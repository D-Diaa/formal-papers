module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Alpern Word Tilings and Discrete DAG Flow Decomposition

This module develops the finite combinatorial core underlying the independent Alpern lemma
with prescribed tower masses: tilings of discrete intervals `{0, ..., l - 1}` by tiles of
lengths `N` and `N + 1`, Frobenius coin representations for `{N, N + 1}`, nonnegative flows
on the Alpern `(N, N + 1)` DAG and their greedy decomposition into convex combinations of
tilings, explicit realization of prescribed interior vertex marginals with fixed boundary
flows, and color-balanced convex combinations of Alpern tilings.

## Main declarations

- `Dynamics.IsAlpernWordTiling`: exact tiling of `{0, ..., l - 1}` by tiles of lengths `N`
  and `N + 1`, with API lemmas `isAlpernWordTiling_def`, `isAlpernWordTiling_iff`,
  `IsAlpernWordTiling.subset_range_left`, `IsAlpernWordTiling.subset_range_right`,
  `IsAlpernWordTiling.mul_card_add`, `isAlpernWordTiling_concat`, and witnesses
  `isAlpernWordTiling_two_two`, `isAlpernWordTiling_two_five`,
  `not_exists_isAlpernWordTiling_two_one`.
- `Dynamics.exists_alpern_decomp_of_ge`, `Dynamics.exists_isAlpernWordTiling_of_ge`:
  Frobenius coin representation for `{N, N + 1}` above `N * (N - 1)`.
- `Dynamics.IsAlpernDagFlow`, `Dynamics.exists_alpernWordTiling_decomp_of_dagFlow`,
  `Dynamics.IsAlpernDagFlow.add_le_source`: nonnegative flows on the Alpern DAG `{0, ..., l}`
  and greedy path decomposition into convex combinations of Alpern word tilings.
- `Dynamics.exists_alpernDagFlow_interior_marginals`: explicit realization of arbitrary
  interior marginals `π m ∈ [1 / (N + 1), 1 / N]` agreeing with `c` on boundary collars,
  with boundary occupancy independent of the interior values of `π`.
- `Dynamics.alpernFlowThreshold`,
  `Dynamics.exists_convex_comb_isAlpernWordTiling_color_balanced`: color-balanced convex
  combinations of Alpern word tilings.
-/

@[expose] public section

namespace Dynamics

open Finset

/-! ### Alpern word tilings -/

/-- An Alpern word tiling of `{0, ..., l - 1}` by disjoint starting sets `J_N` (tiles of
length `N`) and `J_succ` (tiles of length `N + 1`) covering every position `k < l`
uniquely. -/
def IsAlpernWordTiling (N l : ℕ) (J_N J_succ : Finset ℕ) : Prop :=
  Disjoint J_N J_succ ∧
  (∀ j ∈ J_N, j + N ≤ l) ∧
  (∀ j ∈ J_succ, j + (N + 1) ≤ l) ∧
  (∀ k < l, ∃! j, (j ∈ J_N ∧ j ≤ k ∧ k < j + N) ∨ (j ∈ J_succ ∧ j ≤ k ∧ k < j + (N + 1)))

/-- Definitional unfolding of `IsAlpernWordTiling`. -/
lemma isAlpernWordTiling_def (N l : ℕ) (J_N J_succ : Finset ℕ) :
    IsAlpernWordTiling N l J_N J_succ ↔
      Disjoint J_N J_succ ∧
      (∀ j ∈ J_N, j + N ≤ l) ∧
      (∀ j ∈ J_succ, j + (N + 1) ≤ l) ∧
      (∀ k < l, ∃! j,
        (j ∈ J_N ∧ j ≤ k ∧ k < j + N) ∨ (j ∈ J_succ ∧ j ≤ k ∧ k < j + (N + 1))) :=
  Iff.rfl

/-- Simp characterization of `IsAlpernWordTiling`. -/
@[simp, grind =]
lemma isAlpernWordTiling_iff (N l : ℕ) (J_N J_succ : Finset ℕ) :
    IsAlpernWordTiling N l J_N J_succ ↔
      Disjoint J_N J_succ ∧
      (∀ j ∈ J_N, j + N ≤ l) ∧
      (∀ j ∈ J_succ, j + (N + 1) ≤ l) ∧
      (∀ k < l, ∃! j,
        (j ∈ J_N ∧ j ≤ k ∧ k < j + N) ∨ (j ∈ J_succ ∧ j ≤ k ∧ k < j + (N + 1))) :=
  Iff.rfl

/-- Starting indices of `N`-tiles in an Alpern word tiling lie in `range l` when `1 ≤ N`. -/
lemma IsAlpernWordTiling.subset_range_left {N l : ℕ} (hN : 1 ≤ N) {J_N J_succ : Finset ℕ}
    (h : IsAlpernWordTiling N l J_N J_succ) : J_N ⊆ range l := fun j hj ↦
  mem_range.mpr (by have := h.2.1 j hj; omega)

/-- Starting indices of `(N + 1)`-tiles in an Alpern word tiling lie in `range l`. -/
lemma IsAlpernWordTiling.subset_range_right {N l : ℕ} {J_N J_succ : Finset ℕ}
    (h : IsAlpernWordTiling N l J_N J_succ) : J_succ ⊆ range l := fun j hj ↦
  mem_range.mpr (by have := h.2.2.1 j hj; omega)

/-- All starting indices of an Alpern word tiling lie in `range l` when `1 ≤ N`. -/
lemma IsAlpernWordTiling.subset_range_union {N l : ℕ} (hN : 1 ≤ N) {J_N J_succ : Finset ℕ}
    (h : IsAlpernWordTiling N l J_N J_succ) : J_N ∪ J_succ ⊆ range l :=
  union_subset (h.subset_range_left hN) h.subset_range_right

/-- The lengths of all tiles in an Alpern word tiling of `{0, ..., l - 1}` sum to `l`. -/
theorem IsAlpernWordTiling.mul_card_add {N l : ℕ} {J_N J_succ : Finset ℕ}
    (h : IsAlpernWordTiling N l J_N J_succ) :
    J_N.card * N + J_succ.card * (N + 1) = l := by
  have hdisj : Disjoint (J_N.biUnion fun j ↦ Ico j (j + N))
      (J_succ.biUnion fun j ↦ Ico j (j + (N + 1))) := by
    rw [disjoint_biUnion_left]
    intro j₁ hj₁
    rw [disjoint_biUnion_right]
    intro j₂ hj₂
    rw [disjoint_left]
    intro k hk₁ hk₂
    simp only [mem_Ico] at hk₁ hk₂
    obtain ⟨_, _, hj_uniq⟩ := h.2.2.2 k (lt_of_lt_of_le hk₁.2 (h.2.1 j₁ hj₁))
    exact disjoint_left.mp h.1 hj₁
      (((hj_uniq j₁ (Or.inl ⟨hj₁, hk₁⟩)).trans (hj_uniq j₂ (Or.inr ⟨hj₂, hk₂⟩)).symm) ▸ hj₂)
  have h1 : (J_N.biUnion fun j ↦ Ico j (j + N)).card = J_N.card * N := by
    rw [card_biUnion]
    · simp [Nat.card_Ico]
    · intro j₁ hj₁ j₂ hj₂ hne s hs₁ hs₂ k hk
      have hk₁ := mem_Ico.mp (hs₁ hk); have hk₂ := mem_Ico.mp (hs₂ hk)
      obtain ⟨_, _, hj_uniq⟩ := h.2.2.2 k (lt_of_lt_of_le hk₁.2 (h.2.1 j₁ hj₁))
      exact False.elim (hne ((hj_uniq j₁ (Or.inl ⟨hj₁, hk₁⟩)).trans
        (hj_uniq j₂ (Or.inl ⟨hj₂, hk₂⟩)).symm))
  have h2 : (J_succ.biUnion fun j ↦ Ico j (j + (N + 1))).card = J_succ.card * (N + 1) := by
    rw [card_biUnion]
    · simp [Nat.card_Ico]
    · intro j₁ hj₁ j₂ hj₂ hne s hs₁ hs₂ k hk
      have hk₁ := mem_Ico.mp (hs₁ hk); have hk₂ := mem_Ico.mp (hs₂ hk)
      obtain ⟨_, _, hj_uniq⟩ := h.2.2.2 k (lt_of_lt_of_le hk₁.2 (h.2.2.1 j₁ hj₁))
      exact False.elim (hne ((hj_uniq j₁ (Or.inr ⟨hj₁, hk₁⟩)).trans
        (hj_uniq j₂ (Or.inr ⟨hj₂, hk₂⟩)).symm))
  have hunion : (J_N.biUnion fun j ↦ Ico j (j + N)) ∪
      (J_succ.biUnion fun j ↦ Ico j (j + (N + 1))) = range l := by
    ext k
    simp only [mem_union, mem_biUnion, mem_Ico, mem_range]
    refine ⟨fun h' ↦ h'.elim (fun ⟨j, hj, _, hk⟩ ↦ lt_of_lt_of_le hk (h.2.1 j hj))
      (fun ⟨j, hj, _, hk⟩ ↦ lt_of_lt_of_le hk (h.2.2.1 j hj)), fun hk ↦ ?_⟩
    obtain ⟨j, ⟨hjN, hle, hlt⟩ | ⟨hjS, hle, hlt⟩, _⟩ := h.2.2.2 k hk
    · exact Or.inl ⟨j, hjN, hle, hlt⟩
    · exact Or.inr ⟨j, hjS, hle, hlt⟩
  rw [← h1, ← h2, ← card_union_of_disjoint hdisj, hunion, card_range]

/-- The empty tiling covers the empty interval `{0, ..., -1}`. -/
lemma isAlpernWordTiling_zero (N : ℕ) : IsAlpernWordTiling N 0 ∅ ∅ := by
  simp [IsAlpernWordTiling]

/-- A single tile of length `N` tiles `{0, ..., N - 1}`. -/
lemma isAlpernWordTiling_single_left (N : ℕ) : IsAlpernWordTiling N N {0} ∅ := by
  refine ⟨disjoint_empty_right _, by simp, by simp, fun k hk ↦
    ⟨0, Or.inl ⟨mem_singleton_self 0, Nat.zero_le k, by omega⟩, ?_⟩⟩
  rintro j (⟨hj, _⟩ | ⟨hj, _⟩)
  · exact mem_singleton.mp hj
  · exact (notMem_empty j hj).elim

/-- A single tile of length `N + 1` tiles `{0, ..., N}`. -/
lemma isAlpernWordTiling_single_right (N : ℕ) : IsAlpernWordTiling N (N + 1) ∅ {0} := by
  refine ⟨disjoint_empty_left _, by simp, by simp, fun k hk ↦
    ⟨0, Or.inr ⟨mem_singleton_self 0, Nat.zero_le k, by omega⟩, ?_⟩⟩
  rintro j (⟨hj, _⟩ | ⟨hj, _⟩)
  · exact (notMem_empty j hj).elim
  · exact mem_singleton.mp hj

/-- Concatenation of Alpern word tilings on `[0, m)` and `[0, l - m)` yields a tiling of
`[0, l)` when `1 ≤ N` and `m ≤ l`. -/
theorem isAlpernWordTiling_concat {N m l : ℕ} (hN : 1 ≤ N)
    {J_N₁ J_succ₁ J_N₂ J_succ₂ : Finset ℕ}
    (h₁ : IsAlpernWordTiling N m J_N₁ J_succ₁)
    (h₂ : IsAlpernWordTiling N (l - m) J_N₂ J_succ₂) (hml : m ≤ l) :
    IsAlpernWordTiling N l (J_N₁ ∪ J_N₂.image (· + m))
      (J_succ₁ ∪ J_succ₂.image (· + m)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    refine ⟨⟨h₁.1, disjoint_right.mpr fun x hx hx₁ ↦ ?_⟩,
      ⟨disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_, disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_⟩⟩
    · obtain ⟨j₂, _, rfl⟩ := mem_image.mp hx; have := h₁.2.1 (j₂ + m) hx₁; omega
    · obtain ⟨j₁, _, rfl⟩ := mem_image.mp hx₁; have := h₁.2.2.1 (j₁ + m) hx₂; omega
    · obtain ⟨j₁, hj₁, rfl⟩ := mem_image.mp hx₁; obtain ⟨j₂, hj₂, hEq⟩ := mem_image.mp hx₂
      exact disjoint_left.mp h₂.1 hj₁ ((by omega : j₁ = j₂) ▸ hj₂)
  · intro j hj
    rcases mem_union.mp hj with hj | hj
    · exact (h₁.2.1 j hj).trans hml
    · obtain ⟨j₂, hj₂, rfl⟩ := mem_image.mp hj; have := h₂.2.1 j₂ hj₂; omega
  · intro j hj
    rcases mem_union.mp hj with hj | hj
    · exact (h₁.2.2.1 j hj).trans hml
    · obtain ⟨j₂, hj₂, rfl⟩ := mem_image.mp hj; have := h₂.2.2.1 j₂ hj₂; omega
  · intro k hk
    by_cases hkm : k < m
    · obtain ⟨j, hj, hj_uniq⟩ := h₁.2.2.2 k hkm
      refine ⟨j, hj.imp (fun ⟨hN', h⟩ ↦ ⟨mem_union_left _ hN', h⟩)
        (fun ⟨hS', h⟩ ↦ ⟨mem_union_left _ hS', h⟩), fun j' hj' ↦ ?_⟩
      rcases hj' with ⟨hj'N, hle, hlt⟩ | ⟨hj'S, hle, hlt⟩
      · rcases mem_union.mp hj'N with hj'₁ | hj'₂
        · exact hj_uniq j' (Or.inl ⟨hj'₁, hle, hlt⟩)
        · obtain ⟨j₂, _, rfl⟩ := mem_image.mp hj'₂; omega
      · rcases mem_union.mp hj'S with hj'₁ | hj'₂
        · exact hj_uniq j' (Or.inr ⟨hj'₁, hle, hlt⟩)
        · obtain ⟨j₂, _, rfl⟩ := mem_image.mp hj'₂; omega
    · obtain ⟨j₂, hj₂, hj₂_uniq⟩ := h₂.2.2.2 (k - m) (by omega)
      refine ⟨j₂ + m, hj₂.imp
        (fun ⟨hN', hle, hlt⟩ ↦ ⟨mem_union_right _ (mem_image_of_mem _ hN'), by omega, by omega⟩)
        (fun ⟨hS', hle, hlt⟩ ↦ ⟨mem_union_right _ (mem_image_of_mem _ hS'), by omega, by omega⟩),
        fun j' hj' ↦ ?_⟩
      rcases hj' with ⟨hj'N, hle, hlt⟩ | ⟨hj'S, hle, hlt⟩
      · rcases mem_union.mp hj'N with hj'₁ | hj'₂
        · have := h₁.2.1 j' hj'₁; omega
        · obtain ⟨j₂', hj₂', rfl⟩ := mem_image.mp hj'₂
          have := hj₂_uniq j₂' (Or.inl ⟨hj₂', by omega, by omega⟩); omega
      · rcases mem_union.mp hj'S with hj'₁ | hj'₂
        · have := h₁.2.2.1 j' hj'₁; omega
        · obtain ⟨j₂', hj₂', rfl⟩ := mem_image.mp hj'₂
          have := hj₂_uniq j₂' (Or.inr ⟨hj₂', by omega, by omega⟩); omega

/-- Positive witness: `{0}` tiles `{0, 1}` with a single tile of length `2`. -/
theorem isAlpernWordTiling_two_two : IsAlpernWordTiling 2 2 {0} ∅ :=
  isAlpernWordTiling_single_left 2

/-- Positive witness: `{0}` (length `2`) and `{2}` (length `3`) tile `{0, ..., 4}`. -/
theorem isAlpernWordTiling_two_five : IsAlpernWordTiling 2 5 {0} {2} := by
  simpa using isAlpernWordTiling_concat (by omega : 1 ≤ 2)
    (isAlpernWordTiling_single_left 2) (isAlpernWordTiling_single_right 2) (by omega : 2 ≤ 5)

/-- Negative witness: `{0}` cannot be tiled by tiles of lengths `2` and `3`. -/
theorem not_exists_isAlpernWordTiling_two_one :
    ¬ ∃ J_N J_succ : Finset ℕ, IsAlpernWordTiling 2 1 J_N J_succ := by
  rintro ⟨J_N, J_succ, h⟩; have := h.mul_card_add; omega

/-! ### Frobenius coin representation for `{N, N + 1}` -/

/-- Every integer `l ≥ N * (N - 1)` is a nonnegative integer linear combination of `N` and
`N + 1`. -/
theorem exists_alpern_decomp_of_ge {N l : ℕ} (hl : N * (N - 1) ≤ l) :
    ∃ a b : ℕ, a * N + b * (N + 1) = l := by
  have hle : N.pred * (N + 1).pred ≤ l := by
    have : N.pred * (N + 1).pred = N * (N - 1) := by
      rw [Nat.pred_eq_sub_one, Nat.pred_eq_sub_one, add_tsub_cancel_right, mul_comm]
    omega
  exact Nat.exists_add_mul_eq_of_gcd_dvd_of_mul_pred_le N (N + 1) l (by simp) hle

private lemma exists_isAlpernWordTiling_mul_left {N : ℕ} (hN : 1 ≤ N) (a : ℕ) :
    ∃ J_N : Finset ℕ, IsAlpernWordTiling N (a * N) J_N ∅ := by
  induction a with
  | zero => exact ⟨∅, by simp⟩
  | succ a ih =>
    obtain ⟨J_N, hJ⟩ := ih
    have hcat := isAlpernWordTiling_concat hN hJ
      (by rw [show (a + 1) * N - a * N = N by rw [add_mul, one_mul, add_tsub_cancel_left]]
          exact isAlpernWordTiling_single_left N)
      (Nat.mul_le_mul_right N (Nat.le_succ a))
    rw [image_empty, union_empty] at hcat; exact ⟨_, hcat⟩

private lemma exists_isAlpernWordTiling_mul_right {N : ℕ} (hN : 1 ≤ N) (b : ℕ) :
    ∃ J_succ : Finset ℕ, IsAlpernWordTiling N (b * (N + 1)) ∅ J_succ := by
  induction b with
  | zero => exact ⟨∅, by simp⟩
  | succ b ih =>
    obtain ⟨J_succ, hJ⟩ := ih
    have hcat := isAlpernWordTiling_concat hN hJ
      (by rw [show (b + 1) * (N + 1) - b * (N + 1) = N + 1 by
            rw [add_mul, one_mul, add_tsub_cancel_left]]
          exact isAlpernWordTiling_single_right N)
      (Nat.mul_le_mul_right (N + 1) (Nat.le_succ b))
    rw [image_empty, union_empty] at hcat; exact ⟨_, hcat⟩

/-- Every interval `{0, ..., l - 1}` of length `l ≥ N * (N - 1)` admits an Alpern word
tiling by tiles of lengths `N` and `N + 1`. -/
theorem exists_isAlpernWordTiling_of_ge {N l : ℕ} (hl : N * (N - 1) ≤ l) :
    ∃ J_N J_succ : Finset ℕ, IsAlpernWordTiling N l J_N J_succ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨∅, range l, disjoint_empty_left _, by simp,
      fun j hj ↦ by rw [mem_range] at hj; omega, fun k hk ↦
      ⟨k, Or.inr ⟨mem_range.mpr hk, le_rfl, by omega⟩, ?_⟩⟩
    rintro j (⟨hj, _⟩ | ⟨_, hle, hlt⟩)
    · exact (notMem_empty j hj).elim
    · omega
  · obtain ⟨a, b, hab⟩ := exists_alpern_decomp_of_ge hl
    obtain ⟨J_N, hN_tile⟩ := exists_isAlpernWordTiling_mul_left hN a
    obtain ⟨J_succ, hS_tile⟩ := exists_isAlpernWordTiling_mul_right hN b
    have hcat := isAlpernWordTiling_concat hN hN_tile
      (by rwa [show l - a * N = b * (N + 1) by omega]) (by omega : a * N ≤ l)
    rw [image_empty, union_empty, empty_union] at hcat; exact ⟨_, _, hcat⟩

/-! ### Alpern DAG flows and greedy path decomposition -/

/-- A nonnegative flow `(fN, fS)` on the Alpern `(N, N + 1)` DAG `{0, ..., l}`: edges
`k ↦ k + N` carry flow `fN k ≥ 0`, edges `k ↦ k + (N + 1)` carry flow `fS k ≥ 0`, out-of-range
edges carry zero flow, and flow conservation holds at every interior vertex `1 ≤ j < l`. -/
def IsAlpernDagFlow (N l : ℕ) (fN fS : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ fN k ∧ 0 ≤ fS k) ∧
  (∀ k, l < k + N → fN k = 0) ∧
  (∀ k, l < k + (N + 1) → fS k = 0) ∧
  (∀ j, 1 ≤ j → j < l →
    fN j + fS j = (if N ≤ j then fN (j - N) else 0) +
      (if N + 1 ≤ j then fS (j - (N + 1)) else 0))

/-- Definitional unfolding of `IsAlpernDagFlow`. -/
lemma isAlpernDagFlow_def (N l : ℕ) (fN fS : ℕ → ℝ) :
    IsAlpernDagFlow N l fN fS ↔
      (∀ k, 0 ≤ fN k ∧ 0 ≤ fS k) ∧
      (∀ k, l < k + N → fN k = 0) ∧
      (∀ k, l < k + (N + 1) → fS k = 0) ∧
      (∀ j, 1 ≤ j → j < l →
        fN j + fS j = (if N ≤ j then fN (j - N) else 0) +
          (if N + 1 ≤ j then fS (j - (N + 1)) else 0)) :=
  Iff.rfl

/-- Simp characterization of `IsAlpernDagFlow`. -/
@[simp, grind =]
lemma isAlpernDagFlow_iff (N l : ℕ) (fN fS : ℕ → ℝ) :
    IsAlpernDagFlow N l fN fS ↔
      (∀ k, 0 ≤ fN k ∧ 0 ≤ fS k) ∧
      (∀ k, l < k + N → fN k = 0) ∧
      (∀ k, l < k + (N + 1) → fS k = 0) ∧
      (∀ j, 1 ≤ j → j < l →
        fN j + fS j = (if N ≤ j then fN (j - N) else 0) +
          (if N + 1 ≤ j then fS (j - (N + 1)) else 0)) :=
  Iff.rfl

/-- Pointwise sum of two Alpern DAG flows is an Alpern DAG flow. -/
lemma IsAlpernDagFlow.add {N l : ℕ} {fN₁ fS₁ fN₂ fS₂ : ℕ → ℝ}
    (h₁ : IsAlpernDagFlow N l fN₁ fS₁) (h₂ : IsAlpernDagFlow N l fN₂ fS₂) :
    IsAlpernDagFlow N l (fun k ↦ fN₁ k + fN₂ k) (fun k ↦ fS₁ k + fS₂ k) := by
  refine ⟨fun k ↦ ⟨add_nonneg (h₁.1 k).1 (h₂.1 k).1, add_nonneg (h₁.1 k).2 (h₂.1 k).2⟩,
    fun k hk ↦ by simp [h₁.2.1 k hk, h₂.2.1 k hk],
    fun k hk ↦ by simp [h₁.2.2.1 k hk, h₂.2.2.1 k hk], fun j hj1 hjl ↦ ?_⟩
  dsimp only; have c₁ := h₁.2.2.2 j hj1 hjl; have c₂ := h₂.2.2.2 j hj1 hjl
  split_ifs at c₁ c₂ ⊢ <;> linarith

/-- Pointwise difference of two Alpern DAG flows is an Alpern DAG flow when nonnegative. -/
lemma IsAlpernDagFlow.sub {N l : ℕ} {fN₁ fS₁ fN₂ fS₂ : ℕ → ℝ}
    (h₁ : IsAlpernDagFlow N l fN₁ fS₁) (h₂ : IsAlpernDagFlow N l fN₂ fS₂)
    (hle : ∀ k, fN₂ k ≤ fN₁ k ∧ fS₂ k ≤ fS₁ k) :
    IsAlpernDagFlow N l (fun k ↦ fN₁ k - fN₂ k) (fun k ↦ fS₁ k - fS₂ k) := by
  refine ⟨fun k ↦ ⟨sub_nonneg.mpr (hle k).1, sub_nonneg.mpr (hle k).2⟩,
    fun k hk ↦ by simp [h₁.2.1 k hk, h₂.2.1 k hk],
    fun k hk ↦ by simp [h₁.2.2.1 k hk, h₂.2.2.1 k hk], fun j hj1 hjl ↦ ?_⟩
  dsimp only; have c₁ := h₁.2.2.2 j hj1 hjl; have c₂ := h₂.2.2.2 j hj1 hjl
  split_ifs at c₁ c₂ ⊢ <;> linarith

/-- In a tiling of `[0, l)` with `1 ≤ l`, the initial vertex `0` starts a unique tile. -/
private lemma IsAlpernWordTiling.source_sum {N l : ℕ} (hl : 1 ≤ l)
    {J_N J_succ : Finset ℕ} (ht : IsAlpernWordTiling N l J_N J_succ) (w : ℝ) :
    (if 0 ∈ J_N then w else 0) + (if 0 ∈ J_succ then w else 0) = w := by
  obtain ⟨j, ⟨hjN, hle, _⟩ | ⟨hjS, hle, _⟩, _⟩ := ht.2.2.2 0 (by omega)
  · obtain rfl : j = 0 := by omega
    simp [hjN, disjoint_left.mp ht.1 hjN]
  · obtain rfl : j = 0 := by omega
    simp [hjS, disjoint_right.mp ht.1 hjS]

/-- In a tiling of `[0, l)` with `1 ≤ N` and `1 ≤ l`, the final vertex `l` receives exactly
one incoming tile edge. -/
private lemma IsAlpernWordTiling.incoming_end {N l : ℕ} (hN : 1 ≤ N) (hl : 1 ≤ l)
    {J_N J_succ : Finset ℕ} (ht : IsAlpernWordTiling N l J_N J_succ) (w : ℝ) :
    (if N ≤ l then if l - N ∈ J_N then w else 0 else 0) +
      (if N + 1 ≤ l then if l - (N + 1) ∈ J_succ then w else 0 else 0) = w := by
  obtain ⟨j, ⟨hjN, hle, hlt⟩ | ⟨hjS, hle, hlt⟩, hj_uniq⟩ := ht.2.2.2 (l - 1) (by omega)
  · have hjend : j + N = l := by have := ht.2.1 j hjN; omega
    have hmemN : l - N ∈ J_N := by rwa [show l - N = j by omega]
    by_cases hS : N + 1 ≤ l
    · have hmS : l - (N + 1) ∉ J_succ := fun h ↦ disjoint_left.mp ht.1 hjN
        ((hj_uniq (l - (N + 1)) (Or.inr ⟨h, by omega, by omega⟩)) ▸ h)
      simp [show N ≤ l by omega, hmemN, hS, hmS]
    · simp [show N ≤ l by omega, hmemN, hS]
  · have hjend : j + (N + 1) = l := by have := ht.2.2.1 j hjS; omega
    have hmemS : l - (N + 1) ∈ J_succ := by rwa [show l - (N + 1) = j by omega]
    by_cases hNl : N ≤ l
    · have hmN : l - N ∉ J_N := fun h ↦ disjoint_left.mp ht.1
        ((hj_uniq (l - N) (Or.inl ⟨h, by omega, by omega⟩)) ▸ h) hjS
      simp [show N + 1 ≤ l by omega, hmemS, hNl, hmN]
    · simp [show N + 1 ≤ l by omega, hmemS, hNl]

/-- A single Alpern word tiling weighted by `w ≥ 0` defines an Alpern DAG flow when `1 ≤ N`. -/
theorem IsAlpernWordTiling.isAlpernDagFlow {N l : ℕ} (hN : 1 ≤ N)
    {J_N J_succ : Finset ℕ} (ht : IsAlpernWordTiling N l J_N J_succ)
    {w : ℝ} (hw : 0 ≤ w) :
    IsAlpernDagFlow N l (fun k ↦ if k ∈ J_N then w else 0)
      (fun k ↦ if k ∈ J_succ then w else 0) := by
  refine ⟨fun k ↦ ⟨by dsimp only; split_ifs <;> linarith,
      by dsimp only; split_ifs <;> linarith⟩,
    fun k hk ↦ by simp [show k ∉ J_N from fun h ↦ by have := ht.2.1 k h; omega],
    fun k hk ↦ by simp [show k ∉ J_succ from fun h ↦ by have := ht.2.2.1 k h; omega],
    fun j hj1 hjl ↦ ?_⟩
  dsimp only
  obtain ⟨j₀, hj₀, hj₀_uniq⟩ := ht.2.2.2 j hjl
  obtain ⟨j₁, hj₁, hj₁_uniq⟩ := ht.2.2.2 (j - 1) (by omega)
  by_cases hjj0 : j = j₀
  · subst hjj0
    have hL : (if j ∈ J_N then w else 0) + (if j ∈ J_succ then w else 0) = w := by
      rcases hj₀ with ⟨hjN, _⟩ | ⟨hjS, _⟩
      · simp [hjN, disjoint_left.mp ht.1 hjN]
      · simp [hjS, disjoint_right.mp ht.1 hjS]
    have hne : j₁ ≠ j := by rcases hj₁ with ⟨_, hle, _⟩ | ⟨_, hle, _⟩ <;> omega
    have hR : (if N ≤ j then if j - N ∈ J_N then w else 0 else 0) +
        (if N + 1 ≤ j then if j - (N + 1) ∈ J_succ then w else 0 else 0) = w := by
      rcases hj₁ with ⟨hj₁N, hle₁, hlt₁⟩ | ⟨hj₁S, hle₁, hlt₁⟩
      · have hj₁end : j₁ + N = j := by
          by_contra! hne'; exact hne (hj₀_uniq j₁ (Or.inl ⟨hj₁N, by omega, by omega⟩))
        have hmN : j - N ∈ J_N := by rwa [show j - N = j₁ by omega]
        by_cases hS : N + 1 ≤ j
        · have hmS : j - (N + 1) ∉ J_succ := fun h ↦ disjoint_left.mp ht.1 hj₁N
            ((hj₁_uniq (j - (N + 1)) (Or.inr ⟨h, by omega, by omega⟩)) ▸ h)
          simp [show N ≤ j by omega, hmN, hS, hmS]
        · simp [show N ≤ j by omega, hmN, hS]
      · have hj₁end : j₁ + (N + 1) = j := by
          by_contra! hne'; exact hne (hj₀_uniq j₁ (Or.inr ⟨hj₁S, by omega, by omega⟩))
        have hmS : j - (N + 1) ∈ J_succ := by rwa [show j - (N + 1) = j₁ by omega]
        by_cases hNj : N ≤ j
        · have hmN : j - N ∉ J_N := fun h ↦ disjoint_left.mp ht.1
            ((hj₁_uniq (j - N) (Or.inl ⟨h, by omega, by omega⟩)) ▸ h) hj₁S
          simp [show N + 1 ≤ j by omega, hmS, hNj, hmN]
        · simp [show N + 1 ≤ j by omega, hmS, hNj]
    exact hL.trans hR.symm
  · have hnotN : j ∉ J_N := fun h ↦ hjj0 (hj₀_uniq j (Or.inl ⟨h, le_rfl, by omega⟩))
    have hnotS : j ∉ J_succ := fun h ↦ hjj0 (hj₀_uniq j (Or.inr ⟨h, le_rfl, by omega⟩))
    have hj10 : j₁ = j₀ := by
      rcases hj₀ with ⟨hjN, hle, hlt⟩ | ⟨hjS, hle, hlt⟩
      · exact (hj₁_uniq j₀ (Or.inl ⟨hjN, by omega, by omega⟩)).symm
      · exact (hj₁_uniq j₀ (Or.inr ⟨hjS, by omega, by omega⟩)).symm
    subst hj10
    have hR1 : (if N ≤ j then if j - N ∈ J_N then w else 0 else 0) = 0 := by
      by_cases hNj : N ≤ j
      · have hmN : j - N ∉ J_N := fun h ↦ by
          have heq := hj₁_uniq (j - N) (Or.inl ⟨h, by omega, by omega⟩)
          rcases hj₀ with ⟨_, _, hlt⟩ | ⟨hjS, _, _⟩
          · omega
          · exact disjoint_left.mp ht.1 (heq ▸ h) hjS
        simp [hNj, hmN]
      · simp [hNj]
    have hR2 : (if N + 1 ≤ j then if j - (N + 1) ∈ J_succ then w else 0 else 0) = 0 := by
      by_cases hSj : N + 1 ≤ j
      · have hmS : j - (N + 1) ∉ J_succ := fun h ↦ by
          have heq := hj₁_uniq (j - (N + 1)) (Or.inr ⟨h, by omega, by omega⟩)
          rcases hj₀ with ⟨hjN, _, _⟩ | ⟨_, _, hlt⟩
          · exact disjoint_left.mp ht.1 hjN (heq ▸ h)
          · omega
        simp [hSj, hmS]
      · simp [hSj]
    rw [hR1, hR2]; simp [hnotN, hnotS]

/-- An Alpern DAG flow with zero source outflow vanishes identically when `1 ≤ N`. -/
lemma IsAlpernDagFlow.eq_zero_of_source_zero {N l : ℕ} (hN : 1 ≤ N) {fN fS : ℕ → ℝ}
    (hf : IsAlpernDagFlow N l fN fS) (h0 : fN 0 + fS 0 = 0) :
    ∀ k, fN k = 0 ∧ fS k = 0 := fun k ↦ by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact ⟨by linarith [(hf.1 0).1, (hf.1 0).2], by linarith [(hf.1 0).1, (hf.1 0).2]⟩
    · by_cases hkl : k < l
      · have hcons := hf.2.2.2 k hkpos hkl
        have h1 : (if N ≤ k then fN (k - N) else 0) = 0 := by
          split_ifs with hNk
          · exact (ih (k - N) (by omega)).1
          · rfl
        have h2 : (if N + 1 ≤ k then fS (k - (N + 1)) else 0) = 0 := by
          split_ifs with hSk
          · exact (ih (k - (N + 1)) (by omega)).2
          · rfl
        exact ⟨by linarith [(hf.1 k).1, (hf.1 k).2], by linarith [(hf.1 k).1, (hf.1 k).2]⟩
      · exact ⟨hf.2.1 k (by omega), hf.2.2.1 k (by omega)⟩

private lemma exists_alpernWordTiling_pos_path_aux {N l : ℕ} (hN : 1 ≤ N)
    {fN fS : ℕ → ℝ} (hf : IsAlpernDagFlow N l fN fS) :
    ∀ d k, l - k = d → k ≤ l → (k = l ∨ 0 < fN k + fS k) →
      ∃ J_N J_succ : Finset ℕ, IsAlpernWordTiling N (l - k) J_N J_succ ∧
        (∀ j ∈ J_N, 0 < fN (j + k)) ∧ (∀ j ∈ J_succ, 0 < fS (j + k)) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro k rfl hkl hpos
    rcases eq_or_lt_of_le hkl with rfl | hlt
    · exact ⟨∅, ∅, by simp, fun j hj ↦ (notMem_empty j hj).elim,
        fun j hj ↦ (notMem_empty j hj).elim⟩
    · have hsum : 0 < fN k + fS k := hpos.resolve_left (ne_of_lt hlt)
      rcases lt_or_ge 0 (fN k) with hfN | hfN
      · have hkN : k + N ≤ l := by by_contra! hgt; linarith [hf.2.1 k hgt]
        have hnext : k + N = l ∨ 0 < fN (k + N) + fS (k + N) := by
          rcases eq_or_lt_of_le hkN with heq | hltN
          · exact Or.inl heq
          · refine Or.inr ?_
            have hcons := hf.2.2.2 (k + N) (by omega) hltN
            have hifN : (if N ≤ k + N then fN (k + N - N) else 0) = fN k := by simp
            have hSnonneg : 0 ≤ if N + 1 ≤ k + N then fS (k + N - (N + 1)) else 0 := by
              split_ifs <;> [exact (hf.1 _).2; exact le_rfl]
            linarith
        obtain ⟨J_N', J_succ', ht', hJN', hJS'⟩ :=
          ih (l - (k + N)) (by omega) (k + N) rfl hkN hnext
        refine ⟨insert 0 (J_N'.image (· + N)), J_succ'.image (· + N), ?_, ?_, ?_⟩
        · have hcat := isAlpernWordTiling_concat hN (isAlpernWordTiling_single_left N)
            (by rwa [show l - k - N = l - (k + N) by omega]) (by omega)
          simpa [singleton_union] using hcat
        · intro j hj
          rcases mem_insert.mp hj with rfl | hj
          · simpa using hfN
          · obtain ⟨j', hj', rfl⟩ := mem_image.mp hj; convert hJN' j' hj' using 2; omega
        · intro j hj
          obtain ⟨j', hj', rfl⟩ := mem_image.mp hj; convert hJS' j' hj' using 2; omega
      · have hfS : 0 < fS k := by linarith
        have hkS : k + (N + 1) ≤ l := by by_contra! hgt; linarith [hf.2.2.1 k hgt]
        have hnext : k + (N + 1) = l ∨ 0 < fN (k + (N + 1)) + fS (k + (N + 1)) := by
          rcases eq_or_lt_of_le hkS with heq | hltS
          · exact Or.inl heq
          · refine Or.inr ?_
            have hcons := hf.2.2.2 (k + (N + 1)) (by omega) hltS
            have hifS :
                (if N + 1 ≤ k + (N + 1) then fS (k + (N + 1) - (N + 1)) else 0) = fS k := by simp
            have hNnonneg : 0 ≤ if N ≤ k + (N + 1) then fN (k + (N + 1) - N) else 0 := by
              split_ifs <;> [exact (hf.1 _).1; exact le_rfl]
            linarith
        obtain ⟨J_N', J_succ', ht', hJN', hJS'⟩ :=
          ih (l - (k + (N + 1))) (by omega) (k + (N + 1)) rfl hkS hnext
        refine ⟨J_N'.image (· + (N + 1)), insert 0 (J_succ'.image (· + (N + 1))), ?_, ?_, ?_⟩
        · have hcat := isAlpernWordTiling_concat hN (isAlpernWordTiling_single_right N)
            (by rwa [show l - k - (N + 1) = l - (k + (N + 1)) by omega]) (by omega)
          simpa [singleton_union] using hcat
        · intro j hj
          obtain ⟨j', hj', rfl⟩ := mem_image.mp hj; convert hJN' j' hj' using 2; omega
        · intro j hj
          rcases mem_insert.mp hj with rfl | hj
          · simpa using hfS
          · obtain ⟨j', hj', rfl⟩ := mem_image.mp hj; convert hJS' j' hj' using 2; omega

/-- Every nonnegative flow on the Alpern DAG `{0, ..., l}` (`1 ≤ N`, `1 ≤ l`) decomposes into
a nonnegative linear combination of Alpern word tilings with total weight `fN 0 + fS 0`,
matching every edge flow and every vertex occupancy on `{0, ..., l - 1}`. -/
theorem exists_alpernWordTiling_decomp_of_dagFlow
    {N l : ℕ} (hN : 1 ≤ N) (hl : 1 ≤ l) {fN fS : ℕ → ℝ}
    (hf : IsAlpernDagFlow N l fN fS) :
    ∃ (R : ℕ) (p : Fin R → ℝ) (J_N J_succ : Fin R → Finset ℕ),
      (∀ r, 0 ≤ p r) ∧
      (∑ r, p r = fN 0 + fS 0) ∧
      (∀ r, IsAlpernWordTiling N l (J_N r) (J_succ r)) ∧
      (∀ k < l, ∑ r, (if k ∈ J_N r then p r else 0) = fN k) ∧
      (∀ k < l, ∑ r, (if k ∈ J_succ r then p r else 0) = fS k) ∧
      (∀ k < l, ∑ r, (if k ∈ J_N r ∪ J_succ r then p r else 0) = fN k + fS k) := by
  classical
  have hmain : ∀ m (fN fS : ℕ → ℝ), IsAlpernDagFlow N l fN fS →
      ((range l).filter fun k ↦ 0 < fN k).card + ((range l).filter fun k ↦ 0 < fS k).card = m →
      ∃ (R : ℕ) (p : Fin R → ℝ) (J_N J_succ : Fin R → Finset ℕ),
        (∀ r, 0 ≤ p r) ∧ (∑ r, p r = fN 0 + fS 0) ∧
        (∀ r, IsAlpernWordTiling N l (J_N r) (J_succ r)) ∧
        (∀ k < l, ∑ r, (if k ∈ J_N r then p r else 0) = fN k) ∧
        (∀ k < l, ∑ r, (if k ∈ J_succ r then p r else 0) = fS k) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro fN fS hf hm
      have h0nonneg : 0 ≤ fN 0 + fS 0 := add_nonneg (hf.1 0).1 (hf.1 0).2
      rcases eq_or_lt_of_le h0nonneg with h0eq | h0pos
      · have hzero := hf.eq_zero_of_source_zero hN h0eq.symm
        exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun r ↦ r.elim0, by simp [← h0eq],
          fun r ↦ r.elim0, fun k _ ↦ by simp [(hzero k).1], fun k _ ↦ by simp [(hzero k).2]⟩
      · obtain ⟨J_N₀, J_succ₀, ht₀, hJN₀, hJS₀⟩ :=
          exists_alpernWordTiling_pos_path_aux hN hf l 0 (Nat.sub_zero l) (Nat.zero_le l)
            (Or.inr h0pos)
        simp only [Nat.sub_zero, add_zero] at ht₀ hJN₀ hJS₀
        let E : Finset ℝ := J_N₀.image fN ∪ J_succ₀.image fS
        have hEne : E.Nonempty := by
          obtain ⟨j, ⟨hjN, _⟩ | ⟨hjS, _⟩, _⟩ := ht₀.2.2.2 0 (by omega)
          · exact ⟨fN j, mem_union_left _ (mem_image_of_mem fN hjN)⟩
          · exact ⟨fS j, mem_union_right _ (mem_image_of_mem fS hjS)⟩
        let w : ℝ := E.min' hEne
        have hw_pos : 0 < w := by
          change 0 < E.min' hEne
          rcases mem_union.mp (min'_mem E hEne) with hmem | hmem
          · obtain ⟨j, hj, hjw⟩ := mem_image.mp hmem; rw [← hjw]; exact hJN₀ j hj
          · obtain ⟨j, hj, hjw⟩ := mem_image.mp hmem; rw [← hjw]; exact hJS₀ j hj
        have hwN : ∀ j ∈ J_N₀, w ≤ fN j := fun j hj ↦
          min'_le E (fN j) (mem_union_left _ (mem_image_of_mem fN hj))
        have hwS : ∀ j ∈ J_succ₀, w ≤ fS j := fun j hj ↦
          min'_le E (fS j) (mem_union_right _ (mem_image_of_mem fS hj))
        let fN' : ℕ → ℝ := fun k ↦ fN k - if k ∈ J_N₀ then w else 0
        let fS' : ℕ → ℝ := fun k ↦ fS k - if k ∈ J_succ₀ then w else 0
        have hf' : IsAlpernDagFlow N l fN' fS' :=
          hf.sub (ht₀.isAlpernDagFlow hN hw_pos.le) fun k ↦
            ⟨by split_ifs with hk <;> [exact hwN k hk; exact (hf.1 k).1],
             by split_ifs with hk <;> [exact hwS k hk; exact (hf.1 k).2]⟩
        have hsubN : ((range l).filter fun k ↦ 0 < fN' k) ⊆
            ((range l).filter fun k ↦ 0 < fN k) := fun k hk ↦ by
          simp only [mem_filter] at hk ⊢
          have : (if k ∈ J_N₀ then w else 0) ≥ 0 := by split_ifs <;> linarith
          exact ⟨hk.1, by linarith [hk.2]⟩
        have hsubS : ((range l).filter fun k ↦ 0 < fS' k) ⊆
            ((range l).filter fun k ↦ 0 < fS k) := fun k hk ↦ by
          simp only [mem_filter] at hk ⊢
          have : (if k ∈ J_succ₀ then w else 0) ≥ 0 := by split_ifs <;> linarith
          exact ⟨hk.1, by linarith [hk.2]⟩
        have hlt_card : ((range l).filter fun k ↦ 0 < fN' k).card +
            ((range l).filter fun k ↦ 0 < fS' k).card < m := by
          rw [← hm]
          rcases mem_union.mp (min'_mem E hEne) with hmem | hmem
          · obtain ⟨j, hj, hjw⟩ := mem_image.mp hmem
            have hss : ((range l).filter fun k ↦ 0 < fN' k) ⊂
                ((range l).filter fun k ↦ 0 < fN k) := by
              refine Finset.ssubset_iff_subset_ne.mpr ⟨hsubN, fun heq ↦ ?_⟩
              have hj_in : j ∈ (range l).filter fun k ↦ 0 < fN k :=
                mem_filter.mpr ⟨ht₀.subset_range_left hN hj, hJN₀ j hj⟩
              rw [← heq, mem_filter] at hj_in
              simp only [fN', hj, ↓reduceIte, hjw] at hj_in; linarith [hj_in.2]
            exact add_lt_add_of_lt_of_le (card_lt_card hss) (card_le_card hsubS)
          · obtain ⟨j, hj, hjw⟩ := mem_image.mp hmem
            have hss : ((range l).filter fun k ↦ 0 < fS' k) ⊂
                ((range l).filter fun k ↦ 0 < fS k) := by
              refine Finset.ssubset_iff_subset_ne.mpr ⟨hsubS, fun heq ↦ ?_⟩
              have hj_in : j ∈ (range l).filter fun k ↦ 0 < fS k :=
                mem_filter.mpr ⟨ht₀.subset_range_right hj, hJS₀ j hj⟩
              rw [← heq, mem_filter] at hj_in
              simp only [fS', hj, ↓reduceIte, hjw] at hj_in; linarith [hj_in.2]
            exact add_lt_add_of_le_of_lt (card_le_card hsubN) (card_lt_card hss)
        obtain ⟨R', p', J_N', J_succ', hp', hsum', ht', hrecN', hrecS'⟩ :=
          ih _ hlt_card fN' fS' hf' rfl
        refine ⟨R' + 1, Fin.cons w p', Fin.cons J_N₀ J_N', Fin.cons J_succ₀ J_succ',
          Fin.cases hw_pos.le hp', ?_, Fin.cases ht₀ ht', ?_, ?_⟩
        · rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]
          linarith [ht₀.source_sum hl w, hsum']
        · intro k hk; rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
          linarith [hrecN' k hk]
        · intro k hk; rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
          linarith [hrecS' k hk]
  obtain ⟨R, p, J_N, J_succ, hp, hsum, ht, hrecN, hrecS⟩ := hmain _ fN fS hf rfl
  refine ⟨R, p, J_N, J_succ, hp, hsum, ht, hrecN, hrecS, fun k hk ↦ ?_⟩
  have hpoint : ∀ r, (if k ∈ J_N r ∪ J_succ r then p r else 0) =
      (if k ∈ J_N r then p r else 0) + (if k ∈ J_succ r then p r else 0) := fun r ↦ by
    by_cases hkN : k ∈ J_N r
    · simp [hkN, disjoint_left.mp (ht r).1 hkN]
    · by_cases hkS : k ∈ J_succ r <;> simp [hkN, hkS]
  simp_rw [hpoint, sum_add_distrib, hrecN k hk, hrecS k hk]

/-- Vertex occupancy `fN k + fS k` at any vertex `k < l` of an Alpern DAG flow is bounded
above by the source outflow `fN 0 + fS 0`. -/
theorem IsAlpernDagFlow.add_le_source {N l : ℕ} (hN : 1 ≤ N) {fN fS : ℕ → ℝ}
    (hf : IsAlpernDagFlow N l fN fS) {k : ℕ} (hk : k < l) :
    fN k + fS k ≤ fN 0 + fS 0 := by
  obtain ⟨R, p, J_N, J_succ, hp, hsum, _, _, _, hrecU⟩ :=
    exists_alpernWordTiling_decomp_of_dagFlow hN (by omega) hf
  rw [← hrecU k hk, ← hsum]
  exact sum_le_sum fun r _ ↦ by split_ifs <;> [exact le_rfl; exact hp r]

/-! ### Explicit interior marginal realizability -/

/-- Left-boundary flow on `[0, K₀)` (`K₀ = N ^ 2 + N`) with source outflow `1` depositing
constant crossing flows into `[K₀, K₀ + N]`. -/
private lemma exists_left_boundary_alpern_flow {N : ℕ} (hN : 1 ≤ N) {c : ℝ}
    (hc_lo : 1 / ((N + 1 : ℕ) : ℝ) < c) (hc_hi : c < 1 / (N : ℝ)) :
    let K₀ := N ^ 2 + N
    ∃ fN fS : ℕ → ℝ,
      (∀ k, 0 ≤ fN k ∧ 0 ≤ fS k) ∧
      (∀ k, K₀ ≤ k → fN k = 0 ∧ fS k = 0) ∧
      (fN 0 + fS 0 = 1) ∧
      (∀ j, 1 ≤ j → j < K₀ →
        fN j + fS j = (if N ≤ j then fN (j - N) else 0) +
          (if N + 1 ≤ j then fS (j - (N + 1)) else 0)) ∧
      (∀ j, K₀ ≤ j →
        (if N ≤ j then fN (j - N) else 0) + (if N + 1 ≤ j then fS (j - (N + 1)) else 0) =
          if j < K₀ + N then c else if j = K₀ + N then 1 - (N : ℝ) * c else 0) := by
  intro K₀
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNc_lt : (N : ℝ) * c < 1 := by
    have := mul_lt_mul_of_pos_left hc_hi hNpos
    rwa [mul_one_div_cancel hNpos.ne'] at this
  have hN1c_gt : 1 < ((N + 1 : ℕ) : ℝ) * c := by
    have := mul_lt_mul_of_pos_left hc_lo hN1pos
    rwa [mul_one_div_cancel hN1pos.ne'] at this
  set wN : ℝ := ((N + 1 : ℕ) : ℝ) * c - 1
  set wS : ℝ := 1 - (N : ℝ) * c
  have hwN_pos : 0 ≤ wN := by linarith
  have hwS_pos : 0 ≤ wS := by linarith
  have hK₀_eq : K₀ = N * N + N := by dsimp only [K₀]; ring
  have hK₀_ge : N + 1 ≤ K₀ := by have := Nat.le_mul_self N; omega
  have htile : ∀ p, K₀ - N - 1 ≤ p →
      ∃ J_N J_succ : Finset ℕ, IsAlpernWordTiling N p J_N J_succ := fun p hp ↦ by
    refine exists_isAlpernWordTiling_of_ge ?_
    cases N with
    | zero => omega
    | succ m =>
      have : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
      have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
      rw [hsub]; omega
  choose JN JS hJ using htile
  let JN' : ℕ → Finset ℕ := fun p ↦ if h : K₀ - N - 1 ≤ p then JN p h else ∅
  let JS' : ℕ → Finset ℕ := fun p ↦ if h : K₀ - N - 1 ≤ p then JS p h else ∅
  have hJ' : ∀ p, K₀ - N - 1 ≤ p → IsAlpernWordTiling N p (JN' p) (JS' p) := fun p hp ↦ by
    simp only [JN', JS', hp, ↓reduceDIte]; exact hJ p hp
  let pN : ℕ → ℕ → ℝ := fun p k ↦ (if k ∈ JN' p then wN else 0) + (if k = p then wN else 0)
  let pS : ℕ → ℕ → ℝ := fun p k ↦ if k ∈ JS' p then wN else 0
  let qN : ℕ → ℕ → ℝ := fun p k ↦ if k ∈ JN' p then wS else 0
  let qS : ℕ → ℕ → ℝ := fun p k ↦ (if k ∈ JS' p then wS else 0) + (if k = p then wS else 0)
  let fN : ℕ → ℝ := fun k ↦
    (∑ p ∈ Ico (K₀ - N) K₀, pN p k) + (∑ p ∈ Ico (K₀ - N - 1) K₀, qN p k)
  let fS : ℕ → ℝ := fun k ↦
    (∑ p ∈ Ico (K₀ - N) K₀, pS p k) + (∑ p ∈ Ico (K₀ - N - 1) K₀, qS p k)
  refine ⟨fN, fS, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    refine ⟨add_nonneg (sum_nonneg fun p _ ↦ ?_) (sum_nonneg fun p _ ↦ ?_),
      add_nonneg (sum_nonneg fun p _ ↦ ?_) (sum_nonneg fun p _ ↦ ?_)⟩ <;>
      · dsimp only [pN, pS, qN, qS]; split_ifs <;> linarith
  · intro k hk
    have hzero : ∀ p, K₀ - N - 1 ≤ p → p < K₀ → k ∉ JN' p ∧ k ∉ JS' p ∧ k ≠ p := fun p h1 h2 ↦
      ⟨fun h ↦ by have := (hJ' p h1).2.1 k h; omega,
       fun h ↦ by have := (hJ' p h1).2.2.1 k h; omega, by omega⟩
    refine ⟨by
      dsimp only [fN]
      rw [sum_eq_zero fun p hp ↦ by
            rw [mem_Ico] at hp; obtain ⟨h1, _, h3⟩ := hzero p (by omega) hp.2; simp [pN, h1, h3],
          sum_eq_zero fun p hp ↦ by
            rw [mem_Ico] at hp; obtain ⟨h1, _, _⟩ := hzero p hp.1 hp.2; simp [qN, h1], add_zero],
      by
      dsimp only [fS]
      rw [sum_eq_zero fun p hp ↦ by
            rw [mem_Ico] at hp; obtain ⟨_, h2, _⟩ := hzero p (by omega) hp.2; simp [pS, h2],
          sum_eq_zero fun p hp ↦ by
            rw [mem_Ico] at hp; obtain ⟨_, h2, h3⟩ := hzero p hp.1 hp.2; simp [qS, h2, h3],
          add_zero]⟩
  · have hp0 : ∀ p ∈ Ico (K₀ - N) K₀, pN p 0 + pS p 0 = wN := fun p hp ↦ by
      rw [mem_Ico] at hp
      have hp_pos : 1 ≤ p := by have := Nat.mul_pos (by omega : 0 < N) (by omega : 0 < N); omega
      have hsrc := (hJ' p (by omega)).source_sum hp_pos wN
      have hne : (0 : ℕ) ≠ p := by omega
      simp only [pN, pS, hne, ↓reduceIte, add_zero]
      exact hsrc
    have hq0 : ∀ p ∈ Ico (K₀ - N - 1) K₀, qN p 0 + qS p 0 = wS := fun p hp ↦ by
      rw [mem_Ico] at hp
      rcases Nat.eq_zero_or_pos p with rfl | hp_pos
      · have ht := hJ' 0 hp.1
        have h1 : 0 ∉ JN' 0 := fun h ↦ by have := ht.2.1 0 h; omega
        have h2 : 0 ∉ JS' 0 := fun h ↦ by have := ht.2.2.1 0 h; omega
        simp [qN, qS, h1, h2]
      · have hsrc := (hJ' p hp.1).source_sum hp_pos wS
        have hne : (0 : ℕ) ≠ p := by omega
        simp only [qN, qS, hne, ↓reduceIte, add_zero]
        exact hsrc
    have hsum_eq : fN 0 + fS 0 =
        (∑ p ∈ Ico (K₀ - N) K₀, (pN p 0 + pS p 0)) +
          (∑ p ∈ Ico (K₀ - N - 1) K₀, (qN p 0 + qS p 0)) := by
      dsimp only [fN, fS]
      rw [sum_add_distrib (f := fun p ↦ pN p 0) (g := fun p ↦ pS p 0),
        sum_add_distrib (f := fun p ↦ qN p 0) (g := fun p ↦ qS p 0)]
      ring
    rw [hsum_eq, sum_congr rfl hp0, sum_congr rfl hq0, sum_const, sum_const,
      Nat.card_Ico, Nat.card_Ico, nsmul_eq_mul, nsmul_eq_mul,
      show K₀ - (K₀ - N) = N by omega, show K₀ - (K₀ - N - 1) = N + 1 by omega]
    dsimp only [wN, wS]; push_cast; ring
  · intro j hj1 hjK
    have hcons_aux : ∀ p (w : ℝ) (isLeft : Bool),
        (if isLeft then K₀ - N ≤ p else K₀ - N - 1 ≤ p) → p < K₀ → 0 ≤ w →
        let aN : ℕ → ℝ := fun k ↦
          (if k ∈ JN' p then w else 0) + (if isLeft ∧ k = p then w else 0)
        let aS : ℕ → ℝ := fun k ↦
          (if k ∈ JS' p then w else 0) + (if !isLeft ∧ k = p then w else 0)
        aN j + aS j =
          (if N ≤ j then aN (j - N) else 0) + (if N + 1 ≤ j then aS (j - (N + 1)) else 0) := by
      intro p w isLeft hp1 hp2 hw aN aS
      have hp1' : K₀ - N - 1 ≤ p := by cases isLeft <;> simp at hp1 <;> omega
      have ht := hJ' p hp1'
      rcases lt_trichotomy j p with hlt | rfl | hgt
      · have hc := (ht.isAlpernDagFlow hN hw).2.2.2 j hj1 hlt
        have h1 : j ≠ p := ne_of_lt hlt
        have h2 : j - N ≠ p := by omega
        have h3 : j - (N + 1) ≠ p := by omega
        dsimp only [aN, aS]
        simp only [h1, h2, h3, and_false, ↓reduceIte, add_zero]
        exact hc
      · have hnotN : j ∉ JN' j := fun h ↦ by have := ht.2.1 j h; omega
        have hnotS : j ∉ JS' j := fun h ↦ by have := ht.2.2.1 j h; omega
        have h2 : j - N ≠ j := by omega
        have h3 : j - (N + 1) ≠ j := by omega
        have hinc := ht.incoming_end hN hj1 w
        dsimp only [aN, aS]
        simp only [hnotN, hnotS, h2, h3, and_false, and_true, ↓reduceIte, zero_add, add_zero]
        cases isLeft <;> simpa using hinc.symm
      · have hnotN : j ∉ JN' p := fun h ↦ by have := ht.2.1 j h; omega
        have hnotS : j ∉ JS' p := fun h ↦ by have := ht.2.2.1 j h; omega
        have h1 : j ≠ p := ne_of_gt hgt
        have hr1 : (if N ≤ j then aN (j - N) else 0) = 0 := by
          split_ifs with hNj
          · have hnot : j - N ∉ JN' p := fun h ↦ by have := ht.2.1 (j - N) h; omega
            have hne : ¬ (isLeft = true ∧ j - N = p) := by
              rintro ⟨rfl, heq⟩; simp at hp1; omega
            simp [aN, hnot, hne]
          · rfl
        have hr2 : (if N + 1 ≤ j then aS (j - (N + 1)) else 0) = 0 := by
          split_ifs with hSj
          · have hnot : j - (N + 1) ∉ JS' p := fun h ↦ by have := ht.2.2.1 (j - (N + 1)) h; omega
            have hne : j - (N + 1) ≠ p := by omega
            simp [aS, hnot, hne]
          · rfl
        rw [hr1, hr2]; simp [aN, aS, hnotN, hnotS, h1]
    have hp_cons : ∀ p ∈ Ico (K₀ - N) K₀, pN p j + pS p j =
        (if N ≤ j then pN p (j - N) else 0) + (if N + 1 ≤ j then pS p (j - (N + 1)) else 0) :=
      fun p hp ↦ by
        rw [mem_Ico] at hp
        simpa [pN, pS] using hcons_aux p wN true (by simp [hp.1]) hp.2 hwN_pos
    have hq_cons : ∀ p ∈ Ico (K₀ - N - 1) K₀, qN p j + qS p j =
        (if N ≤ j then qN p (j - N) else 0) + (if N + 1 ≤ j then qS p (j - (N + 1)) else 0) :=
      fun p hp ↦ by
        rw [mem_Ico] at hp
        simpa [qN, qS] using hcons_aux p wS false (by simp [hp.1]) hp.2 hwS_pos
    have hL : fN j + fS j =
        (∑ p ∈ Ico (K₀ - N) K₀, (pN p j + pS p j)) +
          (∑ p ∈ Ico (K₀ - N - 1) K₀, (qN p j + qS p j)) := by
      dsimp only [fN, fS]
      rw [sum_add_distrib (f := fun p ↦ pN p j) (g := fun p ↦ pS p j),
        sum_add_distrib (f := fun p ↦ qN p j) (g := fun p ↦ qS p j)]
      ring
    rw [hL, sum_congr rfl hp_cons, sum_congr rfl hq_cons, sum_add_distrib, sum_add_distrib]
    dsimp only [fN, fS]
    split_ifs <;> (try simp only [sum_const_zero]) <;> ring
  · intro j hjK
    have hNj : N ≤ j := by omega
    have hSj : N + 1 ≤ j := by omega
    simp only [hNj, hSj, ↓reduceIte]
    have hN_eval : fN (j - N) = if j < K₀ + N then wN else 0 := by
      dsimp only [fN]
      have hq_zero : ∑ p ∈ Ico (K₀ - N - 1) K₀, qN p (j - N) = 0 :=
        sum_eq_zero fun p hp ↦ by
          rw [mem_Ico] at hp
          simp [qN, show j - N ∉ JN' p from fun h ↦ by have := (hJ' p hp.1).2.1 (j - N) h; omega]
      have hp_eq : ∀ p ∈ Ico (K₀ - N) K₀, pN p (j - N) = if p = j - N then wN else 0 :=
        fun p hp ↦ by
          rw [mem_Ico] at hp
          have hnot : j - N ∉ JN' p := fun h ↦ by have := (hJ' p (by omega)).2.1 (j - N) h; omega
          simp [pN, hnot, eq_comm]
      rw [hq_zero, add_zero, sum_congr rfl hp_eq, sum_ite_eq']
      by_cases hlt : j < K₀ + N
      · simp [show j - N ∈ Ico (K₀ - N) K₀ by rw [mem_Ico]; omega, hlt]
      · simp [show j - N ∉ Ico (K₀ - N) K₀ by rw [mem_Ico]; omega, hlt]
    have hS_eval : fS (j - (N + 1)) = if j ≤ K₀ + N then wS else 0 := by
      dsimp only [fS]
      have hp_zero : ∑ p ∈ Ico (K₀ - N) K₀, pS p (j - (N + 1)) = 0 :=
        sum_eq_zero fun p hp ↦ by
          rw [mem_Ico] at hp
          have hnot : j - (N + 1) ∉ JS' p := fun h ↦ by
            have := (hJ' p (by omega)).2.2.1 (j - (N + 1)) h; omega
          simp [pS, hnot]
      have hq_eq : ∀ p ∈ Ico (K₀ - N - 1) K₀,
          qS p (j - (N + 1)) = if p = j - (N + 1) then wS else 0 := fun p hp ↦ by
        rw [mem_Ico] at hp
        have hnot : j - (N + 1) ∉ JS' p := fun h ↦ by
          have := (hJ' p hp.1).2.2.1 (j - (N + 1)) h; omega
        simp [qS, hnot, eq_comm]
      rw [hp_zero, zero_add, sum_congr rfl hq_eq, sum_ite_eq']
      by_cases hle : j ≤ K₀ + N
      · simp [show j - (N + 1) ∈ Ico (K₀ - N - 1) K₀ by rw [mem_Ico]; omega, hle]
      · simp [show j - (N + 1) ∉ Ico (K₀ - N - 1) K₀ by rw [mem_Ico]; omega, hle]
    rw [hN_eval, hS_eval]
    split_ifs
    · dsimp only [wN, wS]; push_cast; ring
    · omega
    · simp [wS]
    · omega
    · omega
    · simp

/-- Right-boundary flow from `M = l - K₀` to `l` absorbing the constant arriving flows `c`
at `j ∈ [M, M + N)` and `1 - N * c` at `j = M + N`. -/
private lemma exists_right_boundary_alpern_flow {N l : ℕ} (hN : 1 ≤ N)
    (hl : 2 * (N ^ 2 + 2 * N + 1) + 2 ≤ l) {c : ℝ}
    (hc_lo : 1 / ((N + 1 : ℕ) : ℝ) < c) (hc_hi : c < 1 / (N : ℝ)) :
    let K₀ := N ^ 2 + N
    let M := l - K₀
    ∃ fN fS : ℕ → ℝ,
      (∀ k, 0 ≤ fN k ∧ 0 ≤ fS k) ∧
      (∀ k, k < M → fN k = 0 ∧ fS k = 0) ∧
      (∀ k, l < k + N → fN k = 0) ∧
      (∀ k, l < k + (N + 1) → fS k = 0) ∧
      (∀ j, M ≤ j → j < l →
        fN j + fS j =
          (if N ≤ j then fN (j - N) else 0) +
          (if N + 1 ≤ j then fS (j - (N + 1)) else 0) +
          (if j < M + N then c else if j = M + N then 1 - (N : ℝ) * c else 0)) := by
  intro K₀ M
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_pos : 0 ≤ c := le_of_lt ((div_pos one_pos (Nat.cast_pos.mpr (by omega))).trans hc_lo)
  have hNc_lt : (N : ℝ) * c < 1 := by
    have := mul_lt_mul_of_pos_left hc_hi hNpos
    rwa [mul_one_div_cancel hNpos.ne'] at this
  set wE : ℝ := 1 - (N : ℝ) * c
  have hwE_pos : 0 ≤ wE := by linarith
  have htile : ∀ s, M ≤ s → s ≤ M + N →
      ∃ J_N J_succ : Finset ℕ, IsAlpernWordTiling N (l - s) J_N J_succ := fun s hs1 hs2 ↦ by
    refine exists_isAlpernWordTiling_of_ge ?_
    have hK₀ : K₀ = N * N + N := by dsimp only [K₀]; ring
    have hge : N * (N - 1) ≤ N * N := Nat.mul_le_mul_left N (Nat.sub_le N 1)
    dsimp only [M] at hs1 hs2; omega
  choose JN JS hJ using htile
  let JN' : ℕ → Finset ℕ := fun s ↦ if h : M ≤ s ∧ s ≤ M + N then JN s h.1 h.2 else ∅
  let JS' : ℕ → Finset ℕ := fun s ↦ if h : M ≤ s ∧ s ≤ M + N then JS s h.1 h.2 else ∅
  have hJ' : ∀ s ∈ Icc M (M + N), IsAlpernWordTiling N (l - s) (JN' s) (JS' s) := fun s hs ↦ by
    have h := mem_Icc.mp hs; simp only [JN', JS', h, and_self, ↓reduceDIte]; exact hJ s h.1 h.2
  let wt : ℕ → ℝ := fun s ↦ if s < M + N then c else wE
  have hwt_nonneg : ∀ s, 0 ≤ wt s := fun s ↦ by dsimp only [wt]; split_ifs <;> linarith
  let rN : ℕ → ℕ → ℝ := fun s k ↦ if s ≤ k ∧ k - s ∈ JN' s then wt s else 0
  let rS : ℕ → ℕ → ℝ := fun s k ↦ if s ≤ k ∧ k - s ∈ JS' s then wt s else 0
  let fN : ℕ → ℝ := fun k ↦ ∑ s ∈ Icc M (M + N), rN s k
  let fS : ℕ → ℝ := fun k ↦ ∑ s ∈ Icc M (M + N), rS s k
  refine ⟨fN, fS, fun k ↦ ⟨sum_nonneg fun s _ ↦ ?_, sum_nonneg fun s _ ↦ ?_⟩,
    fun k hk ↦ ⟨sum_eq_zero fun s hs ↦ by rw [mem_Icc] at hs; simp [rN, show ¬ (s ≤ k) by omega],
      sum_eq_zero fun s hs ↦ by rw [mem_Icc] at hs; simp [rS, show ¬ (s ≤ k) by omega]⟩,
    fun k hk ↦ sum_eq_zero fun s hs ↦ by
      simp [rN, show ¬ (s ≤ k ∧ k - s ∈ JN' s) from
        fun ⟨_, hm⟩ ↦ by have := (hJ' s hs).2.1 (k - s) hm; omega],
    fun k hk ↦ sum_eq_zero fun s hs ↦ by
      simp [rS, show ¬ (s ≤ k ∧ k - s ∈ JS' s) from
        fun ⟨_, hm⟩ ↦ by have := (hJ' s hs).2.2.1 (k - s) hm; omega],
    fun j hjM hjl ↦ ?_⟩
  · dsimp only [rN]; split_ifs <;> [exact hwt_nonneg s; exact le_rfl]
  · dsimp only [rS]; split_ifs <;> [exact hwt_nonneg s; exact le_rfl]
  · have hpt : ∀ s ∈ Icc M (M + N),
        rN s j + rS s j =
          (if N ≤ j then rN s (j - N) else 0) +
          (if N + 1 ≤ j then rS s (j - (N + 1)) else 0) +
          (if s = j then wt s else 0) := fun s hs ↦ by
      have ht := hJ' s hs
      rcases lt_trichotomy j s with hlt | rfl | hgt
      · have hr1 : (if N ≤ j then rN s (j - N) else 0) = 0 := by
          split_ifs <;> simp [rN, show ¬ (s ≤ j - N) by omega]
        have hr2 : (if N + 1 ≤ j then rS s (j - (N + 1)) else 0) = 0 := by
          split_ifs <;> simp [rS, show ¬ (s ≤ j - (N + 1)) by omega]
        rw [hr1, hr2]; simp [rN, rS, show ¬ (s ≤ j) by omega, ne_of_gt hlt]
      · have hr1 : (if N ≤ j then rN j (j - N) else 0) = 0 := by
          split_ifs <;> simp [rN, show ¬ (j ≤ j - N) by omega]
        have hr2 : (if N + 1 ≤ j then rS j (j - (N + 1)) else 0) = 0 := by
          split_ifs <;> simp [rS, show ¬ (j ≤ j - (N + 1)) by omega]
        rw [hr1, hr2]
        simp only [rN, rS, le_rfl, Nat.sub_self, true_and, ↓reduceIte, zero_add]
        exact ht.source_sum (by omega : 1 ≤ l - j) (wt j)
      · have hc := (ht.isAlpernDagFlow hN (hwt_nonneg s)).2.2.2 (j - s) (by omega) (by omega)
        have hNj : N ≤ j := by rw [mem_Icc] at hs; dsimp only [M, K₀] at hs; omega
        have hSj : N + 1 ≤ j := by rw [mem_Icc] at hs; dsimp only [M, K₀] at hs; omega
        simp only [rN, rS, le_of_lt hgt, true_and, hNj, hSj, ↓reduceIte, ne_of_lt hgt, add_zero]
        have hL1 : (if s ≤ j - N ∧ j - N - s ∈ JN' s then wt s else 0) =
            if N ≤ j - s then if j - s - N ∈ JN' s then wt s else 0 else 0 := by
          by_cases h1 : N ≤ j - s
          · simp [h1, show s ≤ j - N by omega, show j - N - s = j - s - N by omega]
          · simp [h1, show ¬ (s ≤ j - N) by omega]
        have hL2 : (if s ≤ j - (N + 1) ∧ j - (N + 1) - s ∈ JS' s then wt s else 0) =
            if N + 1 ≤ j - s then if j - s - (N + 1) ∈ JS' s then wt s else 0 else 0 := by
          by_cases h1 : N + 1 ≤ j - s
          · simp [h1, show s ≤ j - (N + 1) by omega,
              show j - (N + 1) - s = j - s - (N + 1) by omega]
          · simp [h1, show ¬ (s ≤ j - (N + 1)) by omega]
        rw [hL1, hL2]; exact hc
    have hL : fN j + fS j = ∑ s ∈ Icc M (M + N), (rN s j + rS s j) := sum_add_distrib.symm
    rw [hL, sum_congr rfl hpt, sum_add_distrib, sum_add_distrib]
    have hsum1 : ∑ s ∈ Icc M (M + N), (if N ≤ j then rN s (j - N) else 0) =
        if N ≤ j then fN (j - N) else 0 := by split_ifs <;> simp [fN]
    have hsum2 : ∑ s ∈ Icc M (M + N), (if N + 1 ≤ j then rS s (j - (N + 1)) else 0) =
        if N + 1 ≤ j then fS (j - (N + 1)) else 0 := by split_ifs <;> simp [fS]
    have hsum3 : ∑ s ∈ Icc M (M + N), (if s = j then wt s else 0) =
        if j < M + N then c else if j = M + N then 1 - (N : ℝ) * c else 0 := by
      rw [sum_ite_eq']
      by_cases h1 : j < M + N
      · simp [show j ∈ Icc M (M + N) by rw [mem_Icc]; omega, h1, wt]
      · by_cases h2 : j = M + N
        · subst h2; simp [wt, wE]
        · simp [show j ∉ Icc M (M + N) by rw [mem_Icc]; omega, h1, h2]
    rw [hsum1, hsum2, hsum3]

/-- Given `1 ≤ N`, `1 / (N + 1) < c < 1 / N`, and `l ≥ 2 * (N ^ 2 + 2 * N + 1) + 2`, there
exists a fixed boundary occupancy function `uBd : ℕ → ℝ` (with `0 ≤ uBd k ≤ 1` for all `k < l`,
depending only on `N, l, c`) such that for any interior marginal profile `π : ℕ → ℝ` taking
values in `[1 / (N + 1), 1 / N]` on `[K₀, l - K₀)` and equal to `c` on the collars
`[K₀, K₁)` and `[l - K₁, l - K₀)` (where `K₀ = N ^ 2 + N` and `K₁ = N ^ 2 + 2 * N + 1`),
there is a unit Alpern DAG flow `(fN, fS)` with `fN 0 + fS 0 = 1`, explicit interior edge
flows on `[K₀, l - K₀)` satisfying `fN k + fS k = π k`, occupancy `uBd k` outside
`[K₀, l - K₀)`, and `0 ≤ fN k + fS k ≤ 1` for all `k < l`. -/
theorem exists_alpernDagFlow_interior_marginals
    {N l : ℕ} (hN : 1 ≤ N) (hl : 2 * (N ^ 2 + 2 * N + 1) + 2 ≤ l)
    {c : ℝ} (hc_lo : 1 / ((N + 1 : ℕ) : ℝ) < c) (hc_hi : c < 1 / (N : ℝ)) :
    let K₀ := N ^ 2 + N
    let K₁ := N ^ 2 + 2 * N + 1
    ∃ uBd : ℕ → ℝ,
      (∀ k < l, 0 ≤ uBd k ∧ uBd k ≤ 1) ∧
      ∀ π : ℕ → ℝ,
        (∀ m, K₀ ≤ m → m < l - K₀ →
          1 / ((N + 1 : ℕ) : ℝ) ≤ π m ∧ π m ≤ 1 / (N : ℝ)) →
        (∀ m, K₀ ≤ m → m < K₁ → π m = c) →
        (∀ m, l - K₁ ≤ m → m < l - K₀ → π m = c) →
        ∃ fN fS : ℕ → ℝ,
          IsAlpernDagFlow N l fN fS ∧
          fN 0 + fS 0 = 1 ∧
          (∀ k, K₀ ≤ k → k < l - K₀ →
            fN k = (∑ m ∈ Icc k (k + N), (if m < l - K₀ then π m else c)) - 1 ∧
            fS k = 1 - ∑ m ∈ Icc (k + 1) (k + N), (if m < l - K₀ then π m else c) ∧
            fN k + fS k = π k) ∧
          (∀ k, (k < K₀ ∨ l - K₀ ≤ k) → fN k + fS k = uBd k) ∧
          (∀ k < l, 0 ≤ fN k + fS k ∧ fN k + fS k ≤ 1) := by
  intro K₀ K₁
  set M := l - K₀
  have hK₀_ge : N + 1 ≤ K₀ := by
    have := Nat.le_self_pow (by omega : 2 ≠ 0) N; dsimp only [K₀]; omega
  have hM_gt : K₀ + N + 1 < M := by dsimp only [M, K₀, K₁] at *; omega
  obtain ⟨lN, lS, hl_nonneg, hl_zero, hl_src, hl_cons, hl_exit⟩ :=
    exists_left_boundary_alpern_flow hN hc_lo hc_hi
  obtain ⟨rN, rS, hr_nonneg, hr_zero, hr_outN, hr_outS, hr_cons⟩ :=
    exists_right_boundary_alpern_flow hN hl hc_lo hc_hi
  have hbuild : ∀ π : ℕ → ℝ,
      (∀ m, K₀ ≤ m → m < M → 1 / ((N + 1 : ℕ) : ℝ) ≤ π m ∧ π m ≤ 1 / (N : ℝ)) →
      (∀ m, K₀ ≤ m → m < K₁ → π m = c) →
      (∀ m, l - K₁ ≤ m → m < M → π m = c) →
      ∃ fN fS : ℕ → ℝ,
        IsAlpernDagFlow N l fN fS ∧
        fN 0 + fS 0 = 1 ∧
        (∀ k, K₀ ≤ k → k < M →
          fN k = (∑ m ∈ Icc k (k + N), (if m < M then π m else c)) - 1 ∧
          fS k = 1 - ∑ m ∈ Icc (k + 1) (k + N), (if m < M then π m else c) ∧
          fN k + fS k = π k) ∧
        (∀ k, (k < K₀ ∨ M ≤ k) → fN k + fS k = (lN k + rN k) + (lS k + rS k)) ∧
        (∀ k < l, 0 ≤ fN k + fS k ∧ fN k + fS k ≤ 1) := by
    intro π hπ_bd hπ_L hπ_R
    let π' : ℕ → ℝ := fun m ↦ if m < M then π m else c
    have hπ'_bd : ∀ m, K₀ ≤ m → 1 / ((N + 1 : ℕ) : ℝ) ≤ π' m ∧ π' m ≤ 1 / (N : ℝ) := fun m hm ↦ by
      dsimp only [π']
      split_ifs with hlt
      · exact hπ_bd m hm hlt
      · exact ⟨hc_lo.le, hc_hi.le⟩
    let iN : ℕ → ℝ := fun k ↦ if K₀ ≤ k ∧ k < M then (∑ m ∈ Icc k (k + N), π' m) - 1 else 0
    let iS : ℕ → ℝ := fun k ↦ if K₀ ≤ k ∧ k < M then 1 - ∑ m ∈ Icc (k + 1) (k + N), π' m else 0
    let fN : ℕ → ℝ := fun k ↦ lN k + iN k + rN k
    let fS : ℕ → ℝ := fun k ↦ lS k + iS k + rS k
    have hi_out : ∀ k, ¬ (K₀ ≤ k ∧ k < M) → iN k = 0 ∧ iS k = 0 := fun k hk ↦
      ⟨by simp [iN, hk], by simp [iS, hk]⟩
    have hi_nonneg : ∀ k, 0 ≤ iN k ∧ 0 ≤ iS k := fun k ↦ by
      dsimp only [iN, iS]
      split_ifs with hk
      · refine ⟨?_, ?_⟩
        · have hlb : ((N + 1 : ℕ) : ℝ) * (1 / ((N + 1 : ℕ) : ℝ)) ≤ ∑ m ∈ Icc k (k + N), π' m := by
            calc ((N + 1 : ℕ) : ℝ) * (1 / ((N + 1 : ℕ) : ℝ))
                = ∑ _m ∈ Icc k (k + N), (1 / ((N + 1 : ℕ) : ℝ)) := by
                  rw [sum_const, Nat.card_Icc, show k + N + 1 - k = N + 1 by omega, nsmul_eq_mul]
              _ ≤ ∑ m ∈ Icc k (k + N), π' m :=
                  sum_le_sum fun m hm ↦ (hπ'_bd m (by rw [mem_Icc] at hm; omega)).1
          have h1 : ((N + 1 : ℕ) : ℝ) * (1 / ((N + 1 : ℕ) : ℝ)) = 1 :=
            mul_one_div_cancel (Nat.cast_pos.mpr (by omega)).ne'
          linarith
        · have hub : ∑ m ∈ Icc (k + 1) (k + N), π' m ≤ (N : ℝ) * (1 / (N : ℝ)) := by
            calc ∑ m ∈ Icc (k + 1) (k + N), π' m
                ≤ ∑ _m ∈ Icc (k + 1) (k + N), (1 / (N : ℝ)) :=
                  sum_le_sum fun m hm ↦ (hπ'_bd m (by rw [mem_Icc] at hm; omega)).2
              _ = (N : ℝ) * (1 / (N : ℝ)) := by
                  rw [sum_const, Nat.card_Icc, show k + N + 1 - (k + 1) = N by omega, nsmul_eq_mul]
          have h1 : (N : ℝ) * (1 / (N : ℝ)) = 1 :=
            mul_one_div_cancel (Nat.cast_pos.mpr (by omega)).ne'
          linarith
      · exact ⟨le_rfl, le_rfl⟩
    have hi_sum : ∀ k, K₀ ≤ k → k < M → iN k + iS k = π k := fun k hk1 hk2 ↦ by
      have hsplit : ∑ m ∈ Icc k (k + N), π' m = π' k + ∑ m ∈ Icc (k + 1) (k + N), π' m := by
        change ∑ m ∈ Ico k (k + N + 1), π' m = π' k + ∑ m ∈ Ico (k + 1) (k + N + 1), π' m
        exact sum_eq_sum_Ico_succ_bot (by omega) π'
      simp only [iN, iS, hk1, hk2, and_self, ↓reduceIte, hsplit, π']; ring
    have hi_const_eval : ∀ k, K₀ ≤ k → k < M → (∀ m ∈ Icc k (k + N), π' m = c) →
        iN k = ((N + 1 : ℕ) : ℝ) * c - 1 ∧ iS k = 1 - (N : ℝ) * c := fun k hk1 hk2 hconst ↦ by
      have h1 : ∑ m ∈ Icc k (k + N), π' m = ((N + 1 : ℕ) : ℝ) * c := by
        rw [sum_congr rfl hconst, sum_const, Nat.card_Icc,
          show k + N + 1 - k = N + 1 by omega, nsmul_eq_mul]
      have h2 : ∑ m ∈ Icc (k + 1) (k + N), π' m = (N : ℝ) * c := by
        rw [sum_congr rfl fun m hm ↦ hconst m (mem_Icc.mpr ⟨by have := (mem_Icc.mp hm).1; omega,
          (mem_Icc.mp hm).2⟩), sum_const, Nat.card_Icc,
          show k + N + 1 - (k + 1) = N by omega, nsmul_eq_mul]
      simp [iN, iS, hk1, hk2, h1, h2]
    have hi_right_collar : ∀ k, M - (N + 1) ≤ k → k < M →
        iN k = ((N + 1 : ℕ) : ℝ) * c - 1 ∧ iS k = 1 - (N : ℝ) * c := fun k hk1 hk2 ↦
      hi_const_eval k (by omega) hk2 fun m hm ↦ by
        rw [mem_Icc] at hm; dsimp only [π']
        split_ifs with hmM
        · exact hπ_R m (by dsimp only [M, K₀, K₁] at *; omega) hmM
        · rfl
    have hflow : IsAlpernDagFlow N l fN fS := by
      refine ⟨fun k ↦ ⟨by linarith [(hl_nonneg k).1, (hi_nonneg k).1, (hr_nonneg k).1],
          by linarith [(hl_nonneg k).2, (hi_nonneg k).2, (hr_nonneg k).2]⟩,
        fun k hk ↦ by
          have hkM : M ≤ k := by dsimp only [M, K₀] at *; omega
          simp [fN, (hl_zero k (by omega)).1, (hi_out k (by omega)).1, hr_outN k hk],
        fun k hk ↦ by
          have hkM : M ≤ k := by dsimp only [M, K₀] at *; omega
          simp [fS, (hl_zero k (by omega)).2, (hi_out k (by omega)).2, hr_outS k hk],
        fun j hj1 hjl ↦ ?_⟩
      by_cases hjK : j < K₀
      · have h1 : (if N ≤ j then fN (j - N) else 0) = if N ≤ j then lN (j - N) else 0 := by
          split_ifs with hNj
          · simp [fN, (hi_out (j - N) (by omega)).1, (hr_zero (j - N) (by omega)).1]
          · rfl
        have h2 : (if N + 1 ≤ j then fS (j - (N + 1)) else 0) =
            if N + 1 ≤ j then lS (j - (N + 1)) else 0 := by
          split_ifs with hSj
          · simp [fS, (hi_out (j - (N + 1)) (by omega)).2, (hr_zero (j - (N + 1)) (by omega)).2]
          · rfl
        rw [h1, h2]; dsimp only [fN, fS]
        rw [(hi_out j (by omega)).1, (hi_out j (by omega)).2,
          (hr_zero j (by omega)).1, (hr_zero j (by omega)).2,
          add_zero, add_zero, add_zero, add_zero]
        exact hl_cons j hj1 hjK
      · push Not at hjK
        have hNj : N ≤ j := by omega
        have hSj : N + 1 ≤ j := by omega
        simp only [hNj, hSj, ↓reduceIte]
        by_cases hjM : j < M
        · have hL : fN j + fS j = π j := by
            dsimp only [fN, fS]
            rw [(hl_zero j hjK).1, (hl_zero j hjK).2, (hr_zero j hjM).1, (hr_zero j hjM).2,
              zero_add, zero_add, add_zero, add_zero]
            exact hi_sum j hjK hjM
          rw [hL]; dsimp only [fN, fS]
          rw [(hr_zero (j - N) (by omega)).1, (hr_zero (j - (N + 1)) (by omega)).2,
            add_zero, add_zero]
          have hlex := hl_exit j hjK
          change _ = if j < K₀ + N then c else if j = K₀ + N then 1 - (N : ℝ) * c else 0 at hlex
          simp only [hNj, hSj, ↓reduceIte] at hlex
          by_cases hj_lo : j < K₀ + N
          · simp only [hj_lo, ↓reduceIte] at hlex
            rw [(hi_out (j - N) (by omega)).1, (hi_out (j - (N + 1)) (by omega)).2,
              add_zero, add_zero, hlex, hπ_L j hjK (by dsimp only [K₀, K₁] at *; omega)]
          · by_cases hj_eq : j = K₀ + N
            · subst hj_eq
              have hi_pN : iN (K₀ + N - N) = ((N + 1 : ℕ) : ℝ) * c - 1 := by
                rw [add_tsub_cancel_right]
                refine (hi_const_eval K₀ le_rfl (by omega) fun m hm ↦ ?_).1
                rw [mem_Icc] at hm; simp only [π', show m < M by omega, ↓reduceIte]
                exact hπ_L m hm.1 (by dsimp only [K₀, K₁] at *; omega)
              have hπj : π (K₀ + N) = c :=
                hπ_L (K₀ + N) (by omega) (by dsimp only [K₀, K₁]; omega)
              simp only [lt_irrefl, ↓reduceIte] at hlex
              rw [hi_pN, (hi_out (K₀ + N - (N + 1)) (by omega)).2, add_zero, hπj]
              have hcast : ((N + 1 : ℕ) : ℝ) * c = (N : ℝ) * c + c := by push_cast; ring
              linarith
            · rw [(hl_zero (j - N) (by omega)).1, (hl_zero (j - (N + 1)) (by omega)).2,
                zero_add, zero_add]
              have hiN_val : iN (j - N) = (∑ m ∈ Icc (j - N) j, π' m) - 1 := by
                have hk : K₀ ≤ j - N ∧ j - N < M := ⟨by omega, by omega⟩
                simp only [iN, hk.1, hk.2, and_self, ↓reduceIte, show j - N + N = j by omega]
              have hiS_val : iS (j - (N + 1)) = 1 - ∑ m ∈ Icc (j - N) (j - 1), π' m := by
                have hk : K₀ ≤ j - (N + 1) ∧ j - (N + 1) < M := ⟨by omega, by omega⟩
                simp only [iS, hk.1, hk.2, and_self, ↓reduceIte,
                  show j - (N + 1) + 1 = j - N by omega, show j - (N + 1) + N = j - 1 by omega]
              have htele : ∑ m ∈ Icc (j - N) j, π' m =
                  (∑ m ∈ Icc (j - N) (j - 1), π' m) + π' j := by
                have h2 : Icc (j - N) (j - 1) = Ico (j - N) j := by
                  change Ico (j - N) (j - 1 + 1) = Ico (j - N) j
                  rw [show j - 1 + 1 = j by omega]
                change ∑ m ∈ Ico (j - N) (j + 1), π' m = _
                rw [h2, sum_Ico_succ_top (by omega : j - N ≤ j)]
              rw [hiN_val, hiS_val, htele]; simp only [π', hjM, ↓reduceIte]; ring
        · push Not at hjM
          have hrc := hr_cons j hjM hjl
          simp only [hNj, hSj, ↓reduceIte] at hrc
          have hi_arr : iN (j - N) + iS (j - (N + 1)) =
              if j < M + N then c else if j = M + N then 1 - (N : ℝ) * c else 0 := by
            by_cases h1 : j < M + N
            · rw [(hi_right_collar (j - N) (by omega) (by omega)).1,
                (hi_right_collar (j - (N + 1)) (by omega) (by omega)).2]
              simp only [h1, ↓reduceIte]; push_cast; ring
            · by_cases h2 : j = M + N
              · rw [(hi_out (j - N) (by omega)).1,
                  (hi_right_collar (j - (N + 1)) (by omega) (by omega)).2, zero_add]
                simp only [h2, lt_irrefl, ↓reduceIte]
              · rw [(hi_out (j - N) (by omega)).1, (hi_out (j - (N + 1)) (by omega)).2, add_zero]
                simp only [h1, h2, ↓reduceIte]
          dsimp only [fN, fS]
          rw [(hl_zero j hjK).1, (hl_zero j hjK).2, (hi_out j (by omega)).1,
            (hi_out j (by omega)).2, (hl_zero (j - N) (by omega)).1,
            (hl_zero (j - (N + 1)) (by omega)).2]
          linarith
    have hsrc : fN 0 + fS 0 = 1 := by
      dsimp only [fN, fS]
      rw [(hi_out 0 (by omega)).1, (hi_out 0 (by omega)).2, (hr_zero 0 (by omega)).1,
        (hr_zero 0 (by omega)).2, add_zero, add_zero, add_zero, add_zero]
      exact hl_src
    refine ⟨fN, fS, hflow, hsrc, fun k hk1 hk2 ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · refine ⟨by
        dsimp only [fN]; rw [(hl_zero k hk1).1, (hr_zero k hk2).1, zero_add, add_zero]
        simp only [iN, π', hk1, hk2, and_self, ↓reduceIte],
        by
        dsimp only [fS]; rw [(hl_zero k hk1).2, (hr_zero k hk2).2, zero_add, add_zero]
        simp only [iS, π', hk1, hk2, and_self, ↓reduceIte],
        by
        dsimp only [fN, fS]
        rw [(hl_zero k hk1).1, (hl_zero k hk1).2, (hr_zero k hk2).1, (hr_zero k hk2).2,
          zero_add, zero_add, add_zero, add_zero]
        exact hi_sum k hk1 hk2⟩
    · dsimp only [fN, fS]
      rw [(hi_out k (by omega)).1, (hi_out k (by omega)).2, add_zero, add_zero]
    · exact ⟨add_nonneg (hflow.1 k).1 (hflow.1 k).2, by linarith [hflow.add_le_source hN hk]⟩
  obtain ⟨_, _, _, _, _, hbd₀, hunit₀⟩ := hbuild (fun _ ↦ c)
    (fun _ _ _ ↦ ⟨hc_lo.le, hc_hi.le⟩) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  refine ⟨fun k ↦ (lN k + rN k) + (lS k + rS k), fun k hk ↦ ?_, hbuild⟩
  dsimp only
  by_cases hbd : k < K₀ ∨ M ≤ k
  · rw [← hbd₀ k hbd]; exact hunit₀ k hk
  · push Not at hbd
    rw [(hl_zero k hbd.1).1, (hl_zero k hbd.1).2, (hr_zero k hbd.2).1, (hr_zero k hbd.2).2]
    norm_num

/-! ### Color-balanced convex combinations of Alpern word tilings -/

/-- Explicit count threshold per color guaranteeing existence of a color-balanced convex
combination of Alpern word tilings of length `l` with density `c ∈ (1 / (N + 1), 1 / N)`. -/
noncomputable def alpernFlowThreshold (N : ℕ) (c : ℝ) : ℕ :=
  let K₁ : ℕ := N ^ 2 + 2 * N + 1
  let η : ℝ := min (1 / (N : ℝ) - c) (c - 1 / ((N + 1 : ℕ) : ℝ))
  Nat.ceil (2 * (K₁ : ℝ) * (1 + 1 / η)) + 2 * K₁ + 2

/-- Definitional unfolding of `alpernFlowThreshold`. -/
lemma alpernFlowThreshold_def (N : ℕ) (c : ℝ) :
    alpernFlowThreshold N c =
      Nat.ceil (2 * ((N ^ 2 + 2 * N + 1 : ℕ) : ℝ) *
        (1 + 1 / min (1 / (N : ℝ) - c) (c - 1 / ((N + 1 : ℕ) : ℝ)))) +
        2 * (N ^ 2 + 2 * N + 1) + 2 :=
  rfl

/-- Given a coloring `w : ℕ → ι` of `{0, ..., l - 1}` taking values in `colors` such that
every color `i ∈ colors` occurs strictly more than `alpernFlowThreshold N c` times
(with `1 ≤ N` and `1 / (N + 1) < c < 1 / N`), there exists a convex combination of Alpern
word tilings of `{0, ..., l - 1}` whose expected number of tile starts in color `i` equals
`c` times the total count of color `i` in `{0, ..., l - 1}`. -/
theorem exists_convex_comb_isAlpernWordTiling_color_balanced
    {ι : Type*} [DecidableEq ι] {N l : ℕ} (hN : 1 ≤ N)
    {c : ℝ} (hc_lo : 1 / ((N + 1 : ℕ) : ℝ) < c) (hc_hi : c < 1 / (N : ℝ))
    (w : ℕ → ι) (colors : Finset ι)
    (hw_mem : ∀ j < l, w j ∈ colors)
    (hw_count : ∀ i ∈ colors,
      alpernFlowThreshold N c < ((range l).filter (fun j ↦ w j = i)).card) :
    ∃ (R : ℕ) (p : Fin R → ℝ) (J_N J_succ : Fin R → Finset ℕ),
      (∀ r, 0 ≤ p r) ∧
      (∑ r, p r = 1) ∧
      (∀ r, IsAlpernWordTiling N l (J_N r) (J_succ r)) ∧
      (∀ i ∈ colors,
        ∑ r, p r * ((((J_N r ∪ J_succ r).filter (fun j ↦ w j = i)).card : ℕ) : ℝ) =
          c * ((((range l).filter (fun j ↦ w j = i)).card : ℕ) : ℝ)) := by
  by_cases hcolors : colors = ∅
  · subst hcolors
    have hl0 : l = 0 := by
      by_contra hne; exact notMem_empty (w 0) (hw_mem 0 (Nat.pos_of_ne_zero hne))
    subst hl0
    exact ⟨1, fun _ ↦ 1, fun _ ↦ ∅, fun _ ↦ ∅, fun _ ↦ zero_le_one, by simp,
      fun _ ↦ isAlpernWordTiling_zero N, fun i hi ↦ (notMem_empty i hi).elim⟩
  · obtain ⟨i₀, hi₀⟩ := nonempty_iff_ne_empty.mpr hcolors
    set K₀ := N ^ 2 + N
    set K₁ := N ^ 2 + 2 * N + 1
    set η := min (1 / (N : ℝ) - c) (c - 1 / ((N + 1 : ℕ) : ℝ))
    have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
    have hl_ge : 2 * K₁ + 2 ≤ l := by
      have hle : ((range l).filter (fun j ↦ w j = i₀)).card ≤ l := by
        simpa [card_range] using card_filter_le (range l) (fun j ↦ w j = i₀)
      have hgt := hw_count i₀ hi₀
      dsimp only [alpernFlowThreshold] at hgt; omega
    obtain ⟨uBd, huBd_unit, hbuild⟩ :=
      exists_alpernDagFlow_interior_marginals hN hl_ge hc_lo hc_hi
    let C : ι → Finset ℕ := fun i ↦ (range l).filter (fun j ↦ w j = i)
    let C_int : ι → Finset ℕ := fun i ↦ (Ico K₁ (l - K₁)).filter (fun j ↦ w j = i)
    let C_bd : ι → Finset ℕ := fun i ↦ (range K₀ ∪ Ico (l - K₀) l).filter (fun j ↦ w j = i)
    let C_mid : ι → Finset ℕ := fun i ↦
      (Ico K₀ K₁ ∪ Ico (l - K₁) (l - K₀)).filter (fun j ↦ w j = i)
    have hdisj_bd_mid : ∀ i, Disjoint (C_bd i) (C_mid i) := fun i ↦
      disjoint_left.mpr fun k h1 h2 ↦ by
        simp only [C_bd, C_mid, mem_filter, mem_union, mem_range, mem_Ico] at h1 h2; omega
    have hdisj_bm_int : ∀ i, Disjoint (C_bd i ∪ C_mid i) (C_int i) := fun i ↦
      disjoint_left.mpr fun k h1 h2 ↦ by
        simp only [C_bd, C_mid, C_int, mem_union, mem_filter, mem_range, mem_Ico] at h1 h2; omega
    have hC_bd_le : ∀ i, (C_bd i).card ≤ 2 * K₀ := fun i ↦
      (card_filter_le _ _).trans <| (card_union_le _ _).trans <| by
        rw [card_range, Nat.card_Ico]; omega
    have hC_out_le : ∀ i, (C_bd i).card + (C_mid i).card ≤ 2 * K₁ := fun i ↦ by
      have hsub : C_bd i ∪ C_mid i ⊆ range K₁ ∪ Ico (l - K₁) l := fun k hk ↦ by
        simp only [C_bd, C_mid, mem_union, mem_filter, mem_range, mem_Ico] at hk ⊢; omega
      rw [← card_union_of_disjoint (hdisj_bd_mid i)]
      exact (card_le_card hsub).trans <| (card_union_le _ _).trans <| by
        rw [card_range, Nat.card_Ico]; omega
    have hC_decomp : ∀ i, C i = C_bd i ∪ C_mid i ∪ C_int i := fun i ↦ by
      ext k
      simp only [C, C_bd, C_mid, C_int, mem_filter, mem_union, mem_range, mem_Ico]
      constructor
      · rintro ⟨hkl, hwk⟩
        by_cases h1 : k < K₀ ∨ l - K₀ ≤ k
        · exact Or.inl (Or.inl ⟨h1.imp id fun h ↦ ⟨h, hkl⟩, hwk⟩)
        · by_cases h2 : K₁ ≤ k ∧ k < l - K₁
          · exact Or.inr ⟨h2, hwk⟩
          · exact Or.inl (Or.inr ⟨by omega, hwk⟩)
      · rintro ((⟨h1, hwk⟩ | ⟨h2, hwk⟩) | ⟨h3, hwk⟩) <;> exact ⟨by omega, hwk⟩
    have hC_card : ∀ i, (C i).card = (C_bd i).card + (C_mid i).card + (C_int i).card := fun i ↦ by
      rw [hC_decomp i, card_union_of_disjoint (hdisj_bm_int i),
        card_union_of_disjoint (hdisj_bd_mid i)]
    have hC_int_gt : ∀ i ∈ colors, 2 * (K₁ : ℝ) * (1 + 1 / η) < ((C_int i).card : ℝ) := by
      intro i hi
      have hgt := hw_count i hi; have hout := hC_out_le i; have hcard := hC_card i
      dsimp only [alpernFlowThreshold] at hgt
      change Nat.ceil (2 * (K₁ : ℝ) * (1 + 1 / η)) + 2 * K₁ + 2 < (C i).card at hgt
      have hnat : Nat.ceil (2 * (K₁ : ℝ) * (1 + 1 / η)) < (C_int i).card := by omega
      linarith [Nat.le_ceil (2 * (K₁ : ℝ) * (1 + 1 / η)), Nat.cast_lt (α := ℝ).mpr hnat]
    have hC_int_pos : ∀ i ∈ colors, (0 : ℝ) < ((C_int i).card : ℝ) := fun i hi ↦
      lt_of_le_of_lt (by positivity) (hC_int_gt i hi)
    let π_val : ι → ℝ := fun i ↦ c + (∑ k ∈ C_bd i, (c - uBd k)) / ((C_int i).card : ℝ)
    let π : ℕ → ℝ := fun m ↦ if K₁ ≤ m ∧ m < l - K₁ then π_val (w m) else c
    have hπ_val_bd : ∀ i ∈ colors, 1 / ((N + 1 : ℕ) : ℝ) ≤ π_val i ∧ π_val i ≤ 1 / (N : ℝ) := by
      intro i hi
      have hc_gt0 : 0 < c := (div_pos one_pos (Nat.cast_pos.mpr (by omega))).trans hc_lo
      have hc_lt1 : c < 1 := by
        have : 1 / (N : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.mpr hN) (by positivity)
        linarith
      have hcard_bd : ((C_bd i).card : ℝ) ≤ 2 * (K₁ : ℝ) := by
        exact_mod_cast (hC_bd_le i).trans (by omega : 2 * K₀ ≤ 2 * K₁)
      have hnum_le : ∑ k ∈ C_bd i, (c - uBd k) ≤ 2 * (K₁ : ℝ) := by
        have h1 : ∑ k ∈ C_bd i, (c - uBd k) ≤ ∑ _k ∈ C_bd i, (1 : ℝ) :=
          sum_le_sum fun k hk ↦ by
            simp only [C_bd, mem_filter, mem_union, mem_range, mem_Ico] at hk
            linarith [(huBd_unit k (by omega)).1]
        simp only [sum_const, nsmul_eq_mul, mul_one] at h1; linarith
      have hnum_ge : -(2 * (K₁ : ℝ)) ≤ ∑ k ∈ C_bd i, (c - uBd k) := by
        have h1 : ∑ _k ∈ C_bd i, (-1 : ℝ) ≤ ∑ k ∈ C_bd i, (c - uBd k) :=
          sum_le_sum fun k hk ↦ by
            simp only [C_bd, mem_filter, mem_union, mem_range, mem_Ico] at hk
            linarith [(huBd_unit k (by omega)).2]
        simp only [sum_const, nsmul_eq_mul, mul_neg, mul_one] at h1; linarith
      have hden_pos : 0 < ((C_int i).card : ℝ) := hC_int_pos i hi
      have hden_ge : 2 * (K₁ : ℝ) / η ≤ ((C_int i).card : ℝ) := by
        have hK1_nonneg : (0 : ℝ) ≤ 2 * (K₁ : ℝ) := by positivity
        have hmul : 2 * (K₁ : ℝ) / η ≤ 2 * (K₁ : ℝ) * (1 + 1 / η) := by
          rw [mul_add, mul_one, mul_one_div]; linarith
        linarith [hC_int_gt i hi]
      have hη_mul : 2 * (K₁ : ℝ) ≤ η * ((C_int i).card : ℝ) := by
        have := mul_le_mul_of_nonneg_left hden_ge hη_pos.le
        rwa [mul_div_cancel₀ _ hη_pos.ne'] at this
      have hfrac_le : (∑ k ∈ C_bd i, (c - uBd k)) / ((C_int i).card : ℝ) ≤ η :=
        (div_le_iff₀ hden_pos).mpr (by linarith)
      have hfrac_ge : -η ≤ (∑ k ∈ C_bd i, (c - uBd k)) / ((C_int i).card : ℝ) :=
        (le_div_iff₀ hden_pos).mpr (by linarith)
      dsimp only [π_val]
      exact ⟨by linarith [min_le_right (1 / (N : ℝ) - c) (c - 1 / ((N + 1 : ℕ) : ℝ))],
        by linarith [min_le_left (1 / (N : ℝ) - c) (c - 1 / ((N + 1 : ℕ) : ℝ))]⟩
    obtain ⟨fN, fS, hflow, hsrc, hint, hbd_eq, _⟩ := hbuild π
      (fun m _ _ ↦ by
        dsimp only [π]; split_ifs with hm
        · exact hπ_val_bd (w m) (hw_mem m (by omega))
        · exact ⟨hc_lo.le, hc_hi.le⟩)
      (fun m _ hm2 ↦ by simp [π, show ¬ (K₁ ≤ m ∧ m < l - K₁) by omega])
      (fun m hm1 _ ↦ by simp [π, show ¬ (K₁ ≤ m ∧ m < l - K₁) by omega])
    obtain ⟨R, p, J_N, J_succ, hp, hsum_p, htil, _, _, hrecU⟩ :=
      exists_alpernWordTiling_decomp_of_dagFlow hN (by omega) hflow
    refine ⟨R, p, J_N, J_succ, hp, by rw [hsum_p, hsrc], htil, fun i hi ↦ ?_⟩
    have hswap :
        ∑ r, p r * ((((J_N r ∪ J_succ r).filter (fun j ↦ w j = i)).card : ℕ) : ℝ) =
          ∑ k ∈ C i, (fN k + fS k) := by
      have hcard_eq : ∀ r,
          p r * ((((J_N r ∪ J_succ r).filter (fun j ↦ w j = i)).card : ℕ) : ℝ) =
            ∑ k ∈ C i, (if k ∈ J_N r ∪ J_succ r then p r else 0) := fun r ↦ by
        have hfilt : (J_N r ∪ J_succ r).filter (fun j ↦ w j = i) =
            (C i).filter (fun k ↦ k ∈ J_N r ∪ J_succ r) := by
          ext k; simp only [C, mem_filter, mem_range]
          exact ⟨fun ⟨hkU, hwk⟩ ↦ ⟨⟨mem_range.mp ((htil r).subset_range_union hN hkU), hwk⟩, hkU⟩,
            fun ⟨⟨_, hwk⟩, hkU⟩ ↦ ⟨hkU, hwk⟩⟩
        rw [hfilt, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      simp_rw [hcard_eq]; rw [sum_comm]
      exact sum_congr rfl fun k hk ↦ hrecU k (mem_range.mp (mem_filter.mp hk).1)
    rw [hswap, hC_decomp i, sum_union (hdisj_bm_int i), sum_union (hdisj_bd_mid i)]
    have hS_bd : ∑ k ∈ C_bd i, (fN k + fS k) = ∑ k ∈ C_bd i, uBd k :=
      sum_congr rfl fun k hk ↦ hbd_eq k <| by
        simp only [C_bd, mem_filter, mem_union, mem_range, mem_Ico] at hk; omega
    have hS_mid : ∑ k ∈ C_mid i, (fN k + fS k) = c * ((C_mid i).card : ℝ) := by
      have hpt : ∀ k ∈ C_mid i, fN k + fS k = c := fun k hk ↦ by
        simp only [C_mid, mem_filter, mem_union, mem_Ico] at hk
        rw [(hint k (by omega) (by omega)).2.2]
        simp [π, show ¬ (K₁ ≤ k ∧ k < l - K₁) by omega]
      rw [sum_congr rfl hpt, sum_const, nsmul_eq_mul, mul_comm]
    have hS_int : ∑ k ∈ C_int i, (fN k + fS k) = π_val i * ((C_int i).card : ℝ) := by
      have hpt : ∀ k ∈ C_int i, fN k + fS k = π_val i := fun k hk ↦ by
        simp only [C_int, mem_filter, mem_Ico] at hk
        rw [(hint k (by omega) (by omega)).2.2]
        simp [π, hk.1.1, hk.1.2, hk.2]
      rw [sum_congr rfl hpt, sum_const, nsmul_eq_mul, mul_comm]
    rw [hS_bd, hS_mid, hS_int]
    dsimp only [π_val]
    rw [add_mul, div_mul_cancel₀ _ (hC_int_pos i hi).ne', sum_sub_distrib, sum_const, nsmul_eq_mul]
    have hcard_cast : (((range l).filter (fun j ↦ w j = i)).card : ℝ) =
        ((C_bd i).card : ℝ) + ((C_mid i).card : ℝ) + ((C_int i).card : ℝ) := by
      exact_mod_cast hC_card i
    rw [hcard_cast]; ring

end Dynamics
