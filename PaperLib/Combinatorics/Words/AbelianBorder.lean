module

public import PaperLib.Combinatorics.Enumerative.CylindricPartition.LatticePath
public import PaperLib.Combinatorics.Words.Bifix
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.Field.Rat
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.Ring

/-!
# Abelian Borders, Lattice-Path Characterization, and Catalan Enumeration

This module develops the theory of abelian borders of finite words `List α` over an arbitrary
alphabet `α : Type*`, the Rampersad--Rigo--Salimov (2013) lattice-path characterization of abelian
borders of binary words on `PaperLib.CylindricPartition.LatticePath`, and the
Blanchet-Sadri--Chen--Hawes (2022) Catalan enumeration formula
$$D(m, k) = C_{k - 1} \cdot 2^{m - 2k + 1} = \frac{1}{k}\binom{2k - 2}{k - 1} 2^{m - 2k + 1}$$
counting length-`m` binary words whose shortest abelian border has length `k`.

## Main declarations

- `List.IsAbelianBorder`, `List.HasAbelianBorderLen`, `List.IsAbelianBordered`:
  nonempty proper abelian borders, border-length predicates with complement symmetry
  `List.hasAbelianBorderLen_complement_iff` and reversal invariance
  `List.hasAbelianBorderLen_reverse_iff`, decidability instances, and the half-length
  characterization `List.isAbelianBordered_iff_exists_le_half`.
- `List.shortestAbelianBorderLen`:
  computable shortest abelian border length (or `0` for abelian-unbordered words), minimality
  characterization `List.shortestAbelianBorderLen_eq_iff`, the half-length bound
  `List.two_mul_shortestAbelianBorderLen_le`, and reversal invariance
  `List.shortestAbelianBorderLen_reverse`.
- `List.prefix_perm_iff_endPoint_eq`, `List.hasAbelianBorderLen_iff_endPoint_eq`,
  `List.hasAbelianBorderLen_iff_latticePath_vertex_eq`,
  `List.shortestAbelianBorderLen_eq_iff_first_meet`:
  Rampersad--Rigo--Salimov (2013) characterization of abelian borders and shortest abelian borders
  of binary words as common vertices and first nontrivial intersections of the lattice paths of
  `w` and `w.reverse`.
- `List.abelianBorderedWords`, `List.abelianBorderedCount`,
  `List.abelianBorderedCount_eq_zero_of_lt`,
  `List.abelianBorderedCount_eq_catalan_mul_pow`,
  `List.abelianBorderedCount_eq_choose_div`, `List.abelianBorderedCount_eq_rat`:
  Blanchet-Sadri--Chen--Hawes (2022) Catalan enumeration of length-`m` binary words with shortest
  abelian border length `k`.
- `List.abelianBorderedCount_two_one`, `List.abelianBorderedCount_four_two`,
  `List.shortestAbelianBorderLen_nine_example`:
  concrete evaluation examples.
-/

public section

namespace List

/-! ### 1. Abelian Borders of Finite Words -/

section AbelianBorderBasic

variable {α : Type*}

/-- A pair `(u, v)` is a (nonempty proper) abelian border of `w` if `u` is a nonempty proper
prefix of `w`, `v` is a suffix of `w`, and `u` is a permutation of `v`. -/
def IsAbelianBorder (u v w : List α) : Prop :=
  u ≠ [] ∧ u.length < w.length ∧ u <+: w ∧ v <:+ w ∧ u.Perm v

/-- Definitional expansion of `List.IsAbelianBorder`. -/
theorem isAbelianBorder_def (u v w : List α) :
    IsAbelianBorder u v w = (u ≠ [] ∧ u.length < w.length ∧ u <+: w ∧ v <:+ w ∧ u.Perm v) := by
  rfl

/-- Characterization of `List.IsAbelianBorder`. -/
theorem isAbelianBorder_iff {u v w : List α} :
    IsAbelianBorder u v w ↔ u ≠ [] ∧ u.length < w.length ∧ u <+: w ∧ v <:+ w ∧ u.Perm v := by
  rfl

/-- The prefix of an abelian border is nonempty. -/
theorem IsAbelianBorder.ne_nil {u v w : List α} (h : IsAbelianBorder u v w) : u ≠ [] := by
  exact h.1

/-- The prefix of an abelian border has positive length. -/
theorem IsAbelianBorder.length_pos {u v w : List α} (h : IsAbelianBorder u v w) :
    0 < u.length := by
  exact List.length_pos_of_ne_nil h.1

/-- The prefix of an abelian border is strictly shorter than the host word. -/
theorem IsAbelianBorder.length_lt {u v w : List α} (h : IsAbelianBorder u v w) :
    u.length < w.length := by
  exact h.2.1

/-- The first component of an abelian border is a prefix of `w`. -/
theorem IsAbelianBorder.isPrefix {u v w : List α} (h : IsAbelianBorder u v w) : u <+: w := by
  exact h.2.2.1

/-- The second component of an abelian border is a suffix of `w`. -/
theorem IsAbelianBorder.isSuffix {u v w : List α} (h : IsAbelianBorder u v w) : v <:+ w := by
  exact h.2.2.2.1

/-- The prefix and suffix components of an abelian border are permutations of one another. -/
theorem IsAbelianBorder.perm {u v w : List α} (h : IsAbelianBorder u v w) : u.Perm v := by
  exact h.2.2.2.2

/-- The prefix and suffix components of an abelian border have equal length. -/
theorem IsAbelianBorder.length_eq {u v w : List α} (h : IsAbelianBorder u v w) :
    u.length = v.length := by
  exact h.perm.length_eq

/-- The prefix component of an abelian border equals `w.take u.length`. -/
theorem IsAbelianBorder.take_eq {u v w : List α} (h : IsAbelianBorder u v w) :
    w.take u.length = u := by
  rcases h.isPrefix with ⟨t, rfl⟩
  simp

/-- The suffix component of an abelian border equals `w.drop (w.length - u.length)`. -/
theorem IsAbelianBorder.drop_eq {u v w : List α} (h : IsAbelianBorder u v w) :
    w.drop (w.length - u.length) = v := by
  rcases h.isSuffix with ⟨s, rfl⟩
  rw [h.length_eq, length_append, Nat.add_sub_cancel]
  simp

/-- Every proper bifix of `w` forms an abelian border `(u, u)` of `w`. -/
theorem IsProperBifix.isAbelianBorder {u w : List α} (h : IsProperBifix u w) :
    IsAbelianBorder u u w := by
  exact ⟨h.ne_nil, h.length_lt, h.isPrefix, h.isSuffix, Perm.refl u⟩

/-! ### 2. Abelian Border Lengths and Symmetries -/

/-- `w` has an abelian border of length `k` if `0 < k < w.length` and its length-`k` prefix is a
permutation of its length-`k` suffix. -/
def HasAbelianBorderLen (w : List α) (k : ℕ) : Prop :=
  0 < k ∧ k < w.length ∧ (w.take k).Perm (w.drop (w.length - k))

/-- Definitional expansion of `List.HasAbelianBorderLen`. -/
theorem hasAbelianBorderLen_def (w : List α) (k : ℕ) :
    w.HasAbelianBorderLen k =
      (0 < k ∧ k < w.length ∧ (w.take k).Perm (w.drop (w.length - k))) := by
  rfl

/-- Characterization of `List.HasAbelianBorderLen`. -/
theorem hasAbelianBorderLen_iff {w : List α} {k : ℕ} :
    w.HasAbelianBorderLen k ↔
      0 < k ∧ k < w.length ∧ (w.take k).Perm (w.drop (w.length - k)) := by
  rfl

/-- `w` has an abelian border of length `k` if and only if there exists an abelian border `(u, v)`
of `w` with `u.length = k`. -/
theorem hasAbelianBorderLen_iff_exists_isAbelianBorder {w : List α} {k : ℕ} :
    w.HasAbelianBorderLen k ↔ ∃ u v : List α, u.length = k ∧ IsAbelianBorder u v w := by
  constructor
  · rintro ⟨hk1, hk2, hperm⟩
    refine ⟨w.take k, w.drop (w.length - k), ?_, ?_, ?_, take_prefix k w, drop_suffix _ w, hperm⟩
    · exact length_take_of_le (le_of_lt hk2)
    · intro hnil
      have := congrArg List.length hnil
      rw [length_take_of_le (le_of_lt hk2), length_nil] at this
      omega
    · rw [length_take_of_le (le_of_lt hk2)]
      exact hk2
  · rintro ⟨u, v, rfl, h⟩
    refine ⟨h.length_pos, h.length_lt, ?_⟩
    rw [h.take_eq, h.drop_eq]
    exact h.perm

private theorem hasAbelianBorderLen_complement {w : List α} {k : ℕ}
    (h : w.HasAbelianBorderLen k) : w.HasAbelianBorderLen (w.length - k) := by
  rcases h with ⟨hk1, hk2, hperm⟩
  refine ⟨by omega, by omega, ?_⟩
  rw [Nat.sub_sub_self (le_of_lt hk2)]
  have hcat : w.take k ++ w.drop k = w.take (w.length - k) ++ w.drop (w.length - k) := by
    rw [take_append_drop, take_append_drop]
  have h1 : (w.drop (w.length - k) ++ w.drop k).Perm
      (w.drop (w.length - k) ++ w.take (w.length - k)) := by
    calc
      (w.drop (w.length - k) ++ w.drop k).Perm (w.take k ++ w.drop k) :=
        hperm.symm.append_right _
      _ = w.take (w.length - k) ++ w.drop (w.length - k) := hcat
      _ ~ w.drop (w.length - k) ++ w.take (w.length - k) := perm_append_comm
  exact ((perm_append_left_iff _).mp h1).symm

/-- Complement symmetry: `w` has an abelian border of length `k` if and only if it has one of
length `w.length - k`. -/
theorem hasAbelianBorderLen_complement_iff {w : List α} {k : ℕ} :
    w.HasAbelianBorderLen k ↔ w.HasAbelianBorderLen (w.length - k) := by
  constructor
  · exact hasAbelianBorderLen_complement
  · intro h
    have hcomp := hasAbelianBorderLen_complement h
    have hklt : k < w.length := by
      have hpos : 0 < w.length - k := h.1
      omega
    rwa [Nat.sub_sub_self (le_of_lt hklt)] at hcomp

private theorem reverse_take_eq_drop_reverse (w : List α) {k : ℕ} (hk : k ≤ w.length) :
    w.reverse.take k = (w.drop (w.length - k)).reverse := by
  have hsplit : w = w.take (w.length - k) ++ w.drop (w.length - k) := (take_append_drop _ w).symm
  conv_lhs => rw [hsplit]
  rw [reverse_append, take_left' (by rw [length_reverse, length_drop]; omega)]

private theorem reverse_drop_eq_take_reverse (w : List α) (k : ℕ) :
    w.reverse.drop (w.length - k) = (w.take k).reverse := by
  have hlen : (w.drop k).reverse.length = w.length - k := by rw [length_reverse, length_drop]
  have hrev : w.reverse = (w.drop k).reverse ++ (w.take k).reverse := by
    rw [← reverse_append, take_append_drop]
  rw [hrev, drop_left' hlen]

/-- Reversal invariance: `w.reverse` has an abelian border of length `k` if and only if
`w` does. -/
theorem hasAbelianBorderLen_reverse_iff {w : List α} {k : ℕ} :
    w.reverse.HasAbelianBorderLen k ↔ w.HasAbelianBorderLen k := by
  simp only [hasAbelianBorderLen_iff, length_reverse]
  constructor
  · rintro ⟨hk1, hk2, hperm⟩
    refine ⟨hk1, hk2, ?_⟩
    rw [reverse_take_eq_drop_reverse w (le_of_lt hk2),
      reverse_drop_eq_take_reverse w k] at hperm
    exact ((reverse_perm _).symm.trans (hperm.symm.trans (reverse_perm _)))
  · rintro ⟨hk1, hk2, hperm⟩
    refine ⟨hk1, hk2, ?_⟩
    rw [reverse_take_eq_drop_reverse w (le_of_lt hk2),
      reverse_drop_eq_take_reverse w k]
    exact (reverse_perm _).trans (hperm.symm.trans (reverse_perm _).symm)

/-- Decidability of `List.HasAbelianBorderLen` when equality on `α` is decidable. -/
instance instDecidableHasAbelianBorderLen [DecidableEq α] (w : List α) (k : ℕ) :
    Decidable (w.HasAbelianBorderLen k) :=
  decidable_of_iff' _ hasAbelianBorderLen_iff

/-! ### 3. Abelian-Bordered Words -/

/-- A finite word `w` is abelian-bordered if it has an abelian border of some length `k`. -/
def IsAbelianBordered (w : List α) : Prop :=
  ∃ k, w.HasAbelianBorderLen k

/-- Definitional expansion of `List.IsAbelianBordered`. -/
theorem isAbelianBordered_def (w : List α) :
    w.IsAbelianBordered = ∃ k, w.HasAbelianBorderLen k := by
  rfl

/-- Characterization of `List.IsAbelianBordered`. -/
theorem isAbelianBordered_iff {w : List α} :
    w.IsAbelianBordered ↔ ∃ k, w.HasAbelianBorderLen k := by
  rfl

/-- A word is abelian-bordered if and only if it has an abelian border of length at most half its
length. -/
theorem isAbelianBordered_iff_exists_le_half {w : List α} :
    w.IsAbelianBordered ↔ ∃ k, 1 ≤ k ∧ 2 * k ≤ w.length ∧ w.HasAbelianBorderLen k := by
  constructor
  · rintro ⟨k, hk⟩
    by_cases h2 : 2 * k ≤ w.length
    · exact ⟨k, hk.1, h2, hk⟩
    · refine ⟨w.length - k, ?_, ?_, hasAbelianBorderLen_complement_iff.mp hk⟩
      · have := hk.2.1; omega
      · omega
  · rintro ⟨k, -, -, hk⟩
    exact ⟨k, hk⟩

/-- The empty word is not abelian-bordered. -/
theorem not_isAbelianBordered_nil : ¬ ([] : List α).IsAbelianBordered := by
  rintro ⟨k, hk1, hk2, -⟩
  simp at hk2

/-- Every single-letter word is not abelian-bordered. -/
theorem not_isAbelianBordered_singleton (a : α) : ¬ ([a] : List α).IsAbelianBordered := by
  rintro ⟨k, hk1, hk2, -⟩
  simp at hk2
  omega

/-- Reversal preserves abelian-borderedness. -/
theorem isAbelianBordered_reverse_iff {w : List α} :
    w.reverse.IsAbelianBordered ↔ w.IsAbelianBordered := by
  simp only [isAbelianBordered_iff, hasAbelianBorderLen_reverse_iff]

/-- Decidability of `List.IsAbelianBordered` when equality on `α` is decidable. -/
instance instDecidableIsAbelianBordered [DecidableEq α] (w : List α) :
    Decidable (w.IsAbelianBordered) :=
  decidable_of_iff (∃ k ∈ List.range w.length, w.HasAbelianBorderLen k) <| by
    simp only [isAbelianBordered_iff, mem_range]
    exact ⟨fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.2.1, hk⟩⟩

/-! ### 4. Shortest Abelian Border Length -/

/-- The shortest abelian border length of `w`, or `0` if `w` is abelian-unbordered. -/
def shortestAbelianBorderLen [DecidableEq α] (w : List α) : ℕ :=
  ((List.range w.length).filter (fun k ↦ decide (w.HasAbelianBorderLen k))).headD 0

/-- Definitional expansion of `List.shortestAbelianBorderLen`. -/
theorem shortestAbelianBorderLen_def [DecidableEq α] (w : List α) :
    w.shortestAbelianBorderLen =
      ((List.range w.length).filter (fun k ↦ decide (w.HasAbelianBorderLen k))).headD 0 := by
  rfl

private theorem pairwise_lt_borderLens [DecidableEq α] (w : List α) :
    ((List.range w.length).filter (fun k ↦ decide (w.HasAbelianBorderLen k))).Pairwise (· < ·) :=
  (pairwise_lt_range (n := w.length)).filter _

private theorem mem_borderLens_iff [DecidableEq α] {w : List α} {k : ℕ} :
    k ∈ (List.range w.length).filter (fun j ↦ decide (w.HasAbelianBorderLen j)) ↔
      w.HasAbelianBorderLen k := by
  simp only [mem_filter, mem_range, decide_eq_true_eq, and_iff_right_iff_imp]
  exact fun h ↦ h.2.1

/-- `w.shortestAbelianBorderLen = 0` if and only if `w` is not abelian-bordered. -/
theorem shortestAbelianBorderLen_eq_zero_iff [DecidableEq α] {w : List α} :
    w.shortestAbelianBorderLen = 0 ↔ ¬ w.IsAbelianBordered := by
  rw [shortestAbelianBorderLen_def]
  set L := (List.range w.length).filter (fun k ↦ decide (w.HasAbelianBorderLen k))
  cases hL : L with
  | nil =>
    simp only [headD_nil, true_iff, isAbelianBordered_iff, not_exists]
    intro k hk
    have hmem : k ∈ L := mem_borderLens_iff.mpr hk
    rw [hL] at hmem
    simp at hmem
  | cons a tl =>
    simp only [headD_cons]
    have ha : w.HasAbelianBorderLen a :=
      mem_borderLens_iff.mp (by change a ∈ L; rw [hL]; exact mem_cons_self)
    have hne : a ≠ 0 := Nat.ne_of_gt ha.1
    have hbord : w.IsAbelianBordered := ⟨a, ha⟩
    exact ⟨fun h0 ↦ absurd h0 hne, fun hnot ↦ absurd hbord hnot⟩

/-- `0 < w.shortestAbelianBorderLen` if and only if `w` is abelian-bordered. -/
theorem shortestAbelianBorderLen_pos_iff [DecidableEq α] {w : List α} :
    0 < w.shortestAbelianBorderLen ↔ w.IsAbelianBordered := by
  rw [Nat.pos_iff_ne_zero, ne_eq, shortestAbelianBorderLen_eq_zero_iff, not_not]

/-- Minimality characterization of `w.shortestAbelianBorderLen = k` for positive `k`. -/
theorem shortestAbelianBorderLen_eq_iff [DecidableEq α] {w : List α} {k : ℕ} (hk : 0 < k) :
    w.shortestAbelianBorderLen = k ↔
      w.HasAbelianBorderLen k ∧ ∀ j, 0 < j → j < k → ¬ w.HasAbelianBorderLen j := by
  rw [shortestAbelianBorderLen_def]
  set L := (List.range w.length).filter (fun j ↦ decide (w.HasAbelianBorderLen j))
  have hpair : L.Pairwise (· < ·) := pairwise_lt_borderLens w
  cases hL : L with
  | nil =>
    simp only [headD_nil]
    constructor
    · intro h0; omega
    · rintro ⟨hk_bord, -⟩
      have hmem : k ∈ L := mem_borderLens_iff.mpr hk_bord
      rw [hL] at hmem
      simp at hmem
  | cons a tl =>
    simp only [headD_cons]
    have ha : w.HasAbelianBorderLen a :=
      mem_borderLens_iff.mp (by change a ∈ L; rw [hL]; exact mem_cons_self)
    rw [hL, pairwise_cons] at hpair
    constructor
    · rintro rfl
      refine ⟨ha, fun j _ hjlt hjb ↦ ?_⟩
      have hmem : j ∈ L := mem_borderLens_iff.mpr hjb
      rw [hL, mem_cons] at hmem
      rcases hmem with rfl | htl
      · omega
      · have := hpair.1 j htl; omega
    · rintro ⟨hk_bord, hmin⟩
      have hmem : k ∈ L := mem_borderLens_iff.mpr hk_bord
      rw [hL, mem_cons] at hmem
      rcases hmem with rfl | htl
      · rfl
      · have halt : a < k := hpair.1 k htl
        exact False.elim (hmin a ha.1 halt ha)

/-- When `w` is abelian-bordered, `w.shortestAbelianBorderLen` is an abelian border length
of `w`. -/
theorem hasAbelianBorderLen_shortestAbelianBorderLen [DecidableEq α] {w : List α}
    (h : w.IsAbelianBordered) :
    w.HasAbelianBorderLen w.shortestAbelianBorderLen := by
  have hpos : 0 < w.shortestAbelianBorderLen := shortestAbelianBorderLen_pos_iff.mpr h
  exact ((shortestAbelianBorderLen_eq_iff hpos).mp rfl).1

/-- `w.shortestAbelianBorderLen` is at most every abelian border length of `w`. -/
theorem shortestAbelianBorderLen_le_of_hasAbelianBorderLen [DecidableEq α] {w : List α} {k : ℕ}
    (h : w.HasAbelianBorderLen k) :
    w.shortestAbelianBorderLen ≤ k := by
  have hpos : 0 < w.shortestAbelianBorderLen := shortestAbelianBorderLen_pos_iff.mpr ⟨k, h⟩
  have hmin := ((shortestAbelianBorderLen_eq_iff hpos).mp rfl).2
  by_contra hgt
  push Not at hgt
  exact hmin k h.1 hgt h

/-- The shortest abelian border of any word has length at most half the length of the word. -/
theorem two_mul_shortestAbelianBorderLen_le [DecidableEq α] (w : List α) :
    2 * w.shortestAbelianBorderLen ≤ w.length := by
  by_cases h : w.IsAbelianBordered
  · have hlen := hasAbelianBorderLen_shortestAbelianBorderLen h
    have hcomp : w.HasAbelianBorderLen (w.length - w.shortestAbelianBorderLen) :=
      hasAbelianBorderLen_complement_iff.mp hlen
    have hle := shortestAbelianBorderLen_le_of_hasAbelianBorderLen hcomp
    have hlt := hlen.2.1
    omega
  · rw [shortestAbelianBorderLen_eq_zero_iff.mpr h]
    omega

/-- Reversal preserves the shortest abelian border length. -/
theorem shortestAbelianBorderLen_reverse [DecidableEq α] (w : List α) :
    w.reverse.shortestAbelianBorderLen = w.shortestAbelianBorderLen := by
  simp only [shortestAbelianBorderLen_def, length_reverse]
  congr 2
  funext k
  exact decide_eq_decide.mpr hasAbelianBorderLen_reverse_iff

end AbelianBorderBasic

/-! ### 5. Binary Words and Lattice-Path Characterization (Rampersad--Rigo--Salimov 2013) -/

section LatticePathCharacterization

private theorem perm_iff_count_false_of_length_eq {u v : List Bool} (h : u.length = v.length) :
    u.Perm v ↔ u.count false = v.count false := by
  rw [perm_iff_count]
  constructor
  · intro hc; exact hc false
  · intro hf b
    cases b
    · exact hf
    · have hu := PaperLib.CylindricPartition.count_false_add_count_true u
      have hv := PaperLib.CylindricPartition.count_false_add_count_true v
      omega

/-- Two equal-length prefixes of binary words are permutations of one another if and only if their
East--North lattice paths from `A` reach the same endpoint. -/
theorem prefix_perm_iff_endPoint_eq (u v : List Bool) (A : ℤ × ℤ) {k : ℕ}
    (hu : k ≤ u.length) (hv : k ≤ v.length) :
    (u.take k).Perm (v.take k) ↔
      PaperLib.CylindricPartition.endPoint A (u.take k) =
        PaperLib.CylindricPartition.endPoint A (v.take k) := by
  have hlen : (u.take k).length = (v.take k).length := by
    rw [length_take_of_le hu, length_take_of_le hv]
  rw [perm_iff_count_false_of_length_eq hlen]
  simp only [PaperLib.CylindricPartition.endPoint_def, Prod.mk.injEq]
  have hcu := PaperLib.CylindricPartition.count_false_add_count_true (u.take k)
  have hcv := PaperLib.CylindricPartition.count_false_add_count_true (v.take k)
  omega

/-- A binary word `w` has an abelian border of length `k` (`0 < k < w.length`) if and only if the
East--North paths of `w` and `w.reverse` starting from `A` meet at step `k`. -/
theorem hasAbelianBorderLen_iff_endPoint_eq (w : List Bool) (A : ℤ × ℤ) {k : ℕ}
    (hk1 : 0 < k) (hk2 : k < w.length) :
    w.HasAbelianBorderLen k ↔
      PaperLib.CylindricPartition.endPoint A (w.take k) =
        PaperLib.CylindricPartition.endPoint A (w.reverse.take k) := by
  have hk_le : k ≤ w.length := le_of_lt hk2
  have hk_rev : k ≤ w.reverse.length := by rw [length_reverse]; exact hk_le
  rw [hasAbelianBorderLen_iff, ← prefix_perm_iff_endPoint_eq w w.reverse A hk_le hk_rev,
    reverse_take_eq_drop_reverse w hk_le]
  constructor
  · rintro ⟨-, -, hperm⟩
    exact hperm.trans (reverse_perm _).symm
  · intro hperm
    exact ⟨hk1, hk2, hperm.trans (reverse_perm _)⟩

/-- Rampersad--Rigo--Salimov lattice-path characterization: `w` has an abelian border of length
`k` (`0 < k < w.length`) if and only if the lattice paths of `w` and `w.reverse` share their
`k`-th vertex. -/
theorem hasAbelianBorderLen_iff_latticePath_vertex_eq (w : List Bool) (A : ℤ × ℤ) {k : ℕ}
    (hk1 : 0 < k) (hk2 : k < w.length) :
    w.HasAbelianBorderLen k ↔
      (⟨w, rfl⟩ :
          PaperLib.CylindricPartition.LatticePath A
            (PaperLib.CylindricPartition.endPoint A w)).vertex k =
        (⟨w.reverse, rfl⟩ :
          PaperLib.CylindricPartition.LatticePath A
            (PaperLib.CylindricPartition.endPoint A w.reverse)).vertex k := by
  simp only [PaperLib.CylindricPartition.LatticePath.vertex_def]
  exact hasAbelianBorderLen_iff_endPoint_eq w A hk1 hk2

/-- Rampersad--Rigo--Salimov first-meeting characterization: `w.shortestAbelianBorderLen = k`
(`0 < k < w.length`) if and only if `k` is the smallest positive index at which the lattice paths
of `w` and `w.reverse` meet. -/
theorem shortestAbelianBorderLen_eq_iff_first_meet (w : List Bool) (A : ℤ × ℤ) {k : ℕ}
    (hk1 : 0 < k) (hk2 : k < w.length) :
    w.shortestAbelianBorderLen = k ↔
      (⟨w, rfl⟩ :
          PaperLib.CylindricPartition.LatticePath A
            (PaperLib.CylindricPartition.endPoint A w)).vertex k =
        (⟨w.reverse, rfl⟩ :
          PaperLib.CylindricPartition.LatticePath A
            (PaperLib.CylindricPartition.endPoint A w.reverse)).vertex k ∧
      ∀ j, 0 < j → j < k →
        (⟨w, rfl⟩ :
          PaperLib.CylindricPartition.LatticePath A
            (PaperLib.CylindricPartition.endPoint A w)).vertex j ≠
        (⟨w.reverse, rfl⟩ :
          PaperLib.CylindricPartition.LatticePath A
            (PaperLib.CylindricPartition.endPoint A w.reverse)).vertex j := by
  rw [shortestAbelianBorderLen_eq_iff hk1,
    hasAbelianBorderLen_iff_latticePath_vertex_eq w A hk1 hk2]
  constructor
  · rintro ⟨heq, hmin⟩
    refine ⟨heq, fun j hj1 hjk ↦ ?_⟩
    rw [ne_eq, ← hasAbelianBorderLen_iff_latticePath_vertex_eq w A hj1 (lt_trans hjk hk2)]
    exact hmin j hj1 hjk
  · rintro ⟨heq, hmin⟩
    refine ⟨heq, fun j hj1 hjk ↦ ?_⟩
    rw [hasAbelianBorderLen_iff_latticePath_vertex_eq w A hj1 (lt_trans hjk hk2), ← ne_eq]
    exact hmin j hj1 hjk

end LatticePathCharacterization

/-! ### 6. Catalan Enumeration of Binary Words by Shortest Abelian Border -/

section CatalanEnumeration

/-- The finite set of length-`m` binary words whose shortest abelian border has length `k`. -/
def abelianBorderedWords (m k : ℕ) : Finset (List Bool) :=
  (wordsOfLength Bool m).filter (fun w ↦ w.shortestAbelianBorderLen = k)

/-- Definitional expansion of `List.abelianBorderedWords`. -/
theorem abelianBorderedWords_def (m k : ℕ) :
    abelianBorderedWords m k =
      (wordsOfLength Bool m).filter (fun w ↦ w.shortestAbelianBorderLen = k) := by
  rfl

/-- Membership characterization for `List.abelianBorderedWords`. -/
@[simp]
theorem mem_abelianBorderedWords {m k : ℕ} {w : List Bool} :
    w ∈ abelianBorderedWords m k ↔ w.length = m ∧ w.shortestAbelianBorderLen = k := by
  simp [abelianBorderedWords_def, mem_wordsOfLength]

/-- The number `D(m, k)` of length-`m` binary words whose shortest abelian border has
length `k`. -/
def abelianBorderedCount (m k : ℕ) : ℕ :=
  (abelianBorderedWords m k).card

/-- Definitional expansion of `List.abelianBorderedCount`. -/
theorem abelianBorderedCount_def (m k : ℕ) :
    abelianBorderedCount m k = (abelianBorderedWords m k).card := by
  rfl

/-- No binary word of length `m < 2 * k` has shortest abelian border length `k`. -/
theorem abelianBorderedCount_eq_zero_of_lt {m k : ℕ} (h : m < 2 * k) :
    abelianBorderedCount m k = 0 := by
  rw [abelianBorderedCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw
  rw [mem_abelianBorderedWords] at hw
  have hle := two_mul_shortestAbelianBorderLen_le w
  omega

private def boolToDyck (b : Bool) : DyckStep :=
  if b then DyckStep.D else DyckStep.U

private def dyckToBool : DyckStep → Bool
  | DyckStep.U => false
  | DyckStep.D => true

private theorem dyckToBool_boolToDyck (b : Bool) : dyckToBool (boolToDyck b) = b := by
  cases b <;> rfl

private theorem boolToDyck_dyckToBool (s : DyckStep) : boolToDyck (dyckToBool s) = s := by
  cases s <;> rfl

private def interleaveDyck : List Bool → List Bool → List DyckStep
  | [], _ => []
  | _, [] => []
  | a :: u, b :: v => boolToDyck a :: boolToDyck (!b) :: interleaveDyck u v

private def deinterleaveDyck : List DyckStep → List Bool × List Bool
  | [] => ([], [])
  | [_] => ([], [])
  | s₁ :: s₂ :: rest =>
    let p := deinterleaveDyck rest
    (dyckToBool s₁ :: p.1, (!(dyckToBool s₂)) :: p.2)

private theorem length_interleaveDyck {u v : List Bool} (h : u.length = v.length) :
    (interleaveDyck u v).length = 2 * u.length := by
  induction u generalizing v with
  | nil => simp [interleaveDyck]
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      simp only [length_cons, Nat.add_right_cancel_iff] at h
      simp only [interleaveDyck, length_cons, ih h]
      omega

private theorem take_two_mul_interleaveDyck (u v : List Bool) (r : ℕ) :
    (interleaveDyck u v).take (2 * r) = interleaveDyck (u.take r) (v.take r) := by
  induction r generalizing u v with
  | zero => simp [interleaveDyck]
  | succ r ih =>
    cases u with
    | nil => simp [interleaveDyck]
    | cons a u =>
      cases v with
      | nil => simp [interleaveDyck]
      | cons b v =>
        rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega]
        simp only [interleaveDyck, take_succ_cons, ← ih u v]

private theorem count_U_interleaveDyck {u v : List Bool} (h : u.length = v.length) :
    (interleaveDyck u v).count DyckStep.U = u.count false + v.count true := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp [interleaveDyck]
    | cons _ _ => simp at h
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      simp only [length_cons, Nat.add_right_cancel_iff] at h
      cases a <;> cases b <;>
        simp [interleaveDyck, boolToDyck, ih h] <;> omega

private theorem count_D_interleaveDyck {u v : List Bool} (h : u.length = v.length) :
    (interleaveDyck u v).count DyckStep.D = u.count true + v.count false := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp [interleaveDyck]
    | cons _ _ => simp at h
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      simp only [length_cons, Nat.add_right_cancel_iff] at h
      cases a <;> cases b <;>
        simp [interleaveDyck, boolToDyck, ih h] <;> omega

private theorem deinterleaveDyck_interleaveDyck {u v : List Bool} (h : u.length = v.length) :
    deinterleaveDyck (interleaveDyck u v) = (u, v) := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons _ _ => simp at h
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      simp only [length_cons, Nat.add_right_cancel_iff] at h
      simp [interleaveDyck, deinterleaveDyck, dyckToBool_boolToDyck, ih h]

private theorem interleaveDyck_deinterleaveDyck :
    ∀ {L : List DyckStep} {k : ℕ}, L.length = 2 * k →
      interleaveDyck (deinterleaveDyck L).1 (deinterleaveDyck L).2 = L
  | [], _, _ => rfl
  | [_], _, h => by simp at h; omega
  | s₁ :: s₂ :: rest, k, h => by
    have hrest : rest.length = 2 * (k - 1) := by simp at h; omega
    simp only [deinterleaveDyck, interleaveDyck, boolToDyck_dyckToBool, Bool.not_not,
      interleaveDyck_deinterleaveDyck hrest]

private theorem length_deinterleaveDyck :
    ∀ {L : List DyckStep} {k : ℕ}, L.length = 2 * k →
      (deinterleaveDyck L).1.length = k ∧ (deinterleaveDyck L).2.length = k
  | [], k, h => by
    have hk0 : k = 0 := by simp only [length_nil] at h; omega
    subst hk0
    simp [deinterleaveDyck]
  | [_], _, h => by simp at h; omega
  | s₁ :: s₂ :: rest, k, h => by
    have hk : 1 ≤ k := by simp at h; omega
    have hrest : rest.length = 2 * (k - 1) := by simp at h; omega
    have ih := length_deinterleaveDyck hrest
    simp only [deinterleaveDyck, length_cons]
    omega

private theorem count_take_succ_le {α : Type*} [DecidableEq α] (w : List α) (a : α) (r : ℕ) :
    (w.take (r + 1)).count a ≤ (w.take r).count a + 1 := by
  by_cases hr : r < w.length
  · rw [take_succ_eq_append_getElem hr, count_append, count_cons, count_nil]
    split_ifs <;> omega
  · rw [take_of_length_le (by omega), take_of_length_le (by omega)]
    omega

private theorem count_take_le_succ {α : Type*} [DecidableEq α] (w : List α) (a : α) (r : ℕ) :
    (w.take r).count a ≤ (w.take (r + 1)).count a := by
  by_cases hr : r < w.length
  · rw [take_succ_eq_append_getElem hr, count_append]
    omega
  · rw [take_of_length_le (by omega), take_of_length_le (by omega)]

private theorem count_false_lt_of_head_false {u v : List Bool} {k : ℕ}
    (hu : u.length = k) (hv : v.length = k) (hhead : u.head? = some false)
    (hne : ∀ r < k, 1 ≤ r → (u.take r).count false ≠ (v.take r).count false) :
    ∀ r, 1 ≤ r → r < k → (v.take r).count false < (u.take r).count false := by
  intro r hr1 hrk
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr0 : r = 0
    · subst hr0
      cases u with
      | nil => simp at hhead
      | cons a u' =>
        simp only [head?_cons, Option.some.injEq] at hhead
        subst hhead
        cases v with
        | nil => simp at hv; omega
        | cons b v' =>
          have h1 := hne 1 hrk le_rfl
          cases b <;> simp at h1 ⊢
    · have hprev : (v.take r).count false < (u.take r).count false :=
        ih (by omega) (by omega)
      have hv_step := count_take_succ_le v false r
      have hu_step := count_take_le_succ u false r
      have hdiff := hne (r + 1) hrk (by omega)
      omega

private def borderPairs (k : ℕ) : Finset (List Bool × List Bool) :=
  (wordsOfLength Bool k ×ˢ wordsOfLength Bool k).filter (fun p ↦
    p.1.count false = p.2.count false ∧
    ∀ r < k, 1 ≤ r → (p.1.take r).count false ≠ (p.2.take r).count false)

private def borderPairsFalse (k : ℕ) : Finset (List Bool × List Bool) :=
  (borderPairs k).filter (fun p ↦ p.1.head? = some false)

private def borderPairsTrue (k : ℕ) : Finset (List Bool × List Bool) :=
  (borderPairs k).filter (fun p ↦ p.1.head? = some true)

private theorem mem_borderPairs {k : ℕ} {p : List Bool × List Bool} :
    p ∈ borderPairs k ↔
      p.1.length = k ∧ p.2.length = k ∧ p.1.count false = p.2.count false ∧
      ∀ r < k, 1 ≤ r → (p.1.take r).count false ≠ (p.2.take r).count false := by
  simp only [borderPairs, Finset.mem_filter, Finset.mem_product, mem_wordsOfLength, and_assoc]

private theorem count_false_map_not (u : List Bool) :
    (u.map (!·)).count false = u.count true := by
  induction u with
  | nil => simp
  | cons a u ih => cases a <;> simp [ih]

private theorem map_not_map_not (u : List Bool) : (u.map (!·)).map (!·) = u := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [ih]

private theorem flip_mem_borderPairs {k : ℕ} {u v : List Bool} (h : (u, v) ∈ borderPairs k) :
    (u.map (!·), v.map (!·)) ∈ borderPairs k := by
  simp only [mem_borderPairs] at h ⊢
  rcases h with ⟨hu, hv, hcf, hne⟩
  refine ⟨by simp [hu], by simp [hv], ?_, ?_⟩
  · rw [count_false_map_not, count_false_map_not]
    have h1 := PaperLib.CylindricPartition.count_false_add_count_true u
    have h2 := PaperLib.CylindricPartition.count_false_add_count_true v
    omega
  · intro r hrk hr1
    rw [← map_take, ← map_take, count_false_map_not, count_false_map_not]
    have h1 := PaperLib.CylindricPartition.count_false_add_count_true (u.take r)
    have h2 := PaperLib.CylindricPartition.count_false_add_count_true (v.take r)
    have hl1 : (u.take r).length = r := length_take_of_le (by omega)
    have hl2 : (v.take r).length = r := length_take_of_le (by omega)
    have hdiff := hne r hrk hr1
    omega

private theorem card_borderPairs_eq_two_mul {k : ℕ} (hk : 1 ≤ k) :
    (borderPairs k).card = 2 * (borderPairsFalse k).card := by
  have hunion : borderPairsFalse k ∪ borderPairsTrue k = borderPairs k := by
    ext ⟨u, v⟩
    simp only [Finset.mem_union, borderPairsFalse, borderPairsTrue, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      have hlen : u.length = k := (mem_borderPairs.mp h).1
      cases u with
      | nil => simp at hlen; omega
      | cons a u' =>
        cases a
        · exact Or.inl ⟨h, rfl⟩
        · exact Or.inr ⟨h, rfl⟩
  have hdisj : _root_.Disjoint (borderPairsFalse k) (borderPairsTrue k) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [borderPairsFalse, borderPairsTrue, Finset.mem_filter] at h1 h2
    rw [h1.2] at h2
    simp at h2
  have heq : (borderPairsFalse k).card = (borderPairsTrue k).card := by
    refine Finset.card_bij (fun p _ ↦ (p.1.map (!·), p.2.map (!·))) ?_ ?_ ?_
    · intro ⟨u, v⟩ hp
      simp only [borderPairsFalse, borderPairsTrue, Finset.mem_filter] at hp ⊢
      refine ⟨flip_mem_borderPairs hp.1, ?_⟩
      cases u with
      | nil => simp at hp
      | cons a u' =>
        simp only [head?_cons, Option.some.injEq] at hp
        rw [hp.2]
        rfl
    · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      ext1
      · have h1 := congrArg (List.map (!·)) heq.1
        simpa only [map_not_map_not] using h1
      · have h2 := congrArg (List.map (!·)) heq.2
        simpa only [map_not_map_not] using h2
    · intro ⟨u, v⟩ hp
      refine ⟨(u.map (!·), v.map (!·)), ?_, by simp only [map_not_map_not]⟩
      simp only [borderPairsFalse, borderPairsTrue, Finset.mem_filter] at hp ⊢
      refine ⟨flip_mem_borderPairs hp.1, ?_⟩
      cases u with
      | nil => simp at hp
      | cons a u' =>
        simp only [head?_cons, Option.some.injEq] at hp
        rw [hp.2]
        rfl
  rw [← hunion, Finset.card_union_of_disjoint hdisj, ← heq, two_mul]

private theorem interleave_isNested_props {k : ℕ} (hk : 1 ≤ k) {u v : List Bool}
    (hu : u.length = k) (hv : v.length = k) (hcf : u.count false = v.count false)
    (hhead : u.head? = some false)
    (hne : ∀ r < k, 1 ≤ r → (u.take r).count false ≠ (v.take r).count false) :
    (interleaveDyck u v).count DyckStep.U = (interleaveDyck u v).count DyckStep.D ∧
    (∀ i, 0 < i → i < (interleaveDyck u v).length →
      ((interleaveDyck u v).take i).count DyckStep.D <
        ((interleaveDyck u v).take i).count DyckStep.U) := by
  have hlen : u.length = v.length := hu.trans hv.symm
  have htot : (interleaveDyck u v).count DyckStep.U = (interleaveDyck u v).count DyckStep.D := by
    rw [count_U_interleaveDyck hlen, count_D_interleaveDyck hlen]
    have h1 := PaperLib.CylindricPartition.count_false_add_count_true u
    have h2 := PaperLib.CylindricPartition.count_false_add_count_true v
    omega
  refine ⟨htot, fun i hi1 hi2 ↦ ?_⟩
  rw [length_interleaveDyck hlen, hu] at hi2
  have hpos := count_false_lt_of_head_false hu hv hhead hne
  have heven : ∀ r, 1 ≤ r → r < k →
      ((interleaveDyck u v).take (2 * r)).count DyckStep.D + 2 ≤
        ((interleaveDyck u v).take (2 * r)).count DyckStep.U := by
    intro r hr1 hrk
    rw [take_two_mul_interleaveDyck]
    have hlr : (u.take r).length = (v.take r).length := by
      rw [length_take_of_le (by omega), length_take_of_le (by omega)]
    rw [count_U_interleaveDyck hlr, count_D_interleaveDyck hlr]
    have h1 := PaperLib.CylindricPartition.count_false_add_count_true (u.take r)
    have h2 := PaperLib.CylindricPartition.count_false_add_count_true (v.take r)
    have hlt := hpos r hr1 hrk
    omega
  rcases Nat.even_or_odd' i with ⟨r, rfl | rfl⟩
  · have := heven r (by omega) (by omega)
    omega
  · by_cases hr0 : r = 0
    · subst hr0
      cases u with
      | nil => simp at hhead
      | cons a u' =>
        simp only [head?_cons, Option.some.injEq] at hhead
        subst hhead
        cases v with
        | nil => simp at hv; omega
        | cons b v' =>
          simp [interleaveDyck, boolToDyck]
    · have h2r := heven r (by omega) (by omega)
      have hD := count_take_succ_le (interleaveDyck u v) DyckStep.D (2 * r)
      have hU := count_take_le_succ (interleaveDyck u v) DyckStep.U (2 * r)
      omega

private def borderPairDyckWord {k : ℕ} (hk : 1 ≤ k) (p : List Bool × List Bool)
    (hp : p ∈ borderPairsFalse k) : DyckWord :=
  let hmem := Finset.mem_filter.mp hp
  let hbp := mem_borderPairs.mp hmem.1
  let hprops := interleave_isNested_props hk hbp.1 hbp.2.1 hbp.2.2.1 hmem.2 hbp.2.2.2
  { toList := interleaveDyck p.1 p.2
    count_U_eq_count_D := hprops.1
    count_D_le_count_U := fun i ↦ by
      by_cases h0 : i = 0
      · subst h0; simp
      · by_cases hlt : i < (interleaveDyck p.1 p.2).length
        · exact le_of_lt (hprops.2 i (Nat.pos_of_ne_zero h0) hlt)
        · rw [take_of_length_le (by omega), hprops.1] }

private theorem borderPairDyckWord_isNested {k : ℕ} (hk : 1 ≤ k) (p : List Bool × List Bool)
    (hp : p ∈ borderPairsFalse k) : (borderPairDyckWord hk p hp).IsNested := by
  have hmem := Finset.mem_filter.mp hp
  have hbp := mem_borderPairs.mp hmem.1
  have hprops := interleave_isNested_props hk hbp.1 hbp.2.1 hbp.2.2.1 hmem.2 hbp.2.2.2
  refine ⟨?_, fun i hi1 hi2 ↦ hprops.2 i hi1 hi2⟩
  intro h0
  have hlen := congrArg (fun x : DyckWord ↦ x.toList.length) h0
  change (interleaveDyck p.1 p.2).length = 0 at hlen
  rw [length_interleaveDyck (hbp.1.trans hbp.2.1.symm), hbp.1] at hlen
  omega

private def borderPairToDyck {k : ℕ} (hk : 1 ≤ k) (p : List Bool × List Bool)
    (hp : p ∈ borderPairsFalse k) : { q : DyckWord // q.semilength = k - 1 } :=
  ⟨(borderPairDyckWord hk p hp).denest (borderPairDyckWord_isNested hk p hp), by
    have hbp := mem_borderPairs.mp (Finset.mem_filter.mp hp).1
    have hnest := DyckWord.semilength_nest
      (p := (borderPairDyckWord hk p hp).denest (borderPairDyckWord_isNested hk p hp))
    rw [DyckWord.nest_denest (borderPairDyckWord hk p hp)
      (borderPairDyckWord_isNested hk p hp)] at hnest
    have h2 := DyckWord.two_mul_semilength_eq_length (p := borderPairDyckWord hk p hp)
    change 2 * (borderPairDyckWord hk p hp).semilength = (interleaveDyck p.1 p.2).length at h2
    rw [length_interleaveDyck (hbp.1.trans hbp.2.1.symm), hbp.1] at h2
    omega⟩

private theorem borderPairToDyck_nest_toList {k : ℕ} (hk : 1 ≤ k) (p : List Bool × List Bool)
    (hp : p ∈ borderPairsFalse k) :
    (borderPairToDyck hk p hp).1.nest.toList = interleaveDyck p.1 p.2 := by
  exact congrArg DyckWord.toList
    (DyckWord.nest_denest (borderPairDyckWord hk p hp) (borderPairDyckWord_isNested hk p hp))

private theorem dyckWord_nest_inj {q₁ q₂ : DyckWord} (h : q₁.nest = q₂.nest) : q₁ = q₂ := by
  have h1 := DyckWord.denest_nest q₁
  have h2 := DyckWord.denest_nest q₂
  rw [← h1, ← h2]
  congr 1

private theorem card_borderPairsFalse_eq_catalan {k : ℕ} (hk : 1 ≤ k) :
    (borderPairsFalse k).card = catalan (k - 1) := by
  rw [← DyckWord.card_dyckWord_semilength_eq_catalan (k - 1), ← Finset.card_univ]
  refine Finset.card_bij (fun p hp ↦ borderPairToDyck hk p hp) ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · rintro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ heq
    have hbp₁ := mem_borderPairs.mp (Finset.mem_filter.mp hp₁).1
    have hbp₂ := mem_borderPairs.mp (Finset.mem_filter.mp hp₂).1
    have hval : (borderPairToDyck hk (u₁, v₁) hp₁).1 = (borderPairToDyck hk (u₂, v₂) hp₂).1 :=
      congrArg Subtype.val heq
    have hnest : interleaveDyck u₁ v₁ = interleaveDyck u₂ v₂ := by
      rw [← borderPairToDyck_nest_toList hk (u₁, v₁) hp₁,
        ← borderPairToDyck_nest_toList hk (u₂, v₂) hp₂, hval]
    have h1 := deinterleaveDyck_interleaveDyck (hbp₁.1.trans hbp₁.2.1.symm)
    have h2 := deinterleaveDyck_interleaveDyck (hbp₂.1.trans hbp₂.2.1.symm)
    rw [← h1, ← h2, hnest]
  · intro ⟨q, hq⟩ _
    set d : DyckWord := q.nest with hd_def
    have hd_len : d.toList.length = 2 * k := by
      have h1 := DyckWord.two_mul_semilength_eq_length (p := d)
      have h2 : d.semilength = q.semilength + 1 := by
        rw [hd_def, DyckWord.semilength_nest]
      omega
    set p : List Bool × List Bool := deinterleaveDyck d.toList with hp_def
    have hp_len : p.1.length = k ∧ p.2.length = k := length_deinterleaveDyck hd_len
    have hp_inter : interleaveDyck p.1 p.2 = d.toList :=
      interleaveDyck_deinterleaveDyck hd_len
    have hp_head : p.1.head? = some false := by
      have hne : d.toList ≠ [] := by
        intro hnil; rw [hnil] at hd_len; simp at hd_len; omega
      have hhd : d.toList.head hne = DyckStep.U := DyckWord.head_eq_U d hne
      cases hdl : d.toList with
      | nil => exact False.elim (hne hdl)
      | cons s₁ rest =>
        cases rest with
        | nil => rw [hdl] at hd_len; simp at hd_len; omega
        | cons s₂ rest' =>
          simp only [hdl, head_cons] at hhd
          subst hhd
          simp only [hp_def, hdl, deinterleaveDyck, dyckToBool, head?_cons]
    have hp_mem : p ∈ borderPairsFalse k := by
      simp only [borderPairsFalse, Finset.mem_filter, mem_borderPairs]
      refine ⟨⟨hp_len.1, hp_len.2, ?_, ?_⟩, hp_head⟩
      · have hcd := d.count_U_eq_count_D
        rw [← hp_inter, count_U_interleaveDyck (hp_len.1.trans hp_len.2.symm),
          count_D_interleaveDyck (hp_len.1.trans hp_len.2.symm)] at hcd
        have h1 := PaperLib.CylindricPartition.count_false_add_count_true p.1
        have h2 := PaperLib.CylindricPartition.count_false_add_count_true p.2
        omega
      · intro r hrk hr1
        have hnest := DyckWord.IsNested.nest (p := q)
        have hlt := hnest.2 (i := 2 * r) (by omega) (by rw [← hd_def, hd_len]; omega)
        change (d.toList.take (2 * r)).count DyckStep.D <
          (d.toList.take (2 * r)).count DyckStep.U at hlt
        rw [← hp_inter, take_two_mul_interleaveDyck] at hlt
        have hlr : (p.1.take r).length = (p.2.take r).length := by
          rw [length_take_of_le (by omega), length_take_of_le (by omega)]
        rw [count_U_interleaveDyck hlr, count_D_interleaveDyck hlr] at hlt
        have h1 := PaperLib.CylindricPartition.count_false_add_count_true (p.1.take r)
        have h2 := PaperLib.CylindricPartition.count_false_add_count_true (p.2.take r)
        omega
    refine ⟨p, hp_mem, ?_⟩
    apply Subtype.ext
    apply dyckWord_nest_inj
    apply DyckWord.ext
    rw [borderPairToDyck_nest_toList hk p hp_mem, hp_inter]

private theorem hasAbelianBorderLen_iff_count_false_eq {w : List Bool} {k : ℕ}
    (hk1 : 0 < k) (hk2 : k < w.length) :
    w.HasAbelianBorderLen k ↔
      (w.take k).count false = (w.reverse.take k).count false := by
  have hk_le : k ≤ w.length := le_of_lt hk2
  have hk_rev : k ≤ w.reverse.length := by rw [length_reverse]; exact hk_le
  have hlen : (w.take k).length = (w.reverse.take k).length := by
    rw [length_take_of_le hk_le, length_take_of_le hk_rev]
  rw [hasAbelianBorderLen_iff, ← perm_iff_count_false_of_length_eq hlen,
    reverse_take_eq_drop_reverse w hk_le]
  constructor
  · rintro ⟨-, -, hperm⟩; exact hperm.trans (reverse_perm _).symm
  · intro hperm; exact ⟨hk1, hk2, hperm.trans (reverse_perm _)⟩

private theorem card_abelianBorderedWords_eq_mul {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k ≤ m) :
    (abelianBorderedWords m k).card =
      (borderPairs k).card * (wordsOfLength Bool (m - 2 * k)).card := by
  rw [← Finset.card_product]
  refine Finset.card_bij
    (fun w _ ↦ ((w.take k, (w.drop (m - k)).reverse), (w.drop k).take (m - 2 * k))) ?_ ?_ ?_
  · intro w hw
    rw [mem_abelianBorderedWords] at hw
    rcases hw with ⟨hwlen, hshort⟩
    rw [Finset.mem_product, mem_borderPairs, mem_wordsOfLength]
    have hrev_k : w.reverse.take k = (w.drop (m - k)).reverse := by
      rw [reverse_take_eq_drop_reverse w (by omega), hwlen]
    have hmin := (shortestAbelianBorderLen_eq_iff (by omega : 0 < k)).mp hshort
    refine ⟨⟨length_take_of_le (by omega), ?_, ?_, ?_⟩, ?_⟩
    · rw [length_reverse, length_drop, hwlen]; omega
    · rw [← hrev_k]
      exact (hasAbelianBorderLen_iff_count_false_eq (by omega) (by omega)).mp hmin.1
    · intro r hrk hr1
      have htake_u : (w.take k).take r = w.take r := by rw [take_take, Nat.min_eq_left (by omega)]
      have htake_v : ((w.drop (m - k)).reverse).take r = w.reverse.take r := by
        rw [← hrev_k, take_take, Nat.min_eq_left (by omega)]
      rw [htake_u, htake_v, ne_eq,
        ← hasAbelianBorderLen_iff_count_false_eq (by omega) (by omega)]
      exact hmin.2 r (by omega) hrk
    · rw [length_take_of_le (by rw [length_drop, hwlen]; omega)]
  · intro w₁ hw₁ w₂ hw₂ heq
    rw [mem_abelianBorderedWords] at hw₁ hw₂
    simp only [Prod.mk.injEq] at heq
    have hrecon : ∀ w : List Bool, w.length = m →
        w.take k ++ (w.drop k).take (m - 2 * k) ++ ((w.drop (m - k)).reverse).reverse = w := by
      intro w hlen
      rw [reverse_reverse, ← take_add, show k + (m - 2 * k) = m - k by omega, take_append_drop]
    rw [← hrecon w₁ hw₁.1, ← hrecon w₂ hw₂.1, heq.1.1, heq.1.2, heq.2]
  · rintro ⟨⟨u, v⟩, mid⟩ hmem
    rw [Finset.mem_product, mem_borderPairs, mem_wordsOfLength] at hmem
    rcases hmem with ⟨⟨hu, hv, hcf, hne⟩, hmid⟩
    let w : List Bool := u ++ mid ++ v.reverse
    have hwlen : w.length = m := by
      simp only [w, length_append, length_reverse, hu, hv, hmid]; omega
    have hwtake : w.take k = u := by
      simp only [w, append_assoc]
      rw [take_left' hu]
    have hwdrop : w.drop (m - k) = v.reverse := by
      have hlen_um : (u ++ mid).length = m - k := by simp only [length_append, hu, hmid]; omega
      exact drop_left' hlen_um
    have hwmid : (w.drop k).take (m - 2 * k) = mid := by
      simp only [w, append_assoc]
      rw [drop_left' hu, take_left' hmid]
    have hrev_k : w.reverse.take k = v := by
      rw [reverse_take_eq_drop_reverse w (by omega), hwlen, hwdrop, reverse_reverse]
    refine ⟨w, ?_, ?_⟩
    · rw [mem_abelianBorderedWords]
      refine ⟨hwlen, (shortestAbelianBorderLen_eq_iff (by omega : 0 < k)).mpr ⟨?_, ?_⟩⟩
      · rw [hasAbelianBorderLen_iff_count_false_eq (by omega) (by omega), hwtake, hrev_k]
        exact hcf
      · intro r hr1 hrk
        rw [hasAbelianBorderLen_iff_count_false_eq hr1 (by omega)]
        have h1 : w.take r = u.take r := by
          rw [← hwtake, take_take, Nat.min_eq_left (by omega)]
        have h2 : w.reverse.take r = v.take r := by
          rw [← hrev_k, take_take, Nat.min_eq_left (by omega)]
        rw [h1, h2]
        exact hne r hrk hr1
    · simp only [hwtake, hwdrop, reverse_reverse, hwmid]

/-- Blanchet-Sadri--Chen--Hawes (2022) Catalan enumeration theorem: for `1 ≤ k` and `2 * k ≤ m`,
the number of length-`m` binary words whose shortest abelian border has length `k` equals
`catalan (k - 1) * 2 ^ (m - 2 * k + 1)`. -/
theorem abelianBorderedCount_eq_catalan_mul_pow {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k ≤ m) :
    abelianBorderedCount m k = catalan (k - 1) * 2 ^ (m - 2 * k + 1) := by
  rw [abelianBorderedCount_def, card_abelianBorderedWords_eq_mul hk hkm,
    card_borderPairs_eq_two_mul hk, card_borderPairsFalse_eq_catalan hk,
    card_wordsOfLength, Fintype.card_bool, pow_succ]
  ring

/-- Binomial-quotient form of the Blanchet-Sadri--Chen--Hawes enumeration formula over `ℕ`. -/
theorem abelianBorderedCount_eq_choose_div {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k ≤ m) :
    abelianBorderedCount m k = (2 * k - 2).choose (k - 1) / k * 2 ^ (m - 2 * k + 1) := by
  rw [abelianBorderedCount_eq_catalan_mul_pow hk hkm, catalan_eq_centralBinom_div,
    Nat.centralBinom_eq_two_mul_choose, show 2 * (k - 1) = 2 * k - 2 by omega,
    show k - 1 + 1 = k by omega]

/-- Rational form of the Blanchet-Sadri--Chen--Hawes enumeration formula
`D(m, k) = (1 / k) * C(2k - 2, k - 1) * 2^(m - 2k + 1)`. -/
theorem abelianBorderedCount_eq_rat {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k ≤ m) :
    (abelianBorderedCount m k : ℚ) =
      (1 / (k : ℚ)) * ((2 * k - 2).choose (k - 1) : ℚ) * (2 : ℚ) ^ (m - 2 * k + 1) := by
  rw [abelianBorderedCount_eq_catalan_mul_pow hk hkm]
  push_cast
  have hcat : (k : ℚ) * (catalan (k - 1) : ℚ) = ((2 * k - 2).choose (k - 1) : ℚ) := by
    have hnat := succ_mul_catalan_eq_centralBinom (k - 1)
    rw [Nat.centralBinom_eq_two_mul_choose, show k - 1 + 1 = k by omega,
      show 2 * (k - 1) = 2 * k - 2 by omega] at hnat
    exact_mod_cast hnat
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hcat' : (catalan (k - 1) : ℚ) = (1 / (k : ℚ)) * ((2 * k - 2).choose (k - 1) : ℚ) := by
    rw [← hcat, one_div, inv_mul_cancel_left₀ hk0]
  rw [hcat']

end CatalanEnumeration

/-! ### 7. Concrete Examples -/

section ConcreteWitnesses

/-- Among length-`2` binary words, exactly `2` have shortest abelian border length `1`
(`00` and `11`). -/
theorem abelianBorderedCount_two_one : abelianBorderedCount 2 1 = 2 := by
  rw [abelianBorderedCount_eq_catalan_mul_pow (by omega) (by omega)]
  simp [catalan_zero]

/-- Among length-`4` binary words, exactly `2` have shortest abelian border length `2`
(`0101` and `1010`). -/
theorem abelianBorderedCount_four_two : abelianBorderedCount 4 2 = 2 := by
  rw [abelianBorderedCount_eq_catalan_mul_pow (by omega) (by omega)]
  simp [catalan_one]

/-- The binary word `ababaaabb` (encoded as `[false, true, false, true, false, false, false, true,
true]`) has shortest abelian border length `4`, and by complement symmetry also has an abelian
border of length `5`. -/
theorem shortestAbelianBorderLen_nine_example :
    ([false, true, false, true, false, false, false, true, true] :
        List Bool).shortestAbelianBorderLen = 4 ∧
    ([false, true, false, true, false, false, false, true, true] :
        List Bool).HasAbelianBorderLen 5 := by
  constructor
  · rw [shortestAbelianBorderLen_eq_iff (by omega)]
    refine ⟨by decide, fun j hj1 hj4 ↦ ?_⟩
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl <;> decide
  · decide

end ConcreteWitnesses

end List
