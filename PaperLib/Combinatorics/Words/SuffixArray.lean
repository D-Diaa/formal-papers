module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.List.Lex
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Fin.Basic
public import TauCeti.Data.List.CommonPrefix

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Suffix Arrays and Longest Common Prefix Monotonicity

This module formalizes suffix arrays for finite words over a linearly ordered alphabet
(Manber and Myers, *Suffix arrays: a new method for on-line string searches*, SIAM Journal on
Computing **22** (1993), no. 5, 935–948), together with the longest common prefix (LCP)
monotonicity and nearest-neighbor supremum identities on sorted suffix ranks.

Given a word $w$ of length $n$ over a linearly ordered type $\alpha$, a suffix array
(`List.SuffixArray w`) is a permutation $\pi$ of $\mathrm{Fin}\,n$ whose associated suffixes
$w[\pi(r) \dots n)$ are strictly increasing in the lexicographic order as the rank $r$ increases.
The inverse permutation `List.SuffixArray.rank` assigns to each starting position $i$ its
lexicographic rank $\pi^{-1}(i)$, and `List.SuffixArray.lcpAt` measures the longest common prefix
length between the suffixes at two ranks $r_1$ and $r_2$.

## Main declarations

- `List.SuffixArray`: structure packaging a permutation `perm : Equiv.Perm (Fin w.length)` and a
  proof `strictMono` that $r \mapsto w.\mathrm{drop}\;(\pi(r))$ is strictly monotone.
- `List.sortedSuffixArray`: constructs a canonical `List.SuffixArray w` for every word `w` by
  sorting the suffix positions lexicographically via `Tuple.sort`.
- `List.SuffixArray.rank`, `List.SuffixArray.rank_def`, `List.SuffixArray.perm_rank`,
  `List.SuffixArray.rank_perm`: inverse rank permutation $\pi^{-1}$ and cancellation identities.
- `List.SuffixArray.lcpAt`, `List.SuffixArray.lcpAt_def`, `List.SuffixArray.lcpAt_self`,
  `List.SuffixArray.lcpAt_comm`, `List.SuffixArray.le_lcpAt_iff`: longest common prefix length
  between suffixes at two ranks and its prefix-equality characterization.
- `List.SuffixArray.lcpAt_le_left_of_le_of_le`, `List.SuffixArray.lcpAt_le_right_of_le_of_le`,
  `List.SuffixArray.lcpAt_eq_min_of_le_of_le`: monotonicity and range-minimum property
  $\mathrm{LCP}(a, c) = \min(\mathrm{LCP}(a, b), \mathrm{LCP}(b, c))$ for sorted ranks
  $a \le b \le c$.
- `List.SuffixArray.sup_lcpAt_eq_max_pred_succ`: reduction of the maximum LCP between a target
  rank $p \notin S$ and a rank set $S$ to the predecessor $\max(S \cap (-\infty, p))$ and
  successor $\min(S \cap (p, \infty))$.
-/

public section

namespace List

section SuffixArray

variable {α : Type*} [LinearOrder α]

/-- A suffix array for a finite word `w : List α` over a linearly ordered alphabet is a
permutation `perm` of `Fin w.length` sorting the nonempty suffixes `w.drop (perm r).1` in
strictly increasing lexicographic order. -/
@[ext]
structure SuffixArray (w : List α) where
  /-- The permutation mapping each lexicographic rank `r` to its starting index in `w`. -/
  perm : Equiv.Perm (Fin w.length)
  /-- Strictly increasing lexicographic order of suffixes along ranks. -/
  strictMono : StrictMono (fun r : Fin w.length ↦ w.drop (perm r).1)

/-- Construct a canonical sorted suffix array for any word `w : List α` by sorting the starting
positions `i : Fin w.length` according to the lexicographic order on `w.drop i.1`. -/
noncomputable def sortedSuffixArray (w : List α) : SuffixArray w where
  perm := Tuple.sort (fun i : Fin w.length ↦ w.drop i.1)
  strictMono := by
    let f : Fin w.length → List α := fun i ↦ w.drop i.1
    have hf : Function.Injective f := by
      intro i j hij
      have hlen : (w.drop i.1).length = (w.drop j.1).length := congrArg List.length hij
      rw [List.length_drop, List.length_drop] at hlen
      exact Fin.ext (by omega)
    exact (Tuple.monotone_sort f).strictMono_of_injective (hf.comp (Tuple.sort f).injective)

namespace SuffixArray

variable {w : List α}

omit [LinearOrder α] in
/-- The inverse rank permutation assigning to each starting index `i : Fin w.length` its
position in the sorted suffix order. -/
def rank (sa : SuffixArray w) : Equiv.Perm (Fin w.length) :=
  sa.perm.symm

/-- Definitional unfolding of `List.SuffixArray.rank`. -/
theorem rank_def (sa : SuffixArray w) : sa.rank = sa.perm.symm := by
  rw [rank]

@[simp]
theorem perm_rank (sa : SuffixArray w) (i : Fin w.length) : sa.perm (sa.rank i) = i :=
  sa.perm.apply_symm_apply i

@[simp]
theorem rank_perm (sa : SuffixArray w) (r : Fin w.length) : sa.rank (sa.perm r) = r :=
  sa.perm.symm_apply_apply r

/-- The length of the longest common prefix of the suffixes of `w` at ranks `r₁` and `r₂`. -/
def lcpAt (sa : SuffixArray w) (r₁ r₂ : Fin w.length) : ℕ :=
  (w.drop (sa.perm r₁).1).commonPrefixLength (w.drop (sa.perm r₂).1)

/-- Definitional unfolding of `List.SuffixArray.lcpAt`. -/
theorem lcpAt_def (sa : SuffixArray w) (r₁ r₂ : Fin w.length) :
    sa.lcpAt r₁ r₂ = (w.drop (sa.perm r₁).1).commonPrefixLength (w.drop (sa.perm r₂).1) := by
  rw [lcpAt]

@[simp]
theorem lcpAt_self (sa : SuffixArray w) (r : Fin w.length) :
    sa.lcpAt r r = w.length - (sa.perm r).1 := by
  simp [lcpAt]

/-- Symmetry of the longest common prefix length between two suffix ranks. -/
theorem lcpAt_comm (sa : SuffixArray w) (r₁ r₂ : Fin w.length) :
    sa.lcpAt r₁ r₂ = sa.lcpAt r₂ r₁ :=
  List.commonPrefixLength_comm _ _

/-- Characterization of `n ≤ sa.lcpAt r₁ r₂` via suffix lengths and equality of `n`-prefixes. -/
theorem le_lcpAt_iff (sa : SuffixArray w) (r₁ r₂ : Fin w.length) (n : ℕ) :
    n ≤ sa.lcpAt r₁ r₂ ↔
      n ≤ w.length - (sa.perm r₁).1 ∧
      n ≤ w.length - (sa.perm r₂).1 ∧
      (w.drop (sa.perm r₁).1).take n = (w.drop (sa.perm r₂).1).take n := by
  simp [lcpAt, List.le_commonPrefixLength_iff]

/-- If `l₁ ≤ l₂ ≤ l₃` in lexicographic order and the endpoints agree on their first `n` entries,
then the intermediate list `l₂` also has length at least `n` and shares that `n`-prefix. -/
private theorem take_eq_of_le_of_le {l₁ l₂ l₃ : List α} (h₁₂ : l₁ ≤ l₂) (h₂₃ : l₂ ≤ l₃)
    {n : ℕ} (hn₁ : n ≤ l₁.length) (hn₃ : n ≤ l₃.length) (htake : l₁.take n = l₃.take n) :
    n ≤ l₂.length ∧ l₁.take n = l₂.take n ∧ l₂.take n = l₃.take n := by
  induction n generalizing l₁ l₂ l₃ with
  | zero => simp
  | succ n ih =>
    cases l₁ with
    | nil => simp at hn₁
    | cons a t₁ =>
      cases l₃ with
      | nil => simp at hn₃
      | cons c t₃ =>
        have ⟨hac, htake'⟩ : a = c ∧ t₁.take n = t₃.take n := by simpa using htake
        subst hac
        cases l₂ with
        | nil =>
          exfalso
          exact not_lt_of_ge h₁₂ ((List.lt_iff_lex_lt [] (a :: t₁)).mpr List.Lex.nil)
        | cons b t₂ =>
          have hab : a ≤ b := by
            by_contra hba
            have hlt : b < a := lt_of_not_ge hba
            exact not_lt_of_ge h₁₂ ((List.lt_iff_lex_lt (b :: t₂) (a :: t₁)).mpr (List.Lex.rel hlt))
          have hba : b ≤ a := by
            by_contra hab'
            have hlt : a < b := lt_of_not_ge hab'
            exact not_lt_of_ge h₂₃ ((List.lt_iff_lex_lt (a :: t₃) (b :: t₂)).mpr (List.Lex.rel hlt))
          obtain rfl : a = b := le_antisymm hab hba
          have ht₁₂ : t₁ ≤ t₂ := by
            by_contra h21
            have hlt : List.Lex (· < ·) t₂ t₁ :=
              (List.lt_iff_lex_lt t₂ t₁).mp (lt_of_not_ge h21)
            exact not_lt_of_ge h₁₂
              ((List.lt_iff_lex_lt (a :: t₂) (a :: t₁)).mpr (List.Lex.cons hlt))
          have ht₂₃ : t₂ ≤ t₃ := by
            by_contra h32
            have hlt : List.Lex (· < ·) t₃ t₂ :=
              (List.lt_iff_lex_lt t₃ t₂).mp (lt_of_not_ge h32)
            exact not_lt_of_ge h₂₃
              ((List.lt_iff_lex_lt (a :: t₃) (a :: t₂)).mpr (List.Lex.cons hlt))
          obtain ⟨hn₂, h12', h23'⟩ := ih ht₁₂ ht₂₃ (Nat.succ_le_succ_iff.mp hn₁)
            (Nat.succ_le_succ_iff.mp hn₃) htake'
          exact ⟨Nat.succ_le_succ hn₂, by simp [h12'], by simp [h23']⟩

/-- Left LCP monotonicity along sorted suffix ranks: for `a ≤ b ≤ c`, the common prefix of the
outer ranks `(a, c)` is at most that of `(a, b)`. -/
theorem lcpAt_le_left_of_le_of_le (sa : SuffixArray w) {a b c : Fin w.length}
    (hab : a ≤ b) (hbc : b ≤ c) : sa.lcpAt a c ≤ sa.lcpAt a b := by
  obtain ⟨hn₁, hn₃, htake⟩ := List.le_commonPrefixLength_iff.mp (le_refl (sa.lcpAt a c))
  obtain ⟨hn₂, h12, -⟩ := take_eq_of_le_of_le (sa.strictMono.monotone hab)
    (sa.strictMono.monotone hbc) hn₁ hn₃ htake
  exact List.le_commonPrefixLength_iff.mpr ⟨hn₁, hn₂, h12⟩

/-- Right LCP monotonicity along sorted suffix ranks: for `a ≤ b ≤ c`, the common prefix of the
outer ranks `(a, c)` is at most that of `(b, c)`. -/
theorem lcpAt_le_right_of_le_of_le (sa : SuffixArray w) {a b c : Fin w.length}
    (hab : a ≤ b) (hbc : b ≤ c) : sa.lcpAt a c ≤ sa.lcpAt b c := by
  obtain ⟨hn₁, hn₃, htake⟩ := List.le_commonPrefixLength_iff.mp (le_refl (sa.lcpAt a c))
  obtain ⟨hn₂, -, h23⟩ := take_eq_of_le_of_le (sa.strictMono.monotone hab)
    (sa.strictMono.monotone hbc) hn₁ hn₃ htake
  exact List.le_commonPrefixLength_iff.mpr ⟨hn₂, hn₃, h23⟩

/-- Range-minimum identity for longest common prefixes in a sorted suffix array: for any
ranks `a ≤ b ≤ c`, `sa.lcpAt a c = min (sa.lcpAt a b) (sa.lcpAt b c)`. -/
theorem lcpAt_eq_min_of_le_of_le (sa : SuffixArray w) {a b c : Fin w.length}
    (hab : a ≤ b) (hbc : b ≤ c) : sa.lcpAt a c = min (sa.lcpAt a b) (sa.lcpAt b c) :=
  le_antisymm
    (le_min (sa.lcpAt_le_left_of_le_of_le hab hbc) (sa.lcpAt_le_right_of_le_of_le hab hbc))
    (List.min_commonPrefixLength_le _ _ _)

/-- For any rank `p` outside a finite set `S` of suffix ranks, the supremum of `sa.lcpAt p r`
over `r ∈ S` equals the maximum of the LCP with the immediate predecessor of `p` in `S` and
the LCP with the immediate successor of `p` in `S` (with empty sides contributing `0`). -/
theorem sup_lcpAt_eq_max_pred_succ (sa : SuffixArray w) (p : Fin w.length)
    (S : Finset (Fin w.length)) (hp : p ∉ S) :
    S.sup (fun r ↦ sa.lcpAt p r) =
      max (if h : (S.filter (· < p)).Nonempty then
            sa.lcpAt p ((S.filter (· < p)).max' h) else 0)
          (if h : (S.filter (p < ·)).Nonempty then
            sa.lcpAt p ((S.filter (p < ·)).min' h) else 0) := by
  apply le_antisymm
  · refine Finset.sup_le fun r hr ↦ ?_
    have hrp_ne : r ≠ p := fun h ↦ hp (h ▸ hr)
    rcases lt_trichotomy r p with hrp | rfl | hpr
    · have hr_mem : r ∈ S.filter (· < p) := Finset.mem_filter.mpr ⟨hr, hrp⟩
      have hne : (S.filter (· < p)).Nonempty := ⟨r, hr_mem⟩
      have hr_le : r ≤ (S.filter (· < p)).max' hne := Finset.le_max' _ r hr_mem
      have hmax_lt : (S.filter (· < p)).max' hne < p :=
        (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
      have hle : sa.lcpAt p r ≤ sa.lcpAt p ((S.filter (· < p)).max' hne) := by
        rw [sa.lcpAt_comm p r, sa.lcpAt_comm p ((S.filter (· < p)).max' hne)]
        exact sa.lcpAt_le_right_of_le_of_le hr_le hmax_lt.le
      simp only [hne, ↓reduceDIte]
      exact le_max_of_le_left hle
    · exact absurd rfl hrp_ne
    · have hr_mem : r ∈ S.filter (p < ·) := Finset.mem_filter.mpr ⟨hr, hpr⟩
      have hne : (S.filter (p < ·)).Nonempty := ⟨r, hr_mem⟩
      have hmin_gt : p < (S.filter (p < ·)).min' hne :=
        (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
      have hle_r : (S.filter (p < ·)).min' hne ≤ r := Finset.min'_le _ r hr_mem
      have hle : sa.lcpAt p r ≤ sa.lcpAt p ((S.filter (p < ·)).min' hne) :=
        sa.lcpAt_le_left_of_le_of_le hmin_gt.le hle_r
      simp only [hne, ↓reduceDIte]
      exact le_max_of_le_right hle
  · apply max_le
    · split_ifs with hne
      · exact Finset.le_sup (f := fun r ↦ sa.lcpAt p r)
          (Finset.mem_filter.mp (Finset.max'_mem _ hne)).1
      · exact Nat.zero_le _
    · split_ifs with hne
      · exact Finset.le_sup (f := fun r ↦ sa.lcpAt p r)
          (Finset.mem_filter.mp (Finset.min'_mem _ hne)).1
      · exact Nat.zero_le _

end SuffixArray

end SuffixArray

end List
