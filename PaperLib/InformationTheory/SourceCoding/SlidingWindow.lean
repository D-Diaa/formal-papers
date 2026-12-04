module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.List.Infix

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sliding-Window Longest Prefix Match and Lempel–Ziv Codelengths

This module develops the combinatorial and information-theoretic foundations of sliding-window
(LZ77/LZSS-style) universal string matching and incremental codelengths over arbitrary finite or
countable alphabets:

1. **Longest prefix match length and backward distance**:
   `PaperLib.InformationTheory.longestMatchLen`,
   `PaperLib.InformationTheory.longestMatchDist`, and
   `PaperLib.InformationTheory.findLongestMatch` compute the maximum prefix length
   $L \le \min(|y|, |w|)$ of a lookahead buffer $y$ occurring as an infix of a sliding window $w$,
   together with the smallest backward distance $D \in [L, |w|]$ (when $L \ge 1$) from the end of
   $w$ to a matching slice $(w.\mathrm{drop}\,(|w| - D)).\mathrm{take}\,L = y.\mathrm{take}\,L$.
   The module proves infix admissibility, strict maximality
   (`PaperLib.InformationTheory.not_infix_take_succ_longestMatchLen`), zero-match membership
   criteria (`PaperLib.InformationTheory.longestMatchLen_eq_zero_iff`,
   `PaperLib.InformationTheory.one_le_longestMatchLen_iff`), distance minimality
   (`PaperLib.InformationTheory.longestMatchDist_minimal`), and single-symbol left-extension
   bounds (`PaperLib.InformationTheory.longestMatchLen_cons_le_succ`,
   `PaperLib.InformationTheory.longestMatchLen_cons_of_eq_zero`,
   `PaperLib.InformationTheory.longestMatchDist_cons_of_unique`).
2. **Recursive sliding-window bit-string encoder and unique decodability**:
   `PaperLib.InformationTheory.lzWindowBitCode` recursively parses a lookahead buffer $b$ against
   a fixed window $w$, emitting literal tokens when $L = 0$ and $(D, L)$ match tokens when
   $L \ge 1$. `PaperLib.InformationTheory.lzWindowBitCode_injective` proves that prefixing literal
   tokens with `false` and match tokens with `true` yields an injective map
   `List α → List Bool` whenever the literal and match sub-encoders have fixed lengths and are
   injective on their respective domains.
3. **Idealized LZSS codelengths and exact marginal decomposition**:
   `PaperLib.InformationTheory.lzssMatchBits`, `PaperLib.InformationTheory.lzssLiteralBits`, and
   `PaperLib.InformationTheory.lzWindowCodeLength` model logarithmic token and total window
   codelengths in base $b$, and `PaperLib.InformationTheory.lzWindowCodeLength_cons_sub` (together
   with its specialized corollaries across all match-extension cases) establishes the exact
   marginal codelength difference between `a :: b` and `b`.
4. **Ternary concrete witnesses**:
   `PaperLib.InformationTheory.exists_fin_three_intermediate_match_length` and
   `PaperLib.InformationTheory.exists_fin_three_left_extension_dist_succ` exhibit concrete words
   over `Fin 3` realizing intermediate left-extension match lengths and strict distance
   increments.

## Main declarations

* `PaperLib.InformationTheory.longestMatchLen`, `PaperLib.InformationTheory.longestMatchDist`,
  `PaperLib.InformationTheory.findLongestMatch`,
  `PaperLib.InformationTheory.longestMatchLen_def`,
  `PaperLib.InformationTheory.longestMatchDist_def`,
  `PaperLib.InformationTheory.findLongestMatch_def`,
  `PaperLib.InformationTheory.longestMatchLen_nil_left`,
  `PaperLib.InformationTheory.longestMatchLen_nil_right`,
  `PaperLib.InformationTheory.longestMatchDist_nil_left`,
  `PaperLib.InformationTheory.longestMatchDist_nil_right`,
  `PaperLib.InformationTheory.longestMatchLen_le_min`,
  `PaperLib.InformationTheory.longestMatchLen_le_left`,
  `PaperLib.InformationTheory.longestMatchLen_le_right`,
  `PaperLib.InformationTheory.longestMatch_infix`,
  `PaperLib.InformationTheory.not_infix_take_succ_longestMatchLen`,
  `PaperLib.InformationTheory.longestMatchLen_eq_zero_iff`,
  `PaperLib.InformationTheory.one_le_longestMatchLen_iff`,
  `PaperLib.InformationTheory.one_le_longestMatchDist_of_pos`,
  `PaperLib.InformationTheory.longestMatchDist_le_length`,
  `PaperLib.InformationTheory.longestMatch_le_dist`,
  `PaperLib.InformationTheory.longestMatch_slice_eq`,
  `PaperLib.InformationTheory.longestMatchDist_minimal`,
  `PaperLib.InformationTheory.longestMatchLen_cons_le_succ`,
  `PaperLib.InformationTheory.longestMatchLen_cons_of_eq_zero`,
  `PaperLib.InformationTheory.longestMatchDist_cons_of_unique`.
* `PaperLib.InformationTheory.lzWindowBitCode`, `PaperLib.InformationTheory.lzWindowBitCode_def`,
  `PaperLib.InformationTheory.lzWindowBitCode_nil`,
  `PaperLib.InformationTheory.lzWindowBitCode_of_len_eq_zero`,
  `PaperLib.InformationTheory.lzWindowBitCode_of_len_eq_length`,
  `PaperLib.InformationTheory.lzWindowBitCode_of_len_lt`,
  `PaperLib.InformationTheory.lzWindowBitCode_injective`.
* `PaperLib.InformationTheory.lzssMatchBits`, `PaperLib.InformationTheory.lzssMatchBits_def`,
  `PaperLib.InformationTheory.lzssMatchBits_eq_logb_mul`,
  `PaperLib.InformationTheory.lzssLiteralBits`, `PaperLib.InformationTheory.lzssLiteralBits_def`,
  `PaperLib.InformationTheory.lzWindowCodeLength`,
  `PaperLib.InformationTheory.lzWindowCodeLength_def`,
  `PaperLib.InformationTheory.lzWindowCodeLength_nil`,
  `PaperLib.InformationTheory.lzWindowCodeLength_of_len_eq_zero`,
  `PaperLib.InformationTheory.lzWindowCodeLength_of_len_pos`,
  `PaperLib.InformationTheory.lzWindowCodeLength_of_len_eq_length`,
  `PaperLib.InformationTheory.lzWindowCodeLength_cons_sub`,
  `PaperLib.InformationTheory.lzWindowCodeLength_cons_sub_of_len_eq_zero`,
  `PaperLib.InformationTheory.lzWindowCodeLength_cons_sub_of_ext_eq_zero`,
  `PaperLib.InformationTheory.lzWindowCodeLength_cons_sub_of_ext_eq_one`,
  `PaperLib.InformationTheory.lzWindowCodeLength_cons_sub_of_ext_eq_succ`,
  `PaperLib.InformationTheory.lzWindowCodeLength_cons_sub_of_ext_eq_succ_of_one_lt`,
  `PaperLib.InformationTheory.lzWindowCodeLength_cons_sub_general`.
* `PaperLib.InformationTheory.exists_fin_three_intermediate_match_length`,
  `PaperLib.InformationTheory.exists_fin_three_left_extension_dist_succ`.
-/

public section

open scoped List

namespace PaperLib.InformationTheory

/-! ### Longest prefix match length and backward distance -/

section LongestMatch

variable {α : Type*}

private theorem le_foldr_max {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.le_max_left x _
    · exact (ih hx).trans (Nat.le_max_right a _)

private theorem foldr_max_mem {l : List ℕ} (hl : l ≠ []) : l.foldr max 0 ∈ l := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b u =>
      change max a ((b :: u).foldr max 0) ∈ a :: b :: u
      rcases le_total a ((b :: u).foldr max 0) with hle | hle
      · rw [Nat.max_eq_right hle]
        exact List.mem_cons_of_mem a (ih (List.cons_ne_nil b u))
      · rw [Nat.max_eq_left hle]
        exact List.mem_cons_self

private theorem le_foldr_max_filter_range {n k : ℕ} {p : ℕ → Bool}
    (hk : k ≤ n) (hp : p k = true) :
    k ≤ ((List.range (n + 1)).filter p).foldr max 0 := by
  apply le_foldr_max
  simp only [List.mem_filter, List.mem_range]
  exact ⟨Nat.lt_succ_of_le hk, hp⟩

private theorem foldr_max_filter_range_spec {n k₀ : ℕ} {p : ℕ → Bool}
    (hk₀ : k₀ ≤ n) (hp₀ : p k₀ = true) :
    ((List.range (n + 1)).filter p).foldr max 0 ≤ n ∧
      p (((List.range (n + 1)).filter p).foldr max 0) = true := by
  have hmem₀ : k₀ ∈ (List.range (n + 1)).filter p := by
    simp only [List.mem_filter, List.mem_range]
    exact ⟨Nat.lt_succ_of_le hk₀, hp₀⟩
  have hmem := foldr_max_mem (List.ne_nil_of_mem hmem₀)
  simp only [List.mem_filter, List.mem_range] at hmem
  exact ⟨Nat.lt_succ_iff.mp hmem.1, hmem.2⟩

private theorem exists_drop_take_eq_of_infix {u w : List α} (h : u <:+: w) :
    ∃ j, j + u.length ≤ w.length ∧ (w.drop j).take u.length = u := by
  rcases h with ⟨s, t, rfl⟩
  refine ⟨s.length, ?_, ?_⟩
  · simp only [List.length_append]
    omega
  · rw [List.append_assoc, List.drop_left, List.take_left]

/-- Maximum length `k ≤ min y.length w.length` such that the prefix `y.take k` occurs as an
infix of the sliding window `w`. -/
def longestMatchLen [DecidableEq α] (y w : List α) : ℕ :=
  ((List.range (min y.length w.length + 1)).filter (fun k ↦ y.take k <:+: w)).foldr max 0

/-- Explicit unfolding equation for `longestMatchLen`. -/
theorem longestMatchLen_def [DecidableEq α] (y w : List α) :
    longestMatchLen y w =
      ((List.range (min y.length w.length + 1)).filter (fun k ↦ y.take k <:+: w)).foldr max 0 := by
  rw [longestMatchLen]

/-- Backward distance from the end of `w` to the start of the most recent occurrence of
`y.take (longestMatchLen y w)` in `w`, or `0` when no positive-length match exists. -/
def longestMatchDist [DecidableEq α] (y w : List α) : ℕ :=
  let L := longestMatchLen y w
  if L = 0 then 0
  else
    let j := ((List.range (w.length - L + 1)).filter
      (fun j ↦ (w.drop j).take L = y.take L)).foldr max 0
    w.length - j

/-- Explicit unfolding equation for `longestMatchDist`. -/
theorem longestMatchDist_def [DecidableEq α] (y w : List α) :
    longestMatchDist y w =
      let L := longestMatchLen y w
      if L = 0 then 0
      else
        let j := ((List.range (w.length - L + 1)).filter
          (fun j ↦ (w.drop j).take L = y.take L)).foldr max 0
        w.length - j := by
  rw [longestMatchDist]

/-- Combined sliding-window matcher returning `(longestMatchDist y w, longestMatchLen y w)`. -/
def findLongestMatch [DecidableEq α] (y w : List α) : ℕ × ℕ :=
  (longestMatchDist y w, longestMatchLen y w)

/-- Explicit unfolding equation for `findLongestMatch`. -/
theorem findLongestMatch_def [DecidableEq α] (y w : List α) :
    findLongestMatch y w = (longestMatchDist y w, longestMatchLen y w) := by
  rw [findLongestMatch]

private theorem longestMatchLen_spec [DecidableEq α] (y w : List α) :
    longestMatchLen y w ≤ min y.length w.length ∧
      y.take (longestMatchLen y w) <:+: w := by
  have h := foldr_max_filter_range_spec (n := min y.length w.length) (k₀ := 0)
    (p := fun k ↦ decide (y.take k <:+: w)) (Nat.zero_le _) (by simp)
  exact ⟨h.1, of_decide_eq_true h.2⟩

private theorem le_longestMatchLen_of_infix [DecidableEq α] {y w : List α} {k : ℕ}
    (hk : k ≤ y.length) (hinf : y.take k <:+: w) :
    k ≤ longestMatchLen y w := by
  have hkw : k ≤ w.length := by
    have hlen := hinf.length_le
    rw [List.length_take, Nat.min_eq_left hk] at hlen
    exact hlen
  exact le_foldr_max_filter_range (Nat.le_min.mpr ⟨hk, hkw⟩) (decide_eq_true hinf)

/-- The longest prefix match length is at most `min y.length w.length`. -/
theorem longestMatchLen_le_min [DecidableEq α] (y w : List α) :
    longestMatchLen y w ≤ min y.length w.length :=
  (longestMatchLen_spec y w).1

/-- The longest prefix match length is at most the lookahead buffer length `y.length`. -/
theorem longestMatchLen_le_left [DecidableEq α] (y w : List α) :
    longestMatchLen y w ≤ y.length :=
  (longestMatchLen_le_min y w).trans (Nat.min_le_left _ _)

/-- The longest prefix match length is at most the sliding-window length `w.length`. -/
theorem longestMatchLen_le_right [DecidableEq α] (y w : List α) :
    longestMatchLen y w ≤ w.length :=
  (longestMatchLen_le_min y w).trans (Nat.min_le_right _ _)

/-- The prefix `y.take (longestMatchLen y w)` occurs as an infix of `w`. -/
theorem longestMatch_infix [DecidableEq α] (y w : List α) :
    y.take (longestMatchLen y w) <:+: w :=
  (longestMatchLen_spec y w).2

@[simp, grind =]
theorem longestMatchLen_nil_left [DecidableEq α] (w : List α) :
    longestMatchLen [] w = 0 :=
  Nat.eq_zero_of_le_zero (longestMatchLen_le_left [] w)

@[simp, grind =]
theorem longestMatchLen_nil_right [DecidableEq α] (y : List α) :
    longestMatchLen y [] = 0 :=
  Nat.eq_zero_of_le_zero (longestMatchLen_le_right y [])

@[simp, grind =]
theorem longestMatchDist_nil_left [DecidableEq α] (w : List α) :
    longestMatchDist [] w = 0 := by
  simp [longestMatchDist_def]

@[simp, grind =]
theorem longestMatchDist_nil_right [DecidableEq α] (y : List α) :
    longestMatchDist y [] = 0 := by
  simp [longestMatchDist_def]

/-- Strict maximality of `longestMatchLen`: whenever `longestMatchLen y w < y.length`, the
one-symbol longer prefix `y.take (longestMatchLen y w + 1)` is not an infix of `w`. -/
theorem not_infix_take_succ_longestMatchLen [DecidableEq α] {y w : List α}
    (h : longestMatchLen y w < y.length) :
    ¬ (y.take (longestMatchLen y w + 1) <:+: w) := by
  intro hinf
  have hle := le_longestMatchLen_of_infix (Nat.succ_le_of_lt h) hinf
  omega

/-- A nonempty lookahead buffer `b :: bs` has longest match length `0` in `w` if and only if its
leading symbol `b` does not occur in `w`. -/
theorem longestMatchLen_eq_zero_iff [DecidableEq α] (b : α) (bs w : List α) :
    longestMatchLen (b :: bs) w = 0 ↔ b ∉ w := by
  constructor
  · intro h0 hmem
    have hinf : (b :: bs).take 1 <:+: w := by
      simpa using (List.singleton_infix_iff b w).mpr hmem
    have hle := le_longestMatchLen_of_infix (by simp) hinf
    omega
  · intro hnmem
    by_contra hne
    have hinf := longestMatch_infix (b :: bs) w
    have hsub : [b] <:+: (b :: bs).take (longestMatchLen (b :: bs) w) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
      rw [hk]
      exact ⟨[], bs.take k, by simp⟩
    exact hnmem ((List.singleton_infix_iff b w).mp (hsub.trans hinf))

/-- A nonempty lookahead buffer `b :: bs` has positive longest match length in `w` if and only if
its leading symbol `b` occurs in `w`. -/
theorem one_le_longestMatchLen_iff [DecidableEq α] (b : α) (bs w : List α) :
    1 ≤ longestMatchLen (b :: bs) w ↔ b ∈ w := by
  rw [← not_iff_not, not_le, Nat.lt_one_iff, longestMatchLen_eq_zero_iff]

private theorem longestMatchDist_spec [DecidableEq α] {y w : List α}
    (h : 1 ≤ longestMatchLen y w) :
    let L := longestMatchLen y w
    let j := ((List.range (w.length - L + 1)).filter
      (fun j ↦ decide ((w.drop j).take L = y.take L))).foldr max 0
    j + L ≤ w.length ∧ (w.drop j).take L = y.take L ∧
      longestMatchDist y w = w.length - j := by
  intro L j
  have hL_ne : L ≠ 0 := by omega
  have hL_le_y : L ≤ y.length := longestMatchLen_le_left y w
  have hL_le_w : L ≤ w.length := longestMatchLen_le_right y w
  obtain ⟨j₀, hj₀_le, hj₀_eq⟩ := exists_drop_take_eq_of_infix (longestMatch_infix y w)
  rw [List.length_take, Nat.min_eq_left hL_le_y] at hj₀_le hj₀_eq
  have hspec := foldr_max_filter_range_spec (n := w.length - L) (k₀ := j₀)
    (p := fun j ↦ decide ((w.drop j).take L = y.take L))
    (by omega) (decide_eq_true hj₀_eq)
  have hdist : longestMatchDist y w = w.length - j := by
    rw [longestMatchDist_def]
    dsimp only
    exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hL_ne
  exact ⟨by omega, of_decide_eq_true hspec.2, hdist⟩

/-- Whenever a positive-length match exists, the backward match distance is at least `1`. -/
theorem one_le_longestMatchDist_of_pos [DecidableEq α] {y w : List α}
    (h : 1 ≤ longestMatchLen y w) :
    1 ≤ longestMatchDist y w := by
  obtain ⟨hj_le, _, hdist⟩ := longestMatchDist_spec h
  omega

/-- The backward match distance never exceeds the sliding-window length `w.length`. -/
theorem longestMatchDist_le_length [DecidableEq α] (y w : List α) :
    longestMatchDist y w ≤ w.length := by
  rw [longestMatchDist_def]
  dsimp only
  split_ifs
  · exact Nat.zero_le _
  · exact Nat.sub_le _ _

/-- Whenever a positive-length match exists, the backward match distance is at least the match
length `longestMatchLen y w`. -/
theorem longestMatch_le_dist [DecidableEq α] {y w : List α}
    (h : 1 ≤ longestMatchLen y w) :
    longestMatchLen y w ≤ longestMatchDist y w := by
  obtain ⟨hj_le, _, hdist⟩ := longestMatchDist_spec h
  omega

/-- Slice recovery at the backward match distance: for `1 ≤ longestMatchLen y w`, the window
slice starting at `w.length - longestMatchDist y w` of length `longestMatchLen y w` equals
`y.take (longestMatchLen y w)`. -/
theorem longestMatch_slice_eq [DecidableEq α] {y w : List α}
    (h : 1 ≤ longestMatchLen y w) :
    (w.drop (w.length - longestMatchDist y w)).take (longestMatchLen y w) =
      y.take (longestMatchLen y w) := by
  obtain ⟨hj_le, heq, hdist⟩ := longestMatchDist_spec h
  have hsub : w.length - longestMatchDist y w =
      ((List.range (w.length - longestMatchLen y w + 1)).filter
        (fun j ↦ decide ((w.drop j).take (longestMatchLen y w) =
          y.take (longestMatchLen y w)))).foldr max 0 := by
    omega
  rw [hsub]
  exact heq

/-- Minimality of `longestMatchDist`: any valid matching start index `j` in `w` satisfies
`longestMatchDist y w ≤ w.length - j`. -/
theorem longestMatchDist_minimal [DecidableEq α] {y w : List α} {j : ℕ}
    (hj : j + longestMatchLen y w ≤ w.length)
    (heq : (w.drop j).take (longestMatchLen y w) = y.take (longestMatchLen y w)) :
    longestMatchDist y w ≤ w.length - j := by
  rw [longestMatchDist_def]
  dsimp only
  split_ifs with h0
  · exact Nat.zero_le _
  · have hle := le_foldr_max_filter_range (n := w.length - longestMatchLen y w) (k := j)
      (p := fun k ↦ decide ((w.drop k).take (longestMatchLen y w) =
        y.take (longestMatchLen y w)))
      (by omega) (decide_eq_true heq)
    exact Nat.sub_le_sub_left hle w.length

/-- Prepending one symbol increases the longest prefix match length by at most `1`. -/
theorem longestMatchLen_cons_le_succ [DecidableEq α] (a : α) (b w : List α) :
    longestMatchLen (a :: b) w ≤ longestMatchLen b w + 1 := by
  cases hL : longestMatchLen (a :: b) w with
  | zero => exact Nat.zero_le _
  | succ k =>
    have hinf : (a :: b).take (k + 1) <:+: w := by
      rw [← hL]
      exact longestMatch_infix (a :: b) w
    have hinf_b : b.take k <:+: w :=
      List.IsInfix.trans ⟨[a], [], by simp⟩ hinf
    have hk_le : k ≤ b.length := by
      have hle := longestMatchLen_le_left (a :: b) w
      rw [hL, List.length_cons] at hle
      omega
    exact Nat.succ_le_succ (le_longestMatchLen_of_infix hk_le hinf_b)

/-- When `b` has no positive-length match in `w`, prepending `a` yields match length `1` if
`a ∈ w` and `0` otherwise. -/
theorem longestMatchLen_cons_of_eq_zero [DecidableEq α] (a : α) {b w : List α}
    (hb : b ≠ []) (h0 : longestMatchLen b w = 0) :
    longestMatchLen (a :: b) w = if a ∈ w then 1 else 0 := by
  cases b with
  | nil => exact absurd rfl hb
  | cons head tail =>
    have hle : longestMatchLen (a :: head :: tail) w ≤ 1 := by
      have := longestMatchLen_cons_le_succ a (head :: tail) w
      omega
    split_ifs with ha
    · have hge := (one_le_longestMatchLen_iff a (head :: tail) w).mpr ha
      omega
    · exact (longestMatchLen_eq_zero_iff a (head :: tail) w).mpr ha

/-- When the longest match of `b` in `w` occurs at a unique start index `j ≥ 1` and extends one
step left to `a`, prepending `a` increments both the match length and the backward distance by
`1`. -/
theorem longestMatchDist_cons_of_unique [DecidableEq α] {a : α} {b w : List α} {j : ℕ}
    (hl : 1 ≤ longestMatchLen b w)
    (hj_le : j + longestMatchLen b w ≤ w.length)
    (hj_eq : (w.drop j).take (longestMatchLen b w) = b.take (longestMatchLen b w))
    (huniq : ∀ j', j' + longestMatchLen b w ≤ w.length →
      (w.drop j').take (longestMatchLen b w) = b.take (longestMatchLen b w) → j' = j)
    (hj_pos : 1 ≤ j)
    (hext : (w.drop (j - 1)).take (longestMatchLen b w + 1) =
      (a :: b).take (longestMatchLen b w + 1)) :
    longestMatchLen (a :: b) w = longestMatchLen b w + 1 ∧
      longestMatchDist (a :: b) w = longestMatchDist b w + 1 := by
  have hlen : longestMatchLen (a :: b) w = longestMatchLen b w + 1 := by
    have hle := longestMatchLen_cons_le_succ a b w
    have hinf : (a :: b).take (longestMatchLen b w + 1) <:+: w := by
      rw [← hext]
      exact ⟨w.take (j - 1), (w.drop (j - 1)).drop (longestMatchLen b w + 1), by
        rw [List.append_assoc, List.take_append_drop, List.take_append_drop]⟩
    have hge := le_longestMatchLen_of_infix
      (Nat.succ_le_succ (longestMatchLen_le_left b w)) hinf
    omega
  have hd_le := longestMatchDist_le_length b w
  have hl_le_d := longestMatch_le_dist hl
  have hd_le_sub : longestMatchDist b w ≤ w.length - j := longestMatchDist_minimal hj_le hj_eq
  have hj₀_eq := huniq (w.length - longestMatchDist b w) (by omega) (longestMatch_slice_eq hl)
  have hdist_b : longestMatchDist b w = w.length - j := by omega
  have hl' : 1 ≤ longestMatchLen (a :: b) w := by omega
  have hd'_le := longestMatchDist_le_length (a :: b) w
  have hl'_le_d' := longestMatch_le_dist hl'
  have hslice := longestMatch_slice_eq hl'
  rw [hlen] at hslice hl'_le_d'
  have hdrop : (w.drop (w.length - longestMatchDist (a :: b) w + 1)).take (longestMatchLen b w) =
      b.take (longestMatchLen b w) := by
    have h1 := congrArg (List.drop 1) hslice
    simpa [List.drop_take, List.drop_drop] using h1
  have hj₁_eq := huniq (w.length - longestMatchDist (a :: b) w + 1) (by omega) hdrop
  have hj_sub_add : j - 1 + 1 = j := Nat.sub_add_cancel hj_pos
  exact ⟨hlen, by omega⟩

end LongestMatch

/-! ### Recursive sliding-window bit-string encoder and codelengths -/

section SlidingWindowCoding

variable {α : Type*}

/-- Recursive LZ77/LZSS sliding-window bit-string compressor on lookahead buffer `b` relative to
window `w`. -/
def lzWindowBitCode [DecidableEq α] (encLit : α → List Bool)
    (encMatch : ℕ × ℕ → List Bool) : List α → List α → List Bool
  | [], _ => []
  | head :: tail, w =>
    let (d, l) := findLongestMatch (head :: tail) w
    if l = 0 then
      encLit head ++ lzWindowBitCode encLit encMatch tail w
    else if l = (head :: tail).length then
      encMatch (d, l)
    else
      encMatch (d, l) ++ lzWindowBitCode encLit encMatch ((head :: tail).drop l) w
termination_by b _ => b.length
decreasing_by
  · simp
  · simp
    omega

/-- Explicit unfolding equation for `lzWindowBitCode`. -/
theorem lzWindowBitCode_def [DecidableEq α] (encLit : α → List Bool)
    (encMatch : ℕ × ℕ → List Bool) (b w : List α) :
    lzWindowBitCode encLit encMatch b w =
      match b with
      | [] => []
      | head :: tail =>
        let (d, l) := findLongestMatch (head :: tail) w
        if l = 0 then
          encLit head ++ lzWindowBitCode encLit encMatch tail w
        else if l = (head :: tail).length then
          encMatch (d, l)
        else
          encMatch (d, l) ++
            lzWindowBitCode encLit encMatch ((head :: tail).drop l) w := by
  cases b with
  | nil => simp [lzWindowBitCode]
  | cons head tail => rw [lzWindowBitCode]

@[simp, grind =]
theorem lzWindowBitCode_nil [DecidableEq α] (encLit : α → List Bool)
    (encMatch : ℕ × ℕ → List Bool) (w : List α) :
    lzWindowBitCode encLit encMatch [] w = [] := by
  simp [lzWindowBitCode]

/-- Unfolding of `lzWindowBitCode` on `head :: tail` when no positive-length match exists. -/
theorem lzWindowBitCode_of_len_eq_zero [DecidableEq α] (encLit : α → List Bool)
    (encMatch : ℕ × ℕ → List Bool) (head : α) (tail w : List α)
    (hl : longestMatchLen (head :: tail) w = 0) :
    lzWindowBitCode encLit encMatch (head :: tail) w =
      encLit head ++ lzWindowBitCode encLit encMatch tail w := by
  rw [lzWindowBitCode]
  dsimp only [findLongestMatch]
  exact ite_eq_left_iff.mpr fun hne ↦ absurd hl hne

/-- Unfolding of `lzWindowBitCode` on `head :: tail` when the entire buffer matches `w`. -/
theorem lzWindowBitCode_of_len_eq_length [DecidableEq α] (encLit : α → List Bool)
    (encMatch : ℕ × ℕ → List Bool) (head : α) (tail w : List α)
    (hl : longestMatchLen (head :: tail) w = (head :: tail).length) :
    lzWindowBitCode encLit encMatch (head :: tail) w =
      encMatch (findLongestMatch (head :: tail) w) := by
  rw [lzWindowBitCode]
  dsimp only [findLongestMatch]
  have hne : longestMatchLen (head :: tail) w ≠ 0 := by
    rw [hl]
    exact Nat.succ_ne_zero tail.length
  rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne, ite_eq_left_iff.mpr fun hne' ↦ absurd hl hne']

/-- Unfolding of `lzWindowBitCode` on `head :: tail` when a strict prefix of positive length
matches `w`. -/
theorem lzWindowBitCode_of_len_lt [DecidableEq α] (encLit : α → List Bool)
    (encMatch : ℕ × ℕ → List Bool) (head : α) (tail w : List α)
    (hl0 : 0 < longestMatchLen (head :: tail) w)
    (hlt : longestMatchLen (head :: tail) w < (head :: tail).length) :
    lzWindowBitCode encLit encMatch (head :: tail) w =
      encMatch (findLongestMatch (head :: tail) w) ++
        lzWindowBitCode encLit encMatch
          ((head :: tail).drop (longestMatchLen (head :: tail) w)) w := by
  rw [lzWindowBitCode]
  dsimp only [findLongestMatch]
  rw [ite_eq_right_iff.mpr fun h0 ↦ by omega, ite_eq_right_iff.mpr fun heq ↦ by omega]

private theorem lzWindowBitCode_cons_of_len_pos [DecidableEq α] (encLit : α → List Bool)
    (encMatch : ℕ × ℕ → List Bool) (head : α) (tail w : List α)
    (hl0 : 0 < longestMatchLen (head :: tail) w) :
    lzWindowBitCode encLit encMatch (head :: tail) w =
      encMatch (findLongestMatch (head :: tail) w) ++
        lzWindowBitCode encLit encMatch
          ((head :: tail).drop (longestMatchLen (head :: tail) w)) w := by
  have hle := longestMatchLen_le_left (head :: tail) w
  rcases Nat.eq_or_lt_of_le hle with heq | hlt
  · rw [lzWindowBitCode_of_len_eq_length encLit encMatch head tail w heq, heq,
      List.drop_length, lzWindowBitCode_nil, List.append_nil]
  · exact lzWindowBitCode_of_len_lt encLit encMatch head tail w hl0 hlt

private theorem lzWindowBitCode_tagged_ne_nil [DecidableEq α] (encLit : α → List Bool)
    (encMatch : ℕ × ℕ → List Bool) (head : α) (tail w : List α) :
    lzWindowBitCode (fun a ↦ false :: encLit a) (fun p ↦ true :: encMatch p)
      (head :: tail) w ≠ [] := by
  cases hL : longestMatchLen (head :: tail) w with
  | zero =>
    rw [lzWindowBitCode_of_len_eq_zero _ _ head tail w hL]
    simp
  | succ k =>
    rw [lzWindowBitCode_cons_of_len_pos _ _ head tail w (by rw [hL]; exact Nat.succ_pos k)]
    simp

/-- Unique decodability (injectivity) of the 1-bit-tagged LZ77/LZSS sliding-window compressor
when literal tokens have fixed length `L_lit` and match tokens are injective of fixed length
`L_match` on `{(d, l) | 1 ≤ l ∧ l ≤ d ∧ d ≤ w.length}`. -/
theorem lzWindowBitCode_injective [DecidableEq α] (encLit : α → List Bool)
    (encMatch : ℕ × ℕ → List Bool) (w : List α) {L_lit L_match : ℕ}
    (hencLit : Function.Injective encLit)
    (hlenLit : ∀ a : α, (encLit a).length = L_lit)
    (hencMatch : Set.InjOn encMatch {(d, l) | 1 ≤ l ∧ l ≤ d ∧ d ≤ w.length})
    (hlenMatch : ∀ p : ℕ × ℕ, (encMatch p).length = L_match) :
    Function.Injective
      (fun b ↦ lzWindowBitCode (fun a ↦ false :: encLit a) (fun p ↦ true :: encMatch p) b w) := by
  let encL := fun a ↦ false :: encLit a
  let encM := fun p ↦ true :: encMatch p
  suffices hmain : ∀ n : ℕ, ∀ b₁ b₂ : List α, b₁.length ≤ n →
      lzWindowBitCode encL encM b₁ w = lzWindowBitCode encL encM b₂ w → b₁ = b₂ by
    intro b₁ b₂ heq
    exact hmain b₁.length b₁ b₂ le_rfl heq
  intro n
  induction n with
  | zero =>
    intro b₁ b₂ hlen heq
    have hb₁ : b₁ = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hb₁
    cases b₂ with
    | nil => rfl
    | cons h₂ t₂ =>
      exact absurd heq.symm
        (by simpa [encL, encM] using lzWindowBitCode_tagged_ne_nil encLit encMatch h₂ t₂ w)
  | succ n ih =>
    intro b₁ b₂ hlen heq
    cases b₁ with
    | nil =>
      cases b₂ with
      | nil => rfl
      | cons h₂ t₂ =>
        exact absurd heq.symm
          (by simpa [encL, encM] using lzWindowBitCode_tagged_ne_nil encLit encMatch h₂ t₂ w)
    | cons h₁ t₁ =>
      cases b₂ with
      | nil =>
        exact absurd heq
          (by simpa [encL, encM] using lzWindowBitCode_tagged_ne_nil encLit encMatch h₁ t₁ w)
      | cons h₂ t₂ =>
        rcases Nat.eq_zero_or_pos (longestMatchLen (h₁ :: t₁) w) with hl₁ | hl₁ <;>
          rcases Nat.eq_zero_or_pos (longestMatchLen (h₂ :: t₂) w) with hl₂ | hl₂
        · rw [lzWindowBitCode_of_len_eq_zero _ _ h₁ t₁ w hl₁,
            lzWindowBitCode_of_len_eq_zero _ _ h₂ t₂ w hl₂] at heq
          simp only [encL, List.cons_append, List.cons.injEq, true_and] at heq
          obtain ⟨hlit_eq, htail_eq⟩ := List.append_inj heq (by rw [hlenLit, hlenLit])
          have hh : h₁ = h₂ := hencLit hlit_eq
          have ht : t₁ = t₂ := ih t₁ t₂ (by simp at hlen; omega) htail_eq
          rw [hh, ht]
        · rw [lzWindowBitCode_of_len_eq_zero _ _ h₁ t₁ w hl₁,
            lzWindowBitCode_cons_of_len_pos _ _ h₂ t₂ w hl₂] at heq
          simp [encL, encM] at heq
        · rw [lzWindowBitCode_cons_of_len_pos _ _ h₁ t₁ w hl₁,
            lzWindowBitCode_of_len_eq_zero _ _ h₂ t₂ w hl₂] at heq
          simp [encL, encM] at heq
        · rw [lzWindowBitCode_cons_of_len_pos _ _ h₁ t₁ w hl₁,
            lzWindowBitCode_cons_of_len_pos _ _ h₂ t₂ w hl₂] at heq
          simp only [encM, List.cons_append, List.cons.injEq, true_and] at heq
          obtain ⟨hm_eq, hdrop_eq⟩ := List.append_inj heq (by rw [hlenMatch, hlenMatch])
          have hmem₁ : findLongestMatch (h₁ :: t₁) w ∈
              {(d, l) | 1 ≤ l ∧ l ≤ d ∧ d ≤ w.length} :=
            ⟨hl₁, longestMatch_le_dist hl₁, longestMatchDist_le_length _ w⟩
          have hmem₂ : findLongestMatch (h₂ :: t₂) w ∈
              {(d, l) | 1 ≤ l ∧ l ≤ d ∧ d ≤ w.length} :=
            ⟨hl₂, longestMatch_le_dist hl₂, longestMatchDist_le_length _ w⟩
          have hpair : findLongestMatch (h₁ :: t₁) w = findLongestMatch (h₂ :: t₂) w :=
            hencMatch hmem₁ hmem₂ hm_eq
          have hd : longestMatchDist (h₁ :: t₁) w = longestMatchDist (h₂ :: t₂) w :=
            congrArg Prod.fst hpair
          have hl : longestMatchLen (h₁ :: t₁) w = longestMatchLen (h₂ :: t₂) w :=
            congrArg Prod.snd hpair
          have htake : (h₁ :: t₁).take (longestMatchLen (h₁ :: t₁) w) =
              (h₂ :: t₂).take (longestMatchLen (h₁ :: t₁) w) := by
            rw [← longestMatch_slice_eq hl₁, hd, hl, longestMatch_slice_eq hl₂]
          have hdrop_len : ((h₁ :: t₁).drop (longestMatchLen (h₁ :: t₁) w)).length ≤ n := by
            simp only [List.length_drop, List.length_cons] at hlen ⊢
            omega
          have hdrop : (h₁ :: t₁).drop (longestMatchLen (h₁ :: t₁) w) =
              (h₂ :: t₂).drop (longestMatchLen (h₁ :: t₁) w) := by
            apply ih _ _ hdrop_len
            simpa [hl] using hdrop_eq
          rw [← List.take_append_drop (longestMatchLen (h₁ :: t₁) w) (h₁ :: t₁), htake, hdrop,
            List.take_append_drop]

/-- Idealized base-`base` codelength `log_base(len) + log_base(dist) + 1` of an LZSS match token
of length `len` and backward distance `dist`. -/
noncomputable def lzssMatchBits (base : ℝ) (len dist : ℕ) : ℝ :=
  Real.logb base len + Real.logb base dist + 1

/-- Explicit unfolding equation for `lzssMatchBits`. -/
theorem lzssMatchBits_def (base : ℝ) (len dist : ℕ) :
    lzssMatchBits base len dist = Real.logb base len + Real.logb base dist + 1 := by
  rw [lzssMatchBits]

/-- Idealized base-`base` codelength `log_base(cardV) + 1` of an LZSS literal token over an
alphabet of size `cardV`. -/
noncomputable def lzssLiteralBits (base : ℝ) (cardV : ℝ) : ℝ :=
  Real.logb base cardV + 1

/-- Explicit unfolding equation for `lzssLiteralBits`. -/
theorem lzssLiteralBits_def (base : ℝ) (cardV : ℝ) :
    lzssLiteralBits base cardV = Real.logb base cardV + 1 := by
  rw [lzssLiteralBits]

/-- Product-logarithm form of `lzssMatchBits` for positive `len` and `dist`. -/
theorem lzssMatchBits_eq_logb_mul (base : ℝ) {len dist : ℕ}
    (hlen : 0 < len) (hdist : 0 < dist) :
    lzssMatchBits base len dist = Real.logb base ((len : ℝ) * dist) + 1 := by
  rw [lzssMatchBits_def,
    Real.logb_mul (Nat.cast_ne_zero.mpr hlen.ne') (Nat.cast_ne_zero.mpr hdist.ne')]

/-- Recursive idealized base-`base` codelength of encoding lookahead buffer `b` relative to
sliding window `w`. -/
noncomputable def lzWindowCodeLength [DecidableEq α] (cardV base : ℝ) :
    List α → List α → ℝ
  | [], _ => 0
  | head :: tail, w =>
    let (d, l) := findLongestMatch (head :: tail) w
    if l = 0 then
      lzssLiteralBits base cardV + lzWindowCodeLength cardV base tail w
    else
      lzssMatchBits base l d + lzWindowCodeLength cardV base ((head :: tail).drop l) w
termination_by b _ => b.length
decreasing_by
  · simp
  · simp
    omega

/-- Explicit unfolding equation for `lzWindowCodeLength`. -/
theorem lzWindowCodeLength_def [DecidableEq α] (cardV base : ℝ) (b w : List α) :
    lzWindowCodeLength cardV base b w =
      match b with
      | [] => 0
      | head :: tail =>
        let (d, l) := findLongestMatch (head :: tail) w
        if l = 0 then
          lzssLiteralBits base cardV + lzWindowCodeLength cardV base tail w
        else
          lzssMatchBits base l d +
            lzWindowCodeLength cardV base ((head :: tail).drop l) w := by
  cases b with
  | nil => simp [lzWindowCodeLength]
  | cons head tail => rw [lzWindowCodeLength]

@[simp, grind =]
theorem lzWindowCodeLength_nil [DecidableEq α] (cardV base : ℝ) (w : List α) :
    lzWindowCodeLength cardV base [] w = 0 := by
  simp [lzWindowCodeLength]

/-- Unfolding of `lzWindowCodeLength` on `head :: tail` when no positive-length match exists. -/
theorem lzWindowCodeLength_of_len_eq_zero [DecidableEq α] (cardV base : ℝ)
    (head : α) (tail w : List α) (hl : longestMatchLen (head :: tail) w = 0) :
    lzWindowCodeLength cardV base (head :: tail) w =
      lzssLiteralBits base cardV + lzWindowCodeLength cardV base tail w := by
  rw [lzWindowCodeLength]
  dsimp only [findLongestMatch]
  exact ite_eq_left_iff.mpr fun hne ↦ absurd hl hne

/-- Unfolding of `lzWindowCodeLength` on any nonempty buffer `b` with positive match length. -/
theorem lzWindowCodeLength_of_len_pos [DecidableEq α] (cardV base : ℝ)
    {b w : List α} (hb : b ≠ []) (hl : 0 < longestMatchLen b w) :
    lzWindowCodeLength cardV base b w =
      lzssMatchBits base (longestMatchLen b w) (longestMatchDist b w) +
        lzWindowCodeLength cardV base (b.drop (longestMatchLen b w)) w := by
  cases b with
  | nil => exact absurd rfl hb
  | cons head tail =>
    rw [lzWindowCodeLength]
    dsimp only [findLongestMatch]
    exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hl.ne'

/-- Unfolding of `lzWindowCodeLength` on any nonempty buffer `b` matching `w` in full. -/
theorem lzWindowCodeLength_of_len_eq_length [DecidableEq α] (cardV base : ℝ)
    {b w : List α} (hb : b ≠ []) (hl : longestMatchLen b w = b.length) :
    lzWindowCodeLength cardV base b w =
      lzssMatchBits base (longestMatchLen b w) (longestMatchDist b w) := by
  have hpos : 0 < longestMatchLen b w := by
    rw [hl]
    exact List.length_pos_iff.mpr hb
  rw [lzWindowCodeLength_of_len_pos cardV base hb hpos, hl, List.drop_length,
    lzWindowCodeLength_nil, add_zero]

/-- Master marginal codelength decomposition for prepending a symbol `a` to `b` relative to `w`. -/
theorem lzWindowCodeLength_cons_sub [DecidableEq α] (cardV base : ℝ) (a : α) (b w : List α) :
    lzWindowCodeLength cardV base (a :: b) w - lzWindowCodeLength cardV base b w =
      let lam := longestMatchLen (a :: b) w
      let delta := longestMatchDist (a :: b) w
      if lam = 0 then
        lzssLiteralBits base cardV
      else
        lzssMatchBits base lam delta +
          lzWindowCodeLength cardV base (b.drop (lam - 1)) w -
          lzWindowCodeLength cardV base b w := by
  dsimp only
  split_ifs with h0
  · rw [lzWindowCodeLength_of_len_eq_zero cardV base a b w h0]
    ring
  · have hpos : 0 < longestMatchLen (a :: b) w := Nat.pos_of_ne_zero h0
    rw [lzWindowCodeLength_of_len_pos cardV base (List.cons_ne_nil a b) hpos]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
    simp [hk]

/-- Marginal codelength difference when `longestMatchLen (a :: b) w = 0`. -/
theorem lzWindowCodeLength_cons_sub_of_ext_eq_zero [DecidableEq α] (cardV base : ℝ)
    (a : α) (b w : List α) (hlam : longestMatchLen (a :: b) w = 0) :
    lzWindowCodeLength cardV base (a :: b) w - lzWindowCodeLength cardV base b w =
      Real.logb base cardV + 1 := by
  rw [lzWindowCodeLength_cons_sub, ite_eq_left_iff.mpr (fun hne ↦ absurd hlam hne),
    lzssLiteralBits_def]

/-- Marginal codelength difference when `longestMatchLen (a :: b) w = 1`. -/
theorem lzWindowCodeLength_cons_sub_of_ext_eq_one [DecidableEq α] (cardV base : ℝ)
    (a : α) (b w : List α) (hlam : longestMatchLen (a :: b) w = 1) :
    lzWindowCodeLength cardV base (a :: b) w - lzWindowCodeLength cardV base b w =
      Real.logb base (longestMatchDist (a :: b) w) + 1 := by
  rw [lzWindowCodeLength_cons_sub, ite_eq_right_iff.mpr (fun h0 ↦ by omega), hlam]
  simp [lzssMatchBits_def]

/-- Marginal codelength difference when `b ≠ []` and `longestMatchLen b w = 0`. -/
theorem lzWindowCodeLength_cons_sub_of_len_eq_zero [DecidableEq α] (cardV base : ℝ)
    (a : α) {b w : List α} (hb : b ≠ []) (hl : longestMatchLen b w = 0) :
    lzWindowCodeLength cardV base (a :: b) w - lzWindowCodeLength cardV base b w =
      if a ∈ w then Real.logb base (longestMatchDist (a :: b) w) + 1
      else Real.logb base cardV + 1 := by
  have hlam := longestMatchLen_cons_of_eq_zero a hb hl
  split_ifs with ha
  · rw [ite_eq_left_iff.mpr (fun hna ↦ absurd ha hna)] at hlam
    exact lzWindowCodeLength_cons_sub_of_ext_eq_one cardV base a b w hlam
  · rw [ite_eq_right_iff.mpr (fun ha' ↦ absurd ha' ha)] at hlam
    exact lzWindowCodeLength_cons_sub_of_ext_eq_zero cardV base a b w hlam

/-- Marginal codelength difference in the general intermediate case
`2 ≤ longestMatchLen (a :: b) w`. -/
theorem lzWindowCodeLength_cons_sub_general [DecidableEq α] (cardV base : ℝ)
    (a : α) (b w : List α) (hlam : 2 ≤ longestMatchLen (a :: b) w) :
    lzWindowCodeLength cardV base (a :: b) w - lzWindowCodeLength cardV base b w =
      lzssMatchBits base (longestMatchLen (a :: b) w) (longestMatchDist (a :: b) w) +
        lzWindowCodeLength cardV base (b.drop (longestMatchLen (a :: b) w - 1)) w -
        lzWindowCodeLength cardV base b w := by
  rw [lzWindowCodeLength_cons_sub, ite_eq_right_iff.mpr (fun h0 ↦ by omega)]

/-- Marginal codelength difference when `1 ≤ longestMatchLen b w` and prepending `a` extends the
match length by `1` (`longestMatchLen (a :: b) w = longestMatchLen b w + 1`). -/
theorem lzWindowCodeLength_cons_sub_of_ext_eq_succ [DecidableEq α] (cardV base : ℝ)
    (a : α) {b w : List α} (hl : 1 ≤ longestMatchLen b w)
    (hlam : longestMatchLen (a :: b) w = longestMatchLen b w + 1) :
    lzWindowCodeLength cardV base (a :: b) w - lzWindowCodeLength cardV base b w =
      Real.logb base ((longestMatchLen b w + 1 : ℕ) * longestMatchDist (a :: b) w) -
        Real.logb base (longestMatchLen b w * longestMatchDist b w) := by
  have hb : b ≠ [] := by
    have hlen := longestMatchLen_le_left b w
    exact List.length_pos_iff.mp (by omega)
  have hl_pos : 0 < longestMatchLen b w := by omega
  have hd_pos : 0 < longestMatchDist b w := one_le_longestMatchDist_of_pos hl
  have hlam_pos : 1 ≤ longestMatchLen (a :: b) w := by omega
  have hdelta_pos : 0 < longestMatchDist (a :: b) w := one_le_longestMatchDist_of_pos hlam_pos
  rw [lzWindowCodeLength_cons_sub, ite_eq_right_iff.mpr (fun h0 ↦ by omega), hlam,
    Nat.add_sub_cancel, lzWindowCodeLength_of_len_pos cardV base hb hl_pos]
  have hm₁ := lzssMatchBits_eq_logb_mul base (Nat.succ_pos (longestMatchLen b w)) hdelta_pos
  have hm₂ := lzssMatchBits_eq_logb_mul base hl_pos hd_pos
  push_cast at hm₁ hm₂ ⊢
  linarith

/-- Quotient-logarithm form of `lzWindowCodeLength_cons_sub_of_ext_eq_succ` for `1 < base`. -/
theorem lzWindowCodeLength_cons_sub_of_ext_eq_succ_of_one_lt [DecidableEq α] (cardV : ℝ)
    {base : ℝ} (hbase : 1 < base) (a : α) {b w : List α} (hl : 1 ≤ longestMatchLen b w)
    (hlam : longestMatchLen (a :: b) w = longestMatchLen b w + 1) :
    lzWindowCodeLength cardV base (a :: b) w - lzWindowCodeLength cardV base b w =
      Real.logb base
        ((((longestMatchLen b w : ℝ) + 1) * (longestMatchDist (a :: b) w : ℝ)) /
          ((longestMatchLen b w : ℝ) * (longestMatchDist b w : ℝ))) := by
  rw [lzWindowCodeLength_cons_sub_of_ext_eq_succ cardV base a hl hlam]
  have hbase_pos : 0 < base := zero_lt_one.trans hbase
  have hd_pos : (0 : ℝ) < longestMatchDist b w :=
    Nat.cast_pos.mpr (one_le_longestMatchDist_of_pos hl)
  have hlam_pos : 1 ≤ longestMatchLen (a :: b) w := by omega
  have hdelta_pos : (0 : ℝ) < longestMatchDist (a :: b) w :=
    Nat.cast_pos.mpr (one_le_longestMatchDist_of_pos hlam_pos)
  have hnum_pos : (0 : ℝ) < ((longestMatchLen b w + 1 : ℕ) : ℝ) * longestMatchDist (a :: b) w := by
    push_cast
    positivity
  have hden_pos : (0 : ℝ) < (longestMatchLen b w : ℝ) * longestMatchDist b w := by
    positivity
  apply (Real.rpow_right_inj hbase_pos hbase.ne').mp
  rw [Real.rpow_sub hbase_pos, Real.rpow_logb hbase_pos hbase.ne' hnum_pos,
    Real.rpow_logb hbase_pos hbase.ne' hden_pos]
  push_cast at hnum_pos ⊢
  rw [Real.rpow_logb hbase_pos hbase.ne' (div_pos hnum_pos hden_pos)]

end SlidingWindowCoding

/-! ### Concrete ternary witnesses -/

section TernaryWitnesses

/-- Concrete witness over `Fin 3` (`w = [0, 1, 2, 0]`, `b = [0, 1]`, `a = 2`) where `b` has
match length `2` and prepending `a` yields the intermediate match length `2` (strictly below
`2 + 1 = 3`, yet at least `2`). -/
theorem exists_fin_three_intermediate_match_length :
    ∃ (a : Fin 3) (b w : List (Fin 3)),
      longestMatchLen b w = 2 ∧ longestMatchLen (a :: b) w = 2 :=
  ⟨2, [0, 1], [0, 1, 2, 0], by decide, by decide⟩

/-- Concrete witness over `Fin 3` (`w = [0, 1, 2]`, `b = [1, 2]`, `a = 0`) where left-extending
`b` by `a` increments both the longest match length (from `2` to `3`) and the backward match
distance (from `2` to `3`). -/
theorem exists_fin_three_left_extension_dist_succ :
    ∃ (a : Fin 3) (b w : List (Fin 3)),
      longestMatchLen b w = 2 ∧ longestMatchDist b w = 2 ∧
        longestMatchLen (a :: b) w = 3 ∧ longestMatchDist (a :: b) w = 3 :=
  ⟨0, [1, 2], [0, 1, 2], by decide, by decide, by decide, by decide⟩

end TernaryWitnesses

end PaperLib.InformationTheory
