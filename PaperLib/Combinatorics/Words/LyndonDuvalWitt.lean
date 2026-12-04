/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Words.LyndonFactorization
public import PaperLib.Combinatorics.Words.PrimitiveCount

/-!
# Lyndon Words, Standard Factorization, Chen–Fox–Lyndon, Duval Algorithm, and Witt Formula

This module develops Lyndon words via their suffix characterization, standard right factorization,
the Chen–Fox–Lyndon unique factorization theorem, Duval's linear-time factorization algorithm, and
Witt's Möbius necklace counting formula over a linearly ordered alphabet (`List α`,
`[LinearOrder α]`).

## Main definitions

* `PaperLib.Combinatorics.Words.IsLyndonWord`: suffix characterization of Lyndon words
  (`w ≠ [] ∧ ∀ u v ≠ [], w = u ++ v → w < v`).
* `PaperLib.Combinatorics.Words.standardFactorization`: computable splitting of a word of
  length `≥ 2` at its longest proper nonempty Lyndon suffix `(u, v)`.
* `PaperLib.Combinatorics.Words.IsNonincreasingLyndonFactorization`: nonincreasing chain
  factorization into Lyndon words
  (`(∀ l ∈ L, IsLyndonWord l) ∧ L.IsChain (· ≥ ·) ∧ L.flatten = w`).
* `PaperLib.Combinatorics.Words.DuvalInvariant`: pre-Lyndon periodic window invariant for
  Duval's algorithm.
* `PaperLib.Combinatorics.Words.duvalFactorize`: computable linear-time Chen–Fox–Lyndon
  factorization.

## Main results

* `PaperLib.Combinatorics.Words.isLyndonWord_iff_lt_drop`,
  `PaperLib.Combinatorics.Words.isLyndonWord_iff_listIsLyndon`,
  `PaperLib.Combinatorics.Words.isLyndonWord_iff_lt_rotate`,
  `PaperLib.Combinatorics.Words.isLyndonWord_iff_isPrimitive_and_uniqueMinRotation`,
  `PaperLib.Combinatorics.Words.isLyndonWord_append_of_lt`,
  `PaperLib.Combinatorics.Words.instDecidablePredIsLyndonWord`: drop, cyclic-rotation,
  unique-minimum, concatenation-closure, and constructive decidability results for `IsLyndonWord`.
* `PaperLib.Combinatorics.Words.standardFactorization_longest_suffix`,
  `PaperLib.Combinatorics.Words.standardFactorization_eq_iff`,
  `PaperLib.Combinatorics.Words.standardFactorization_isLongestProperLyndonSuffix`,
  `PaperLib.Combinatorics.Words.lyndon_standardFactorization_concat`: standard right
  factorization theorem.
* `PaperLib.Combinatorics.Words.chenFoxLyndon_uniqueNonincreasingFactorization`,
  `PaperLib.Combinatorics.Words.IsNonincreasingLyndonFactorization.eq_lyndonFactorization`:
  Chen–Fox–Lyndon existence and uniqueness bridged to `List.lyndonFactorization`.
* `PaperLib.Combinatorics.Words.duvalInvariant_init`,
  `PaperLib.Combinatorics.Words.duvalInvariant_step_lt`,
  `PaperLib.Combinatorics.Words.duvalInvariant_step_eq`,
  `PaperLib.Combinatorics.Words.duvalInvariant_step_gt`,
  `PaperLib.Combinatorics.Words.duvalInvariant_flush_end`,
  `PaperLib.Combinatorics.Words.duvalFactorize_isNonincreasingLyndonFactorization`,
  `PaperLib.Combinatorics.Words.duvalFactorize_eq_lyndonFactorization`,
  `PaperLib.Combinatorics.Words.duvalFactorize_eq_iff`: invariant preservation and correctness
  of Duval's algorithm.
* `PaperLib.Combinatorics.Words.existsUnique_lyndon_isRotated_of_mem_primitiveWords`,
  `PaperLib.Combinatorics.Words.card_lyndonWords_mul_eq_card_primitiveWords`,
  `PaperLib.Combinatorics.Words.wittNecklaceFormula_lyndonWords_int`,
  `PaperLib.Combinatorics.Words.wittNecklaceFormula_lyndonWords_rat`,
  `PaperLib.Combinatorics.Words.wittNecklaceFormula_aperiodicLyndonCard`,
  `PaperLib.Combinatorics.Words.wittNecklaceFormula_bool_six_eq_nine`: unique Lyndon rotation
  representative, orbit-counting identity, `ℤ`/`ℚ` Witt Möbius formulas, and binary evaluation.

## References

* E. Witt, *Treue Darstellung Liescher Ringe* (1937), Journal für die reine und angewandte
  Mathematik 177, 152-160, Satz 3, doi:10.1515/crll.1937.177.152.
* K.-T. Chen, R. H. Fox, and R. C. Lyndon, *Free differential calculus. IV. The quotient groups of
  the lower central series* (1958), Annals of Mathematics 68(1), 81-95, Section 1,
  doi:10.2307/1970044.
* J.-P. Duval, *Factorizing words over an ordered alphabet* (1983), Journal of Algorithms 4(4),
  363-381, Algorithm and Theorem 2.1, doi:10.1016/0196-6774(83)90017-2.
* M. Lothaire, *Combinatorics on Words* (1997), Cambridge Mathematical Library, Chapter 5, ISBN
  978-0-521-59924-5.

## Tags

Lyndon word, Chen–Fox–Lyndon factorization, standard factorization, Duval algorithm, Witt formula,
aperiodic necklace, combinatorics on words
-/

public section

open scoped ArithmeticFunction.Moebius

namespace PaperLib.Combinatorics.Words

/-! ### 1. Suffix Characterization of Lyndon Words -/

section LyndonWord

variable {α : Type*} [LinearOrder α]

/-- A finite word `w : List α` over a linearly ordered alphabet is a **Lyndon word** if it is
nonempty and strictly lexicographically smaller than every nonempty proper suffix `v` (`w = u ++ v`
with `u ≠ []` and `v ≠ []`). -/
def IsLyndonWord (w : List α) : Prop :=
  w ≠ [] ∧ ∀ u v : List α, u ≠ [] → v ≠ [] → w = u ++ v → w < v

/-- Definitional expansion of `IsLyndonWord`. -/
theorem isLyndonWord_def (w : List α) :
    IsLyndonWord w = (w ≠ [] ∧ ∀ u v : List α, u ≠ [] → v ≠ [] → w = u ++ v → w < v) := by
  rfl

/-- Logical characterization of `IsLyndonWord`. -/
theorem isLyndonWord_iff {w : List α} :
    IsLyndonWord w ↔ w ≠ [] ∧ ∀ u v : List α, u ≠ [] → v ≠ [] → w = u ++ v → w < v := by
  exact Iff.rfl

/-- Every Lyndon word is nonempty. -/
theorem IsLyndonWord.ne_nil {w : List α} (hw : IsLyndonWord w) : w ≠ [] :=
  hw.1

/-- Index-drop characterization of `IsLyndonWord`: `w` is a Lyndon word iff it is nonempty and
`w < w.drop k` for all `0 < k < w.length`. -/
theorem isLyndonWord_iff_lt_drop {w : List α} :
    IsLyndonWord w ↔ w ≠ [] ∧ ∀ k : ℕ, 0 < k → k < w.length → w < w.drop k := by
  rw [isLyndonWord_iff]
  refine and_congr_right fun _ ↦ ⟨fun h k hk0 hk ↦ ?_, fun h u v hu hv huv ↦ ?_⟩
  · have htake : w.take k ≠ [] := fun h0 ↦ by
      have := congrArg List.length h0; simp only [List.length_take, List.length_nil] at this; omega
    have hdrop : w.drop k ≠ [] := fun h0 ↦ by
      have := congrArg List.length h0; simp only [List.length_drop, List.length_nil] at this; omega
    exact h (w.take k) (w.drop k) htake hdrop (List.take_append_drop k w).symm
  · have h0 := List.length_pos_of_ne_nil hu; have hv0 := List.length_pos_of_ne_nil hv
    have hlt : u.length < w.length := by
      have := congrArg List.length huv; simp only [List.length_append] at this; omega
    rw [← show w.drop u.length = v by rw [huv, List.drop_left]]; exact h u.length h0 hlt

/-- Equivalence between the suffix characterization `IsLyndonWord` and `List.IsLyndon`. -/
theorem isLyndonWord_iff_listIsLyndon {w : List α} : IsLyndonWord w ↔ List.IsLyndon w := by
  constructor
  · rintro ⟨hne, hsuf⟩
    refine List.isLyndon_iff_lt_suffix_append.mpr ⟨hne, fun u v hu hv huv ↦ ?_⟩
    have hnot_pref : ¬ w <+: v := fun hp ↦ by
      have := hp.length_le; have := congrArg List.length huv; have := List.length_pos_of_ne_nil hu
      simp only [List.length_append] at *; omega
    simpa only [List.append_nil] using
      List.append_lt_append_of_not_isPrefix (hsuf u v hu hv huv) hnot_pref [] u
  · exact fun hw ↦ ⟨hw.ne_nil, fun u v hu hv huv ↦ hw.lt_suffix hu hv huv⟩

/-- Rotation characterization of `IsLyndonWord`: `w` is a Lyndon word iff `w ≠ []` and
`w < w.rotate k` for all `0 < k < w.length`. -/
theorem isLyndonWord_iff_lt_rotate {w : List α} :
    IsLyndonWord w ↔ w ≠ [] ∧ ∀ k : ℕ, 0 < k → k < w.length → w < w.rotate k :=
  isLyndonWord_iff_listIsLyndon.trans List.isLyndon_iff_lt_rotate

/-- Unique-minimum rotation characterization of `IsLyndonWord`: `w` is a Lyndon word iff it is
primitive and strictly smaller than every cyclic rotation distinct from `w`. -/
theorem isLyndonWord_iff_isPrimitive_and_uniqueMinRotation {w : List α} :
    IsLyndonWord w ↔
      List.IsPrimitive w ∧ ∀ u ∈ (List.range w.length).map w.rotate, u ≠ w → w < u :=
  isLyndonWord_iff_listIsLyndon.trans List.isLyndon_iff_isPrimitive_and_lt_rotation

/-- Every single-letter word `[a]` is a Lyndon word. -/
theorem isLyndonWord_singleton (a : α) : IsLyndonWord [a] :=
  isLyndonWord_iff_listIsLyndon.mpr (List.isLyndon_singleton a)

/-- Concatenation closure of Lyndon words: if `r` and `s` are Lyndon words with `r < s`, then
`r ++ s` is a Lyndon word. -/
theorem isLyndonWord_append_of_lt {r s : List α} (hr : IsLyndonWord r) (hs : IsLyndonWord s)
    (hrs : r < s) : IsLyndonWord (r ++ s) :=
  isLyndonWord_iff_listIsLyndon.mpr
    (List.isLyndon_append_of_lt (isLyndonWord_iff_listIsLyndon.mp hr)
      (isLyndonWord_iff_listIsLyndon.mp hs) hrs)

/-- Every Lyndon word is primitive. -/
theorem IsLyndonWord.isPrimitive {w : List α} (hw : IsLyndonWord w) : List.IsPrimitive w :=
  (isLyndonWord_iff_listIsLyndon.mp hw).isPrimitive

/-- Every Lyndon word is bifix-free. -/
theorem IsLyndonWord.isBifixFree {w : List α} (hw : IsLyndonWord w) : List.IsBifixFree w :=
  (isLyndonWord_iff_listIsLyndon.mp hw).isBifixFree

/-- Every letter in a Lyndon word is at least its initial letter. -/
theorem IsLyndonWord.head_le_of_mem {a : α} {t : List α} (hw : IsLyndonWord (a :: t)) {b : α}
    (hb : b ∈ t) : a ≤ b :=
  (isLyndonWord_iff_listIsLyndon.mp hw).head_le_of_mem hb

/-- Constructive decidability of `IsLyndonWord` over a linearly ordered alphabet. -/
instance instDecidablePredIsLyndonWord : DecidablePred (IsLyndonWord (α := α)) :=
  fun _ ↦ decidable_of_iff _ isLyndonWord_iff_listIsLyndon.symm

end LyndonWord

/-! ### 2. Standard Right Factorization -/

section StandardFactorization

variable {α : Type*} [LinearOrder α]

private def firstLyndonSuffixIdxFuel (fuel : ℕ) (w : List α) (k : ℕ) : ℕ :=
  match fuel with
  | 0 => w.length
  | fuel + 1 =>
    if k < w.length then
      if IsLyndonWord (w.drop k) then k else firstLyndonSuffixIdxFuel fuel w (k + 1)
    else w.length

private lemma le_firstLyndonSuffixIdxFuel (fuel : ℕ) (w : List α) {k : ℕ}
    (hk : k ≤ w.length) : k ≤ firstLyndonSuffixIdxFuel fuel w k := by
  induction fuel generalizing k with
  | zero => exact hk
  | succ fuel ih =>
    dsimp only [firstLyndonSuffixIdxFuel]
    split_ifs <;> [exact le_rfl; exact le_trans (Nat.le_succ k) (ih (by omega)); exact hk]

private lemma firstLyndonSuffixIdxFuel_spec (fuel : ℕ) (w : List α) (k : ℕ)
    (hfuel : w.length - k ≤ fuel)
    (hex : ∃ m, k ≤ m ∧ m < w.length ∧ IsLyndonWord (w.drop m)) :
    firstLyndonSuffixIdxFuel fuel w k < w.length ∧
      IsLyndonWord (w.drop (firstLyndonSuffixIdxFuel fuel w k)) ∧
      ∀ m, k ≤ m → m < firstLyndonSuffixIdxFuel fuel w k → ¬ IsLyndonWord (w.drop m) := by
  induction fuel generalizing k with
  | zero => rcases hex with ⟨m, hkm, hmw, _⟩; omega
  | succ fuel ih =>
    dsimp only [firstLyndonSuffixIdxFuel]
    split_ifs with hk hly
    · exact ⟨hk, hly, fun m hkm hmk ↦ by omega⟩
    · have hex' : ∃ m, k + 1 ≤ m ∧ m < w.length ∧ IsLyndonWord (w.drop m) := by
        rcases hex with ⟨m, hkm, hmw, hml⟩
        by_cases hmk : m = k
        · subst hmk; exact absurd hml hly
        · exact ⟨m, by omega, hmw, hml⟩
      obtain ⟨hlt, hly', hmin⟩ := ih (k + 1) (by omega) hex'
      refine ⟨hlt, hly', fun m hkm hmk hml ↦ ?_⟩
      by_cases hmk' : m = k
      · subst hmk'; exact hly hml
      · exact hmin m (by omega) hmk hml
    · rcases hex with ⟨m, hkm, hmw, _⟩; omega

/-- Computable **standard right factorization** of a finite word `w : List α`, splitting `w` at
its longest proper nonempty Lyndon suffix `(u, v)`. -/
def standardFactorization (w : List α) : List α × List α :=
  let k := firstLyndonSuffixIdxFuel w.length w 1
  (w.take k, w.drop k)

/-- Concatenating the two components of `standardFactorization w` always recovers `w`. -/
@[simp, grind =]
theorem standardFactorization_append_eq (w : List α) :
    (standardFactorization w).1 ++ (standardFactorization w).2 = w :=
  List.take_append_drop (firstLyndonSuffixIdxFuel w.length w 1) w

/-- `standardFactorization [] = ([], [])`. -/
@[simp]
theorem standardFactorization_nil : standardFactorization ([] : List α) = ([], []) := by
  simp [standardFactorization, firstLyndonSuffixIdxFuel]

/-- `standardFactorization [a] = ([a], [])` for any singleton word. -/
@[simp]
theorem standardFactorization_singleton (a : α) : standardFactorization [a] = ([a], []) := by
  simp [standardFactorization, firstLyndonSuffixIdxFuel]

/-- For any word `w` of length `≥ 2`, `standardFactorization w` splits `w` into a nonempty prefix
`u` and the longest proper nonempty Lyndon suffix `v`. -/
theorem standardFactorization_longest_suffix {w : List α} (hlen : 2 ≤ w.length) :
    let (u, v) := standardFactorization w
    u ≠ [] ∧ IsLyndonWord v ∧ u ++ v = w ∧
      ∀ r' s' : List α, r' ≠ [] → IsLyndonWord s' → w = r' ++ s' → s'.length ≤ v.length := by
  have hex : ∃ m, 1 ≤ m ∧ m < w.length ∧ IsLyndonWord (w.drop m) := by
    refine ⟨w.length - 1, by omega, by omega, ?_⟩
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp (by rw [List.length_drop]; omega :
      (w.drop (w.length - 1)).length = 1)
    exact ha ▸ isLyndonWord_singleton a
  obtain ⟨hlt, hly, hmin⟩ := firstLyndonSuffixIdxFuel_spec w.length w 1 (by omega) hex
  have h1le := le_firstLyndonSuffixIdxFuel w.length w (by omega : 1 ≤ w.length)
  dsimp only [standardFactorization]
  refine ⟨fun hu0 ↦ by
    have := congrArg List.length hu0; simp only [List.length_take, List.length_nil] at this; omega,
    hly, List.take_append_drop _ w, fun r' s' hr' hs' hw' ↦ ?_⟩
  have hdrop : w.drop r'.length = s' := by rw [hw', List.drop_left]
  have hlen_r' := List.length_pos_of_ne_nil hr'; have hs0 := List.length_pos_of_ne_nil hs'.ne_nil
  have heq := congrArg List.length hw'; simp only [List.length_append] at heq
  have hle_idx : firstLyndonSuffixIdxFuel w.length w 1 ≤ r'.length := by
    by_contra hlt_idx; exact hmin r'.length hlen_r' (Nat.lt_of_not_ge hlt_idx) (hdrop ▸ hs')
  simp only [List.length_drop]; omega

/-- Characterization equation for `standardFactorization w = (u, v)` when `2 ≤ w.length`. -/
theorem standardFactorization_eq_iff {w u v : List α} (hlen : 2 ≤ w.length) :
    standardFactorization w = (u, v) ↔
      u ≠ [] ∧ IsLyndonWord v ∧ u ++ v = w ∧
        ∀ r' s' : List α, r' ≠ [] → IsLyndonWord s' → w = r' ++ s' → s'.length ≤ v.length := by
  have hspec := standardFactorization_longest_suffix hlen
  constructor
  · intro hp; rwa [hp] at hspec
  · rintro ⟨hu, hv, huv, hmax⟩
    rcases hsf : standardFactorization w with ⟨p₁, p₂⟩
    rw [hsf] at hspec; dsimp only at hspec
    obtain ⟨hu₀, hv₀, huv₀, hmax₀⟩ := hspec
    have hle1 : v.length ≤ p₂.length := hmax₀ u v hu hv huv.symm
    have hle2 : p₂.length ≤ v.length := hmax p₁ p₂ hu₀ hv₀ huv₀.symm
    have hdrop : p₁.length = u.length := by
      have h1 := congrArg List.length huv₀; have h2 := congrArg List.length huv
      simp only [List.length_append] at h1 h2; omega
    have hv_eq : p₂ = v := by
      have h1 : w.drop p₁.length = p₂ := by rw [← huv₀, List.drop_left]
      have h2 : w.drop u.length = v := by rw [← huv, List.drop_left]
      rw [← h1, hdrop, h2]
    have hu_eq : p₁ = u := by
      have h1 : w.take p₁.length = p₁ := by rw [← huv₀, List.take_left]
      have h2 : w.take u.length = u := by rw [← huv, List.take_left]
      rw [← h1, hdrop, h2]
    exact Prod.ext hu_eq hv_eq

/-- Longest-proper-Lyndon-suffix optimality of `standardFactorization` on Lyndon words of length
`≥ 2` (`u < w ∧ w < v`). -/
theorem standardFactorization_isLongestProperLyndonSuffix {w : List α} (hw : IsLyndonWord w)
    (hlen : 2 ≤ w.length) :
    let (u, v) := standardFactorization w
    IsLyndonWord u ∧ IsLyndonWord v ∧ u < w ∧ w < v ∧ u ++ v = w ∧
      ∀ r' s' : List α, r' ≠ [] → IsLyndonWord s' → w = r' ++ s' → s'.length ≤ v.length := by
  obtain ⟨hu_ne, hv_ly, huv, hmax⟩ := standardFactorization_longest_suffix hlen
  have hsplit := List.isLyndon_split_longest_suffix (isLyndonWord_iff_listIsLyndon.mp hw) hu_ne
    (isLyndonWord_iff_listIsLyndon.mp hv_ly) huv.symm
    (fun r' s' hr' hs' hw' ↦ hmax r' s' hr' (isLyndonWord_iff_listIsLyndon.mpr hs') hw')
  exact ⟨isLyndonWord_iff_listIsLyndon.mpr hsplit.1, hv_ly, hsplit.2.1, hsplit.2.2, huv, hmax⟩

/-- **Standard factorization theorem**: if `w` is a Lyndon word of length at least `2` and
`standardFactorization w = (u, v)`, then `u` and `v` are Lyndon words with `u < v` and
`u ++ v = w`. -/
theorem lyndon_standardFactorization_concat {w : List α} (hw : IsLyndonWord w)
    (hlen : 2 ≤ w.length) :
    let (u, v) := standardFactorization w
    IsLyndonWord u ∧ IsLyndonWord v ∧ u < v ∧ u ++ v = w := by
  obtain ⟨hu, hv, huw, hwv, huv, _⟩ := standardFactorization_isLongestProperLyndonSuffix hw hlen
  exact ⟨hu, hv, lt_trans huw hwv, huv⟩

end StandardFactorization

/-! ### 3. Chen–Fox–Lyndon Unique Factorization Theorem -/

section ChenFoxLyndon

variable {α : Type*} [LinearOrder α]

/-- A list `L : List (List α)` is a **nonincreasing Lyndon factorization** of `w : List α` if
every member of `L` satisfies `IsLyndonWord`, `L.IsChain (· ≥ ·)`, and `L.flatten = w`. -/
def IsNonincreasingLyndonFactorization (w : List α) (L : List (List α)) : Prop :=
  (∀ l ∈ L, IsLyndonWord l) ∧ L.IsChain (· ≥ ·) ∧ L.flatten = w

/-- Definitional expansion of `IsNonincreasingLyndonFactorization`. -/
theorem isNonincreasingLyndonFactorization_def (w : List α) (L : List (List α)) :
    IsNonincreasingLyndonFactorization w L =
      ((∀ l ∈ L, IsLyndonWord l) ∧ L.IsChain (· ≥ ·) ∧ L.flatten = w) := by
  rfl

/-- Logical characterization of `IsNonincreasingLyndonFactorization`. -/
theorem isNonincreasingLyndonFactorization_iff {w : List α} {L : List (List α)} :
    IsNonincreasingLyndonFactorization w L ↔
      (∀ l ∈ L, IsLyndonWord l) ∧ L.IsChain (· ≥ ·) ∧ L.flatten = w := by
  exact Iff.rfl

/-- Decidability of `IsNonincreasingLyndonFactorization w L`. -/
instance instDecidableIsNonincreasingLyndonFactorization (w : List α)
    (L : List (List α)) : Decidable (IsNonincreasingLyndonFactorization w L) :=
  decidable_of_iff _ isNonincreasingLyndonFactorization_iff.symm

/-- Bridge between `IsNonincreasingLyndonFactorization` and `List.IsLyndonFactorization`. -/
theorem isNonincreasingLyndonFactorization_iff_listIsLyndonFactorization
    {w : List α} {L : List (List α)} :
    IsNonincreasingLyndonFactorization w L ↔ List.IsLyndonFactorization w L := by
  rw [isNonincreasingLyndonFactorization_iff, List.isLyndonFactorization_iff]
  simp only [isLyndonWord_iff_listIsLyndon]

/-- The empty list `[]` is a nonincreasing Lyndon factorization of `[]`. -/
@[simp]
theorem isNonincreasingLyndonFactorization_nil :
    IsNonincreasingLyndonFactorization ([] : List α) [] :=
  ⟨fun _ h ↦ by simp at h, List.IsChain.nil, rfl⟩

/-- Any Lyndon word `w` has `[w]` as a nonincreasing Lyndon factorization. -/
theorem isNonincreasingLyndonFactorization_of_isLyndonWord {w : List α} (hw : IsLyndonWord w) :
    IsNonincreasingLyndonFactorization w [w] :=
  isNonincreasingLyndonFactorization_iff_listIsLyndonFactorization.mpr
    (List.isLyndonFactorization_of_isLyndon (isLyndonWord_iff_listIsLyndon.mp hw))

/-- **Chen–Fox–Lyndon theorem**: every finite word `w : List α` over a linearly ordered alphabet
admits a unique nonincreasing factorization into Lyndon words. -/
theorem chenFoxLyndon_uniqueNonincreasingFactorization (w : List α) :
    ∃! L : List (List α), IsNonincreasingLyndonFactorization w L := by
  simpa only [isNonincreasingLyndonFactorization_iff_listIsLyndonFactorization] using
    List.existsUnique_isLyndonFactorization w

/-- Any nonincreasing Lyndon factorization of `w` coincides with `List.lyndonFactorization w`. -/
theorem IsNonincreasingLyndonFactorization.eq_lyndonFactorization {w : List α}
    {L : List (List α)} (h : IsNonincreasingLyndonFactorization w L) :
    L = List.lyndonFactorization w :=
  List.lyndonFactorization_eq_iff.mpr
    (isNonincreasingLyndonFactorization_iff_listIsLyndonFactorization.mp h)

end ChenFoxLyndon

/-! ### 4. Duval's Linear-Time Factorization Algorithm and Invariant -/

section DuvalAlgorithm

variable {α : Type*} [LinearOrder α]

private lemma list_lt_of_eq_of_getElem_lt {z v : List α} {d : ℕ}
    (hdz : d < z.length) (hdv : d < v.length)
    (heq : ∀ x (hx : x < d), z[x]'(lt_trans hx hdz) = v[x]'(lt_trans hx hdv))
    (hlt : z[d]'hdz < v[d]'hdv) : z < v := by
  induction z generalizing v d with
  | nil => simp at hdz
  | cons a zs ih =>
    cases v with
    | nil => simp at hdv
    | cons b vs =>
      cases d with
      | zero => exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.rel hlt)
      | succ d' =>
        obtain rfl : a = b := heq 0 (Nat.zero_lt_succ d')
        exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.cons ((List.lt_iff_lex_lt _ _).mp
          (ih (by simpa using hdz) (by simpa using hdv)
            (fun x hx ↦ heq (x + 1) (Nat.succ_lt_succ hx)) hlt)))

private lemma exists_first_diff_lt_of_lt_of_length_lt {a b : List α}
    (hlt : a < b) (hlen : b.length < a.length) :
    ∃ ℓ, ∃ hℓ : ℓ < b.length,
      (∀ x (hx : x < ℓ), a[x]'(lt_trans hx (lt_trans hℓ hlen)) = b[x]'(lt_trans hx hℓ)) ∧
      a[ℓ]'(lt_trans hℓ hlen) < b[ℓ]'hℓ := by
  induction b generalizing a with
  | nil => cases (List.lt_iff_lex_lt a []).mp hlt
  | cons b₀ bs ih =>
    cases a with
    | nil => simp at hlen
    | cons a₀ as =>
      cases (List.lt_iff_lex_lt _ _).mp hlt with
      | rel hab => exact ⟨0, Nat.zero_lt_succ _, fun _ hx ↦ absurd hx (Nat.not_lt_zero _), hab⟩
      | cons has =>
        obtain ⟨ℓ', hℓ'b, heq', hlt'⟩ := ih ((List.lt_iff_lex_lt _ _).mpr has) (by simpa using hlen)
        refine ⟨ℓ' + 1, Nat.succ_lt_succ hℓ'b, ?_, hlt'⟩
        rintro (_ | x') hx
        · rfl
        · exact heq' x' (Nat.lt_of_succ_lt_succ hx)

private lemma lyndon_extend_gt_isLyndonWord {s : List α} {p : ℕ} (c : α)
    (hper : s.HasBoundedPeriod p) (hroot : IsLyndonWord (s.take p))
    (hlt : (s.take p)[s.length % p]'(Nat.lt_of_lt_of_le (Nat.mod_lt _ hper.pos)
      (by rw [List.length_take]; exact le_min le_rfl hper.le_length)) < c) :
    IsLyndonWord (s ++ [c]) := by
  set u := s.take p
  have hu_len : u.length = p := List.length_take_of_le hper.le_length
  have hp_pos : 0 < p := hper.pos
  have hp_le : p ≤ s.length := hper.le_length
  have hu_get : ∀ x (hx : x < s.length), s[x] = u[x % p]'(hu_len.symm ▸ Nat.mod_lt _ hp_pos) :=
    fun x hx ↦ by rw [hper.getElem_eq_mod x hx]; simp only [u, List.getElem_take]
  refine isLyndonWord_iff_lt_drop.mpr ⟨by simp, fun t ht0 ht ↦ ?_⟩
  simp only [List.length_append, List.length_singleton] at ht
  set z := s ++ [c]; set v := z.drop t
  have hz_len : z.length = s.length + 1 := by simp [z]
  have hv_len : v.length = s.length + 1 - t := by simp [v, hz_len]
  have hz_get : ∀ x (hx : x < s.length), z[x]'(by omega) = s[x] :=
    fun x hx ↦ List.getElem_append_left hx
  have hv_get : ∀ x (hx : x < s.length - t), v[x]'(by omega) = s[t + x]'(by omega) := fun x hx ↦ by
    rw [List.getElem_drop]; exact List.getElem_append_left (by omega)
  have hv_last : v[s.length - t]'(by omega) = c := by
    simp only [v, List.getElem_drop, z]; simp [show t + (s.length - t) = s.length by omega]
  -- Step 1: Singleton final suffix `t = s.length`.
  by_cases hts : t = s.length
  · subst hts
    have hs_pos : 0 < s.length := lt_of_lt_of_le hp_pos hp_le
    have hz0 : z[0]'(by omega) = u[0]'(by rw [hu_len]; exact hp_pos) := by
      rw [hz_get 0 hs_pos, hu_get 0 hs_pos]; simp [Nat.zero_mod]
    have hu0_le : u[0]'(by rw [hu_len]; exact hp_pos) ≤
        u[s.length % p]'(by rw [hu_len]; exact Nat.mod_lt _ hp_pos) := by
      obtain ⟨a, t', hat⟩ := List.exists_cons_of_ne_nil hroot.ne_nil
      have hmem : u[s.length % p]'(by rw [hu_len]; exact Nat.mod_lt _ hp_pos) ∈ a :: t' :=
        hat ▸ List.getElem_mem _
      rw [show u[0]'(by rw [hu_len]; exact hp_pos) = a by simp [hat]]
      rcases List.mem_cons.mp hmem with heq | hmem_t
      · simp [heq]
      · exact (hat ▸ hroot).head_le_of_mem hmem_t
    have hlt0 : z[0]'(by omega) < v[0]'(by omega) := by
      rw [hz0, show v[0]'(by omega) = c by simpa only [Nat.sub_self] using hv_last]
      exact lt_of_le_of_lt hu0_le hlt
    exact list_lt_of_eq_of_getElem_lt (by omega) (by omega)
      (fun _ hx ↦ absurd hx (Nat.not_lt_zero _)) hlt0
  · have ht_lt : t < s.length := by omega
    by_cases hdvd : p ∣ t
    -- Step 2: Shift `t` is a multiple of the period `p`; mismatch occurs at `s.length - t`.
    · have hmod_t : ∀ x (hx : x < s.length - t), (t + x) % p = x % p := fun x _ ↦ by
        rcases hdvd with ⟨q, rfl⟩; rw [Nat.add_comm, Nat.add_mul_mod_self_left]
      have hmod_end : (s.length - t) % p = s.length % p := by
        rcases hdvd with ⟨q, _⟩
        conv_rhs => rw [show s.length = (s.length - t) + p * q by omega, Nat.add_mul_mod_self_left]
      refine list_lt_of_eq_of_getElem_lt (d := s.length - t) (by omega) (by omega)
        (fun x hx ↦ ?_) ?_
      · rw [hz_get x (by omega), hv_get x hx, hu_get x (by omega), hu_get (t + x) (by omega)]
        simp only [hmod_t x hx]
      · rw [hz_get (s.length - t) (by omega), hv_last, hu_get (s.length - t) (by omega)]
        simpa only [hmod_end] using hlt
    -- Step 3: Shift `t` is not a multiple of `p`; compare via Lyndonness of `u` at `m = t % p`.
    · set m := t % p
      have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ hdvd (Nat.dvd_of_mod_eq_zero h0)
      have hu_lt_drop : u < u.drop m :=
        (isLyndonWord_iff_lt_drop.mp hroot).2 m hm0 (by rw [hu_len]; exact Nat.mod_lt t hp_pos)
      obtain ⟨ℓ, hℓ_len, hℓ_eq, hℓ_lt⟩ :=
        exists_first_diff_lt_of_lt_of_length_lt hu_lt_drop (by rw [List.length_drop]; omega)
      rw [List.length_drop, hu_len] at hℓ_len
      have hagree : ∀ x (hxz : x < z.length) (hxv : x < v.length), x < p - m →
          x < s.length - t → x < ℓ → z[x]'hxz = v[x]'hxv := fun x _ _ hxp hxst hxℓ ↦ by
        have htx_mod : (t + x) % p = m + x := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : x < p)]
          exact Nat.mod_eq_of_lt (by omega : m + x < p)
        rw [hz_get x (by omega), hv_get x hxst, hu_get x (by omega), hu_get (t + x) (by omega)]
        simp only [Nat.mod_eq_of_lt (by omega : x < p), htx_mod]
        simpa [List.getElem_drop] using hℓ_eq x hxℓ
      by_cases hℓ_lt_st : ℓ < s.length - t
      · refine list_lt_of_eq_of_getElem_lt (d := ℓ) (by omega) (by omega)
          (fun x hx ↦ hagree x _ _ (by omega) (by omega) hx) ?_
        have htℓ_mod : (t + ℓ) % p = m + ℓ := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : ℓ < p)]
          exact Nat.mod_eq_of_lt (by omega : m + ℓ < p)
        rw [hz_get ℓ (by omega), hv_get ℓ hℓ_lt_st, hu_get ℓ (by omega), hu_get (t + ℓ) (by omega)]
        simp only [Nat.mod_eq_of_lt (by omega : ℓ < p), htℓ_mod]
        simpa [List.getElem_drop] using hℓ_lt
      · set d := s.length - t
        have hr_eq : s.length % p = m + d := by
          rw [show s.length = t + d by omega, Nat.add_mod, Nat.mod_eq_of_lt (by omega : d < p)]
          exact Nat.mod_eq_of_lt (by omega : m + d < p)
        refine list_lt_of_eq_of_getElem_lt (d := d) (by omega) (by omega)
          (fun x hx ↦ hagree x _ _ (by omega) hx (by omega)) ?_
        rw [hz_get d (by omega), hv_last, hu_get d (by omega)]
        simp only [Nat.mod_eq_of_lt (by omega : d < p)]
        have hud_le : u[d]'(by omega) ≤ u[s.length % p]'(by omega) := by
          rcases lt_or_eq_of_le (by omega : d ≤ ℓ) with hd_lt | hdeq
          · have hdrop_d := hℓ_eq d hd_lt; simp only [List.getElem_drop] at hdrop_d
            simp only [hr_eq, hdrop_d, le_rfl]
          · subst hdeq; simp only [hr_eq]; exact le_of_lt (by simpa [List.getElem_drop] using hℓ_lt)
        exact lt_of_le_of_lt hud_le hlt

private lemma take_mul_eq_flatten_replicate {s : List α} {p m : ℕ}
    (hper : s.HasBoundedPeriod p) (hm1 : 1 ≤ m) (hmp : m * p ≤ s.length) :
    s.take (m * p) = (List.replicate m (s.take p)).flatten := by
  induction m with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n' =>
      have hadd : (n' + 2) * p = (n' + 1) * p + p := by ring
      have hle1 : (n' + 1) * p ≤ s.length := by nlinarith [hper.pos]
      have hp_le : p ≤ s.length - (n' + 1) * p := by rw [hadd] at hmp; omega
      rw [hadd, List.take_add, ih (by omega) hle1]
      conv_rhs => rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
      congr 1
      apply List.ext_getElem
      · have hp_s : p ≤ s.length := le_trans hp_le (Nat.sub_le _ _)
        rw [List.length_take, List.length_drop, List.length_take]; omega
      · intro x hx1 _
        rw [List.length_take, List.length_drop] at hx1
        have hx_p : x < p := by omega
        rw [List.getElem_take, List.getElem_drop, List.getElem_take]
        have hmod : ((n' + 1) * p + x) % p = x := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx_p]
        rw [hper.getElem_eq_mod ((n' + 1) * p + x) (by omega), hper.getElem_eq_mod x (by omega)]
        simp only [hmod, Nat.mod_eq_of_lt hx_p]

/-- **Duval loop invariant**: for `w : List α`, `(acc, k, i, j)` satisfies
`DuvalInvariant w acc k i j` if `k ≤ i < j ≤ w.length`, `acc` is a nonincreasing Lyndon
factorization of `w.take k`, `[k, j)` is pre-Lyndon with period `p = j - i` and Lyndon root
`u = (w.drop k).take p`, and every prefix of `w.drop k` is at most `acc.getLast` whenever
`acc ≠ []` (in particular `acc = [] ∨ u ≤ acc.getLast`). -/
def DuvalInvariant (w : List α) (acc : List (List α)) (k i j : ℕ) : Prop :=
  k ≤ i ∧ i < j ∧ j ≤ w.length ∧
    IsNonincreasingLyndonFactorization (w.take k) acc ∧
    (∀ t, t + (j - i) < j - k → w[k + t]? = w[k + (t + (j - i))]?) ∧
    IsLyndonWord ((w.drop k).take (j - i)) ∧
    ∀ (hne : acc ≠ []) (pref : List α), pref <+: w.drop k → pref ≤ acc.getLast hne

/-- Definitional expansion of `DuvalInvariant`. -/
theorem duvalInvariant_def (w : List α) (acc : List (List α)) (k i j : ℕ) :
    DuvalInvariant w acc k i j =
      (k ≤ i ∧ i < j ∧ j ≤ w.length ∧
        IsNonincreasingLyndonFactorization (w.take k) acc ∧
        (∀ t, t + (j - i) < j - k → w[k + t]? = w[k + (t + (j - i))]?) ∧
        IsLyndonWord ((w.drop k).take (j - i)) ∧
        ∀ (hne : acc ≠ []) (pref : List α), pref <+: w.drop k → pref ≤ acc.getLast hne) := by
  rfl

/-- Logical characterization of `DuvalInvariant`. -/
theorem duvalInvariant_iff {w : List α} {acc : List (List α)} {k i j : ℕ} :
    DuvalInvariant w acc k i j ↔
      k ≤ i ∧ i < j ∧ j ≤ w.length ∧
        IsNonincreasingLyndonFactorization (w.take k) acc ∧
        (∀ t, t + (j - i) < j - k → w[k + t]? = w[k + (t + (j - i))]?) ∧
        IsLyndonWord ((w.drop k).take (j - i)) ∧
        ∀ (hne : acc ≠ []) (pref : List α), pref <+: w.drop k → pref ≤ acc.getLast hne := by
  exact Iff.rfl

/-- Index bound `k ≤ i` extracted from `DuvalInvariant`. -/
theorem DuvalInvariant.k_le_i {w : List α} {acc : List (List α)} {k i j : ℕ}
    (h : DuvalInvariant w acc k i j) : k ≤ i := h.1

/-- Index bound `i < j` extracted from `DuvalInvariant`. -/
theorem DuvalInvariant.i_lt_j {w : List α} {acc : List (List α)} {k i j : ℕ}
    (h : DuvalInvariant w acc k i j) : i < j := h.2.1

/-- Index bound `j ≤ w.length` extracted from `DuvalInvariant`. -/
theorem DuvalInvariant.j_le_length {w : List α} {acc : List (List α)} {k i j : ℕ}
    (h : DuvalInvariant w acc k i j) : j ≤ w.length := h.2.2.1

/-- The Lyndon root `u = (w.drop k).take (j - i)` satisfies `acc = [] ∨ u ≤ acc.getLast`. -/
theorem DuvalInvariant.root_le_getLast {w : List α} {acc : List (List α)} {k i j : ℕ}
    (h : DuvalInvariant w acc k i j) :
    acc = [] ∨ ∃ hne : acc ≠ [], (w.drop k).take (j - i) ≤ acc.getLast hne := by
  by_cases hne : acc = []
  · exact Or.inl hne
  · exact Or.inr ⟨hne, h.2.2.2.2.2.2 hne _ (List.take_prefix (j - i) (w.drop k))⟩

private lemma hasBoundedPeriod_of_duvalInvariant {w : List α} {acc : List (List α)} {k i j : ℕ}
    (h : DuvalInvariant w acc k i j) :
    ((w.drop k).take (j - k)).HasBoundedPeriod (j - i) := by
  rcases h with ⟨hki, hij, hjw, _, hper, _, _⟩
  refine List.hasBoundedPeriod_iff_getElem.mpr ⟨by omega, ?_, fun t ht ↦ ?_⟩
  · rw [List.length_take, List.length_drop]; omega
  · rw [List.length_take, List.length_drop] at ht
    rw [List.getElem_take, List.getElem_take, List.getElem_drop, List.getElem_drop]
    have h1 := hper t (by omega)
    rwa [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
      Option.some.injEq] at h1

private lemma duvalInvariant_restart {w : List α} {acc' : List (List α)} {k' : ℕ}
    (hk' : k' < w.length) (hfac : IsNonincreasingLyndonFactorization (w.take k') acc')
    (hle : ∀ (hne : acc' ≠ []) (pref : List α), pref <+: w.drop k' → pref ≤ acc'.getLast hne) :
    DuvalInvariant w acc' k' k' (k' + 1) := by
  have hsub1 : k' + 1 - k' = 1 := Nat.add_sub_cancel_left k' 1
  refine ⟨le_rfl, Nat.lt_succ_self k', hk', hfac, fun t ht ↦ by omega, ?_, hle⟩
  rw [hsub1]
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp
    (by rw [List.length_take, List.length_drop]; omega : ((w.drop k').take 1).length = 1)
  simpa [ha] using isLyndonWord_singleton a

/-- Initial Duval invariant at `(acc = [], k = 0, i = 0, j = 1)` for any nonempty word `w`. -/
theorem duvalInvariant_init {w : List α} (hw : 0 < w.length) :
    DuvalInvariant w [] 0 0 1 :=
  duvalInvariant_restart hw (by simp)
    fun hne ↦ absurd rfl hne

/-- Branch 1 invariant preservation (`w[i] < w[j]`): resetting `i := k` and advancing `j := j + 1`
absorbs the current pre-Lyndon window `[k, j)` plus `w[j]` into a single Lyndon root. -/
theorem duvalInvariant_step_lt {w : List α} {acc : List (List α)} {k i j : ℕ}
    (h : DuvalInvariant w acc k i j) (hj : j < w.length)
    (hlt : w[i]'(lt_trans h.i_lt_j hj) < w[j]'hj) :
    DuvalInvariant w acc k k (j + 1) := by
  have hper := hasBoundedPeriod_of_duvalInvariant h
  rcases h with ⟨hki, hij, hjw, hacc, _, hroot, hle⟩
  set s := (w.drop k).take (j - k)
  have hs_len : s.length = j - k := by simp [s, List.length_take]; omega
  have hp_pos : 0 < j - i := by omega
  have htake_u : s.take (j - i) = (w.drop k).take (j - i) := by
    simp [s, List.take_take, Nat.min_eq_left (by omega : j - i ≤ j - k)]
  have hu_len : (s.take (j - i)).length = j - i := by rw [List.length_take, hs_len]; omega
  have hs_ext : (w.drop k).take (j + 1 - k) = s ++ [w[j]'hj] := by
    rw [show j + 1 - k = (j - k) + 1 by omega,
      List.take_succ_eq_append_getElem (by rw [List.length_drop]; omega)]
    simp [s, Nat.add_sub_of_le (by omega : k ≤ j)]
  have himod : s.length % (j - i) = (i - k) % (j - i) := by
    rw [show s.length = (i - k) + (j - i) by omega, Nat.add_mod_right]
  have hwi_eq : w[i]'(lt_trans hij hj) =
      (s.take (j - i))[s.length % (j - i)]'(by rw [hu_len]; exact Nat.mod_lt _ hp_pos) := by
    have hsik : s[i - k]'(by omega) = w[i]'(lt_trans hij hj) := by
      simp [s, List.getElem_take, List.getElem_drop, Nat.add_sub_of_le hki]
    rw [← hsik, hper.getElem_eq_mod (i - k) (by omega)]; simp only [List.getElem_take, himod]
  have hly_new : IsLyndonWord ((w.drop k).take (j + 1 - k)) := by
    rw [hs_ext]; exact lyndon_extend_gt_isLyndonWord (w[j]'hj) hper (htake_u ▸ hroot) (hwi_eq ▸ hlt)
  refine ⟨le_rfl, by omega, hj, hacc, fun _ ht ↦ by omega, ?_, hle⟩
  simpa only [Nat.add_sub_cancel_right] using hly_new

/-- Branch 2 invariant preservation (`w[i] = w[j]`): advancing `i := i + 1` and `j := j + 1`
preserves the period `p = j - i` and Lyndon root `u`. -/
theorem duvalInvariant_step_eq {w : List α} {acc : List (List α)} {k i j : ℕ}
    (h : DuvalInvariant w acc k i j) (hj : j < w.length)
    (heq : w[i]'(lt_trans h.i_lt_j hj) = w[j]'hj) :
    DuvalInvariant w acc k (i + 1) (j + 1) := by
  rcases h with ⟨hki, hij, hjw, hacc, hper, hroot, hle⟩
  have hp_eq : j + 1 - (i + 1) = j - i := by omega
  refine ⟨by omega, by omega, hj, hacc, fun t ht ↦ ?_, hp_eq ▸ hroot, hle⟩
  rw [hp_eq] at ht ⊢
  by_cases hlast : t + (j - i) = j - k
  · rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), Option.some.injEq]
    simp only [show k + t = i by omega, show k + (t + (j - i)) = j by omega, heq]
  · exact hper t (by omega)

private lemma duvalInvariant_flush_aux {w : List α} {acc : List (List α)} {k i j : ℕ}
    (h : DuvalInvariant w acc k i j) :
    let p := j - i; let m := (i - k) / p + 1; let u := (w.drop k).take p; let k' := k + m * p
    k < k' ∧ k' ≤ j ∧ IsNonincreasingLyndonFactorization (w.take k') (acc ++ List.replicate m u) ∧
      (∀ t, t < j - k' → w[k' + t]? = u[t]?) := by
  have hper := hasBoundedPeriod_of_duvalInvariant h
  rcases h with ⟨hki, hij, hjw, hacc, _, hroot, hle⟩
  set p := j - i; set m := (i - k) / p + 1; set u := (w.drop k).take p; set k' := k + m * p
  change k < k' ∧ k' ≤ j ∧
    IsNonincreasingLyndonFactorization (w.take k') (acc ++ List.replicate m u) ∧
    (∀ t, t < j - k' → w[k' + t]? = u[t]?)
  -- Step 1: Bound `m * p` between `i - k` and `j - k` and flatten `(w.drop k).take (m * p)`.
  have hp_pos : 0 < p := by omega
  have hm_pos : 1 ≤ m := Nat.succ_pos _
  have hdiv : ((i - k) / p) * p + (i - k) % p = i - k := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have hmod := Nat.mod_lt (i - k) hp_pos
  have hmp_gt : i - k < m * p := by dsimp only [m]; rw [Nat.add_mul, Nat.one_mul]; linarith
  have hmp_le : m * p ≤ j - k := by dsimp only [m]; rw [Nat.add_mul, Nat.one_mul]; omega
  have hs_len : ((w.drop k).take (j - k)).length = j - k := by
    rw [List.length_take, List.length_drop]; omega
  have hflat_m : (w.drop k).take (m * p) = (List.replicate m u).flatten := by
    have h1 := take_mul_eq_flatten_replicate hper hm_pos (by rw [hs_len]; exact hmp_le)
    rwa [show ((w.drop k).take (j - k)).take p = u by
      simp only [u, List.take_take, Nat.min_eq_left (by omega : p ≤ j - k)],
      List.take_take, Nat.min_eq_left hmp_le] at h1
  -- Step 2: Verify `acc ++ replicate m u` is a nonincreasing Lyndon factorization of `w.take k'`.
  have hfac : IsNonincreasingLyndonFactorization (w.take k') (acc ++ List.replicate m u) := by
    rw [isNonincreasingLyndonFactorization_iff]
    refine ⟨fun l hl ↦ ?_, ?_, ?_⟩
    · rcases List.mem_append.mp hl with hl | hl
      · exact hacc.1 l hl
      · exact (List.eq_of_mem_replicate hl) ▸ hroot
    · rw [List.isChain_append]
      refine ⟨hacc.2.1, List.isChain_replicate_of_rel m le_rfl, fun a ha b hb ↦ ?_⟩
      have ha_ne : acc ≠ [] := by rintro rfl; simp at ha
      rw [List.getLast?_eq_getLast_of_ne_nil ha_ne, Option.mem_some_iff] at ha; subst ha
      rw [List.eq_of_mem_replicate (List.mem_of_mem_head? hb)]
      exact hle ha_ne u (List.take_prefix p (w.drop k))
    · rw [List.flatten_append, hacc.2.2, ← hflat_m]
      change w.take k ++ (w.drop k).take (m * p) = w.take (k + m * p); rw [← List.take_add]
  -- Step 3: Identify remaining window entries `w[k' + t]?` with `u[t]?` for `t < j - k'`.
  refine ⟨by dsimp only [k']; exact Nat.lt_add_of_pos_right (Nat.mul_pos hm_pos hp_pos),
    by dsimp only [k']; omega, hfac, fun t ht ↦ ?_⟩
  have hkt_w : k' + t < w.length := by omega
  have ht_u : t < u.length := by rw [List.length_take, List.length_drop]; omega
  rw [List.getElem?_eq_getElem hkt_w, List.getElem?_eq_getElem ht_u, Option.some.injEq]
  have ht_lt_s : m * p + t < ((w.drop k).take (j - k)).length := by rw [hs_len]; omega
  have ht_mod : (m * p + t) % p = t := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : t < p)]
  have hper_eq := hper.getElem_eq_mod (m * p + t) ht_lt_s
  have ht_s : ((w.drop k).take (j - k))[m * p + t]'ht_lt_s = w[k' + t]'hkt_w := by
    simp [List.getElem_take, List.getElem_drop, k', Nat.add_assoc]
  have hr_s : ((w.drop k).take (j - k))[(m * p + t) % p]'(Nat.lt_of_lt_of_le (Nat.mod_lt _ hp_pos)
      hper.le_length) = u[t]'ht_u := by simp only [ht_mod, u, List.getElem_take, List.getElem_drop]
  rw [← ht_s, hper_eq, ← hr_s]

omit [LinearOrder α] in
private lemma getLast_append_replicate (acc : List (List α)) {m : ℕ} (hm : 1 ≤ m) (u : List α)
    (hne : acc ++ List.replicate m u ≠ []) : (acc ++ List.replicate m u).getLast hne = u := by
  have hrep_ne : List.replicate m u ≠ [] := by simp [Nat.ne_of_gt hm]
  exact (List.getLast_append_of_ne_nil hne hrep_ne).trans (List.getLast_replicate hrep_ne)

private lemma le_of_isPrefix {a b : List α} (h : a <+: b) : a ≤ b := by
  rcases h with ⟨_ | ⟨x, xs⟩, rfl⟩
  · simp
  · exact le_of_lt ((List.lt_iff_lex_lt _ _).mpr (by
      simpa using List.Lex.append_left (· < ·) (List.Lex.nil : List.Lex (· < ·) [] (x :: xs)) a))

/-- Branch 3 invariant preservation (`w[j] < w[i]`): emitting `m = (i - k) / p + 1` copies of the
Lyndon root `u` advances `k' = k + m * p ≤ j < w.length` and preserves `DuvalInvariant`. -/
theorem duvalInvariant_step_gt {w : List α} {acc : List (List α)} {k i j : ℕ}
    (h : DuvalInvariant w acc k i j) (hj : j < w.length)
    (hgt : w[j]'hj < w[i]'(lt_trans h.i_lt_j hj)) :
    let p := j - i; let m := (i - k) / p + 1; let u := (w.drop k).take p
    DuvalInvariant w (acc ++ List.replicate m u) (k + m * p) (k + m * p) (k + m * p + 1) := by
  have hper := hasBoundedPeriod_of_duvalInvariant h
  obtain ⟨_, hk'_le_j, hfac, hmatch⟩ := duvalInvariant_flush_aux h
  rcases h with ⟨hki, hij, hjw, _, _, _, _⟩
  set p := j - i; set m := (i - k) / p + 1; set u := (w.drop k).take p; set k' := k + m * p
  have hp_pos : 0 < p := by omega
  have hu_len : u.length = p := by rw [List.length_take, List.length_drop]; omega
  set r := j - k'
  -- Step 1: Express the remainder `r = j - k' < p` and match `w[k' + t]` with `u[t]` for `t < r`.
  have hr_lt_p : r < p := by
    have hdiv : ((i - k) / p) * p + (i - k) % p = i - k := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    have := Nat.mod_lt (i - k) hp_pos; dsimp only [r, k', m]; rw [Nat.add_mul, Nat.one_mul]; omega
  have hmatch_el : ∀ t (ht : t < r), w[k' + t]'(by omega) = u[t]'(by rw [hu_len]; omega) :=
    fun t ht ↦ by
    have hm := hmatch t ht
    rwa [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by rw [hu_len]; omega),
      Option.some.injEq] at hm
  -- Step 2: Establish the mismatch `(w.drop k')[r] = w[j] < w[i] = u[r]`.
  have hwi_eq_ur : w[i]'(lt_trans hij hj) = u[r]'(by omega) := by
    have hs_len : ((w.drop k).take (j - k)).length = j - k := by
      rw [List.length_take, List.length_drop]; omega
    have hi_lt_s : i - k < ((w.drop k).take (j - k)).length := by omega
    have hmod_i : (i - k) % p = r := by
      have hmp_eq : m * p = (m - 1) * p + p := by
        dsimp only [m]; rw [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]
      rw [show i - k = (m - 1) * p + r by dsimp only [r, k'] at *; omega,
        Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr_lt_p]
    have hsi : ((w.drop k).take (j - k))[i - k]'hi_lt_s = w[i]'(lt_trans hij hj) := by
      simp [List.getElem_take, List.getElem_drop, Nat.add_sub_of_le hki]
    rw [← hsi, hper.getElem_eq_mod (i - k) hi_lt_s]
    simp only [u, List.getElem_take, List.getElem_drop, hmod_i]
  have hdrop_r_lt : (w.drop k')[r]'(by rw [List.length_drop]; omega) < u[r]'(by omega) := by
    rw [List.getElem_drop,
      show w[k' + r]'(by omega) = w[j]'hj by simp only [show k' + r = j by omega]]
    exact lt_of_lt_of_eq hgt hwi_eq_ur
  -- Step 3: Restart at `(k', k', k' + 1)` and prove every prefix of `w.drop k'` is `≤ u`.
  refine duvalInvariant_restart (lt_of_le_of_lt hk'_le_j hj) hfac fun hne pref hpref ↦ ?_
  rw [getLast_append_replicate acc (Nat.succ_pos _) u hne]
  rcases hpref with ⟨suf, hsuf⟩; change pref ++ suf = w.drop k' at hsuf
  have hpref_get : ∀ x (hx : x < pref.length),
      pref[x]'hx = (w.drop k')[x]'(by rw [← hsuf, List.length_append]; omega) := fun x hx ↦ by
    have hx' : x < (pref ++ suf).length := by rw [List.length_append]; omega
    rw [← List.getElem_append_left (bs := suf) hx (h' := hx')]; simp only [hsuf]
  by_cases hplen : pref.length ≤ r
  · have hpref_eq : pref = u.take pref.length := by
      apply List.ext_getElem (by rw [List.length_take, min_eq_left (by omega)]) fun t ht1 _ ↦ by
        rw [hpref_get t ht1, List.getElem_drop, List.getElem_take, hmatch_el t (by omega)]
    exact hpref_eq ▸ le_of_isPrefix (List.take_prefix _ u)
  · have hr_lt_pref : r < pref.length := Nat.lt_of_not_ge hplen
    refine le_of_lt (list_lt_of_eq_of_getElem_lt hr_lt_pref (by omega) (fun x hx ↦ ?_) ?_)
    · rw [hpref_get x (lt_trans hx hr_lt_pref), List.getElem_drop, hmatch_el x hx]
    · rw [hpref_get r hr_lt_pref]; exact hdrop_r_lt

/-- End-of-word flush preservation (`j = w.length`): if `k' = k + m * p < w.length`, the restarted
window `(acc', k', k', k' + 1)` preserves `DuvalInvariant`; if `k' = w.length`, `acc'` is a
complete nonincreasing Lyndon factorization of `w`. -/
theorem duvalInvariant_flush_end {w : List α} {acc : List (List α)} {k i : ℕ}
    (h : DuvalInvariant w acc k i w.length) :
    let p := w.length - i; let m := (i - k) / p + 1; let u := (w.drop k).take p
    let acc' := acc ++ List.replicate m u; let k' := k + m * p
    if k' < w.length then DuvalInvariant w acc' k' k' (k' + 1)
    else IsNonincreasingLyndonFactorization w acc' := by
  obtain ⟨_, hk'_le_w, hfac, hmatch⟩ := duvalInvariant_flush_aux h
  rcases h with ⟨hki, hij, hjw, _, _, _, _⟩
  set p := w.length - i; set m := (i - k) / p + 1; set u := (w.drop k).take p
  set acc' := acc ++ List.replicate m u; set k' := k + m * p; dsimp only
  split_ifs with hk'
  · refine duvalInvariant_restart hk' hfac fun hne pref hpref ↦ ?_
    rw [getLast_append_replicate acc (Nat.succ_pos _) u hne]
    have hdrop_eq : w.drop k' = u.take (w.length - k') := by
      have hu_len : u.length = p := by rw [List.length_take, List.length_drop]; omega
      have hdiv : ((i - k) / p) * p + (i - k) % p = i - k := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
      have := Nat.mod_lt (i - k) (by omega : 0 < p)
      have hm_eq : m * p = ((i - k) / p) * p + p := by dsimp only [m]; rw [Nat.add_mul, Nat.one_mul]
      apply List.ext_getElem (by rw [List.length_drop, List.length_take, hu_len,
        min_eq_left (by dsimp only [k']; omega)])
      intro t ht1 _; rw [List.length_drop] at ht1; have hm := hmatch t ht1
      rw [List.getElem?_eq_getElem (by dsimp only [k'] at *; omega),
        List.getElem?_eq_getElem (by rw [hu_len]; omega), Option.some.injEq] at hm
      rw [List.getElem_drop, List.getElem_take, hm]
    exact le_of_isPrefix (hpref.trans (hdrop_eq ▸ List.take_prefix _ u))
  · rw [show k' = w.length by dsimp only [k', m] at hk' hk'_le_w ⊢; omega, List.take_length] at hfac
    exact hfac

private def duvalLoopFuel (fuel : ℕ) (w : List α) (acc : List (List α)) (k i j : ℕ) :
    List (List α) :=
  match fuel with
  | 0 => acc
  | fuel + 1 =>
    if hkj : k ≤ i ∧ i < j ∧ j ≤ w.length then
      if hj : j < w.length then
        if w[i] < w[j] then duvalLoopFuel fuel w acc k k (j + 1)
        else if w[i] = w[j] then duvalLoopFuel fuel w acc k (i + 1) (j + 1)
        else
          let p := j - i; let m := (i - k) / p + 1
          let acc' := acc ++ List.replicate m ((w.drop k).take p)
          let k' := k + m * p
          if k' < w.length then duvalLoopFuel fuel w acc' k' k' (k' + 1) else acc'
      else
        let p := j - i; let m := (i - k) / p + 1
        let acc' := acc ++ List.replicate m ((w.drop k).take p)
        let k' := k + m * p
        if k' < w.length then duvalLoopFuel fuel w acc' k' k' (k' + 1) else acc'
    else acc

private lemma duval_potential_step (k i j : ℕ) (hki : k ≤ i) (hij : i < j) :
    let p := j - i; let k' := k + ((i - k) / p + 1) * p; k + j + 1 ≤ k' + (k' + 1) := by
  set p := j - i; have hp : 0 < p := by omega
  have hdiv : ((i - k) / p) * p + (i - k) % p = i - k := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have hmod : (i - k) % p < p := Nat.mod_lt _ hp
  have hk'_eq : k + ((i - k) / p + 1) * p + (i - k) % p = j := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  dsimp only; omega

private lemma duvalLoopFuel_isNonincreasingLyndonFactorization (w : List α) :
    ∀ fuel acc k i j, 2 * w.length ≤ k + j + fuel → DuvalInvariant w acc k i j →
      IsNonincreasingLyndonFactorization w (duvalLoopFuel fuel w acc k i j) := by
  intro fuel; induction fuel with
  | zero =>
    intro acc k i j _ hinv
    have := hinv.k_le_i; have := hinv.i_lt_j; have := hinv.j_le_length; omega
  | succ fuel ih =>
    intro acc k i j hfuel hinv; dsimp only [duvalLoopFuel]
    have hkj : k ≤ i ∧ i < j ∧ j ≤ w.length := ⟨hinv.k_le_i, hinv.i_lt_j, hinv.j_le_length⟩
    simp only [hkj, and_self, ↓reduceDIte]
    by_cases hj : j < w.length
    · simp only [hj, ↓reduceDIte]
      by_cases hlt : w[i]'(lt_trans hkj.2.1 hj) < w[j]'hj
      · rw [ite_eq_left_iff.mpr (fun h_ ↦ absurd hlt h_)]
        exact ih acc k k (j + 1) (by omega) (duvalInvariant_step_lt hinv hj hlt)
      · rw [ite_eq_right_iff.mpr (fun h_ ↦ absurd h_ hlt)]
        by_cases heq : w[i]'(lt_trans hkj.2.1 hj) = w[j]'hj
        · rw [ite_eq_left_iff.mpr (fun h_ ↦ absurd heq h_)]
          exact ih acc k (i + 1) (j + 1) (by omega) (duvalInvariant_step_eq hinv hj heq)
        · rw [ite_eq_right_iff.mpr (fun h_ ↦ absurd h_ heq)]
          have hstep :=
            duvalInvariant_step_gt hinv hj (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq))
          have hk' : k + ((i - k) / (j - i) + 1) * (j - i) < w.length := by
            have := hstep.j_le_length; omega
          rw [ite_eq_left_iff.mpr (fun h_ ↦ absurd hk' h_)]
          have hpot := duval_potential_step k i j hkj.1 hkj.2.1
          exact ih _ _ _ _ (by omega) hstep
    · simp only [hj, ↓reduceDIte]; obtain rfl : j = w.length := by omega
      have hflush := duvalInvariant_flush_end hinv; dsimp only at hflush
      by_cases hk' : k + ((i - k) / (w.length - i) + 1) * (w.length - i) < w.length
      · rw [ite_eq_left_iff.mpr (fun h_ ↦ absurd hk' h_)]; simp only [hk', ↓reduceIte] at hflush
        have hpot := duval_potential_step k i w.length hkj.1 hkj.2.1
        exact ih _ _ _ _ (by omega) hflush
      · rw [ite_eq_right_iff.mpr (fun h_ ↦ absurd h_ hk')]
        simp only [hk', ↓reduceIte] at hflush; exact hflush

/-- **Duval's linear-time Lyndon factorization algorithm**: computes the unique nonincreasing
Lyndon factorization of a finite word `w : List α` in at most `2 * w.length` state steps. -/
def duvalFactorize (w : List α) : List (List α) :=
  if 0 < w.length then duvalLoopFuel (2 * w.length) w [] 0 0 1 else []

/-- Duval's algorithm returns `[]` on the empty word. -/
@[simp]
theorem duvalFactorize_nil : duvalFactorize ([] : List α) = [] := by simp [duvalFactorize]

/-- **Correctness of Duval's algorithm**: for every `w : List α`, `duvalFactorize w` is a
nonincreasing Lyndon factorization of `w`. -/
theorem duvalFactorize_isNonincreasingLyndonFactorization (w : List α) :
    IsNonincreasingLyndonFactorization w (duvalFactorize w) := by
  dsimp only [duvalFactorize]; split_ifs with hw
  · exact duvalLoopFuel_isNonincreasingLyndonFactorization w (2 * w.length) [] 0 0 1
      (by omega) (duvalInvariant_init hw)
  · obtain rfl : w = [] := List.length_eq_zero_iff.mp (by omega)
    exact isNonincreasingLyndonFactorization_nil

/-- **Uniqueness bridge for Duval's algorithm**: `duvalFactorize w` agrees identically with the
canonical Chen–Fox–Lyndon factorization `List.lyndonFactorization w`. -/
theorem duvalFactorize_eq_lyndonFactorization (w : List α) :
    duvalFactorize w = List.lyndonFactorization w :=
  (duvalFactorize_isNonincreasingLyndonFactorization w).eq_lyndonFactorization

/-- Duval's algorithm returns `[w]` on any Lyndon word `w`. -/
theorem duvalFactorize_of_isLyndonWord {w : List α} (hw : IsLyndonWord w) :
    duvalFactorize w = [w] := by
  rw [duvalFactorize_eq_lyndonFactorization,
    List.lyndonFactorization_of_isLyndon (isLyndonWord_iff_listIsLyndon.mp hw)]

/-- Characterization equation for `duvalFactorize w = L`. -/
theorem duvalFactorize_eq_iff {w : List α} {L : List (List α)} :
    duvalFactorize w = L ↔ IsNonincreasingLyndonFactorization w L := by
  rw [duvalFactorize_eq_lyndonFactorization, eq_comm, List.lyndonFactorization_eq_iff,
    isNonincreasingLyndonFactorization_iff_listIsLyndonFactorization]

end DuvalAlgorithm

/-! ### 5. Witt's Möbius Necklace Formula -/

section WittNecklaceFormula

private lemma minRotWord_exists_isLyndon {α : Type*} [LinearOrder α] {n : ℕ} (hn : 0 < n)
    {u : List α} (hu_len : u.length = n) (hu_prim : List.IsPrimitive u) :
    let rots : Finset (List α) := (Finset.univ : Finset (Fin n)).image (fun k ↦ u.rotate k.1)
    have hne : rots.Nonempty := ⟨u.rotate 0, Finset.mem_image.mpr ⟨⟨0, hn⟩, Finset.mem_univ _, rfl⟩⟩
    let w := rots.min' hne
    w.length = n ∧ List.IsLyndon w ∧ ∃ k₀ : Fin n, u.rotate k₀.1 = w := by
  intro rots hne w
  obtain ⟨k₀, _, hw_eq⟩ := Finset.mem_image.mp (Finset.min'_mem rots hne)
  have hw_prim : List.IsPrimitive w := by
    dsimp only [w]; rw [← hw_eq]; exact List.isPrimitive_rotate hu_prim k₀.1
  refine ⟨by dsimp only [w]; rw [← hw_eq, List.length_rotate, hu_len],
    List.isLyndon_iff_isPrimitive_and_lt_rotation.mpr ⟨hw_prim, fun y hy hne' ↦ ?_⟩, k₀, hw_eq⟩
  obtain ⟨r, _, hy_eq⟩ := List.mem_map.mp hy
  refine lt_of_le_of_ne (Finset.min'_le rots y ?_) hne'.symm
  rw [← hy_eq]
  dsimp only [w]
  rw [← hw_eq, List.rotate_rotate, ← List.rotate_mod u (k₀.1 + r), hu_len]
  exact Finset.mem_image.mpr ⟨⟨(k₀.1 + r) % n, Nat.mod_lt _ hn⟩, Finset.mem_univ _, rfl⟩

private lemma lyndon_eq_of_isRotated {α : Type*} [LinearOrder α] {w y : List α}
    (hw : List.IsLyndon w) (hy : List.IsLyndon y) (hrot : w.IsRotated y) : w = y := by
  by_contra hne
  have hmem : ∀ {a b : List α}, List.IsLyndon a → a.IsRotated b →
      b ∈ (List.range a.length).map a.rotate := by
    intro a b ha hab
    obtain ⟨k, _, rfl⟩ := List.isRotated_iff_mod.mp hab
    have hpos : 0 < a.length := List.length_pos_of_ne_nil ha.ne_nil
    exact List.mem_map.mpr
      ⟨k % a.length, List.mem_range.mpr (Nat.mod_lt k hpos), List.rotate_mod a k⟩
  exact lt_asymm
    ((List.isLyndon_iff_isPrimitive_and_lt_rotation.mp hw).2 y (hmem hw hrot) (Ne.symm hne))
    ((List.isLyndon_iff_isPrimitive_and_lt_rotation.mp hy).2 w (hmem hy hrot.symm) hne)

/-- Every primitive word `u ∈ List.primitiveWords α n` (`[NeZero n]`) is cyclically equivalent
(`List.IsRotated`) to a unique Lyndon word `w ∈ List.lyndonWords α n`. -/
theorem existsUnique_lyndon_isRotated_of_mem_primitiveWords {α : Type*} [Fintype α] [LinearOrder α]
    {n : ℕ} [NeZero n] {u : List α} (hu : u ∈ List.primitiveWords α n) :
    ∃! w ∈ List.lyndonWords α n, u.IsRotated w := by
  have hu' := List.mem_primitiveWords_iff.mp hu
  obtain ⟨hw_len, hw_ly, k₀, hw_eq⟩ := minRotWord_exists_isLyndon (NeZero.pos n) hu'.1 hu'.2
  set rots : Finset (List α) := (Finset.univ : Finset (Fin n)).image (fun k ↦ u.rotate k.1)
  have hne : rots.Nonempty :=
    ⟨u.rotate 0, Finset.mem_image.mpr ⟨⟨0, NeZero.pos n⟩, Finset.mem_univ _, rfl⟩⟩
  set w := rots.min' hne
  have hw_mem : w ∈ List.lyndonWords α n := List.mem_lyndonWords_iff.mpr ⟨hw_len, hw_ly⟩
  have hw_rot : u.IsRotated w := hw_eq ▸ (List.IsRotated.forall u k₀.1).symm
  refine ⟨w, ⟨hw_mem, hw_rot⟩, fun y ⟨hy_mem, hy_rot⟩ ↦ ?_⟩
  have hy_ly := (List.mem_lyndonWords_iff.mp hy_mem).2
  exact lyndon_eq_of_isRotated hy_ly hw_ly (hy_rot.symm.trans hw_rot)

/-- **Orbit-counting identity**: for every finite linearly ordered alphabet `α` and every `n : ℕ`,
`n * (List.lyndonWords α n).card = (List.primitiveWords α n).card`. -/
theorem card_lyndonWords_mul_eq_card_primitiveWords (α : Type*) [Fintype α] [LinearOrder α]
    (n : ℕ) : n * (List.lyndonWords α n).card = (List.primitiveWords α n).card := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · let S := List.lyndonWords α n ×ˢ (Finset.univ : Finset (Fin n))
    let T := List.primitiveWords α n
    let f : List α × Fin n → List α := fun p ↦ p.1.rotate p.2.1
    -- Step 1: Every cyclic rotation of a Lyndon word of length `n` is a primitive word.
    have hf_mem : ∀ p ∈ S, f p ∈ T := fun ⟨w, k⟩ hp ↦ by
      have hw := List.mem_lyndonWords_iff.mp (Finset.mem_product.mp hp).1
      exact List.mem_primitiveWords_iff.mpr
        ⟨by rw [List.length_rotate, hw.1], List.isPrimitive_rotate hw.2.isPrimitive k.1⟩
    -- Step 2: Injectivity on `S`: equal rotations lie in the same Lyndon class and share shift.
    have hf_inj : ∀ p₁ ∈ S, ∀ p₂ ∈ S, f p₁ = f p₂ → p₁ = p₂ :=
      fun ⟨w₁, k₁⟩ hp₁ ⟨w₂, k₂⟩ hp₂ hfeq ↦ by
      have hw₁ := List.mem_lyndonWords_iff.mp (Finset.mem_product.mp hp₁).1
      have hw₂ := List.mem_lyndonWords_iff.mp (Finset.mem_product.mp hp₂).1
      have hfeq' : w₁.rotate k₁.1 = w₂.rotate k₂.1 := hfeq
      have hrot : w₁.IsRotated w₂ :=
        (List.IsRotated.forall w₁ k₁.1).symm.trans
          (by rw [hfeq']; exact List.IsRotated.forall w₂ k₂.1)
      have hw_eq : w₁ = w₂ := lyndon_eq_of_isRotated hw₁.2 hw₂.2 hrot
      subst hw_eq
      have hk_aux : ∀ a b : Fin n, a.1 < b.1 → w₁.rotate a.1 = w₁.rotate b.1 → False :=
        fun a b hlt hro ↦ by
        have hback := congrArg (fun l : List α ↦ l.rotate (n - a.1)) hro
        rw [List.rotate_rotate, List.rotate_rotate, Nat.add_sub_cancel' a.2.le,
          show w₁.rotate n = w₁ by rw [← hw₁.1, List.rotate_length],
          ← List.rotate_mod w₁ (b.1 + (n - a.1)), hw₁.1] at hback
        have hmod : (b.1 + (n - a.1)) % n = b.1 - a.1 := by
          rw [show b.1 + (n - a.1) = n + (b.1 - a.1) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at hback
        exact (List.isPrimitive_iff.mp hw₁.2.isPrimitive).2 (b.1 - a.1) (Nat.sub_pos_of_lt hlt)
          (by rw [hw₁.1]; omega) hback.symm
      refine Prod.ext rfl (Fin.ext ?_)
      rcases lt_trichotomy k₁.1 k₂.1 with hlt | heq | hgt
      · exact False.elim (hk_aux k₁ k₂ hlt hfeq)
      · exact heq
      · exact False.elim (hk_aux k₂ k₁ hgt hfeq.symm)
    -- Step 3: Surjectivity onto `T` via the lexicographically minimal rotation of each `u ∈ T`.
    have hf_surj : ∀ u ∈ T, ∃ p, ∃ _ : p ∈ S, f p = u := fun u hu ↦ by
      have hu' := List.mem_primitiveWords_iff.mp hu
      obtain ⟨hw_len, hw_ly, k₀, hw_eq⟩ := minRotWord_exists_isLyndon hn hu'.1 hu'.2
      set rots := (Finset.univ : Finset (Fin n)).image (fun k ↦ u.rotate k.1)
      have hne : rots.Nonempty := ⟨_, Finset.mem_image.mpr ⟨⟨0, hn⟩, Finset.mem_univ _, rfl⟩⟩
      let r : Fin n := ⟨(n - k₀.1) % n, Nat.mod_lt _ hn⟩
      refine ⟨(rots.min' hne, r), Finset.mem_product.mpr
        ⟨List.mem_lyndonWords_iff.mpr ⟨hw_len, hw_ly⟩, Finset.mem_univ _⟩, ?_⟩
      dsimp only [f]; rw [← hw_eq, List.rotate_rotate, ← List.rotate_mod u (k₀.1 + r.1), hu'.1]
      have hmod : (k₀.1 + (n - k₀.1) % n) % n = 0 := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_sub_cancel' k₀.2.le, Nat.mod_self]
      change u.rotate ((k₀.1 + (n - k₀.1) % n) % n) = u; rw [hmod, List.rotate_zero]
    have hcard := Finset.card_bij (fun p _ ↦ f p) hf_mem hf_inj hf_surj
    rwa [show S.card = (List.lyndonWords α n).card * n by simp [S, Finset.card_product],
      mul_comm] at hcard

/-- Cleared-denominator integer form of Witt's Möbius formula for length-`n` Lyndon words
(`n > 0`): `(n : ℤ) * (List.lyndonWords α n).card = ∑ d ∈ n.divisors, μ (n / d) * |α| ^ d`. -/
theorem wittNecklaceFormula_lyndonWords_int (α : Type*) [Fintype α] [LinearOrder α]
    (n : ℕ) [NeZero n] :
    (n : ℤ) * ((List.lyndonWords α n).card : ℤ) =
      ∑ d ∈ n.divisors, μ (n / d) * (Fintype.card α : ℤ) ^ d := by
  rw [show (n : ℤ) * ((List.lyndonWords α n).card : ℤ) = ((List.primitiveWords α n).card : ℤ) by
      exact_mod_cast card_lyndonWords_mul_eq_card_primitiveWords α n,
    List.card_primitiveWords_eq_primCount (NeZero.pos n), List.primCount_def,
    ← Nat.sum_divisorsAntidiagonal (fun d q ↦ μ d * (Fintype.card α : ℤ) ^ q),
    Nat.sum_divisorsAntidiagonal' (fun d q ↦ μ d * (Fintype.card α : ℤ) ^ q)]

/-- Rational Möbius form of Witt's formula for length-`n` Lyndon words (`n ≠ 0`). -/
theorem wittNecklaceFormula_lyndonWords_rat (α : Type*) [Fintype α] [LinearOrder α]
    (n : ℕ) [NeZero n] :
    ((List.lyndonWords α n).card : ℚ) =
      (1 / (n : ℚ)) * ∑ d ∈ n.divisors, (μ (n / d) : ℚ) * (Fintype.card α : ℚ) ^ d := by
  have hq : ((n : ℚ) * ((List.lyndonWords α n).card : ℚ)) =
      ∑ d ∈ n.divisors, (μ (n / d) : ℚ) * (Fintype.card α : ℚ) ^ d := by
    exact_mod_cast wittNecklaceFormula_lyndonWords_int α n
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp [hn0]; rw [mul_comm]; exact hq

/-- **Witt's Möbius necklace formula**: for any finite linearly ordered alphabet `α` and
`[NeZero n]`, gives the cleared-denominator `ℤ` Möbius identity and rational `ℚ` formula for
`(List.lyndonWords α n).card`, the orbit-counting identity
`n * (List.lyndonWords α n).card = (List.primitiveWords α n).card`, and the unique Lyndon
representative property `∃! w ∈ List.lyndonWords α n, u.IsRotated w` for every
`u ∈ List.primitiveWords α n`. -/
theorem wittNecklaceFormula_aperiodicLyndonCard (α : Type*) [Fintype α] [LinearOrder α]
    (n : ℕ) [NeZero n] :
    ((n : ℤ) * ((List.lyndonWords α n).card : ℤ) =
        ∑ d ∈ n.divisors, μ (n / d) * (Fintype.card α : ℤ) ^ d) ∧
    (((List.lyndonWords α n).card : ℚ) =
        (1 / (n : ℚ)) * ∑ d ∈ n.divisors, (μ (n / d) : ℚ) * (Fintype.card α : ℚ) ^ d) ∧
    (n * (List.lyndonWords α n).card = (List.primitiveWords α n).card) ∧
    (∀ u ∈ List.primitiveWords α n, ∃! w ∈ List.lyndonWords α n, u.IsRotated w) :=
  ⟨wittNecklaceFormula_lyndonWords_int α n, wittNecklaceFormula_lyndonWords_rat α n,
   card_lyndonWords_mul_eq_card_primitiveWords α n,
   fun _ hu ↦ existsUnique_lyndon_isRotated_of_mem_primitiveWords hu⟩

/-- Explicit binary Möbius evaluation `L_2(6) = 9` and `P_2(6) = 54` from Witt's formula. -/
theorem wittNecklaceFormula_bool_six_eq_nine :
    (List.lyndonWords Bool 6).card = 9 ∧
      (List.primitiveWords Bool 6).card = 54 := by
  have hw := wittNecklaceFormula_aperiodicLyndonCard Bool 6
  have h1 := hw.1; have h3 := hw.2.2.1
  have hmu3 : μ 3 = -1 := ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 3)
  have hmu2 : μ 2 = -1 := ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 2)
  have hmu1 : μ 1 = 1 := ArithmeticFunction.moebius_apply_one
  have hmu6 : μ 6 = 1 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), hmu2, hmu3]
    norm_num
  have hsum : ∑ d ∈ (6 : ℕ).divisors, μ (6 / d) * (Fintype.card Bool : ℤ) ^ d = 54 := by
    rw [show (6 : ℕ).divisors = {1, 2, 3, 6} by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide), Fintype.card_bool]
    norm_num [hmu6, hmu3, hmu2, hmu1]
  rw [hsum] at h1
  have hcard : (List.lyndonWords Bool 6).card = 9 := by omega
  rw [hcard] at h3
  exact ⟨hcard, by omega⟩

end WittNecklaceFormula

/-! ### 6. Concrete Positive and Negative Sanity Checks -/

section SanityChecks

-- Positive Lyndon sanity check: `00101` (`[false, false, true, false, true]`) is a Lyndon word.
example : IsLyndonWord [false, false, true, false, true] := by decide

-- Negative Lyndon sanity check: `[true, false]` is not a Lyndon word (`[false] < [true, false]`).
example : ¬ IsLyndonWord [true, false] := by decide

-- Negative primitivity and Lyndon sanity check: `[false, true, false, true]`.
example : ¬ List.IsPrimitive [false, true, false, true] ∧
    ¬ IsLyndonWord [false, true, false, true] := by decide

-- Positive standard right factorization sanity check for `00101`.
example : standardFactorization [false, false, true, false, true] =
    ([false, false, true], [false, true]) := by decide

-- Negative standard-factorization sanity check on non-Lyndon `010`.
example : standardFactorization [false, true, false] = ([false, true], [false]) ∧
    ¬ ([false, true] < [false]) := by decide

-- Positive Duval factorization sanity check on `011001`.
example : duvalFactorize [false, true, true, false, false, true] =
    [[false, true, true], [false, false, true]] := by decide

-- Positive Duval repetition sanity check on `01010`.
example : duvalFactorize [false, true, false, true, false] =
    [[false, true], [false, true], [false]] := by decide

-- Negative nonincreasing Lyndon factorization sanity check.
example : ¬ IsNonincreasingLyndonFactorization [false, false, true, false, true, true]
    [[false, false, true], [false, true, true]] := by decide

-- Negative rotation-periodicity and primitivity sanity check on `0101`.
example : [false, true, false, true].rotate 2 = [false, true, false, true] ∧
    [false, true, false, true] ∉ List.primitiveWords Bool 4 ∧
    ¬ ∃ w ∈ List.lyndonWords Bool 4, [false, true, false, true].IsRotated w := by
  refine ⟨by decide, ?_, ?_⟩
  · rw [List.mem_primitiveWords_iff]; decide
  · rintro ⟨w, hw, hrot⟩
    obtain ⟨k, _, hk⟩ := List.isRotated_iff_mod.mp hrot.symm
    have hprim := List.isPrimitive_rotate (List.mem_lyndonWords_iff.mp hw).2.isPrimitive k
    rw [hk] at hprim
    exact absurd hprim (by decide)

-- Positive unique-Lyndon rotation sanity check on `01001`.
example : [false, true, false, false, true] ∈ List.primitiveWords Bool 5 ∧
    (∃! w ∈ List.lyndonWords Bool 5, [false, true, false, false, true].IsRotated w) ∧
    [false, false, true, false, true] ∈ List.lyndonWords Bool 5 ∧
    [false, true, false, false, true].IsRotated [false, false, true, false, true] := by
  have hu : [false, true, false, false, true] ∈ List.primitiveWords Bool 5 :=
    List.mem_primitiveWords_iff.mpr (by decide)
  refine ⟨hu, existsUnique_lyndon_isRotated_of_mem_primitiveWords hu,
    List.mem_lyndonWords_iff.mpr (by decide),
    List.isRotated_iff_mod.mpr ⟨2, by decide, by decide⟩⟩

end SanityChecks

end PaperLib.Combinatorics.Words

end
