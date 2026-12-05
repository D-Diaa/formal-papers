module

public import PaperLib.Combinatorics.Words.Bifix
public import PaperLib.Combinatorics.Words.Period
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closed Words, Repeated Borders, and Closed-Rich Infinite Words

This module develops the combinatorics of finite closed words, internal factor occurrences, longest
borders, largest repeated suffixes and prefixes, exact step formulas for counting distinct closed
factors under single-letter right and left extensions, and closed-rich constants of right-infinite
words.

## Main declarations

- `List.OccursInternally`: predicate asserting that `u` occurs strictly internally in `w`
  (`w = x ++ u ++ y` with `x ≠ []` and `y ≠ []`).
- `List.IsBorderedWord`, `List.longestBorder`: bordered words and the longest proper border
  `w.take (w.length - w.minimalPeriod)` of a finite word `w`.
- `List.IsClosedWord`: finite closed words (`w.length ≤ 1` or admitting a proper bifix without
  internal occurrences), unique non-internal border characterization via `List.longestBorder`, and
  reversal/functoriality laws.
- `List.IsRepeatedSuffix`, `List.IsRepeatedPrefix`, `List.largestRepeatedSuffix`,
  `List.largestRepeatedPrefix`: suffixes (resp. prefixes) occurring at least twice in `w` and their
  unique longest representatives.
- `List.closedFactors`, `List.longClosedFactors`, `List.shortClosedFactors`,
  `List.closedFactorsFinset`, `List.closedFactorCount`, `List.longClosedFactorCount`,
  `List.shortClosedFactorCount`: distinct closed factors of `w` partitioned into length `≥ 2` and
  length `≤ 1`, computable `Finset` enumeration under `[DecidableEq α]`, monotonicity under infixes,
  and the exact right- and left-extension step formulas
  `List.longClosedFactorCount_append_singleton`,
  `List.closedFactorCount_append_singleton_of_mem`, `List.closedFactorCount_cons_of_mem`,
  `List.closedFactorCount_append_singleton_of_not_mem`, and
  `List.closedFactorCount_cons_of_not_mem`.
- `InfiniteWord.closedRichConstant`, `InfiniteWord.IsClosedRich`, `InfiniteWord.closedRichSup`:
  infimum closed-factor density `C_u` of a right-infinite word `u : ℕ → α`, equivalence with the
  supremum lower-bound formulation, universal upper bound `C_u ≤ 1`, and alphabet-independent
  supremum `C_sup` over finite alphabets.
-/

@[expose] public section

namespace List

section InternalAndBorders

variable {α β : Type*}

private lemma isSuffix_reverse_iff {u v : List α} : u.reverse <:+ v.reverse ↔ u <+: v := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s.reverse, ?_⟩
    simpa [reverse_append] using congrArg reverse hs
  · rintro ⟨s, rfl⟩
    exact ⟨s.reverse, by simp [reverse_append]⟩

private lemma isPrefix_reverse_iff {u v : List α} : u.reverse <+: v.reverse ↔ u <:+ v := by
  rw [← isSuffix_reverse_iff, reverse_reverse, reverse_reverse]

private lemma isSuffix_of_isSuffix_length_le {a b w : List α}
    (ha : a <:+ w) (hb : b <:+ w) (hle : a.length ≤ b.length) : a <:+ b := by
  rcases ha with ⟨s₁, hs₁⟩
  rcases hb with ⟨s₂, hs₂⟩
  have hd1 : w.drop (w.length - a.length) = a := by
    conv_lhs => rw [← hs₁]
    rw [length_append, Nat.add_sub_cancel_right, drop_left]
  have hd2 : w.drop (w.length - a.length) = b.drop (b.length - a.length) := by
    conv_lhs => rw [← hs₂]
    have hsub : s₂.length + b.length - a.length = s₂.length + (b.length - a.length) := by omega
    rw [length_append, hsub, drop_append, drop_eq_nil_of_le (by omega), nil_append,
      Nat.add_sub_cancel_left]
  rw [← hd1, hd2]
  exact drop_suffix _ _

/-- A finite word `u` occurs internally in `w` if `w = x ++ u ++ y` for some nonempty `x` and
`y`. -/
def OccursInternally (u w : List α) : Prop :=
  ∃ x y : List α, x ≠ [] ∧ y ≠ [] ∧ x ++ u ++ y = w

lemma occursInternally_def (u w : List α) :
    OccursInternally u w = ∃ x y : List α, x ≠ [] ∧ y ≠ [] ∧ x ++ u ++ y = w := rfl

lemma occursInternally_iff {u w : List α} :
    OccursInternally u w ↔ ∃ x y : List α, x ≠ [] ∧ y ≠ [] ∧ x ++ u ++ y = w := Iff.rfl

/-- Every internal occurrence of `u` in `w` is an infix of `w`. -/
lemma OccursInternally.isInfix {u w : List α} (h : OccursInternally u w) : u <:+: w := by
  rcases h with ⟨x, y, _, _, rfl⟩; exact ⟨x, y, rfl⟩

/-- If `u` occurs internally in `w`, then `u.length + 2 ≤ w.length`. -/
lemma OccursInternally.length_add_two_le {u w : List α} (h : OccursInternally u w) :
    u.length + 2 ≤ w.length := by
  rcases h with ⟨x, y, hx, hy, rfl⟩
  have := length_pos_of_ne_nil hx; have := length_pos_of_ne_nil hy
  simp only [length_append]; omega

/-- No word occurs internally in a word of length at most `1`. -/
lemma not_occursInternally_of_length_le_one {u w : List α} (hw : w.length ≤ 1) :
    ¬ OccursInternally u w := fun h ↦ by have := h.length_add_two_le; omega

/-- Index characterization of internal occurrences: `u` occurs internally in `w` iff `u` appears at
some starting index `1 ≤ i` with `i + u.length < w.length`. -/
lemma occursInternally_iff_exists_index {u w : List α} :
    OccursInternally u w ↔
      ∃ i : ℕ, 1 ≤ i ∧ i + u.length < w.length ∧ (w.drop i).take u.length = u := by
  constructor
  · rintro ⟨x, y, hx, hy, rfl⟩
    have hx1 := length_pos_of_ne_nil hx; have hy1 := length_pos_of_ne_nil hy
    exact ⟨x.length, hx1, by simp only [length_append]; omega,
      by rw [append_assoc, drop_left, take_left]⟩
  · rintro ⟨i, hi1, hilt, hslice⟩
    refine ⟨w.take i, w.drop (i + u.length), ?_, ?_, ?_⟩
    · exact ne_nil_of_length_pos (by rw [length_take_of_le (by omega)]; omega)
    · exact ne_nil_of_length_pos (by rw [length_drop]; omega)
    · have h1 := take_append_drop u.length (w.drop i)
      rw [hslice, drop_drop] at h1
      rw [append_assoc, h1, take_append_drop]

/-- Decidability of `OccursInternally u w` when `α` has decidable equality. -/
instance instDecidableOccursInternally [DecidableEq α] (u w : List α) :
    Decidable (OccursInternally u w) := by
  refine decidable_of_iff
    (∃ i : Fin w.length, 1 ≤ i.1 ∧ i.1 + u.length < w.length ∧
      (w.drop i.1).take u.length = u) ?_
  rw [occursInternally_iff_exists_index]
  exact ⟨fun ⟨i, h1, h2, h3⟩ ↦ ⟨i.1, h1, h2, h3⟩,
    fun ⟨i, h1, h2, h3⟩ ↦ ⟨⟨i, by omega⟩, h1, h2, h3⟩⟩

/-- Internal occurrences are preserved under list reversal. -/
lemma OccursInternally.reverse {u w : List α} (h : OccursInternally u w) :
    OccursInternally u.reverse w.reverse := by
  rcases h with ⟨x, y, hx, hy, rfl⟩
  refine ⟨y.reverse, x.reverse, by simpa using hy, by simpa using hx, ?_⟩
  simp only [reverse_append, append_assoc]

@[simp, grind =] lemma occursInternally_reverse_iff {u w : List α} :
    OccursInternally u.reverse w.reverse ↔ OccursInternally u w :=
  ⟨fun h ↦ by simpa using h.reverse, OccursInternally.reverse⟩

/-- Functoriality of `OccursInternally` under an injective letter map. -/
lemma occursInternally_map_iff_of_injective {f : α → β} (hf : Function.Injective f)
    {u w : List α} : OccursInternally (u.map f) (w.map f) ↔ OccursInternally u w := by
  simp only [occursInternally_iff_exists_index, length_map, ← map_drop, ← map_take,
    (map_injective_iff.mpr hf).eq_iff]

/-- A finite word `w` is bordered if it admits at least one proper bifix (nonempty proper
border). -/
def IsBorderedWord (w : List α) : Prop := ∃ u : List α, IsProperBifix u w

lemma isBorderedWord_def (w : List α) : IsBorderedWord w = ∃ u : List α, IsProperBifix u w := rfl

lemma isBorderedWord_iff {w : List α} :
    IsBorderedWord w ↔ ∃ u : List α, IsProperBifix u w := Iff.rfl

/-- `IsBorderedWord w` is the negation of `IsBifixFree w`. -/
lemma isBorderedWord_iff_not_isBifixFree {w : List α} :
    IsBorderedWord w ↔ ¬ IsBifixFree w := by
  simp only [IsBorderedWord, isBifixFree_iff, Classical.not_forall, not_not]

/-- Decidability of `IsBorderedWord w` when `α` has decidable equality. -/
instance instDecidableIsBorderedWord [DecidableEq α] (w : List α) :
    Decidable (IsBorderedWord w) :=
  decidable_of_iff (¬ IsBifixFree w) isBorderedWord_iff_not_isBifixFree.symm

/-- Every bordered word has length at least `2`. -/
lemma IsBorderedWord.two_le_length {w : List α} (h : IsBorderedWord w) : 2 ≤ w.length := by
  rcases h with ⟨u, hu⟩
  have h1 := hu.length_pos
  have h2 := hu.length_lt
  omega

/-- The longest proper border `LB(w)` of `w`, defined as `w.take (w.length - w.minimalPeriod)`
(yielding `[]` when `w` is unbordered). -/
noncomputable def longestBorder (w : List α) : List α :=
  w.take (w.length - w.minimalPeriod)

lemma longestBorder_def (w : List α) :
    longestBorder w = w.take (w.length - w.minimalPeriod) := rfl

@[simp, grind =] lemma longestBorder_nil : longestBorder ([] : List α) = [] := by
  simp [longestBorder]

/-- For every finite word `w`, `w.minimalPeriod + (longestBorder w).length = w.length`. -/
lemma minimalPeriod_add_length_longestBorder (w : List α) :
    w.minimalPeriod + (longestBorder w).length = w.length := by
  have hle : w.minimalPeriod ≤ w.length := minimalPeriod_le_length w
  rw [longestBorder_def, length_take_of_le (Nat.sub_le _ _)]
  omega

/-- `longestBorder w` is always a prefix of `w`. -/
lemma longestBorder_isPrefix (w : List α) : longestBorder w <+: w :=
  take_prefix _ _

/-- `longestBorder w` is always a suffix of `w`. -/
lemma longestBorder_isSuffix (w : List α) : longestBorder w <:+ w := by
  by_cases hw : w = []
  · subst hw; simp
  · have hbp := hasBoundedPeriod_minimalPeriod
      ⟨w.length, hasBoundedPeriod_length (length_pos_of_ne_nil hw)⟩
    rw [hasBoundedPeriod_iff_take_eq_drop] at hbp
    rw [longestBorder_def, hbp.2.2]
    exact drop_suffix _ _

/-- For every nonempty word `w`, `(longestBorder w).length < w.length`. -/
lemma length_longestBorder_lt {w : List α} (hw : w ≠ []) :
    (longestBorder w).length < w.length := by
  have hp : 0 < w.minimalPeriod := minimalPeriod_pos hw
  have hsum := minimalPeriod_add_length_longestBorder w
  omega

/-- Every proper bifix `u` of `w` gives a bounded period `w.length - u.length`. -/
lemma hasBoundedPeriod_sub_of_isProperBifix {u w : List α} (hu : IsProperBifix u w) :
    HasBoundedPeriod w (w.length - u.length) := by
  rcases isProperBifix_iff_take_eq_drop.mp hu with ⟨hpos, hlt, htake, hdrop⟩
  rw [hasBoundedPeriod_iff_take_eq_drop]
  refine ⟨by omega, by omega, ?_⟩
  have hsub : w.length - (w.length - u.length) = u.length := by omega
  rw [hsub, htake, hdrop]

/-- Every proper bifix `u` of `w` has length at most `(longestBorder w).length`. -/
lemma length_le_length_longestBorder_of_isProperBifix {u w : List α} (hu : IsProperBifix u w) :
    u.length ≤ (longestBorder w).length := by
  have hp : w.minimalPeriod ≤ w.length - u.length :=
    minimalPeriod_le (hasBoundedPeriod_sub_of_isProperBifix hu)
  have hsum := minimalPeriod_add_length_longestBorder w
  have hlt := hu.length_lt
  omega

/-- When `w` is unbordered (`IsBifixFree w`), `longestBorder w = []`. -/
lemma longestBorder_eq_nil_of_isBifixFree {w : List α} (hw : IsBifixFree w) :
    longestBorder w = [] := by
  by_cases hnil : w = []
  · subst hnil; simp
  · by_contra hne
    have hlt : (longestBorder w).length < w.length := length_longestBorder_lt hnil
    exact hw (longestBorder w) ⟨hne, hlt, longestBorder_isPrefix w, longestBorder_isSuffix w⟩

@[simp, grind =] lemma longestBorder_singleton (a : α) : longestBorder [a] = [] :=
  longestBorder_eq_nil_of_isBifixFree (isBifixFree_singleton a)

/-- When `w` is bordered, `longestBorder w` is a proper bifix of `w`. -/
lemma IsBorderedWord.isProperBifix_longestBorder {w : List α} (hw : IsBorderedWord w) :
    IsProperBifix (longestBorder w) w := by
  rcases hw with ⟨u, hu⟩
  have hle := length_le_length_longestBorder_of_isProperBifix hu
  have hpos : 0 < (longestBorder w).length := lt_of_lt_of_le hu.length_pos hle
  have hnil : w ≠ [] := ne_nil_of_length_pos (lt_trans hu.length_pos hu.length_lt)
  exact ⟨ne_nil_of_length_pos hpos, length_longestBorder_lt hnil,
    longestBorder_isPrefix w, longestBorder_isSuffix w⟩

/-- `minimalPeriod` is invariant under list reversal. -/
lemma minimalPeriod_reverse (w : List α) : w.reverse.minimalPeriod = w.minimalPeriod := by
  by_cases hw : w = []
  · subst hw; simp
  · have hwr : w.reverse ≠ [] := by simpa using hw
    refine le_antisymm ?_ ?_
    · have hbp := hasBoundedPeriod_minimalPeriod
        ⟨w.length, hasBoundedPeriod_length (length_pos_of_ne_nil hw)⟩
      simpa using minimalPeriod_le hbp.reverse
    · have hbp := hasBoundedPeriod_minimalPeriod
        ⟨w.reverse.length, hasBoundedPeriod_length (length_pos_of_ne_nil hwr)⟩
      have hbp' : HasBoundedPeriod w w.reverse.minimalPeriod := by simpa using hbp.reverse
      exact minimalPeriod_le hbp'

/-- `longestBorder` commutes with list reversal. -/
lemma longestBorder_reverse (w : List α) :
    longestBorder w.reverse = (longestBorder w).reverse := by
  by_cases hw : w = []
  · subst hw; simp
  · have hbp := hasBoundedPeriod_minimalPeriod
      ⟨w.length, hasBoundedPeriod_length (length_pos_of_ne_nil hw)⟩
    rw [hasBoundedPeriod_iff_take_eq_drop] at hbp
    rw [longestBorder_def, longestBorder_def, length_reverse, minimalPeriod_reverse, hbp.2.2,
      reverse_drop]

end InternalAndBorders

section ClosedWords

variable {α β : Type*}

/-- A finite word `w` is closed if `w.length ≤ 1` or `w` admits a proper bifix with no internal
occurrences in `w`. -/
def IsClosedWord (w : List α) : Prop :=
  w.length ≤ 1 ∨ ∃ u : List α, IsProperBifix u w ∧ ¬ OccursInternally u w

lemma isClosedWord_def (w : List α) :
    IsClosedWord w = (w.length ≤ 1 ∨ ∃ u : List α, IsProperBifix u w ∧ ¬ OccursInternally u w) :=
  rfl

lemma isClosedWord_iff {w : List α} :
    IsClosedWord w ↔ w.length ≤ 1 ∨ ∃ u : List α, IsProperBifix u w ∧ ¬ OccursInternally u w :=
  Iff.rfl

/-- Every word of length at most `1` is closed. -/
lemma isClosedWord_of_length_le_one {w : List α} (hw : w.length ≤ 1) : IsClosedWord w :=
  Or.inl hw

@[simp] lemma isClosedWord_nil : IsClosedWord ([] : List α) :=
  isClosedWord_of_length_le_one (by simp)

@[simp] lemma isClosedWord_singleton (a : α) : IsClosedWord [a] :=
  isClosedWord_of_length_le_one (by simp)

/-- If `u₁` and `u₂` are proper bifixes of `w` with `u₁.length < u₂.length`, then `u₁` occurs
internally in `w`. -/
lemma occursInternally_of_isProperBifix_lt {u₁ u₂ w : List α}
    (hu₁ : IsProperBifix u₁ w) (hu₂ : IsProperBifix u₂ w) (hlt : u₁.length < u₂.length) :
    OccursInternally u₁ w := by
  rcases isProperBifix_iff_take_eq_drop.mp hu₁ with ⟨_, _, htake₁, _⟩
  rcases isProperBifix_iff_take_eq_drop.mp hu₂ with ⟨_, hlt₂, htake₂, hdrop₂⟩
  have hu₁_pref : u₁ <+: u₂ := by
    have heq : u₂.take u₁.length = u₁ := by
      rw [← htake₂, take_take, Nat.min_eq_left (le_of_lt hlt), htake₁]
    rw [← heq]
    exact take_prefix u₁.length u₂
  rcases hu₁_pref with ⟨r, hr⟩
  have hr_ne : r ≠ [] := by
    intro hnil
    rw [hnil, append_nil] at hr
    subst hr
    exact Nat.lt_irrefl _ hlt
  have hlen_l : 0 < w.length - u₂.length := by omega
  refine ⟨w.take (w.length - u₂.length), r, ?_, hr_ne, ?_⟩
  · exact ne_nil_of_length_pos (by rw [length_take_of_le (by omega)]; exact hlen_l)
  · rw [append_assoc, hr]; nth_rw 2 [← hdrop₂]; exact take_append_drop _ _

/-- A proper bifix of `w` without internal occurrences is uniquely determined and equals
`longestBorder w`. -/
theorem eq_longestBorder_of_isProperBifix_not_occursInternally {u w : List α}
    (hu : IsProperBifix u w) (hno : ¬ OccursInternally u w) :
    u = longestBorder w := by
  have hbw : IsBorderedWord w := ⟨u, hu⟩
  have hlb : IsProperBifix (longestBorder w) w := hbw.isProperBifix_longestBorder
  have hle := length_le_length_longestBorder_of_isProperBifix hu
  have heq_len : u.length = (longestBorder w).length := by
    by_contra hne
    exact hno (occursInternally_of_isProperBifix_lt hu hlb (lt_of_le_of_ne hle hne))
  rcases isProperBifix_iff_take_eq_drop.mp hu with ⟨_, _, htake_u, _⟩
  rcases isProperBifix_iff_take_eq_drop.mp hlb with ⟨_, _, htake_lb, _⟩
  rw [← htake_u, heq_len, htake_lb]

/-- For `2 ≤ w.length`, `w` is closed iff `longestBorder w` is a proper bifix of `w` without
internal occurrences. -/
theorem isClosedWord_iff_longestBorder_of_two_le_length {w : List α} (hw : 2 ≤ w.length) :
    IsClosedWord w ↔
      IsProperBifix (longestBorder w) w ∧ ¬ OccursInternally (longestBorder w) w := by
  rw [isClosedWord_iff]
  constructor
  · rintro (hle | ⟨u, hu, hno⟩)
    · omega
    · have heq := eq_longestBorder_of_isProperBifix_not_occursInternally hu hno
      rw [heq] at hu hno; exact ⟨hu, hno⟩
  · exact fun h ↦ Or.inr ⟨longestBorder w, h⟩

/-- Decidability of `IsClosedWord w` when `α` has decidable equality. -/
instance instDecidableIsClosedWord [DecidableEq α] (w : List α) :
    Decidable (IsClosedWord w) := by
  refine decidable_of_iff
    (w.length ≤ 1 ∨ ∃ k : Fin w.length, 1 ≤ k.1 ∧
      IsProperBifix (w.take k.1) w ∧ ¬ OccursInternally (w.take k.1) w) ?_
  rw [isClosedWord_iff]
  refine or_congr Iff.rfl ⟨fun ⟨k, _, hbp, hno⟩ ↦ ⟨w.take k.1, hbp, hno⟩, ?_⟩
  rintro ⟨u, hu, hno⟩
  rcases isProperBifix_iff_take_eq_drop.mp hu with ⟨hpos, hlt, htake, _⟩
  refine ⟨⟨u.length, hlt⟩, hpos, ?_, ?_⟩ <;> rwa [htake]

/-- Proper bifixes are preserved under list reversal. -/
lemma IsProperBifix.reverse {u w : List α} (h : IsProperBifix u w) :
    IsProperBifix u.reverse w.reverse := by
  rw [isProperBifix_iff] at h ⊢
  exact ⟨by simpa using h.1, by simpa using h.2.1,
    isPrefix_reverse_iff.mpr h.2.2.2, isSuffix_reverse_iff.mpr h.2.2.1⟩

/-- Closedness is preserved under list reversal. -/
lemma IsClosedWord.reverse {w : List α} (hw : IsClosedWord w) : IsClosedWord w.reverse := by
  rcases hw with hle | ⟨u, hu, hno⟩
  · exact Or.inl (by simpa using hle)
  · exact Or.inr ⟨u.reverse, hu.reverse, mt occursInternally_reverse_iff.mp hno⟩

@[simp, grind =] lemma isClosedWord_reverse_iff {w : List α} :
    IsClosedWord w.reverse ↔ IsClosedWord w :=
  ⟨fun h ↦ by simpa using h.reverse, IsClosedWord.reverse⟩

/-- Functoriality of `IsProperBifix` under an injective letter map. -/
lemma isProperBifix_map_iff_of_injective {f : α → β} (hf : Function.Injective f)
    {u w : List α} : IsProperBifix (u.map f) (w.map f) ↔ IsProperBifix u w := by
  simp only [isProperBifix_iff_take_eq_drop, length_map, ← map_take, ← map_drop,
    (map_injective_iff.mpr hf).eq_iff]

/-- Functoriality of `IsClosedWord` under an injective letter map. -/
theorem isClosedWord_map_iff_of_injective {f : α → β} (hf : Function.Injective f) {w : List α} :
    IsClosedWord (w.map f) ↔ IsClosedWord w := by
  by_cases hle : w.length ≤ 1
  · exact iff_of_true (isClosedWord_of_length_le_one (by simpa using hle))
      (isClosedWord_of_length_le_one hle)
  · push Not at hle
    constructor
    · rintro (hle' | ⟨u', hu', hno'⟩)
      · rw [length_map] at hle'; omega
      · have hu'_eq : u' = (w.take u'.length).map f := by
          rcases isProperBifix_iff_take_eq_drop.mp hu' with ⟨_, _, htake, _⟩
          conv_lhs => rw [← htake]
          rw [← map_take]
        rw [hu'_eq] at hu' hno'
        exact Or.inr ⟨w.take u'.length,
          (isProperBifix_map_iff_of_injective hf).mp hu',
          mt (occursInternally_map_iff_of_injective hf).mpr hno'⟩
    · rintro (hle' | ⟨u, hu, hno⟩)
      · omega
      · exact Or.inr ⟨u.map f, (isProperBifix_map_iff_of_injective hf).mpr hu,
          mt (occursInternally_map_iff_of_injective hf).mp hno⟩

end ClosedWords

section RepeatedSuffixAndPrefix

variable {α : Type*}

/-- A finite word `u` is a repeated suffix of `w` if `u` is a suffix of `w` and also occurs in
`w.dropLast`. -/
def IsRepeatedSuffix (u w : List α) : Prop :=
  u <:+ w ∧ u <:+: w.dropLast

lemma isRepeatedSuffix_def (u w : List α) :
    IsRepeatedSuffix u w = (u <:+ w ∧ u <:+: w.dropLast) := rfl

@[grind =] lemma isRepeatedSuffix_iff {u w : List α} :
    IsRepeatedSuffix u w ↔ u <:+ w ∧ u <:+: w.dropLast := Iff.rfl

/-- A finite word `u` is a repeated prefix of `w` if `u` is a prefix of `w` and also occurs in
`w.tail`. -/
def IsRepeatedPrefix (u w : List α) : Prop :=
  u <+: w ∧ u <:+: w.tail

lemma isRepeatedPrefix_def (u w : List α) :
    IsRepeatedPrefix u w = (u <+: w ∧ u <:+: w.tail) := rfl

@[grind =] lemma isRepeatedPrefix_iff {u w : List α} :
    IsRepeatedPrefix u w ↔ u <+: w ∧ u <:+: w.tail := Iff.rfl

instance instDecidableIsRepeatedSuffix [DecidableEq α] (u w : List α) :
    Decidable (IsRepeatedSuffix u w) :=
  instDecidableAnd

instance instDecidableIsRepeatedPrefix [DecidableEq α] (u w : List α) :
    Decidable (IsRepeatedPrefix u w) :=
  instDecidableAnd

@[simp] lemma isRepeatedSuffix_nil_left (w : List α) : IsRepeatedSuffix [] w :=
  ⟨nil_suffix, nil_infix⟩

@[simp] lemma isRepeatedPrefix_nil_left (w : List α) : IsRepeatedPrefix [] w :=
  ⟨nil_prefix, nil_infix⟩

/-- For any nonempty word `w`, every repeated suffix `u` of `w` has `u.length < w.length`. -/
lemma IsRepeatedSuffix.length_lt {u w : List α} (h : IsRepeatedSuffix u w) (hw : w ≠ []) :
    u.length < w.length := by
  have hle : u.length ≤ w.dropLast.length := h.2.length_le
  rw [length_dropLast] at hle
  have hpos : 0 < w.length := length_pos_of_ne_nil hw
  omega

/-- Only `[]` is a repeated suffix of `[]`. -/
@[simp, grind =] lemma isRepeatedSuffix_nil_right {u : List α} :
    IsRepeatedSuffix u [] ↔ u = [] := by
  simp [IsRepeatedSuffix]

/-- Any suffix of a repeated suffix of `w` is also a repeated suffix of `w`. -/
lemma IsRepeatedSuffix.of_isSuffix {u v w : List α} (huv : u <:+ v) (hv : IsRepeatedSuffix v w) :
    IsRepeatedSuffix u w :=
  ⟨huv.trans hv.1, huv.isInfix.trans hv.2⟩

/-- Reversal duality between `IsRepeatedPrefix` and `IsRepeatedSuffix`. -/
lemma isRepeatedPrefix_iff_reverse {u w : List α} :
    IsRepeatedPrefix u w ↔ IsRepeatedSuffix u.reverse w.reverse := by
  rw [isRepeatedPrefix_iff, isRepeatedSuffix_iff, ← isSuffix_reverse_iff, dropLast_reverse]
  refine and_congr Iff.rfl ⟨fun ⟨s, t, hst⟩ ↦ ?_, fun ⟨s, t, hst⟩ ↦ ?_⟩
  · refine ⟨t.reverse, s.reverse, ?_⟩
    simpa [reverse_append, append_assoc] using congrArg reverse hst
  · refine ⟨t.reverse, s.reverse, ?_⟩
    simpa [reverse_append, append_assoc] using congrArg reverse hst

lemma IsRepeatedPrefix.length_lt {u w : List α} (h : IsRepeatedPrefix u w) (hw : w ≠ []) :
    u.length < w.length := by
  have hr := isRepeatedPrefix_iff_reverse.mp h
  simpa using hr.length_lt (by simpa using hw)

lemma IsRepeatedPrefix.of_isPrefix {u v w : List α} (huv : u <+: v) (hv : IsRepeatedPrefix v w) :
    IsRepeatedPrefix u w := by
  rw [isRepeatedPrefix_iff_reverse] at hv ⊢
  exact hv.of_isSuffix (isSuffix_reverse_iff.mpr huv)

/-- Every proper bifix of `w` is a repeated suffix of `w`. -/
lemma IsProperBifix.isRepeatedSuffix {u w : List α} (hu : IsProperBifix u w) :
    IsRepeatedSuffix u w := by
  refine ⟨hu.isSuffix, ?_⟩
  have hlt := hu.length_lt
  rcases hu.isPrefix with ⟨r, rfl⟩
  rcases eq_nil_or_concat r with rfl | ⟨r', c, rfl⟩
  · simp at hlt
  · rw [concat_eq_append, ← append_assoc, dropLast_concat]
    exact ⟨[], r', rfl⟩

/-- The largest repeated suffix of `w`, obtained by taking the suffix of `w` of maximum length
that also occurs in `w.dropLast`. -/
noncomputable def largestRepeatedSuffix (w : List α) : List α :=
  w.drop (w.length - sSup { k : ℕ | k ≤ w.length ∧ w.drop (w.length - k) <:+: w.dropLast })

lemma largestRepeatedSuffix_def (w : List α) :
    largestRepeatedSuffix w =
      w.drop (w.length - sSup { k : ℕ | k ≤ w.length ∧ w.drop (w.length - k) <:+: w.dropLast }) :=
  rfl

private lemma bddAbove_repeatedSuffixLengths (w : List α) :
    BddAbove { k : ℕ | k ≤ w.length ∧ w.drop (w.length - k) <:+: w.dropLast } :=
  ⟨w.length, fun _ hk ↦ hk.1⟩

private lemma zero_mem_repeatedSuffixLengths (w : List α) :
    0 ∈ { k : ℕ | k ≤ w.length ∧ w.drop (w.length - k) <:+: w.dropLast } :=
  ⟨Nat.zero_le _, by simp⟩

@[simp, grind =] lemma largestRepeatedSuffix_nil : largestRepeatedSuffix ([] : List α) = [] := by
  simp [largestRepeatedSuffix]

/-- `largestRepeatedSuffix w` is always a repeated suffix of `w`. -/
theorem isRepeatedSuffix_largestRepeatedSuffix (w : List α) :
    IsRepeatedSuffix (largestRepeatedSuffix w) w := by
  have hmem := Nat.sSup_mem ⟨0, zero_mem_repeatedSuffixLengths w⟩ (bddAbove_repeatedSuffixLengths w)
  exact ⟨drop_suffix _ _, hmem.2⟩

/-- The length of `largestRepeatedSuffix w` equals the supremum of repeated-suffix lengths. -/
lemma length_largestRepeatedSuffix (w : List α) :
    (largestRepeatedSuffix w).length =
      sSup { k : ℕ | k ≤ w.length ∧ w.drop (w.length - k) <:+: w.dropLast } := by
  have hmem := Nat.sSup_mem ⟨0, zero_mem_repeatedSuffixLengths w⟩ (bddAbove_repeatedSuffixLengths w)
  rw [largestRepeatedSuffix_def, length_drop]
  have hle := hmem.1
  omega

/-- For any nonempty word `w`, `(largestRepeatedSuffix w).length < w.length`. -/
lemma length_largestRepeatedSuffix_lt {w : List α} (hw : w ≠ []) :
    (largestRepeatedSuffix w).length < w.length :=
  (isRepeatedSuffix_largestRepeatedSuffix w).length_lt hw

@[simp, grind =] lemma largestRepeatedSuffix_singleton (a : α) :
    largestRepeatedSuffix [a] = [] := by
  have hlt := length_largestRepeatedSuffix_lt (cons_ne_nil a [])
  rw [length_singleton, Nat.lt_one_iff, length_eq_zero_iff] at hlt
  exact hlt

/-- Every repeated suffix of `w` has length at most `(largestRepeatedSuffix w).length`. -/
lemma length_le_length_largestRepeatedSuffix {u w : List α} (hu : IsRepeatedSuffix u w) :
    u.length ≤ (largestRepeatedSuffix w).length := by
  rw [length_largestRepeatedSuffix]
  refine le_csSup (bddAbove_repeatedSuffixLengths w) ⟨hu.1.length_le, ?_⟩
  have hdrop : w.drop (w.length - u.length) = u := by
    rcases hu.1 with ⟨s, rfl⟩
    rw [length_append, Nat.add_sub_cancel_right, drop_left]
  rw [hdrop]
  exact hu.2

/-- A word `u` is a repeated suffix of `w` iff `u` is a suffix of `largestRepeatedSuffix w`. -/
theorem isRepeatedSuffix_iff_isSuffix_largestRepeatedSuffix {u w : List α} :
    IsRepeatedSuffix u w ↔ u <:+ largestRepeatedSuffix w :=
  ⟨fun hu ↦ isSuffix_of_isSuffix_length_le hu.1 (isRepeatedSuffix_largestRepeatedSuffix w).1
      (length_le_length_largestRepeatedSuffix hu),
    (isRepeatedSuffix_largestRepeatedSuffix w).of_isSuffix⟩

/-- `largestRepeatedPrefix w` is the longest prefix of `w` that also occurs in `w.tail`. -/
noncomputable def largestRepeatedPrefix (w : List α) : List α :=
  (largestRepeatedSuffix w.reverse).reverse

lemma largestRepeatedPrefix_def (w : List α) :
    largestRepeatedPrefix w = (largestRepeatedSuffix w.reverse).reverse := rfl

/-- Duality expressing `largestRepeatedPrefix w` via `largestRepeatedSuffix w.reverse`. -/
lemma largestRepeatedPrefix_eq_reverse_largestRepeatedSuffix (w : List α) :
    largestRepeatedPrefix w = (largestRepeatedSuffix w.reverse).reverse := rfl

@[simp, grind =] lemma largestRepeatedPrefix_nil : largestRepeatedPrefix ([] : List α) = [] := by
  simp [largestRepeatedPrefix]

@[simp, grind =] lemma largestRepeatedPrefix_singleton (a : α) :
    largestRepeatedPrefix [a] = [] := by
  simp [largestRepeatedPrefix]

/-- `largestRepeatedPrefix w` is always a repeated prefix of `w`. -/
theorem isRepeatedPrefix_largestRepeatedPrefix (w : List α) :
    IsRepeatedPrefix (largestRepeatedPrefix w) w := by
  rw [isRepeatedPrefix_iff_reverse, largestRepeatedPrefix_def, reverse_reverse]
  exact isRepeatedSuffix_largestRepeatedSuffix w.reverse

/-- For any nonempty word `w`, `(largestRepeatedPrefix w).length < w.length`. -/
lemma length_largestRepeatedPrefix_lt {w : List α} (hw : w ≠ []) :
    (largestRepeatedPrefix w).length < w.length :=
  (isRepeatedPrefix_largestRepeatedPrefix w).length_lt hw

/-- Every repeated prefix of `w` has length at most `(largestRepeatedPrefix w).length`. -/
lemma length_le_length_largestRepeatedPrefix {u w : List α} (hu : IsRepeatedPrefix u w) :
    u.length ≤ (largestRepeatedPrefix w).length := by
  rw [isRepeatedPrefix_iff_reverse] at hu
  simpa [largestRepeatedPrefix] using length_le_length_largestRepeatedSuffix hu

/-- A word `u` is a repeated prefix of `w` iff `u` is a prefix of `largestRepeatedPrefix w`. -/
theorem isRepeatedPrefix_iff_isPrefix_largestRepeatedPrefix {u w : List α} :
    IsRepeatedPrefix u w ↔ u <+: largestRepeatedPrefix w := by
  rw [isRepeatedPrefix_iff_reverse, isRepeatedSuffix_iff_isSuffix_largestRepeatedSuffix,
    ← reverse_reverse (largestRepeatedSuffix w.reverse), isSuffix_reverse_iff,
    ← largestRepeatedPrefix_def]

/-- For every closed word `w` of length `≥ 2`, `longestBorder w = largestRepeatedSuffix w`. -/
theorem longestBorder_eq_largestRepeatedSuffix_of_isClosedWord {w : List α}
    (hw : IsClosedWord w) (hlen : 2 ≤ w.length) :
    longestBorder w = largestRepeatedSuffix w := by
  rcases (isClosedWord_iff_longestBorder_of_two_le_length hlen).mp hw with ⟨hlb, hno⟩
  have hrs : IsRepeatedSuffix (longestBorder w) w := hlb.isRepeatedSuffix
  have hsub : longestBorder w <:+ largestRepeatedSuffix w :=
    isRepeatedSuffix_iff_isSuffix_largestRepeatedSuffix.mp hrs
  rcases hsub with ⟨s, hs⟩
  by_cases hs_nil : s = []
  · rw [hs_nil, nil_append] at hs; exact hs
  · exfalso
    have ht := isRepeatedSuffix_largestRepeatedSuffix w
    rcases ht.2 with ⟨x, y, hxy⟩
    have hlast : w ≠ [] := ne_nil_of_length_pos (by omega)
    have hw_eq : w = w.dropLast ++ [w.getLast hlast] := (dropLast_append_getLast hlast).symm
    rw [← hxy, ← hs] at hw_eq
    refine hno ⟨x ++ s, y ++ [w.getLast hlast], by simp [hs_nil], by simp, ?_⟩
    simp only [append_assoc] at hw_eq ⊢
    exact hw_eq.symm

/-- For every closed word `w` of length `≥ 2`, `longestBorder w = largestRepeatedPrefix w`. -/
theorem longestBorder_eq_largestRepeatedPrefix_of_isClosedWord {w : List α}
    (hw : IsClosedWord w) (hlen : 2 ≤ w.length) :
    longestBorder w = largestRepeatedPrefix w := by
  have hlen_r : 2 ≤ w.reverse.length := by simpa using hlen
  have hrev := longestBorder_eq_largestRepeatedSuffix_of_isClosedWord hw.reverse hlen_r
  rw [longestBorder_reverse] at hrev
  simpa [largestRepeatedPrefix] using congrArg reverse hrev

end RepeatedSuffixAndPrefix

section ClosedFactorCountsAndSteps

variable {α β : Type*}

/-- The set of all distinct closed factors of a finite word `w`. -/
def closedFactors (w : List α) : Set (List α) :=
  { v : List α | v <:+: w ∧ IsClosedWord v }

/-- The set of distinct closed factors of `w` of length at least `2` ("long" closed factors). -/
def longClosedFactors (w : List α) : Set (List α) :=
  { v : List α | v <:+: w ∧ 2 ≤ v.length ∧ IsClosedWord v }

/-- The set of distinct closed factors of `w` of length at most `1` ("short" closed factors). -/
def shortClosedFactors (w : List α) : Set (List α) :=
  { v : List α | v <:+: w ∧ v.length ≤ 1 }

lemma closedFactors_def (w : List α) :
    closedFactors w = { v : List α | v <:+: w ∧ IsClosedWord v } := rfl

lemma longClosedFactors_def (w : List α) :
    longClosedFactors w = { v : List α | v <:+: w ∧ 2 ≤ v.length ∧ IsClosedWord v } := rfl

lemma shortClosedFactors_def (w : List α) :
    shortClosedFactors w = { v : List α | v <:+: w ∧ v.length ≤ 1 } := rfl

/-- The set of all infixes of a finite list `w` is finite. -/
lemma finite_infixes (w : List α) : { v : List α | v <:+: w }.Finite := by
  let S : Set (ℕ × ℕ) := Set.Iic w.length ×ˢ Set.Iic w.length
  have hS : S.Finite := (Set.finite_Iic w.length).prod (Set.finite_Iic w.length)
  refine (hS.image fun p : ℕ × ℕ ↦ (w.drop p.1).take p.2).subset ?_
  rintro v ⟨s, t, rfl⟩
  refine ⟨(s.length, v.length), ⟨?_, ?_⟩, ?_⟩
  · simp only [Set.mem_Iic, length_append]; omega
  · simp only [Set.mem_Iic, length_append]; omega
  · simp only [append_assoc, drop_left, take_left]

lemma closedFactors_finite (w : List α) : (closedFactors w).Finite :=
  (finite_infixes w).subset fun _ hv ↦ hv.1

lemma longClosedFactors_finite (w : List α) : (longClosedFactors w).Finite :=
  (finite_infixes w).subset fun _ hv ↦ hv.1

lemma shortClosedFactors_finite (w : List α) : (shortClosedFactors w).Finite :=
  (finite_infixes w).subset fun _ hv ↦ hv.1

/-- Computable finite set of distinct closed factors of `w` when `[DecidableEq α]`. -/
def closedFactorsFinset [DecidableEq α] (w : List α) : Finset (List α) :=
  ((Finset.Iic w.length ×ˢ Finset.Iic w.length).image
    fun p : ℕ × ℕ ↦ (w.drop p.1).take p.2).filter IsClosedWord

lemma mem_closedFactorsFinset_iff [DecidableEq α] {v w : List α} :
    v ∈ closedFactorsFinset w ↔ v ∈ closedFactors w := by
  simp only [closedFactorsFinset, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
    Finset.mem_Iic, closedFactors, Set.mem_ofPred_eq]
  refine and_congr ⟨?_, ?_⟩ Iff.rfl
  · rintro ⟨⟨i, l⟩, _, rfl⟩
    exact (take_prefix _ _).isInfix.trans (drop_suffix _ _).isInfix
  · rintro ⟨s, t, rfl⟩
    refine ⟨(s.length, v.length), ⟨?_, ?_⟩, ?_⟩
    · simp only [length_append]; omega
    · simp only [length_append]; omega
    · simp only [append_assoc, drop_left, take_left]

/-- The number `Cl(w)` of distinct closed factors of `w`. -/
noncomputable def closedFactorCount (w : List α) : ℕ :=
  (closedFactors w).ncard

/-- The number `Cl'(w)` of distinct long closed factors (length `≥ 2`) of `w`. -/
noncomputable def longClosedFactorCount (w : List α) : ℕ :=
  (longClosedFactors w).ncard

/-- The number `Cl^0(w)` of distinct short closed factors (length `≤ 1`) of `w`. -/
noncomputable def shortClosedFactorCount (w : List α) : ℕ :=
  (shortClosedFactors w).ncard

lemma closedFactorCount_def (w : List α) : closedFactorCount w = (closedFactors w).ncard := rfl

lemma longClosedFactorCount_def (w : List α) :
    longClosedFactorCount w = (longClosedFactors w).ncard := rfl

lemma shortClosedFactorCount_def (w : List α) :
    shortClosedFactorCount w = (shortClosedFactors w).ncard := rfl

/-- When `[DecidableEq α]`, `closedFactorCount w` equals `(closedFactorsFinset w).card`. -/
theorem closedFactorCount_eq_card_closedFactorsFinset [DecidableEq α] (w : List α) :
    closedFactorCount w = (closedFactorsFinset w).card := by
  have hcoe : (closedFactorsFinset w : Set (List α)) = closedFactors w := by
    ext v
    simp only [Finset.mem_coe, mem_closedFactorsFinset_iff]
  rw [closedFactorCount_def, ← hcoe, Set.ncard_coe_finset]

/-- Monotonicity of `closedFactorCount` under taking infixes. -/
theorem closedFactorCount_le_of_isInfix {u w : List α} (h : u <:+: w) :
    closedFactorCount u ≤ closedFactorCount w :=
  Set.ncard_le_ncard (fun _ hv ↦ ⟨hv.1.trans h, hv.2⟩) (closedFactors_finite w)

/-- Monotonicity of `longClosedFactorCount` under taking infixes. -/
lemma longClosedFactorCount_le_of_isInfix {u w : List α} (h : u <:+: w) :
    longClosedFactorCount u ≤ longClosedFactorCount w :=
  Set.ncard_le_ncard (fun _ hv ↦ ⟨hv.1.trans h, hv.2⟩) (longClosedFactors_finite w)

/-- Partition identity `Cl(w) = Cl'(w) + Cl^0(w)`. -/
theorem closedFactorCount_eq_add (w : List α) :
    closedFactorCount w = longClosedFactorCount w + shortClosedFactorCount w := by
  have hunion : closedFactors w = longClosedFactors w ∪ shortClosedFactors w := by
    ext v
    simp only [closedFactors, longClosedFactors, shortClosedFactors, Set.mem_ofPred_eq,
      Set.mem_union]
    constructor
    · rintro ⟨hinf, hcl⟩
      by_cases h2 : 2 ≤ v.length
      · exact Or.inl ⟨hinf, h2, hcl⟩
      · exact Or.inr ⟨hinf, by omega⟩
    · rintro (⟨hinf, _, hcl⟩ | ⟨hinf, hle⟩)
      · exact ⟨hinf, hcl⟩
      · exact ⟨hinf, isClosedWord_of_length_le_one hle⟩
  have hdisj : _root_.Disjoint (longClosedFactors w) (shortClosedFactors w) :=
    Set.disjoint_left.mpr fun _ hv₁ hv₂ ↦ by have := hv₁.2.1; have := hv₂.2; omega
  rw [closedFactorCount_def, longClosedFactorCount_def, shortClosedFactorCount_def, hunion,
    Set.ncard_union_eq hdisj (longClosedFactors_finite w) (shortClosedFactors_finite w)]

/-- The set of letters `{ a : α | a ∈ w }` of a finite word `w` is finite. -/
lemma finite_mem_set (w : List α) : { a : α | a ∈ w }.Finite := by
  induction w with
  | nil =>
    have : { a : α | a ∈ ([] : List α) } = ∅ := by ext; simp
    rw [this]; exact Set.finite_empty
  | cons x xs ih =>
    have : { a : α | a ∈ x :: xs } = insert x { a : α | a ∈ xs } := by ext; simp
    rw [this]; exact ih.insert x

/-- `Cl^0(w)` equals `|{ a : α | a ∈ w }| + 1` (the distinct letters of `w` together with `[]`). -/
theorem shortClosedFactorCount_eq_ncard_add_one (w : List α) :
    shortClosedFactorCount w = { a : α | a ∈ w }.ncard + 1 := by
  have hdecomp : shortClosedFactors w =
      insert ([] : List α) ((fun a : α ↦ [a]) '' { a : α | a ∈ w }) := by
    ext v
    simp only [shortClosedFactors, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_image]
    constructor
    · rintro ⟨hinf, hle⟩
      rcases v with _ | ⟨a, _ | _⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨a, ?_, rfl⟩
        rcases hinf with ⟨s, t, rfl⟩
        simp
      · simp at hle
    · rintro (rfl | ⟨a, ha, rfl⟩)
      · exact ⟨nil_infix, by simp⟩
      · obtain ⟨s, t, rfl⟩ := append_of_mem ha
        exact ⟨⟨s, t, by simp⟩, by simp⟩
  have hnotMem : ([] : List α) ∉ (fun a : α ↦ [a]) '' { a : α | a ∈ w } := by
    rintro ⟨a, _, h⟩; simp at h
  have hinj : Function.Injective (fun a : α ↦ [a]) := fun _ _ h ↦ by simpa using h
  rw [shortClosedFactorCount_def, hdecomp,
    Set.ncard_insert_of_notMem hnotMem ((finite_mem_set w).image _),
    Set.ncard_image_of_injective _ hinj, add_comm]

@[simp, grind =] lemma longClosedFactorCount_nil : longClosedFactorCount ([] : List α) = 0 := by
  have : longClosedFactors ([] : List α) = ∅ := by
    ext v
    simp only [longClosedFactors, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hinf, h2, _⟩
    have hle := hinf.length_le
    simp only [length_nil] at hle
    omega
  rw [longClosedFactorCount_def, this, Set.ncard_empty]

@[simp, grind =] lemma longClosedFactorCount_singleton (a : α) :
    longClosedFactorCount [a] = 0 := by
  have : longClosedFactors [a] = ∅ := by
    ext v
    simp only [longClosedFactors, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hinf, h2, _⟩
    have hle := hinf.length_le
    simp only [length_singleton] at hle
    omega
  rw [longClosedFactorCount_def, this, Set.ncard_empty]

@[simp, grind =] lemma closedFactorCount_nil : closedFactorCount ([] : List α) = 1 := by
  have hmem : { a : α | a ∈ ([] : List α) } = ∅ := by ext; simp
  rw [closedFactorCount_eq_add, longClosedFactorCount_nil, shortClosedFactorCount_eq_ncard_add_one,
    hmem, Set.ncard_empty, zero_add, zero_add]

@[simp, grind =] lemma closedFactorCount_singleton (a : α) : closedFactorCount [a] = 2 := by
  have hmem : { x : α | x ∈ [a] } = {a} := by ext; simp
  rw [closedFactorCount_eq_add, longClosedFactorCount_singleton,
    shortClosedFactorCount_eq_ncard_add_one, hmem, Set.ncard_singleton, zero_add]

/-- `longClosedFactorCount` is invariant under list reversal. -/
theorem longClosedFactorCount_reverse (w : List α) :
    longClosedFactorCount w.reverse = longClosedFactorCount w := by
  have himg : longClosedFactors w.reverse = reverse '' longClosedFactors w := by
    ext v
    simp only [longClosedFactors, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨⟨s, t, hst⟩, h2, hcl⟩
      refine ⟨v.reverse, ⟨⟨t.reverse, s.reverse, ?_⟩, by simpa using h2, hcl.reverse⟩,
        reverse_reverse v⟩
      simpa [reverse_append, append_assoc] using congrArg reverse hst
    · rintro ⟨u, ⟨⟨s, t, rfl⟩, h2, hcl⟩, rfl⟩
      refine ⟨⟨t.reverse, s.reverse, ?_⟩, by simpa using h2, hcl.reverse⟩
      simp [reverse_append, append_assoc]
  rw [longClosedFactorCount_def, longClosedFactorCount_def, himg,
    Set.ncard_image_of_injective _ reverse_injective]

/-- `closedFactorCount` is invariant under list reversal. -/
theorem closedFactorCount_reverse (w : List α) :
    closedFactorCount w.reverse = closedFactorCount w := by
  have hmem : { a : α | a ∈ w.reverse } = { a : α | a ∈ w } := by ext; simp
  rw [closedFactorCount_eq_add, closedFactorCount_eq_add, longClosedFactorCount_reverse,
    shortClosedFactorCount_eq_ncard_add_one, shortClosedFactorCount_eq_ncard_add_one, hmem]

/-- `closedFactorCount` is preserved under an injective letter map. -/
theorem closedFactorCount_map_of_injective {f : α → β} (hf : Function.Injective f) (w : List α) :
    closedFactorCount (w.map f) = closedFactorCount w := by
  have himg : closedFactors (w.map f) = map f '' closedFactors w := by
    ext v
    simp only [closedFactors, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨⟨s, t, hst⟩, hcl⟩
      have hv_eq : v = ((w.drop s.length).take v.length).map f := by
        have h1 := congrArg (fun l ↦ (l.drop s.length).take v.length) hst
        simpa only [append_assoc, drop_left, take_left, ← map_drop, ← map_take] using h1
      rw [hv_eq] at hcl ⊢
      refine ⟨(w.drop s.length).take v.length, ⟨?_, (isClosedWord_map_iff_of_injective hf).mp hcl⟩,
        rfl⟩
      exact (take_prefix _ _).isInfix.trans (drop_suffix _ _).isInfix
    · rintro ⟨u, ⟨⟨s, t, rfl⟩, hcl⟩, rfl⟩
      exact ⟨⟨s.map f, t.map f, by simp⟩, (isClosedWord_map_iff_of_injective hf).mpr hcl⟩
  rw [closedFactorCount_def, closedFactorCount_def, himg,
    Set.ncard_image_of_injective _ (map_injective_iff.mpr hf)]

/-- Elementary upper bound on `closedFactorCount w` by total slice count:
`closedFactorCount w ≤ (w.length + 1) ^ 2`. -/
lemma closedFactorCount_le_slice_bound (w : List α) :
    closedFactorCount w ≤ (w.length + 1) ^ 2 := by
  let S : Set (ℕ × ℕ) := Set.Iic w.length ×ˢ Set.Iic w.length
  have hS_fin : S.Finite := (Set.finite_Iic w.length).prod (Set.finite_Iic w.length)
  have hsub : closedFactors w ⊆ (fun p : ℕ × ℕ ↦ (w.drop p.1).take p.2) '' S := by
    rintro v ⟨⟨s, t, rfl⟩, _⟩
    refine ⟨(s.length, v.length), ⟨?_, ?_⟩, ?_⟩
    · simp only [Set.mem_Iic, length_append]; omega
    · simp only [Set.mem_Iic, length_append]; omega
    · simp only [append_assoc, drop_left, take_left]
  calc closedFactorCount w
      ≤ ((fun p : ℕ × ℕ ↦ (w.drop p.1).take p.2) '' S).ncard :=
        Set.ncard_le_ncard hsub (hS_fin.image _)
    _ ≤ S.ncard := Set.ncard_image_le hS_fin
    _ = (w.length + 1) ^ 2 := by
        have hIic : (Set.Iic w.length).ncard = w.length + 1 := by
          rw [← Finset.coe_Iic, Set.ncard_coe_finset, Nat.card_Iic]
        rw [Set.ncard_prod, hIic, sq]

private noncomputable def novelClosedSuffixLen (w : List α) (k : ℕ) : ℕ :=
  sInf { m : ℕ | k < m ∧ m ≤ w.length ∧ w.drop (w.length - k) <+: w.drop (w.length - m) }

private noncomputable def novelClosedSuffix (w : List α) (k : ℕ) : List α :=
  w.drop (w.length - novelClosedSuffixLen w k)

private lemma novelClosedSuffix_nonempty_set {u : List α} {x : α} {k : ℕ}
    (hk1 : 1 ≤ k) (hkt : k ≤ (largestRepeatedSuffix (u ++ [x])).length) :
    { m : ℕ | k < m ∧ m ≤ (u ++ [x]).length ∧
      (u ++ [x]).drop ((u ++ [x]).length - k) <+:
        (u ++ [x]).drop ((u ++ [x]).length - m) }.Nonempty := by
  set w := u ++ [x]
  have hw_ne : w ≠ [] := append_ne_nil_of_right_ne_nil u (cons_ne_nil x [])
  have ht_lt : (largestRepeatedSuffix w).length < w.length := length_largestRepeatedSuffix_lt hw_ne
  have hp_suf_t : w.drop (w.length - k) <:+ largestRepeatedSuffix w :=
    isSuffix_of_isSuffix_length_le (drop_suffix _ _) (isRepeatedSuffix_largestRepeatedSuffix w).1
      (by rw [length_drop]; omega)
  have hp_rs : IsRepeatedSuffix (w.drop (w.length - k)) w :=
    (isRepeatedSuffix_largestRepeatedSuffix w).of_isSuffix hp_suf_t
  rw [isRepeatedSuffix_iff, dropLast_concat] at hp_rs
  rcases hp_rs.2 with ⟨a, b, hab⟩
  set p := w.drop (w.length - k)
  have hp_len : p.length = k := by rw [length_drop]; omega
  refine ⟨k + b.length + 1, by omega, ?_, ?_⟩
  · have hu_len : u.length = a.length + k + b.length := by
      have := congrArg length hab; simp only [length_append, hp_len] at this; omega
    simp only [w, length_append, length_singleton]; omega
  · have hw_eq : w = a ++ (p ++ (b ++ [x])) := by simp only [w, ← hab, append_assoc]
    have hm_sub : w.length - (k + b.length + 1) = a.length := by
      have := congrArg length hw_eq
      simp only [length_append, hp_len, length_singleton] at this
      omega
    rw [hm_sub, hw_eq, drop_left]
    exact prefix_append p (b ++ [x])

private lemma novelClosedSuffix_props {u : List α} {x : α} {k : ℕ}
    (hk1 : 1 ≤ k) (hkt : k ≤ (largestRepeatedSuffix (u ++ [x])).length) :
    2 ≤ (novelClosedSuffix (u ++ [x]) k).length ∧
      IsProperBifix ((u ++ [x]).drop ((u ++ [x]).length - k)) (novelClosedSuffix (u ++ [x]) k) ∧
      IsClosedWord (novelClosedSuffix (u ++ [x]) k) ∧
      longestBorder (novelClosedSuffix (u ++ [x]) k) = (u ++ [x]).drop ((u ++ [x]).length - k) ∧
      (longestBorder (novelClosedSuffix (u ++ [x]) k)).length = k := by
  set w := u ++ [x]
  have hw_ne : w ≠ [] := append_ne_nil_of_right_ne_nil u (cons_ne_nil x [])
  have ht_lt : (largestRepeatedSuffix w).length < w.length := length_largestRepeatedSuffix_lt hw_ne
  have hm_mem := Nat.sInf_mem (novelClosedSuffix_nonempty_set hk1 hkt)
  set m₀ := novelClosedSuffixLen w k
  set β := novelClosedSuffix w k
  set p := w.drop (w.length - k)
  have hm_gt : k < m₀ := hm_mem.1
  have hm_le : m₀ ≤ w.length := hm_mem.2.1
  have hβ_len : β.length = m₀ := by dsimp only [β, novelClosedSuffix]; rw [length_drop]; omega
  have hp_len : p.length = k := by dsimp only [p]; rw [length_drop]; omega
  have hp_suf : p <:+ β := by
    have h1 : β.drop (β.length - k) = p := by
      rw [hβ_len]
      dsimp only [β, novelClosedSuffix, p]
      rw [drop_drop]; congr 1; omega
    rw [← h1]; exact drop_suffix _ _
  have hp_bifix : IsProperBifix p β :=
    ⟨ne_nil_of_length_pos (by omega), by omega, hm_mem.2.2, hp_suf⟩
  have hp_no_int : ¬ OccursInternally p β := by
    rintro ⟨a, b, ha, hb, hab⟩
    have hb_pos : 0 < b.length := length_pos_of_ne_nil hb
    have ha_pos : 0 < a.length := length_pos_of_ne_nil ha
    set m' := k + b.length
    have hm'_lt : m' < m₀ := by
      have := congrArg length hab; simp only [length_append, hp_len, hβ_len] at this; omega
    have hm'_mem : m' ∈ { m : ℕ | k < m ∧ m ≤ w.length ∧ p <+: w.drop (w.length - m) } := by
      refine ⟨by omega, by omega, ?_⟩
      have hdrop_m' : w.drop (w.length - m') = p ++ b := by
        have h2 : w.drop (w.length - m') = β.drop (β.length - m') := by
          rw [hβ_len]
          dsimp only [β, novelClosedSuffix]
          rw [drop_drop]; congr 1; omega
        rw [h2, ← hab]
        have hsub : (a ++ p ++ b).length - m' = a.length := by
          simp only [length_append, hp_len]; omega
        rw [hsub, append_assoc, drop_left]
      rw [hdrop_m']; exact prefix_append p b
    exact Nat.not_lt.mpr (Nat.sInf_le hm'_mem) hm'_lt
  have heq_lb := (eq_longestBorder_of_isProperBifix_not_occursInternally hp_bifix hp_no_int).symm
  exact ⟨by omega, hp_bifix, Or.inr ⟨p, hp_bifix, hp_no_int⟩, heq_lb, by rw [heq_lb, hp_len]⟩

/-- Exact right-extension step formula for long closed factors: appending a single letter `x` to any
finite word `u` increases `longClosedFactorCount` by `|t| - |z|`, where `t` is the largest repeated
suffix of `u ++ [x]` and `z` is the largest repeated suffix of `t`. -/
theorem longClosedFactorCount_append_singleton (u : List α) (x : α) :
    longClosedFactorCount (u ++ [x]) =
      longClosedFactorCount u +
        ((largestRepeatedSuffix (u ++ [x])).length -
          (largestRepeatedSuffix (largestRepeatedSuffix (u ++ [x]))).length) := by
  set w := u ++ [x]
  set t := largestRepeatedSuffix w
  set z := largestRepeatedSuffix t
  have hw_ne : w ≠ [] := append_ne_nil_of_right_ne_nil u (cons_ne_nil x [])
  have hw_dropLast : w.dropLast = u := dropLast_concat
  have hsub_u_w : longClosedFactors u ⊆ longClosedFactors w := fun v hv ↦
    ⟨hv.1.trans ⟨[], [x], rfl⟩, hv.2⟩
  let D : Set (List α) := longClosedFactors w \ longClosedFactors u
  have hunion : longClosedFactors w = longClosedFactors u ∪ D :=
    (Set.union_sdiff_cancel hsub_u_w).symm
  have hdisj : _root_.Disjoint (longClosedFactors u) D := disjoint_sdiff_self_right
  have hD_fin : D.Finite := (longClosedFactors_finite w).subset Set.sdiff_subset
  rw [longClosedFactorCount_def, longClosedFactorCount_def, hunion,
    Set.ncard_union_eq hdisj (longClosedFactors_finite u) hD_fin]
  congr 1
  have hmem_D : ∀ v : List α,
      v ∈ D ↔ v <:+ w ∧ 2 ≤ v.length ∧ IsClosedWord v ∧ ¬ (v <:+: u) := by
    intro v
    simp only [D, Set.mem_sdiff, longClosedFactors, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨⟨s, r, hsr⟩, h2, hcl⟩, hnot⟩
      have hnot_inf : ¬ (v <:+: u) := fun hinf ↦ hnot ⟨hinf, h2, hcl⟩
      rcases eq_nil_or_concat r with rfl | ⟨r', b, rfl⟩
      · rw [append_nil] at hsr; exact ⟨⟨s, hsr⟩, h2, hcl, hnot_inf⟩
      · exfalso
        rw [concat_eq_append] at hsr
        have hsr' : (s ++ v ++ r') ++ [b] = u ++ [x] := by simp only [w, ← hsr, append_assoc]
        exact hnot_inf ⟨s, r', append_inj_left' hsr' rfl⟩
    · rintro ⟨hsuf, h2, hcl, hnot_inf⟩
      exact ⟨⟨hsuf.isInfix, h2, hcl⟩, fun h ↦ hnot_inf h.1⟩
  have hv_bounds : ∀ v ∈ D,
      z.length + 1 ≤ (longestBorder v).length ∧ (longestBorder v).length ≤ t.length := by
    intro v hv
    rcases (hmem_D v).mp hv with ⟨hsuf, h2, hcl, hnot_inf⟩
    rcases (isClosedWord_iff_longestBorder_of_two_le_length h2).mp hcl with ⟨hlb, hno⟩
    set p := longestBorder v
    have hp_inf_u : p <:+: u := by
      have hdl_suf_u : v.dropLast <:+ u := by
        rcases hsuf with ⟨s, hs⟩
        rw [← hw_dropLast, ← hs, dropLast_append_of_ne_nil (ne_nil_of_length_pos (by omega))]
        exact suffix_append _ _
      exact hlb.isRepeatedSuffix.2.trans hdl_suf_u.isInfix
    have hp_rs : IsRepeatedSuffix p w := ⟨hlb.isSuffix.trans hsuf, by rwa [hw_dropLast]⟩
    have hp_le_t : p.length ≤ t.length := length_le_length_largestRepeatedSuffix hp_rs
    refine ⟨?_, hp_le_t⟩
    by_contra hlt_z
    have hp_le_z : p.length ≤ z.length := by omega
    have ht_lt_v : t.length < v.length := by
      by_contra hle_v
      have hv_suf_t : v <:+ t :=
        isSuffix_of_isSuffix_length_le hsuf (isRepeatedSuffix_largestRepeatedSuffix w).1 (by omega)
      have ht_inf_u : t <:+: u := by
        have := (isRepeatedSuffix_largestRepeatedSuffix w).2; rwa [hw_dropLast] at this
      exact hnot_inf (hv_suf_t.isInfix.trans ht_inf_u)
    rcases isSuffix_of_isSuffix_length_le (isRepeatedSuffix_largestRepeatedSuffix w).1 hsuf
        (le_of_lt ht_lt_v) with ⟨q, hq⟩
    have hq_ne : q ≠ [] := by
      intro hnil; rw [hnil, nil_append] at hq; subst hq; exact Nat.lt_irrefl _ ht_lt_v
    have hp_suf_z : p <:+ z :=
      isSuffix_of_isSuffix_length_le
        (isRepeatedSuffix_iff_isSuffix_largestRepeatedSuffix.mp hp_rs)
        (isRepeatedSuffix_largestRepeatedSuffix t).1 hp_le_z
    rcases ((isRepeatedSuffix_largestRepeatedSuffix t).of_isSuffix hp_suf_z).2 with ⟨a, b, hab⟩
    have ht_ne : t ≠ [] := ne_nil_of_length_pos (lt_of_lt_of_le hlb.length_pos hp_le_t)
    have ht_eq : t = a ++ p ++ (b ++ [t.getLast ht_ne]) := by
      have := (dropLast_append_getLast ht_ne).symm
      rw [← hab] at this; simpa only [append_assoc] using this
    refine hno ⟨q ++ a, b ++ [t.getLast ht_ne], by simp [hq_ne], by simp, ?_⟩
    calc (q ++ a) ++ p ++ (b ++ [t.getLast ht_ne])
        = q ++ (a ++ p ++ (b ++ [t.getLast ht_ne])) := by simp only [append_assoc]
      _ = q ++ t := by rw [← ht_eq]
      _ = v := hq
  let I : Set ℕ := Set.Icc (z.length + 1) t.length
  have hI_card : I.ncard = t.length - z.length := by
    dsimp only [I]; rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]; omega
  rw [← hI_card]
  symm
  refine Set.ncard_congr (fun k _ ↦ novelClosedSuffix w k) ?_ ?_ ?_
  · intro k hk
    rcases Set.mem_Icc.mp hk with ⟨hk_lo, hk_hi⟩
    obtain ⟨hβ2, hp_bifix, hβ_cl, _, _⟩ := novelClosedSuffix_props (u := u) (x := x) (by omega)
      hk_hi
    set β := novelClosedSuffix w k
    set p := w.drop (w.length - k)
    have ht_lt : t.length < w.length := length_largestRepeatedSuffix_lt hw_ne
    have hp_len : p.length = k := by dsimp only [p]; rw [length_drop]; omega
    refine (hmem_D β).mpr ⟨drop_suffix _ _, hβ2, hβ_cl, fun hβ_u ↦ ?_⟩
    have hβ_rs : IsRepeatedSuffix β w := ⟨drop_suffix _ _, by rwa [hw_dropLast]⟩
    have hβ_suf_t : β <:+ t := isRepeatedSuffix_iff_isSuffix_largestRepeatedSuffix.mp hβ_rs
    have hdl_suf_tdl : β.dropLast <:+ t.dropLast := by
      rcases hβ_suf_t with ⟨s, hs⟩
      rw [← hs, dropLast_append_of_ne_nil (ne_nil_of_length_pos (by omega))]
      exact suffix_append _ _
    have hp_rs_t : IsRepeatedSuffix p t :=
      ⟨hp_bifix.isSuffix.trans hβ_suf_t, hp_bifix.isRepeatedSuffix.2.trans hdl_suf_tdl.isInfix⟩
    have hk_le_z : k ≤ z.length := hp_len ▸ length_le_length_largestRepeatedSuffix hp_rs_t
    omega
  · intro k₁ k₂ hk₁ hk₂ heq
    have h1 := (novelClosedSuffix_props (u := u) (x := x)
      (by have := (Set.mem_Icc.mp hk₁).1; omega) (Set.mem_Icc.mp hk₁).2).2.2.2.2
    have h2 := (novelClosedSuffix_props (u := u) (x := x)
      (by have := (Set.mem_Icc.mp hk₂).1; omega) (Set.mem_Icc.mp hk₂).2).2.2.2.2
    rw [← h1, heq, h2]
  · intro v hv
    have hbds := hv_bounds v hv
    set k := (longestBorder v).length
    refine ⟨k, Set.mem_Icc.mpr hbds, ?_⟩
    rcases (hmem_D v).mp hv with ⟨hsuf, h2, hcl, _⟩
    rcases (isClosedWord_iff_longestBorder_of_two_le_length h2).mp hcl with ⟨hlb, hno⟩
    have hv_drop : w.drop (w.length - v.length) = v := by
      rcases hsuf with ⟨s, hs⟩
      conv_lhs => rw [← hs]
      rw [length_append, Nat.add_sub_cancel_right, drop_left]
    have hp_eq : w.drop (w.length - k) = longestBorder v := by
      rcases hlb.isSuffix.trans hsuf with ⟨s, hs⟩
      conv_lhs => rw [← hs]
      have hsub : s.length + (longestBorder v).length - k = s.length := by omega
      rw [length_append, hsub, drop_left]
    have hv_in_set : v.length ∈ { m : ℕ | k < m ∧ m ≤ w.length ∧
        w.drop (w.length - k) <+: w.drop (w.length - m) } := by
      refine ⟨hlb.length_lt, hsuf.length_le, ?_⟩
      rw [hp_eq, hv_drop]; exact hlb.isPrefix
    have hm₀_le : novelClosedSuffixLen w k ≤ v.length := Nat.sInf_le hv_in_set
    have hm₀_mem := Nat.sInf_mem (novelClosedSuffix_nonempty_set (by omega) hbds.2)
    have hm₀_eq : novelClosedSuffixLen w k = v.length := by
      by_contra hne
      have hm₀_lt : novelClosedSuffixLen w k < v.length := lt_of_le_of_ne hm₀_le hne
      set β := novelClosedSuffix w k
      have hβ_len : β.length = novelClosedSuffixLen w k := by
        dsimp only [β, novelClosedSuffix]; rw [length_drop]; have := hsuf.length_le; omega
      have hβ_suf_v : β <:+ v :=
        isSuffix_of_isSuffix_length_le (drop_suffix _ _) hsuf (by rw [hβ_len]; omega)
      rcases hβ_suf_v with ⟨c, hc⟩
      have hc_ne : c ≠ [] := by
        intro hnil; rw [hnil, nil_append] at hc
        have hlen_eq := congrArg length hc; rw [hβ_len] at hlen_eq; omega
      have hp_pref_β : longestBorder v <+: β := hp_eq ▸ hm₀_mem.2.2
      rcases hp_pref_β with ⟨d, hd⟩
      have hd_ne : d ≠ [] := by
        intro hnil; rw [hnil, append_nil] at hd
        have hlen_eq := congrArg length hd; rw [hβ_len] at hlen_eq
        have hm₀_gt : k < novelClosedSuffixLen w k := hm₀_mem.1; omega
      exact hno ⟨c, d, hc_ne, hd_ne, by rw [append_assoc, hd, hc]⟩
    simp only [novelClosedSuffix, hm₀_eq, hv_drop]

/-- Same-alphabet right-extension step formula for `closedFactorCount`: if `x ∈ u` (so `u` and
`u ++ [x]` have the same letter set), then `Cl(u ++ [x]) = Cl(u) + (|t| - |z|)`. -/
theorem closedFactorCount_append_singleton_of_mem {u : List α} {x : α} (hx : x ∈ u) :
    closedFactorCount (u ++ [x]) =
      closedFactorCount u +
        ((largestRepeatedSuffix (u ++ [x])).length -
          (largestRepeatedSuffix (largestRepeatedSuffix (u ++ [x]))).length) := by
  have hmem : { a : α | a ∈ u ++ [x] } = { a : α | a ∈ u } := by
    ext a; simp only [Set.mem_ofPred_eq, mem_append, mem_singleton]
    exact ⟨by rintro (h | rfl) <;> assumption, Or.inl⟩
  rw [closedFactorCount_eq_add, closedFactorCount_eq_add, longClosedFactorCount_append_singleton,
    shortClosedFactorCount_eq_ncard_add_one, shortClosedFactorCount_eq_ncard_add_one, hmem]
  omega

/-- Weakened right-extension upper bound: if `x ∈ u`, then
`Cl(u ++ [x]) - Cl(u) ≤ |largestRepeatedSuffix (u ++ [x])|`. -/
theorem closedFactorCount_append_singleton_sub_le {u : List α} {x : α} (hx : x ∈ u) :
    closedFactorCount (u ++ [x]) - closedFactorCount u ≤
      (largestRepeatedSuffix (u ++ [x])).length := by
  rw [closedFactorCount_append_singleton_of_mem hx]; omega

/-- Same-alphabet left-extension step formula for `closedFactorCount`: if `x ∈ u` (so `u` and
`x :: u` have the same letter set), then `Cl(x :: u) = Cl(u) + (|p| - |q|)`. -/
theorem closedFactorCount_cons_of_mem {u : List α} {x : α} (hx : x ∈ u) :
    closedFactorCount (x :: u) =
      closedFactorCount u +
        ((largestRepeatedPrefix (x :: u)).length -
          (largestRepeatedPrefix (largestRepeatedPrefix (x :: u))).length) := by
  have hstep := closedFactorCount_append_singleton_of_mem (mem_reverse.mpr hx)
  have hcons_rev : (x :: u).reverse = u.reverse ++ [x] := reverse_cons
  rw [← closedFactorCount_reverse (x :: u), hcons_rev, hstep, closedFactorCount_reverse]
  congr 2 <;> simp [largestRepeatedPrefix, hcons_rev]

/-- New-letter right-extension step formula: if `x ∉ u`, then `Cl(u ++ [x]) = Cl(u) + 1`. -/
theorem closedFactorCount_append_singleton_of_not_mem {u : List α} {x : α} (hx : x ∉ u) :
    closedFactorCount (u ++ [x]) = closedFactorCount u + 1 := by
  have ht_nil : largestRepeatedSuffix (u ++ [x]) = [] := by
    by_contra hne
    have hrs := isRepeatedSuffix_largestRepeatedSuffix (u ++ [x])
    rw [isRepeatedSuffix_iff, dropLast_concat] at hrs
    rcases eq_nil_or_concat (largestRepeatedSuffix (u ++ [x])) with hnil | ⟨t', c, ht_eq⟩
    · exact hne hnil
    · rcases hrs.1 with ⟨s, hs⟩
      rw [ht_eq, concat_eq_append, ← append_assoc] at hs
      have hc_eq : c = x := by simpa using append_inj_right' hs rfl
      have hmem_t : x ∈ largestRepeatedSuffix (u ++ [x]) := by
        simp [ht_eq, concat_eq_append, hc_eq]
      rcases hrs.2 with ⟨a, b, hab⟩
      exact hx (by rw [← hab]; simp [hmem_t])
  have hmem_set : { a : α | a ∈ u ++ [x] } = insert x { a : α | a ∈ u } := by
    ext a; simp [or_comm]
  rw [closedFactorCount_eq_add, closedFactorCount_eq_add, longClosedFactorCount_append_singleton,
    ht_nil, largestRepeatedSuffix_nil, length_nil, Nat.sub_zero, add_zero,
    shortClosedFactorCount_eq_ncard_add_one, shortClosedFactorCount_eq_ncard_add_one, hmem_set,
    Set.ncard_insert_of_notMem hx (finite_mem_set u)]
  omega

/-- New-letter left-extension step formula: if `x ∉ u`, then `Cl(x :: u) = Cl(u) + 1`. -/
theorem closedFactorCount_cons_of_not_mem {u : List α} {x : α} (hx : x ∉ u) :
    closedFactorCount (x :: u) = closedFactorCount u + 1 := by
  rw [← closedFactorCount_reverse (x :: u), reverse_cons,
    closedFactorCount_append_singleton_of_not_mem (by simpa using hx), closedFactorCount_reverse]

end ClosedFactorCountsAndSteps

section Witnesses

/-- Concrete witness: `[0, 1, 0]` over `Fin 2` is closed with longest border `[0]`. -/
lemma isClosedWord_zero_one_zero : IsClosedWord ([0, 1, 0] : List (Fin 2)) := by
  decide

/-- Concrete witness: `[0, 1, 0, 0]` over `Fin 2` is not closed (its only border `[0]` occurs
internally at index `2`). -/
lemma not_isClosedWord_zero_one_zero_zero : ¬ IsClosedWord ([0, 1, 0, 0] : List (Fin 2)) := by
  decide

/-- Exact closed-factor count on the length-`5` binary word `[false, true, false, false, true]`:
`Cl(abaab) = 7`. -/
theorem closedFactorCount_abaab :
    closedFactorCount [false, true, false, false, true] = 7 := by
  rw [closedFactorCount_eq_card_closedFactorsFinset]
  decide

end Witnesses

end List

namespace InfiniteWord

section ClosedRich

variable {α β : Type*}

/-- The set of closed-factor density ratios `Cl(w) / |w|^2` over all nonempty factors `w` of a
right-infinite word `u : ℕ → α`. -/
def closedRichRatioSet (u : ℕ → α) : Set ℝ :=
  { r : ℝ | ∃ w : List α, List.IsFactorOfInf w u ∧ 1 ≤ w.length ∧
    r = (List.closedFactorCount w : ℝ) / (w.length : ℝ) ^ 2 }

lemma closedRichRatioSet_nonempty (u : ℕ → α) : (closedRichRatioSet u).Nonempty :=
  ⟨(List.closedFactorCount (List.infPrefix u 1) : ℝ) / ((List.infPrefix u 1).length : ℝ) ^ 2,
    List.infPrefix u 1, List.isFactorOfInf_infPrefix u 1, by simp, rfl⟩

lemma bddBelow_closedRichRatioSet (u : ℕ → α) : BddBelow (closedRichRatioSet u) :=
  ⟨0, by rintro _ ⟨w, _, _, rfl⟩; positivity⟩

/-- The closed-rich constant `C_u = inf { Cl(w) / |w|^2 : w ∈ Fac(u), |w| ≥ 1 }` of a
right-infinite word `u : ℕ → α`. -/
noncomputable def closedRichConstant (u : ℕ → α) : ℝ :=
  sInf (closedRichRatioSet u)

lemma closedRichConstant_def (u : ℕ → α) :
    closedRichConstant u =
      sInf { r : ℝ | ∃ w : List α, List.IsFactorOfInf w u ∧ 1 ≤ w.length ∧
        r = (List.closedFactorCount w : ℝ) / (w.length : ℝ) ^ 2 } := rfl

/-- `closedRichConstant u` is always nonnegative. -/
theorem closedRichConstant_nonneg (u : ℕ → α) : 0 ≤ closedRichConstant u :=
  Real.sInf_nonneg fun _ ⟨_, _, _, h⟩ ↦ h ▸ by positivity

/-- Every nonempty factor `w` of `u` gives an upper bound `C_u ≤ Cl(w) / |w|^2`. -/
theorem closedRichConstant_le_of_isFactorOfInf {u : ℕ → α} {w : List α}
    (hw : List.IsFactorOfInf w u) (hlen : 1 ≤ w.length) :
    closedRichConstant u ≤ (List.closedFactorCount w : ℝ) / (w.length : ℝ) ^ 2 :=
  csInf_le (bddBelow_closedRichRatioSet u) ⟨w, hw, hlen, rfl⟩

/-- Conversely, `c ≤ C_u` iff `c * |w|^2 ≤ Cl(w)` for every factor `w` of `u`. -/
theorem le_closedRichConstant_iff {u : ℕ → α} {c : ℝ} :
    c ≤ closedRichConstant u ↔
      ∀ w : List α, List.IsFactorOfInf w u →
        c * (w.length : ℝ) ^ 2 ≤ (List.closedFactorCount w : ℝ) := by
  rw [closedRichConstant, le_csInf_iff (bddBelow_closedRichRatioSet u)
    (closedRichRatioSet_nonempty u)]
  constructor
  · intro h w hw
    rcases Nat.eq_zero_or_pos w.length with h0 | hpos
    · rw [List.length_eq_zero_iff.mp h0]; simp
    · have hpos_sq : (0 : ℝ) < (w.length : ℝ) ^ 2 := by positivity
      exact (le_div_iff₀ hpos_sq).mp (h _ ⟨w, hw, hpos, rfl⟩)
  · rintro h _ ⟨w, hw, hlen, rfl⟩
    have hpos_sq : (0 : ℝ) < (w.length : ℝ) ^ 2 := by positivity
    exact (le_div_iff₀ hpos_sq).mpr (h w hw)

/-- Universal upper bound `C_u ≤ 1` for every right-infinite word `u`. -/
theorem closedRichConstant_le_one (u : ℕ → α) : closedRichConstant u ≤ 1 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨N, hN⟩ := exists_nat_gt (3 / (closedRichConstant u - 1))
  set n := max N 3
  have hn_pos : 1 ≤ n := by omega
  have hle_rat := closedRichConstant_le_of_isFactorOfInf (List.isFactorOfInf_infPrefix u n)
    (by simp [hn_pos])
  have hcl_le := List.closedFactorCount_le_slice_bound (List.infPrefix u n)
  rw [List.length_infPrefix] at hle_rat hcl_le
  have hcl_real : (List.closedFactorCount (List.infPrefix u n) : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
    exact_mod_cast hcl_le
  have h1 : closedRichConstant u * (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by
    have := (le_div_iff₀ (show (0 : ℝ) < (n : ℝ) ^ 2 by positivity)).mp hle_rat
    linarith
  have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right N 3)
  have hn_gt : 3 / (closedRichConstant u - 1) < (n : ℝ) :=
    lt_of_lt_of_le hN (by exact_mod_cast (le_max_left N 3))
  have h2 : 3 < (n : ℝ) * (closedRichConstant u - 1) :=
    (div_lt_iff₀ (by linarith)).mp hn_gt
  nlinarith

/-- A right-infinite word `u : ℕ → α` is closed-rich if `0 < closedRichConstant u`. -/
def IsClosedRich (u : ℕ → α) : Prop := 0 < closedRichConstant u

lemma isClosedRich_def (u : ℕ → α) : IsClosedRich u = (0 < closedRichConstant u) := rfl

@[grind =] lemma isClosedRich_iff {u : ℕ → α} :
    IsClosedRich u ↔ 0 < closedRichConstant u := Iff.rfl

/-- Equivalence between `IsClosedRich u` (`0 < C_u` via `sInf`) and the existence of a positive
constant `c > 0` such that `Cl(w) ≥ c |w|^2` for every factor `w` of `u`. -/
theorem isClosedRich_iff_exists_pos_lower_bound {u : ℕ → α} :
    IsClosedRich u ↔
      ∃ c : ℝ, 0 < c ∧ ∀ w : List α, List.IsFactorOfInf w u →
        c * (w.length : ℝ) ^ 2 ≤ (List.closedFactorCount w : ℝ) :=
  ⟨fun hpos ↦ ⟨closedRichConstant u, hpos, le_closedRichConstant_iff.mp (le_refl _)⟩,
    fun ⟨_, hc, hbound⟩ ↦ lt_of_lt_of_le hc (le_closedRichConstant_iff.mpr hbound)⟩

/-- Supremum characterization of `closedRichConstant u`:
`C_u = sup { c : ℝ | ∀ w ∈ Fac(u), Cl(w) ≥ c |w|^2 }`. -/
theorem closedRichConstant_eq_sSup (u : ℕ → α) :
    closedRichConstant u =
      sSup { c : ℝ | ∀ w : List α, List.IsFactorOfInf w u →
        c * (w.length : ℝ) ^ 2 ≤ (List.closedFactorCount w : ℝ) } := by
  set S := { c : ℝ | ∀ w : List α, List.IsFactorOfInf w u →
    c * (w.length : ℝ) ^ 2 ≤ (List.closedFactorCount w : ℝ) }
  have hmem : ∀ c : ℝ, c ∈ S ↔ c ≤ closedRichConstant u := fun _ ↦ le_closedRichConstant_iff.symm
  refine le_antisymm (le_csSup ⟨closedRichConstant u, fun c hc ↦ (hmem c).mp hc⟩
      ((hmem _).mpr (le_refl _)))
    (csSup_le ⟨0, (hmem 0).mpr (closedRichConstant_nonneg u)⟩ fun c hc ↦ (hmem c).mp hc)

/-- `closedRichConstant` is invariant under injective letter renamings `f : α → β`. -/
theorem closedRichConstant_comp_of_injective {f : α → β} (hf : Function.Injective f)
    (u : ℕ → α) : closedRichConstant (f ∘ u) = closedRichConstant u := by
  have hset : closedRichRatioSet (f ∘ u) = closedRichRatioSet u := by
    ext r; simp only [closedRichRatioSet, Set.mem_ofPred_eq]; constructor
    · rintro ⟨w', hw', hlen', rfl⟩
      obtain ⟨w, hw, rfl⟩ := List.isFactorOfInf_comp_iff.mp hw'
      rw [List.length_map] at hlen'
      rw [List.length_map, List.closedFactorCount_map_of_injective hf]
      exact ⟨w, hw, hlen', rfl⟩
    · rintro ⟨w, hw, hlen, rfl⟩
      refine ⟨w.map f, hw.map_comp f, by simpa using hlen, ?_⟩
      rw [List.length_map, List.closedFactorCount_map_of_injective hf]
  simp only [closedRichConstant, hset]

/-- `IsClosedRich` is invariant under injective letter renamings `f : α → β`. -/
theorem isClosedRich_comp_iff_of_injective {f : α → β} (hf : Function.Injective f)
    {u : ℕ → α} : IsClosedRich (f ∘ u) ↔ IsClosedRich u := by
  simp only [isClosedRich_iff, closedRichConstant_comp_of_injective hf]

/-- The set of closed-rich constants of all closed-rich infinite words over finite alphabets. -/
def closedRichConstantSet : Set ℝ :=
  { c : ℝ | ∃ (k : ℕ) (u : ℕ → Fin k), IsClosedRich u ∧ c = closedRichConstant u }

lemma bddAbove_closedRichConstantSet : BddAbove closedRichConstantSet :=
  ⟨1, by rintro _ ⟨_, u, _, rfl⟩; exact closedRichConstant_le_one u⟩

/-- The supremum `C_sup` of closed-rich constants over all closed-rich infinite words on finite
alphabets. -/
noncomputable def closedRichSup : ℝ := sSup closedRichConstantSet

lemma closedRichSup_def :
    closedRichSup =
      sSup { c : ℝ | ∃ (k : ℕ) (u : ℕ → Fin k), IsClosedRich u ∧ c = closedRichConstant u } := rfl

/-- `closedRichSup` is nonnegative. -/
theorem closedRichSup_nonneg : 0 ≤ closedRichSup :=
  Real.sSup_nonneg fun _ ⟨_, u, _, h⟩ ↦ h ▸ closedRichConstant_nonneg u

/-- Universal upper bound `closedRichSup ≤ 1`. -/
theorem closedRichSup_le_one : closedRichSup ≤ 1 := by
  by_cases hne : closedRichConstantSet.Nonempty
  · exact csSup_le hne fun _ ⟨_, u, _, h⟩ ↦ h ▸ closedRichConstant_le_one u
  · rw [closedRichSup, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; norm_num

/-- Every closed-rich infinite word `u : ℕ → α` over a finite alphabet `[Finite α]` satisfies
`closedRichConstant u ≤ closedRichSup`. -/
theorem le_closedRichSup_of_isClosedRich [Finite α] {u : ℕ → α} (hu : IsClosedRich u) :
    closedRichConstant u ≤ closedRichSup := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  have heq : closedRichConstant (e ∘ u) = closedRichConstant u :=
    closedRichConstant_comp_of_injective e.injective u
  have hu' : IsClosedRich (e ∘ u) := (isClosedRich_comp_iff_of_injective e.injective).mpr hu
  rw [← heq]
  exact le_csSup bddAbove_closedRichConstantSet ⟨k, e ∘ u, hu', rfl⟩

/-- Any real bound `B ≥ 0` bounding `closedRichConstant u` for all closed-rich infinite words over
finite alphabets also bounds `closedRichSup`. -/
theorem closedRichSup_le_of_forall_le {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ (k : ℕ) (u : ℕ → Fin k), IsClosedRich u → closedRichConstant u ≤ B) :
    closedRichSup ≤ B := by
  by_cases hne : closedRichConstantSet.Nonempty
  · exact csSup_le hne fun _ ⟨k, u, hu, h⟩ ↦ h ▸ hB k u hu
  · rw [closedRichSup, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact hB0

end ClosedRich

end InfiniteWord
