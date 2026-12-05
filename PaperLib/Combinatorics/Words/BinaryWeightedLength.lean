module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Nat.Fib.Basic

import Mathlib.Data.Nat.Choose.Basic

/-!
# Binary Weighted Word Length, Adjacent 01-Pairs, and Finset Partitions

This module develops binary letter multiplicities (`false` representing `0` and `true`
representing `1`), the $(2, 1)$-weighted length $2 N_0(\alpha) + N_1(\alpha)$, the adjacent
`(0, 1)` subword counter `List.countZeroOnePairs`, and finite enumeration sets of binary words
indexed by length, exact letter counts, and weighted length.

## Main declarations

- `List.binaryZeroCount`, `List.binaryOneCount`, `List.weightedLength`: counts of `false` and
  `true` letters and the $(2, 1)$-weighted length on `List Bool`, with evaluation, concatenation,
  reversal, replication, `dropLast`/`getLast`, and rightmost-`false` block decomposition.
- `List.countZeroOnePairs`: count of adjacent `(false, true)` occurrences in a binary word, with
  recursive unfolding lemmas, append formulas at `[false]` and `[true]`, replicate vanishing,
  and upper bounds by `binaryZeroCount` and `binaryOneCount`.
- `List.binaryWordsOfLength`: inductive finite set of binary words of length `n`, with
  membership characterization, cardinality `2 ^ n`, prefix/suffix sum recurrences, and fiber
  decomposition by letter counts.
- `List.binaryWordsOfCounts`: finite set of binary words with exact counts `(n₀, n₁)`, with
  membership characterization, binomial cardinality `(n₀ + n₁).choose n₀`, trailing-letter
  decomposition, trailing-`true` bijection, and rightmost-`false` block sum identity.
- `List.binaryWordsOfWeightedLength`: finite set of binary words of weighted length `k`, with
  membership characterization, fiber decomposition into `binaryWordsOfCounts`, Fibonacci prefix
  recurrence, and exact cardinality `Nat.fib (k + 1)`.
-/

public section

namespace List

section CountsAndWeightedLength

/-- The number of `false` (`0`) entries in a binary word `α : List Bool`. -/
def binaryZeroCount (α : List Bool) : ℕ := α.count false

/-- The number of `true` (`1`) entries in a binary word `α : List Bool`. -/
def binaryOneCount (α : List Bool) : ℕ := α.count true

/-- The `(2, 1)`-weighted length `2 * α.binaryZeroCount + α.binaryOneCount` of `α`. -/
def weightedLength (α : List Bool) : ℕ := 2 * α.binaryZeroCount + α.binaryOneCount

/-- Definitional unfolding of `List.binaryZeroCount`. -/
theorem binaryZeroCount_def (α : List Bool) : α.binaryZeroCount = α.count false := by
  rw [binaryZeroCount]

/-- Definitional unfolding of `List.binaryOneCount`. -/
theorem binaryOneCount_def (α : List Bool) : α.binaryOneCount = α.count true := by
  rw [binaryOneCount]

/-- Definitional unfolding of `List.weightedLength`. -/
theorem weightedLength_def (α : List Bool) :
    α.weightedLength = 2 * α.binaryZeroCount + α.binaryOneCount := by
  rw [weightedLength]

@[simp] theorem binaryZeroCount_nil : ([] : List Bool).binaryZeroCount = 0 := by
  simp [binaryZeroCount]

@[simp] theorem binaryZeroCount_cons_false (α : List Bool) :
    (false :: α).binaryZeroCount = α.binaryZeroCount + 1 := by simp [binaryZeroCount]

@[simp] theorem binaryZeroCount_cons_true (α : List Bool) :
    (true :: α).binaryZeroCount = α.binaryZeroCount := by simp [binaryZeroCount]

@[simp] theorem binaryZeroCount_append (α β : List Bool) :
    (α ++ β).binaryZeroCount = α.binaryZeroCount + β.binaryZeroCount := by
  simp [binaryZeroCount, List.count_append]

@[simp] theorem binaryZeroCount_reverse (α : List Bool) :
    α.reverse.binaryZeroCount = α.binaryZeroCount := by simp [binaryZeroCount, List.count_reverse]

@[simp] theorem binaryZeroCount_replicate_false (n : ℕ) :
    (List.replicate n false).binaryZeroCount = n := by simp [binaryZeroCount]

@[simp] theorem binaryZeroCount_replicate_true (n : ℕ) :
    (List.replicate n true).binaryZeroCount = 0 := by simp [binaryZeroCount, List.count_replicate]

/-- Number of `false` entries in a constant binary word `List.replicate n b`. -/
theorem binaryZeroCount_replicate (n : ℕ) (b : Bool) :
    (List.replicate n b).binaryZeroCount = if b then 0 else n := by cases b <;> simp

@[simp] theorem binaryOneCount_nil : ([] : List Bool).binaryOneCount = 0 := by
  simp [binaryOneCount]

@[simp] theorem binaryOneCount_cons_false (α : List Bool) :
    (false :: α).binaryOneCount = α.binaryOneCount := by simp [binaryOneCount]

@[simp] theorem binaryOneCount_cons_true (α : List Bool) :
    (true :: α).binaryOneCount = α.binaryOneCount + 1 := by simp [binaryOneCount]

@[simp] theorem binaryOneCount_append (α β : List Bool) :
    (α ++ β).binaryOneCount = α.binaryOneCount + β.binaryOneCount := by
  simp [binaryOneCount, List.count_append]

@[simp] theorem binaryOneCount_reverse (α : List Bool) :
    α.reverse.binaryOneCount = α.binaryOneCount := by simp [binaryOneCount, List.count_reverse]

@[simp] theorem binaryOneCount_replicate_false (n : ℕ) :
    (List.replicate n false).binaryOneCount = 0 := by simp [binaryOneCount, List.count_replicate]

@[simp] theorem binaryOneCount_replicate_true (n : ℕ) :
    (List.replicate n true).binaryOneCount = n := by simp [binaryOneCount]

/-- Number of `true` entries in a constant binary word `List.replicate n b`. -/
theorem binaryOneCount_replicate (n : ℕ) (b : Bool) :
    (List.replicate n b).binaryOneCount = if b then n else 0 := by cases b <;> simp

@[simp] theorem weightedLength_nil : ([] : List Bool).weightedLength = 0 := by
  simp [weightedLength]

@[simp] theorem weightedLength_cons_false (α : List Bool) :
    (false :: α).weightedLength = α.weightedLength + 2 := by simp [weightedLength_def]; omega

@[simp] theorem weightedLength_cons_true (α : List Bool) :
    (true :: α).weightedLength = α.weightedLength + 1 := by simp [weightedLength_def]; omega

@[simp] theorem weightedLength_append (α β : List Bool) :
    (α ++ β).weightedLength = α.weightedLength + β.weightedLength := by
  simp [weightedLength_def]; omega

@[simp] theorem weightedLength_reverse (α : List Bool) :
    α.reverse.weightedLength = α.weightedLength := by simp [weightedLength_def]

@[simp] theorem weightedLength_replicate_false (n : ℕ) :
    (List.replicate n false).weightedLength = 2 * n := by simp [weightedLength_def]

@[simp] theorem weightedLength_replicate_true (n : ℕ) :
    (List.replicate n true).weightedLength = n := by simp [weightedLength_def]

/-- Weighted length of a constant binary word `List.replicate n b`. -/
theorem weightedLength_replicate (n : ℕ) (b : Bool) :
    (List.replicate n b).weightedLength = if b then n else 2 * n := by cases b <;> simp

/-- The `false` and `true` counts of a binary word sum to its length. -/
theorem binaryZeroCount_add_binaryOneCount (α : List Bool) :
    α.binaryZeroCount + α.binaryOneCount = α.length := by
  induction α with
  | nil => simp
  | cons b _ ih => cases b <;> simp <;> omega

/-- The `false` count of a binary word does not exceed its length. -/
theorem binaryZeroCount_le_length (α : List Bool) : α.binaryZeroCount ≤ α.length := by
  have := binaryZeroCount_add_binaryOneCount α; omega

/-- The `true` count of a binary word does not exceed its length. -/
theorem binaryOneCount_le_length (α : List Bool) : α.binaryOneCount ≤ α.length := by
  have := binaryZeroCount_add_binaryOneCount α; omega

/-- The weighted length equals the word length plus the count of `false` entries. -/
theorem weightedLength_eq_length_add_binaryZeroCount (α : List Bool) :
    α.weightedLength = α.length + α.binaryZeroCount := by
  have := binaryZeroCount_add_binaryOneCount α; rw [weightedLength_def]; omega

/-- Every binary word has length at most its weighted length. -/
theorem length_le_weightedLength (α : List Bool) : α.length ≤ α.weightedLength := by
  rw [weightedLength_eq_length_add_binaryZeroCount]; exact Nat.le_add_right _ _

/-- Every binary word has weighted length at most twice its length. -/
theorem weightedLength_le_two_mul_length (α : List Bool) : α.weightedLength ≤ 2 * α.length := by
  rw [weightedLength_eq_length_add_binaryZeroCount]
  have := binaryZeroCount_le_length α; omega

@[simp] theorem weightedLength_eq_zero_iff (α : List Bool) : α.weightedLength = 0 ↔ α = [] := by
  constructor
  · intro h
    have hlen : α.length ≤ 0 := h ▸ length_le_weightedLength α
    exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
  · rintro rfl; simp

@[simp] theorem binaryZeroCount_eq_zero_iff (α : List Bool) :
    α.binaryZeroCount = 0 ↔ false ∉ α := by simp [binaryZeroCount, List.count_eq_zero]

@[simp] theorem binaryOneCount_eq_zero_iff (α : List Bool) :
    α.binaryOneCount = 0 ↔ true ∉ α := by simp [binaryOneCount, List.count_eq_zero]

/-- Dropping a trailing `false` reduces `binaryZeroCount` by `1`. -/
theorem binaryZeroCount_dropLast_of_getLast_eq_false {α : List Bool} (hne : α ≠ [])
    (hl : α.getLast hne = false) :
    α.dropLast.binaryZeroCount + 1 = α.binaryZeroCount := by
  conv_rhs => rw [← List.dropLast_append_getLast hne, hl]; simp

/-- Dropping a trailing `true` leaves `binaryZeroCount` unchanged. -/
theorem binaryZeroCount_dropLast_of_getLast_eq_true {α : List Bool} (hne : α ≠ [])
    (hl : α.getLast hne = true) : α.dropLast.binaryZeroCount = α.binaryZeroCount := by
  conv_rhs => rw [← List.dropLast_append_getLast hne, hl]; simp

/-- Dropping a trailing `true` reduces `binaryOneCount` by `1`. -/
theorem binaryOneCount_dropLast_of_getLast_eq_true {α : List Bool} (hne : α ≠ [])
    (hl : α.getLast hne = true) : α.dropLast.binaryOneCount + 1 = α.binaryOneCount := by
  conv_rhs => rw [← List.dropLast_append_getLast hne, hl]; simp

/-- Dropping a trailing `false` leaves `binaryOneCount` unchanged. -/
theorem binaryOneCount_dropLast_of_getLast_eq_false {α : List Bool} (hne : α ≠ [])
    (hl : α.getLast hne = false) : α.dropLast.binaryOneCount = α.binaryOneCount := by
  conv_rhs => rw [← List.dropLast_append_getLast hne, hl]; simp

/-- Dropping a trailing `false` reduces `weightedLength` by `2`. -/
theorem weightedLength_dropLast_of_getLast_eq_false {α : List Bool} (hne : α ≠ [])
    (hl : α.getLast hne = false) : α.dropLast.weightedLength + 2 = α.weightedLength := by
  conv_rhs => rw [← List.dropLast_append_getLast hne, hl]; simp

/-- Dropping a trailing `true` reduces `weightedLength` by `1`. -/
theorem weightedLength_dropLast_of_getLast_eq_true {α : List Bool} (hne : α ≠ [])
    (hl : α.getLast hne = true) : α.dropLast.weightedLength + 1 = α.weightedLength := by
  conv_rhs => rw [← List.dropLast_append_getLast hne, hl]; simp

/-- A binary word with no `false` entries consists purely of `true` entries. -/
theorem eq_replicate_true_of_zeroCount_eq_zero {α : List Bool} (h : α.binaryZeroCount = 0) :
    α = List.replicate α.length true := by
  rw [binaryZeroCount_eq_zero_iff] at h
  refine List.eq_replicate_iff.mpr ⟨rfl, fun b hb ↦ ?_⟩
  cases b
  · exact absurd hb h
  · rfl

/-- A binary word with no `true` entries consists purely of `false` entries. -/
theorem eq_replicate_false_of_oneCount_eq_zero {α : List Bool} (h : α.binaryOneCount = 0) :
    α = List.replicate α.length false := by
  rw [binaryOneCount_eq_zero_iff] at h
  refine List.eq_replicate_iff.mpr ⟨rfl, fun b hb ↦ ?_⟩
  cases b
  · rfl
  · exact absurd hb h

/-- Any binary word containing at least one `false` splits at its rightmost `false` into
`δ ++ false :: List.replicate m true`. -/
theorem exists_eq_append_false_replicate_true_of_zeroCount_pos {α : List Bool}
    (h : 0 < α.binaryZeroCount) :
    ∃ δ m, α = δ ++ false :: List.replicate m true := by
  induction α with
  | nil => simp at h
  | cons b t ih =>
    by_cases ht : t.binaryZeroCount = 0
    · cases b
      · exact ⟨[], t.length, by simpa using eq_replicate_true_of_zeroCount_eq_zero ht⟩
      · simp [ht] at h
    · obtain ⟨δ, m, rfl⟩ := ih (Nat.pos_of_ne_zero ht)
      exact ⟨b :: δ, m, rfl⟩

/-- Uniqueness of the rightmost-`false` decomposition `δ ++ false :: List.replicate m true`. -/
theorem append_false_replicate_true_inj {δ₁ δ₂ : List Bool} {m₁ m₂ : ℕ}
    (h : δ₁ ++ false :: List.replicate m₁ true = δ₂ ++ false :: List.replicate m₂ true) :
    δ₁ = δ₂ ∧ m₁ = m₂ := by
  have hm : m₁ = m₂ := by
    have hrev := congrArg List.reverse h
    simp only [List.reverse_append, List.reverse_cons, List.reverse_replicate,
      List.append_assoc] at hrev
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hget := congrArg (fun l : List Bool ↦ l[m₁]?) hrev
      have hm1 : (List.replicate m₁ true ++ ([false] ++ δ₁.reverse))[m₁]? = some false := by
        rw [List.getElem?_append_right (by simp)]; simp
      have hm2 : (List.replicate m₂ true ++ ([false] ++ δ₂.reverse))[m₁]? = some true := by
        rw [List.getElem?_append_left (by simpa using hlt)]; simp [hlt]
      rw [hm1, hm2] at hget
      cases hget
    · have hget := congrArg (fun l : List Bool ↦ l[m₂]?) hrev
      have hm1 : (List.replicate m₁ true ++ ([false] ++ δ₁.reverse))[m₂]? = some true := by
        rw [List.getElem?_append_left (by simpa using hgt)]; simp [hgt]
      have hm2 : (List.replicate m₂ true ++ ([false] ++ δ₂.reverse))[m₂]? = some false := by
        rw [List.getElem?_append_right (by simp)]; simp
      rw [hm1, hm2] at hget
      cases hget
  subst hm
  exact ⟨List.append_cancel_right h, rfl⟩

end CountsAndWeightedLength

section ZeroOnePairs

/-- The number of adjacent `(false, true)` occurrences (`01`-subwords) in a binary word. -/
def countZeroOnePairs : List Bool → ℕ
  | [] => 0
  | [_] => 0
  | false :: true :: t => countZeroOnePairs (true :: t) + 1
  | false :: false :: t => countZeroOnePairs (false :: t)
  | true :: b :: t => countZeroOnePairs (b :: t)

/-- Definitional unfolding of `List.countZeroOnePairs`. -/
theorem countZeroOnePairs_def (α : List Bool) :
    α.countZeroOnePairs = match α with
      | [] => 0
      | [_] => 0
      | false :: true :: t => (true :: t).countZeroOnePairs + 1
      | false :: false :: t => (false :: t).countZeroOnePairs
      | true :: b :: t => (b :: t).countZeroOnePairs := by
  rcases α with _ | ⟨b, _ | ⟨c, t⟩⟩
  · rw [countZeroOnePairs]
  · cases b <;> rw [countZeroOnePairs]
  · cases b <;> cases c <;> rw [countZeroOnePairs]

@[simp] theorem countZeroOnePairs_nil : ([] : List Bool).countZeroOnePairs = 0 := by
  rw [countZeroOnePairs]

@[simp] theorem countZeroOnePairs_singleton (b : Bool) :
    ([b] : List Bool).countZeroOnePairs = 0 := by cases b <;> rw [countZeroOnePairs]

@[simp] theorem countZeroOnePairs_cons_false_true (t : List Bool) :
    (false :: true :: t).countZeroOnePairs = (true :: t).countZeroOnePairs + 1 := by
  rw [countZeroOnePairs]

@[simp] theorem countZeroOnePairs_cons_false_false (t : List Bool) :
    (false :: false :: t).countZeroOnePairs = (false :: t).countZeroOnePairs := by
  rw [countZeroOnePairs]

@[simp] theorem countZeroOnePairs_cons_true (α : List Bool) :
    (true :: α).countZeroOnePairs = α.countZeroOnePairs := by
  rcases α with _ | ⟨b, t⟩ <;> rw [countZeroOnePairs]; rw [countZeroOnePairs]

/-- Concatenation formula for `countZeroOnePairs` when the right factor begins with `false`. -/
theorem countZeroOnePairs_append_cons_false (α β : List Bool) :
    (α ++ false :: β).countZeroOnePairs =
      α.countZeroOnePairs + (false :: β).countZeroOnePairs := by
  induction α with
  | nil => simp
  | cons b t ih =>
    cases t with
    | nil => cases b <;> simp
    | cons c u =>
      cases b
      · cases c
        · rw [List.cons_append, List.cons_append, countZeroOnePairs_cons_false_false,
            ← List.cons_append, ih, countZeroOnePairs_cons_false_false]
        · rw [List.cons_append, List.cons_append, countZeroOnePairs_cons_false_true,
            ← List.cons_append, ih, countZeroOnePairs_cons_false_true]
          omega
      · rw [List.cons_append, countZeroOnePairs_cons_true, ih, countZeroOnePairs_cons_true]

/-- Concatenation formula for `countZeroOnePairs` when the right factor begins with `true`. -/
theorem countZeroOnePairs_append_cons_true (α β : List Bool) :
    (α ++ true :: β).countZeroOnePairs =
      α.countZeroOnePairs + β.countZeroOnePairs + if α.getLast? = some false then 1 else 0 := by
  induction α with
  | nil => simp
  | cons b t ih =>
    cases t with
    | nil => cases b <;> simp
    | cons c u =>
      have hlast : (b :: c :: u).getLast? = (c :: u).getLast? := by simp [List.getLast?_cons]
      cases b
      · cases c
        · rw [List.cons_append, List.cons_append, countZeroOnePairs_cons_false_false,
            ← List.cons_append, ih, countZeroOnePairs_cons_false_false, hlast]
        · rw [List.cons_append, List.cons_append, countZeroOnePairs_cons_false_true,
            ← List.cons_append, ih, countZeroOnePairs_cons_false_true, hlast]
          omega
      · rw [List.cons_append, countZeroOnePairs_cons_true, ih, countZeroOnePairs_cons_true, hlast]

/-- Appending `[false]` on the right does not change `countZeroOnePairs`. -/
@[simp] theorem countZeroOnePairs_append_singleton_false (α : List Bool) :
    (α ++ [false]).countZeroOnePairs = α.countZeroOnePairs := by
  simpa using countZeroOnePairs_append_cons_false α []

/-- Appending `[true]` on the right increases `countZeroOnePairs` by `1` iff `α` ends in
`false`. -/
theorem countZeroOnePairs_append_singleton_true (α : List Bool) :
    (α ++ [true]).countZeroOnePairs =
      α.countZeroOnePairs + if α.getLast? = some false then 1 else 0 := by
  simpa using countZeroOnePairs_append_cons_true α []

/-- Appending `[true]` to a nonempty word ending in `false` adds one `(0, 1)` pair. -/
theorem countZeroOnePairs_append_singleton_true_of_getLast_eq_false {α : List Bool}
    (hne : α ≠ []) (hl : α.getLast hne = false) :
    (α ++ [true]).countZeroOnePairs = α.countZeroOnePairs + 1 := by
  rw [countZeroOnePairs_append_singleton_true, List.getLast?_eq_some_getLast hne, hl]; simp

/-- Appending `[true]` to a word ending in `true` does not change `countZeroOnePairs`. -/
theorem countZeroOnePairs_append_singleton_true_of_getLast_eq_true {α : List Bool}
    (hne : α ≠ []) (hl : α.getLast hne = true) :
    (α ++ [true]).countZeroOnePairs = α.countZeroOnePairs := by
  rw [countZeroOnePairs_append_singleton_true, List.getLast?_eq_some_getLast hne, hl]; simp

/-- Every adjacent `(0, 1)` pair is preceded by a distinct `false` entry. -/
theorem countZeroOnePairs_le_binaryZeroCount (α : List Bool) :
    α.countZeroOnePairs ≤ α.binaryZeroCount := by
  induction hn : α.length using Nat.strong_induction_on generalizing α with
  | ind n ih =>
    match α with
    | [] => simp
    | [_] => simp
    | false :: true :: t =>
      have hle := ih t.length (by simp [← hn]; omega) t rfl
      simp only [countZeroOnePairs_cons_false_true, countZeroOnePairs_cons_true,
        binaryZeroCount_cons_false, binaryZeroCount_cons_true]
      omega
    | false :: false :: t =>
      have hle := ih (false :: t).length (by simp [← hn]) (false :: t) rfl
      rw [countZeroOnePairs_cons_false_false, binaryZeroCount_cons_false]
      exact Nat.le_succ_of_le hle
    | true :: b :: t =>
      have hle := ih (b :: t).length (by simp [← hn]) (b :: t) rfl
      simp only [countZeroOnePairs_cons_true, binaryZeroCount_cons_true]
      exact hle

/-- Every adjacent `(0, 1)` pair is followed by a distinct `true` entry. -/
theorem countZeroOnePairs_le_binaryOneCount (α : List Bool) :
    α.countZeroOnePairs ≤ α.binaryOneCount := by
  induction hn : α.length using Nat.strong_induction_on generalizing α with
  | ind n ih =>
    match α with
    | [] => simp
    | [_] => simp
    | false :: true :: t =>
      have hle := ih t.length (by simp [← hn]; omega) t rfl
      simp only [countZeroOnePairs_cons_false_true, countZeroOnePairs_cons_true,
        binaryOneCount_cons_false, binaryOneCount_cons_true]
      omega
    | false :: false :: t =>
      have hle := ih (false :: t).length (by simp [← hn]) (false :: t) rfl
      simp only [countZeroOnePairs_cons_false_false, binaryOneCount_cons_false]
      exact hle
    | true :: b :: t =>
      have hle := ih (b :: t).length (by simp [← hn]) (b :: t) rfl
      simp only [countZeroOnePairs_cons_true, binaryOneCount_cons_true]
      omega

@[simp] theorem countZeroOnePairs_replicate_false (n : ℕ) :
    (List.replicate n false).countZeroOnePairs = 0 :=
  Nat.eq_zero_of_le_zero
    (by simpa using countZeroOnePairs_le_binaryOneCount (List.replicate n false))

@[simp] theorem countZeroOnePairs_replicate_true (n : ℕ) :
    (List.replicate n true).countZeroOnePairs = 0 :=
  Nat.eq_zero_of_le_zero
    (by simpa using countZeroOnePairs_le_binaryZeroCount (List.replicate n true))

/-- Value of `countZeroOnePairs` on a rightmost-`false` block decomposition
`δ ++ false :: List.replicate m true`. -/
theorem countZeroOnePairs_append_false_replicate_true (δ : List Bool) (m : ℕ) :
    (δ ++ false :: List.replicate m true).countZeroOnePairs =
      δ.countZeroOnePairs + if 0 < m then 1 else 0 := by
  cases m with
  | zero => simp
  | succ k =>
    rw [List.replicate_succ, show δ ++ false :: true :: List.replicate k true =
      (δ ++ [false]) ++ true :: List.replicate k true by simp]
    rw [countZeroOnePairs_append_cons_true, countZeroOnePairs_append_singleton_false,
      countZeroOnePairs_replicate_true]
    have hl : (δ ++ [false]).getLast? = some false := by simp
    simp [hl]

end ZeroOnePairs

section FiniteEnumerations

/-- The finite set of all binary words of exact length `n`, defined inductively by prefixing
`false` and `true`. -/
def binaryWordsOfLength : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 =>
    ((binaryWordsOfLength n).map ⟨(false :: ·), List.cons_injective⟩).disjUnion
      ((binaryWordsOfLength n).map ⟨(true :: ·), List.cons_injective⟩)
      (Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
        rcases Finset.mem_map.mp h₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_map.mp h₂ with ⟨_, _, h⟩
        cases h)

/-- Definitional unfolding of `List.binaryWordsOfLength`. -/
theorem binaryWordsOfLength_def (n : ℕ) :
    binaryWordsOfLength n = match n with
      | 0 => {[]}
      | m + 1 =>
        ((binaryWordsOfLength m).map ⟨(false :: ·), List.cons_injective⟩).disjUnion
          ((binaryWordsOfLength m).map ⟨(true :: ·), List.cons_injective⟩)
          (Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
            rcases Finset.mem_map.mp h₁ with ⟨_, _, rfl⟩
            rcases Finset.mem_map.mp h₂ with ⟨_, _, h⟩
            cases h) := by
  cases n <;> rw [binaryWordsOfLength]

/-- Base case `binaryWordsOfLength 0 = {[]}`. -/
theorem binaryWordsOfLength_zero : binaryWordsOfLength 0 = {[]} := by rw [binaryWordsOfLength]

/-- Prefix disjoint-union recurrence for `binaryWordsOfLength (n + 1)`. -/
theorem binaryWordsOfLength_succ (n : ℕ) :
    binaryWordsOfLength (n + 1) =
      ((binaryWordsOfLength n).map ⟨(false :: ·), List.cons_injective⟩).disjUnion
        ((binaryWordsOfLength n).map ⟨(true :: ·), List.cons_injective⟩)
        (Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
          rcases Finset.mem_map.mp h₁ with ⟨_, _, rfl⟩
          rcases Finset.mem_map.mp h₂ with ⟨_, _, h⟩
          cases h) := by
  rw [binaryWordsOfLength]

@[simp, grind =]
theorem mem_binaryWordsOfLength {n : ℕ} {α : List Bool} :
    α ∈ binaryWordsOfLength n ↔ α.length = n := by
  induction n generalizing α with
  | zero => rw [binaryWordsOfLength_zero, Finset.mem_singleton, List.length_eq_zero_iff]
  | succ n ih =>
    rw [binaryWordsOfLength_succ, Finset.mem_disjUnion, Finset.mem_map, Finset.mem_map]
    simp only [Function.Embedding.coeFn_mk]
    constructor
    · rintro (⟨β, hβ, rfl⟩ | ⟨β, hβ, rfl⟩) <;> simp [ih.mp hβ]
    · intro hlen
      cases α with
      | nil => simp at hlen
      | cons b t =>
        cases b
        · exact Or.inl ⟨t, ih.mpr (by simpa using hlen), rfl⟩
        · exact Or.inr ⟨t, ih.mpr (by simpa using hlen), rfl⟩

@[simp]
theorem card_binaryWordsOfLength (n : ℕ) : (binaryWordsOfLength n).card = 2 ^ n := by
  induction n with
  | zero => simp [binaryWordsOfLength_zero]
  | succ n ih =>
    rw [binaryWordsOfLength_succ, Finset.card_disjUnion, Finset.card_map, Finset.card_map, ih]
    ring

/-- Suffix disjoint-union decomposition of `binaryWordsOfLength (n + 1)` by trailing letter. -/
theorem binaryWordsOfLength_succ_eq_disjUnion_append (n : ℕ) :
    binaryWordsOfLength (n + 1) =
      ((binaryWordsOfLength n).map ⟨(· ++ [false]), List.append_left_injective [false]⟩).disjUnion
        ((binaryWordsOfLength n).map ⟨(· ++ [true]), List.append_left_injective [true]⟩)
        (Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
          rcases Finset.mem_map.mp h₁ with ⟨_, _, rfl⟩
          rcases Finset.mem_map.mp h₂ with ⟨_, _, h⟩
          have hrev := congrArg List.reverse h
          simp at hrev) := by
  ext α
  simp only [mem_binaryWordsOfLength, Finset.mem_disjUnion, Finset.mem_map,
    Function.Embedding.coeFn_mk]
  constructor
  · intro hlen
    have hne : α ≠ [] := List.ne_nil_of_length_eq_add_one hlen
    have hdrop : α.dropLast.length = n := by simp [List.length_dropLast, hlen]
    cases hl : α.getLast hne
    · exact Or.inl ⟨α.dropLast, hdrop, by simpa [hl] using List.dropLast_append_getLast hne⟩
    · exact Or.inr ⟨α.dropLast, hdrop, by simpa [hl] using List.dropLast_append_getLast hne⟩
  · rintro (⟨β, hβ, rfl⟩ | ⟨β, hβ, rfl⟩) <;> simp [hβ]

/-- Prefix split for sums over `binaryWordsOfLength (n + 1)`. -/
theorem sum_binaryWordsOfLength_succ {M : Type*} [AddCommMonoid M]
    (f : List Bool → M) (n : ℕ) :
    ∑ α ∈ binaryWordsOfLength (n + 1), f α =
      (∑ β ∈ binaryWordsOfLength n, f (false :: β)) +
        ∑ β ∈ binaryWordsOfLength n, f (true :: β) := by
  rw [binaryWordsOfLength_succ, Finset.sum_disjUnion, Finset.sum_map, Finset.sum_map]; rfl

/-- Suffix split for sums over `binaryWordsOfLength (n + 1)`. -/
theorem sum_binaryWordsOfLength_succ_append {M : Type*} [AddCommMonoid M]
    (f : List Bool → M) (n : ℕ) :
    ∑ α ∈ binaryWordsOfLength (n + 1), f α =
      (∑ β ∈ binaryWordsOfLength n, f (β ++ [false])) +
        ∑ β ∈ binaryWordsOfLength n, f (β ++ [true]) := by
  rw [binaryWordsOfLength_succ_eq_disjUnion_append, Finset.sum_disjUnion, Finset.sum_map,
    Finset.sum_map]
  rfl

/-- The finite set of binary words with exact `false`-count `n₀` and `true`-count `n₁`. -/
def binaryWordsOfCounts (n₀ n₁ : ℕ) : Finset (List Bool) :=
  (binaryWordsOfLength (n₀ + n₁)).filter
    (fun α ↦ α.binaryZeroCount = n₀ ∧ α.binaryOneCount = n₁)

/-- Definitional unfolding of `List.binaryWordsOfCounts`. -/
theorem binaryWordsOfCounts_def (n₀ n₁ : ℕ) :
    binaryWordsOfCounts n₀ n₁ =
      (binaryWordsOfLength (n₀ + n₁)).filter
        (fun α ↦ α.binaryZeroCount = n₀ ∧ α.binaryOneCount = n₁) := by
  rw [binaryWordsOfCounts]

@[simp, grind =]
theorem mem_binaryWordsOfCounts {n₀ n₁ : ℕ} {α : List Bool} :
    α ∈ binaryWordsOfCounts n₀ n₁ ↔ α.binaryZeroCount = n₀ ∧ α.binaryOneCount = n₁ := by
  rw [binaryWordsOfCounts_def, Finset.mem_filter, mem_binaryWordsOfLength]
  have hsum := binaryZeroCount_add_binaryOneCount α
  exact ⟨fun h ↦ h.2, fun ⟨h0, h1⟩ ↦ ⟨by omega, h0, h1⟩⟩

/-- There is a unique binary word with `0` `false` entries and `n₁` `true` entries. -/
theorem binaryWordsOfCounts_zero_left (n₁ : ℕ) :
    binaryWordsOfCounts 0 n₁ = {List.replicate n₁ true} := by
  ext α
  rw [mem_binaryWordsOfCounts, Finset.mem_singleton]
  constructor
  · rintro ⟨h0, h1⟩
    have hlen : α.length = n₁ := by have := binaryZeroCount_add_binaryOneCount α; omega
    rw [← hlen]; exact eq_replicate_true_of_zeroCount_eq_zero h0
  · rintro rfl; simp

/-- There is a unique binary word with `n₀` `false` entries and `0` `true` entries. -/
theorem binaryWordsOfCounts_zero_right (n₀ : ℕ) :
    binaryWordsOfCounts n₀ 0 = {List.replicate n₀ false} := by
  ext α
  rw [mem_binaryWordsOfCounts, Finset.mem_singleton]
  constructor
  · rintro ⟨h0, h1⟩
    have hlen : α.length = n₀ := by have := binaryZeroCount_add_binaryOneCount α; omega
    rw [← hlen]; exact eq_replicate_false_of_oneCount_eq_zero h1
  · rintro rfl; simp

/-- Trailing-letter disjoint-union decomposition of `binaryWordsOfCounts (n₀ + 1) (n₁ + 1)`. -/
theorem binaryWordsOfCounts_succ_succ_eq_disjUnion_append (n₀ n₁ : ℕ) :
    binaryWordsOfCounts (n₀ + 1) (n₁ + 1) =
      ((binaryWordsOfCounts n₀ (n₁ + 1)).map
        ⟨(· ++ [false]), List.append_left_injective [false]⟩).disjUnion
        ((binaryWordsOfCounts (n₀ + 1) n₁).map
          ⟨(· ++ [true]), List.append_left_injective [true]⟩)
        (Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
          rcases Finset.mem_map.mp h₁ with ⟨_, _, rfl⟩
          rcases Finset.mem_map.mp h₂ with ⟨_, _, h⟩
          have hrev := congrArg List.reverse h
          simp at hrev) := by
  ext α
  simp only [mem_binaryWordsOfCounts, Finset.mem_disjUnion, Finset.mem_map,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨h0, h1⟩
    have hlen : α.length = n₀ + 1 + (n₁ + 1) := by
      have := binaryZeroCount_add_binaryOneCount α; omega
    have hne : α ≠ [] := fun hempty ↦ by simp [hempty] at hlen
    cases hl : α.getLast hne
    · refine Or.inl ⟨α.dropLast, ⟨?_, ?_⟩, ?_⟩
      · have := binaryZeroCount_dropLast_of_getLast_eq_false hne hl; omega
      · have := binaryOneCount_dropLast_of_getLast_eq_false hne hl; omega
      · simpa [hl] using List.dropLast_append_getLast hne
    · refine Or.inr ⟨α.dropLast, ⟨?_, ?_⟩, ?_⟩
      · have := binaryZeroCount_dropLast_of_getLast_eq_true hne hl; omega
      · have := binaryOneCount_dropLast_of_getLast_eq_true hne hl; omega
      · simpa [hl] using List.dropLast_append_getLast hne
  · rintro (⟨β, ⟨h0, h1⟩, rfl⟩ | ⟨β, ⟨h0, h1⟩, rfl⟩) <;> simp [h0, h1]

/-- Number of binary words with `n₀` `false` entries and `n₁` `true` entries is
`Nat.choose (n₀ + n₁) n₀`. -/
theorem card_binaryWordsOfCounts (n₀ n₁ : ℕ) :
    (binaryWordsOfCounts n₀ n₁).card = Nat.choose (n₀ + n₁) n₀ := by
  suffices h : ∀ s n₀ n₁, n₀ + n₁ = s →
      (binaryWordsOfCounts n₀ n₁).card = Nat.choose (n₀ + n₁) n₀ from
    h (n₀ + n₁) n₀ n₁ rfl
  intro s
  induction s with
  | zero =>
    intro a b hs
    obtain rfl : a = 0 := by omega
    obtain rfl : b = 0 := by omega
    simp [binaryWordsOfCounts_zero_left]
  | succ s ih =>
    intro a b hs
    cases a with
    | zero => simp [binaryWordsOfCounts_zero_left]
    | succ a' =>
      cases b with
      | zero => simp [binaryWordsOfCounts_zero_right]
      | succ b' =>
        rw [binaryWordsOfCounts_succ_succ_eq_disjUnion_append, Finset.card_disjUnion,
          Finset.card_map, Finset.card_map, ih a' (b' + 1) (by omega), ih (a' + 1) b' (by omega)]
        have hs1 : a' + (b' + 1) = a' + b' + 1 := by omega
        have hs2 : a' + 1 + b' = a' + b' + 1 := by omega
        have hs3 : a' + 1 + (b' + 1) = (a' + b' + 1) + 1 := by omega
        rw [hs1, hs2, hs3, Nat.choose_succ_succ (a' + b' + 1) a', Nat.add_comm]

/-- Partitioning a sum over `binaryWordsOfLength n` by the `false`-count `n₀`. -/
theorem sum_binaryWordsOfLength_eq_sum_counts {M : Type*} [AddCommMonoid M]
    (f : List Bool → M) (n : ℕ) :
    ∑ α ∈ binaryWordsOfLength n, f α =
      ∑ n₀ ∈ Finset.range (n + 1), ∑ α ∈ binaryWordsOfCounts n₀ (n - n₀), f α := by
  have hmaps : ∀ α ∈ binaryWordsOfLength n, α.binaryZeroCount ∈ Finset.range (n + 1) := by
    intro α hα
    rw [mem_binaryWordsOfLength] at hα
    rw [Finset.mem_range]
    have := binaryZeroCount_le_length α; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun n₀ hn₀ ↦ ?_
  rw [Finset.mem_range] at hn₀
  congr 1
  ext α
  simp only [Finset.mem_filter, mem_binaryWordsOfLength, mem_binaryWordsOfCounts]
  have hsum := binaryZeroCount_add_binaryOneCount α
  exact ⟨fun ⟨hlen, h0⟩ ↦ ⟨h0, by omega⟩, fun ⟨h0, h1⟩ ↦ ⟨by omega, h0⟩⟩

/-- Trailing-letter sum decomposition for `binaryWordsOfCounts (n₀ + 1) (n₁ + 1)`. -/
theorem sum_binaryWordsOfCounts_succ_succ {M : Type*} [AddCommMonoid M]
    (f : List Bool → M) (n₀ n₁ : ℕ) :
    ∑ α ∈ binaryWordsOfCounts (n₀ + 1) (n₁ + 1), f α =
      (∑ β ∈ binaryWordsOfCounts n₀ (n₁ + 1), f (β ++ [false])) +
        ∑ β ∈ binaryWordsOfCounts (n₀ + 1) n₁, f (β ++ [true]) := by
  rw [binaryWordsOfCounts_succ_succ_eq_disjUnion_append, Finset.sum_disjUnion,
    Finset.sum_map, Finset.sum_map]
  rfl

/-- Bijection between words in `binaryWordsOfCounts n₀ n₁` ending in `true` and
`binaryWordsOfCounts n₀ (n₁ - 1)` when `0 < n₁`. -/
theorem binaryWordsOfCounts_filter_getLast_eq_true {n₀ n₁ : ℕ} (hn₁ : 0 < n₁) :
    (binaryWordsOfCounts n₀ n₁).filter (fun α ↦ α.getLast? = some true) =
      (binaryWordsOfCounts n₀ (n₁ - 1)).map
        ⟨(· ++ [true]), List.append_left_injective [true]⟩ := by
  ext α
  simp only [Finset.mem_filter, mem_binaryWordsOfCounts, Finset.mem_map,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨h0, h1⟩, hlast⟩
    have hne : α ≠ [] := fun hempty ↦ by simp [hempty] at hlast
    have hl : α.getLast hne = true := by
      have := List.getLast?_eq_some_getLast hne
      rw [hlast] at this
      exact Option.some.inj this.symm
    refine ⟨α.dropLast, ⟨?_, ?_⟩, ?_⟩
    · have := binaryZeroCount_dropLast_of_getLast_eq_true hne hl; omega
    · have := binaryOneCount_dropLast_of_getLast_eq_true hne hl; omega
    · simpa [hl] using List.dropLast_append_getLast hne
  · rintro ⟨β, ⟨h0, h1⟩, rfl⟩
    refine ⟨⟨by simp [h0], ?_⟩, by simp⟩
    simp [h1]; omega

/-- Rightmost-`false` block-splitting sum decomposition for `binaryWordsOfCounts (n₀ + 1) n₁`. -/
theorem sum_binaryWordsOfCounts_succ_left {M : Type*} [AddCommMonoid M]
    (f : List Bool → M) (n₀ n₁ : ℕ) :
    ∑ α ∈ binaryWordsOfCounts (n₀ + 1) n₁, f α =
      ∑ m ∈ Finset.range (n₁ + 1),
        ∑ δ ∈ binaryWordsOfCounts n₀ (n₁ - m), f (δ ++ false :: List.replicate m true) := by
  let g : ℕ → Finset (List Bool) := fun m ↦
    (binaryWordsOfCounts n₀ (n₁ - m)).map
      ⟨(· ++ false :: List.replicate m true),
        List.append_left_injective (false :: List.replicate m true)⟩
  have hset : binaryWordsOfCounts (n₀ + 1) n₁ = (Finset.range (n₁ + 1)).biUnion g := by
    ext α
    simp only [mem_binaryWordsOfCounts, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map,
      Function.Embedding.coeFn_mk, g]
    constructor
    · rintro ⟨h0, h1⟩
      have hz : 0 < α.binaryZeroCount := by omega
      obtain ⟨δ, m, rfl⟩ := exists_eq_append_false_replicate_true_of_zeroCount_pos hz
      simp only [binaryZeroCount_append, binaryZeroCount_cons_false,
        binaryZeroCount_replicate_true, binaryOneCount_append, binaryOneCount_cons_false,
        binaryOneCount_replicate_true] at h0 h1
      exact ⟨m, by omega, δ, ⟨by omega, by omega⟩, rfl⟩
    · rintro ⟨m, hm, δ, ⟨h0, h1⟩, rfl⟩
      simp only [binaryZeroCount_append, binaryZeroCount_cons_false,
        binaryZeroCount_replicate_true, binaryOneCount_append, binaryOneCount_cons_false,
        binaryOneCount_replicate_true]
      exact ⟨by omega, by omega⟩
  have hdisj : (↑(Finset.range (n₁ + 1)) : Set ℕ).PairwiseDisjoint g := by
    intro m₁ _ m₂ _ hne
    refine Finset.disjoint_left.mpr fun α h₁ h₂ ↦ ?_
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, g] at h₁ h₂
    rcases h₁ with ⟨δ₁, _, rfl⟩
    rcases h₂ with ⟨δ₂, _, heq⟩
    exact hne (append_false_replicate_true_inj heq).2.symm
  rw [hset, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_map]
  rfl

/-- The finite set of all binary words with `(2, 1)`-weighted length `k`. -/
def binaryWordsOfWeightedLength (k : ℕ) : Finset (List Bool) :=
  ((Finset.range (k + 1)).biUnion binaryWordsOfLength).filter (fun α ↦ α.weightedLength = k)

/-- Definitional unfolding of `List.binaryWordsOfWeightedLength`. -/
theorem binaryWordsOfWeightedLength_def (k : ℕ) :
    binaryWordsOfWeightedLength k =
      ((Finset.range (k + 1)).biUnion binaryWordsOfLength).filter
        (fun α ↦ α.weightedLength = k) := by
  rw [binaryWordsOfWeightedLength]

@[simp, grind =]
theorem mem_binaryWordsOfWeightedLength {k : ℕ} {α : List Bool} :
    α ∈ binaryWordsOfWeightedLength k ↔ α.weightedLength = k := by
  rw [binaryWordsOfWeightedLength_def, Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · intro h; exact h.2
  · intro hk
    refine ⟨⟨α.length, Finset.mem_range.mpr ?_, mem_binaryWordsOfLength.mpr rfl⟩, hk⟩
    have := length_le_weightedLength α; omega

/-- Partitioning a sum over `binaryWordsOfWeightedLength k` by the `false`-count `l₀`. -/
theorem sum_binaryWordsOfWeightedLength_eq_sum_counts {M : Type*} [AddCommMonoid M]
    (f : List Bool → M) (k : ℕ) :
    ∑ α ∈ binaryWordsOfWeightedLength k, f α =
      ∑ l₀ ∈ Finset.range (k / 2 + 1),
        ∑ α ∈ binaryWordsOfCounts l₀ (k - 2 * l₀), f α := by
  have hmaps : ∀ α ∈ binaryWordsOfWeightedLength k,
      α.binaryZeroCount ∈ Finset.range (k / 2 + 1) := by
    intro α hα
    rw [mem_binaryWordsOfWeightedLength, weightedLength_def] at hα
    rw [Finset.mem_range]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun l₀ hl₀ ↦ ?_
  rw [Finset.mem_range] at hl₀
  congr 1
  ext α
  simp only [Finset.mem_filter, mem_binaryWordsOfWeightedLength, mem_binaryWordsOfCounts,
    weightedLength_def]
  exact ⟨fun ⟨hw, h0⟩ ↦ ⟨h0, by omega⟩, fun ⟨h0, h1⟩ ↦ ⟨by omega, h0⟩⟩

/-- Prefix disjoint-union recurrence for `binaryWordsOfWeightedLength (k + 2)`. -/
theorem binaryWordsOfWeightedLength_add_two_eq_disjUnion (k : ℕ) :
    binaryWordsOfWeightedLength (k + 2) =
      ((binaryWordsOfWeightedLength k).map ⟨(false :: ·), List.cons_injective⟩).disjUnion
        ((binaryWordsOfWeightedLength (k + 1)).map ⟨(true :: ·), List.cons_injective⟩)
        (Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
          rcases Finset.mem_map.mp h₁ with ⟨_, _, rfl⟩
          rcases Finset.mem_map.mp h₂ with ⟨_, _, h⟩
          cases h) := by
  ext α
  simp only [mem_binaryWordsOfWeightedLength, Finset.mem_disjUnion, Finset.mem_map,
    Function.Embedding.coeFn_mk]
  constructor
  · intro hw
    cases α with
    | nil => simp at hw
    | cons b t =>
      cases b
      · exact Or.inl ⟨t, by simp at hw; omega, rfl⟩
      · exact Or.inr ⟨t, by simp at hw; omega, rfl⟩
  · rintro (⟨β, hβ, rfl⟩ | ⟨β, hβ, rfl⟩) <;> simp [hβ]

/-- Suffix disjoint-union recurrence for `binaryWordsOfWeightedLength (k + 2)`. -/
theorem binaryWordsOfWeightedLength_add_two_eq_disjUnion_append (k : ℕ) :
    binaryWordsOfWeightedLength (k + 2) =
      ((binaryWordsOfWeightedLength k).map
        ⟨(· ++ [false]), List.append_left_injective [false]⟩).disjUnion
        ((binaryWordsOfWeightedLength (k + 1)).map
          ⟨(· ++ [true]), List.append_left_injective [true]⟩)
        (Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
          rcases Finset.mem_map.mp h₁ with ⟨_, _, rfl⟩
          rcases Finset.mem_map.mp h₂ with ⟨_, _, h⟩
          have hrev := congrArg List.reverse h
          simp at hrev) := by
  ext α
  simp only [mem_binaryWordsOfWeightedLength, Finset.mem_disjUnion, Finset.mem_map,
    Function.Embedding.coeFn_mk]
  constructor
  · intro hw
    have hne : α ≠ [] := fun hempty ↦ by simp [hempty] at hw
    cases hl : α.getLast hne
    · refine Or.inl ⟨α.dropLast, ?_, ?_⟩
      · have := weightedLength_dropLast_of_getLast_eq_false hne hl; omega
      · simpa [hl] using List.dropLast_append_getLast hne
    · refine Or.inr ⟨α.dropLast, ?_, ?_⟩
      · have := weightedLength_dropLast_of_getLast_eq_true hne hl; omega
      · simpa [hl] using List.dropLast_append_getLast hne
  · rintro (⟨β, hβ, rfl⟩ | ⟨β, hβ, rfl⟩) <;> simp [hβ]

/-- Prefix split for sums over `binaryWordsOfWeightedLength (k + 2)`. -/
theorem sum_binaryWordsOfWeightedLength_add_two {M : Type*} [AddCommMonoid M]
    (f : List Bool → M) (k : ℕ) :
    ∑ α ∈ binaryWordsOfWeightedLength (k + 2), f α =
      (∑ β ∈ binaryWordsOfWeightedLength k, f (false :: β)) +
        ∑ β ∈ binaryWordsOfWeightedLength (k + 1), f (true :: β) := by
  rw [binaryWordsOfWeightedLength_add_two_eq_disjUnion, Finset.sum_disjUnion,
    Finset.sum_map, Finset.sum_map]
  rfl

/-- Suffix split for sums over `binaryWordsOfWeightedLength (k + 2)`. -/
theorem sum_binaryWordsOfWeightedLength_add_two_append {M : Type*} [AddCommMonoid M]
    (f : List Bool → M) (k : ℕ) :
    ∑ α ∈ binaryWordsOfWeightedLength (k + 2), f α =
      (∑ β ∈ binaryWordsOfWeightedLength k, f (β ++ [false])) +
        ∑ β ∈ binaryWordsOfWeightedLength (k + 1), f (β ++ [true]) := by
  rw [binaryWordsOfWeightedLength_add_two_eq_disjUnion_append, Finset.sum_disjUnion,
    Finset.sum_map, Finset.sum_map]
  rfl

/-- Explicit enumeration of binary words of weighted length `0`. -/
theorem binaryWordsOfWeightedLength_zero : binaryWordsOfWeightedLength 0 = {[]} := by ext α; simp

/-- Explicit enumeration of binary words of weighted length `1`. -/
theorem binaryWordsOfWeightedLength_one : binaryWordsOfWeightedLength 1 = {[true]} := by
  ext α
  simp only [mem_binaryWordsOfWeightedLength, Finset.mem_singleton]
  constructor
  · intro hw
    rcases α with _ | ⟨b, _ | ⟨c, t⟩⟩
    · simp at hw
    · cases b <;> simp at hw ⊢
    · have hlen := length_le_weightedLength (b :: c :: t); simp at hlen hw; omega
  · rintro rfl; simp

/-- Explicit enumeration of binary words of weighted length `2`. -/
theorem binaryWordsOfWeightedLength_two :
    binaryWordsOfWeightedLength 2 = {[false], [true, true]} := by
  ext α
  simp only [mem_binaryWordsOfWeightedLength, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hw
    rcases α with _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩
    · simp at hw
    · cases b <;> simp at hw ⊢
    · cases b <;> cases c <;> simp at hw ⊢
    · have hlen := length_le_weightedLength (b :: c :: d :: t); simp at hlen hw; omega
  · rintro (rfl | rfl) <;> simp

/-- Base count `(binaryWordsOfWeightedLength 0).card = 1`. -/
theorem card_binaryWordsOfWeightedLength_zero : (binaryWordsOfWeightedLength 0).card = 1 := by
  rw [binaryWordsOfWeightedLength_zero, Finset.card_singleton]

/-- Base count `(binaryWordsOfWeightedLength 1).card = 1`. -/
theorem card_binaryWordsOfWeightedLength_one : (binaryWordsOfWeightedLength 1).card = 1 := by
  rw [binaryWordsOfWeightedLength_one, Finset.card_singleton]

/-- Base count `(binaryWordsOfWeightedLength 2).card = 2`. -/
theorem card_binaryWordsOfWeightedLength_two : (binaryWordsOfWeightedLength 2).card = 2 := by
  rw [binaryWordsOfWeightedLength_two, Finset.card_pair (by decide)]

/-- Fibonacci recurrence for the cardinality of `binaryWordsOfWeightedLength`. -/
theorem card_binaryWordsOfWeightedLength_succ_succ (k : ℕ) :
    (binaryWordsOfWeightedLength (k + 2)).card =
      (binaryWordsOfWeightedLength (k + 1)).card + (binaryWordsOfWeightedLength k).card := by
  rw [binaryWordsOfWeightedLength_add_two_eq_disjUnion, Finset.card_disjUnion, Finset.card_map,
    Finset.card_map, Nat.add_comm]

/-- Exact Fibonacci enumeration `(binaryWordsOfWeightedLength k).card = Nat.fib (k + 1)`. -/
theorem card_binaryWordsOfWeightedLength (k : ℕ) :
    (binaryWordsOfWeightedLength k).card = Nat.fib (k + 1) := by
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact card_binaryWordsOfWeightedLength_zero
    | 1 => exact card_binaryWordsOfWeightedLength_one
    | m + 2 =>
      rw [card_binaryWordsOfWeightedLength_succ_succ, ih (m + 1) (by omega), ih m (by omega),
        Nat.add_comm, show m + 1 + 1 = m + 2 by omega, show m + 2 + 1 = m + 1 + 2 by omega,
        ← Nat.fib_add_two]

/-- Diagonal binomial sum formula for `(binaryWordsOfWeightedLength k).card`. -/
theorem card_binaryWordsOfWeightedLength_eq_sum_choose (k : ℕ) :
    (binaryWordsOfWeightedLength k).card =
      ∑ l₀ ∈ Finset.range (k / 2 + 1), Nat.choose (k - l₀) l₀ := by
  have h := sum_binaryWordsOfWeightedLength_eq_sum_counts (fun _ ↦ (1 : ℕ)) k
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  rw [h]
  refine Finset.sum_congr rfl fun l₀ hl₀ ↦ ?_
  rw [Finset.mem_range] at hl₀
  rw [card_binaryWordsOfCounts]
  congr 1
  omega

end FiniteEnumerations

end List
