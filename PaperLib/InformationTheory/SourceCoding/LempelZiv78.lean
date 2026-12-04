module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.OfFn

/-!
# Lempel–Ziv (LZ78) Incremental Parsing, Prefix-Tree Invariants, and Subsequence Bounds

This module develops the combinatorial theory of the incremental Lempel–Ziv (LZ78) parsing
algorithm over arbitrary alphabets, together with its phrase-tree invariants and
context-conditioned subsequence decomposition:

1. **Incremental LZ78 parser, phrase list, dictionary, and context subsequences**:
   `PaperLib.InformationTheory.LZ78State`, `PaperLib.InformationTheory.lz78Step`,
   `PaperLib.InformationTheory.lz78Parse`, `PaperLib.InformationTheory.lz78Phrases`,
   `PaperLib.InformationTheory.lz78Dict`, `PaperLib.InformationTheory.lz78Count`,
   `PaperLib.InformationTheory.lz78Blocks`, `PaperLib.InformationTheory.lz78Context`,
   `PaperLib.InformationTheory.lz78Subseq`, and `PaperLib.InformationTheory.symbolCount` formalize
   online incremental parsing of `xs : List α`, the prefix-closed dictionary of parsed phrases
   rooted at `[]`, the block decomposition of `xs`, and the context-conditioned subsequences
   $Y(x^n, z)$.
2. **Phrase-tree invariants and block context decomposition**:
   `PaperLib.InformationTheory.lz78Phrases_nodup`,
   `PaperLib.InformationTheory.ne_nil_of_mem_lz78Phrases`,
   `PaperLib.InformationTheory.lz78Dict_nodup`, `PaperLib.InformationTheory.take_mem_lz78Dict`,
   `PaperLib.InformationTheory.lz78Parse_current_mem_dict`,
   `PaperLib.InformationTheory.lz78Context_mem_dict`,
   `PaperLib.InformationTheory.lz78Phrases_flatten_append_current`, and
   `PaperLib.InformationTheory.lz78Context_eq_take_of_block` establish pairwise distinctness,
   nonemptiness, prefix closure, reconstruction of the source sequence, and exact block-coordinate
   contexts.
3. **Context-subsequence partition and tail inequalities**:
   `PaperLib.InformationTheory.lz78Subseq_append_singleton`,
   `PaperLib.InformationTheory.sum_length_lz78Subseq`,
   `PaperLib.InformationTheory.length_lz78Subseq_eq_card_blocks`,
   `PaperLib.InformationTheory.card_filter_length_lz78Context_lt`,
   `PaperLib.InformationTheory.length_lz78Subseq_le_root`,
   `PaperLib.InformationTheory.length_lz78Subseq_le_count`,
   `PaperLib.InformationTheory.le_length_lz78Subseq_of_block`,
   `PaperLib.InformationTheory.le_length_lz78Subseq_of_mem_dict`,
   `PaperLib.InformationTheory.card_filter_lz78Blocks_subseq_le`, and
   `PaperLib.InformationTheory.card_filter_length_lz78Subseq_le_add` bound short-context and
   short-subsequence occurrences across blocks.

## Main declarations

* `PaperLib.InformationTheory.LZ78State`, `PaperLib.InformationTheory.lz78Step`,
  `PaperLib.InformationTheory.lz78Step_def`, `PaperLib.InformationTheory.lz78Step_of_mem`,
  `PaperLib.InformationTheory.lz78Step_of_notMem`, `PaperLib.InformationTheory.lz78Parse`,
  `PaperLib.InformationTheory.lz78Parse_def`, `PaperLib.InformationTheory.lz78Parse_nil`,
  `PaperLib.InformationTheory.lz78Parse_append_singleton`,
  `PaperLib.InformationTheory.lz78Parse_append`, `PaperLib.InformationTheory.lz78Phrases`,
  `PaperLib.InformationTheory.lz78Phrases_def`, `PaperLib.InformationTheory.lz78Phrases_nil`,
  `PaperLib.InformationTheory.lz78Dict`, `PaperLib.InformationTheory.lz78Dict_def`,
  `PaperLib.InformationTheory.lz78Dict_nil`, `PaperLib.InformationTheory.mem_lz78Dict_iff`,
  `PaperLib.InformationTheory.nil_mem_lz78Dict`, `PaperLib.InformationTheory.lz78Count`,
  `PaperLib.InformationTheory.lz78Count_def`, `PaperLib.InformationTheory.lz78Count_nil`,
  `PaperLib.InformationTheory.lz78Count_eq_succ`, `PaperLib.InformationTheory.one_le_lz78Count`,
  `PaperLib.InformationTheory.lz78Blocks`, `PaperLib.InformationTheory.lz78Blocks_def`,
  `PaperLib.InformationTheory.lz78Blocks_nil`, `PaperLib.InformationTheory.length_lz78Blocks`,
  `PaperLib.InformationTheory.lz78Context`, `PaperLib.InformationTheory.lz78Context_def`,
  `PaperLib.InformationTheory.lz78Context_zero`, `PaperLib.InformationTheory.lz78Context_take`,
  `PaperLib.InformationTheory.lz78Subseq`, `PaperLib.InformationTheory.lz78Subseq_def`,
  `PaperLib.InformationTheory.lz78Subseq_nil`,
  `PaperLib.InformationTheory.lz78Subseq_append_singleton`,
  `PaperLib.InformationTheory.symbolCount`, `PaperLib.InformationTheory.symbolCount_def`,
  `PaperLib.InformationTheory.symbolCount_nil`, `PaperLib.InformationTheory.symbolCount_cons`,
  `PaperLib.InformationTheory.symbolCount_append`,
  `PaperLib.InformationTheory.symbolCount_le_length`,
  `PaperLib.InformationTheory.sum_symbolCount`.
* `PaperLib.InformationTheory.lz78Phrases_nodup`,
  `PaperLib.InformationTheory.nil_notMem_lz78Phrases`,
  `PaperLib.InformationTheory.ne_nil_of_mem_lz78Phrases`,
  `PaperLib.InformationTheory.lz78Dict_nodup`, `PaperLib.InformationTheory.take_mem_lz78Dict`,
  `PaperLib.InformationTheory.lz78Parse_current_mem_dict`,
  `PaperLib.InformationTheory.lz78Dict_take_subset`,
  `PaperLib.InformationTheory.lz78Context_mem_dict`,
  `PaperLib.InformationTheory.lz78Phrases_flatten_append_current`,
  `PaperLib.InformationTheory.lz78Blocks_flatten`,
  `PaperLib.InformationTheory.mem_lz78Dict_of_mem_lz78Blocks`,
  `PaperLib.InformationTheory.lz78Context_eq_take_of_block`.
* `PaperLib.InformationTheory.length_lz78Subseq_eq_card_filter`,
  `PaperLib.InformationTheory.sum_length_lz78Subseq`,
  `PaperLib.InformationTheory.length_lz78Subseq_eq_card_blocks`,
  `PaperLib.InformationTheory.card_filter_length_lz78Context_lt`,
  `PaperLib.InformationTheory.length_lz78Subseq_le_root`,
  `PaperLib.InformationTheory.length_lz78Subseq_le_count`,
  `PaperLib.InformationTheory.le_length_lz78Subseq_of_block`,
  `PaperLib.InformationTheory.le_length_lz78Subseq_of_mem_dict`,
  `PaperLib.InformationTheory.card_filter_lz78Blocks_subseq_le`,
  `PaperLib.InformationTheory.card_filter_length_lz78Subseq_le_add`.
-/

public section

namespace PaperLib.InformationTheory

/-! ### Incremental LZ78 parser, dictionary, blocks, and context subsequences -/

section ParserDefs

variable {α : Type*}

/-- State of the incremental LZ78 parser, storing the completed phrases in reverse chronological
order (`revPhrases`) and the current matched dictionary prefix (`current`). -/
@[ext]
structure LZ78State (α : Type*) where
  /-- Completed phrases accumulated in reverse order of emission. -/
  revPhrases : List (List α)
  /-- Active prefix currently matched inside the existing dictionary. -/
  current : List α

/-- One online step of the LZ78 parser on state `st` and symbol `a`: extend `st.current` by `a`
if `st.current ++ [a]` already belongs to `st.revPhrases`, and otherwise emit it as a new phrase
and reset `current` to `[]`. -/
def lz78Step [DecidableEq α] (st : LZ78State α) (a : α) : LZ78State α :=
  let cand := st.current ++ [a]
  if cand ∈ st.revPhrases then
    { revPhrases := st.revPhrases, current := cand }
  else
    { revPhrases := cand :: st.revPhrases, current := [] }

/-- Explicit unfolding equation for `lz78Step`. -/
theorem lz78Step_def [DecidableEq α] (st : LZ78State α) (a : α) :
    lz78Step st a =
      let cand := st.current ++ [a]
      if cand ∈ st.revPhrases then
        { revPhrases := st.revPhrases, current := cand }
      else
        { revPhrases := cand :: st.revPhrases, current := [] } := by
  rfl

/-- Reduction of `lz78Step` when the candidate `st.current ++ [a]` is already a parsed phrase. -/
theorem lz78Step_of_mem [DecidableEq α] {st : LZ78State α} {a : α}
    (h : st.current ++ [a] ∈ st.revPhrases) :
    lz78Step st a = { revPhrases := st.revPhrases, current := st.current ++ [a] } := by
  simp [lz78Step_def, h]

/-- Reduction of `lz78Step` when the candidate `st.current ++ [a]` is a novel phrase. -/
theorem lz78Step_of_notMem [DecidableEq α] {st : LZ78State α} {a : α}
    (h : st.current ++ [a] ∉ st.revPhrases) :
    lz78Step st a = { revPhrases := (st.current ++ [a]) :: st.revPhrases, current := [] } := by
  simp [lz78Step_def, h]

/-- Final LZ78 parser state after processing `xs : List α` from the empty state `⟨[], []⟩`. -/
def lz78Parse [DecidableEq α] (xs : List α) : LZ78State α :=
  xs.foldl lz78Step ⟨[], []⟩

/-- Explicit unfolding equation for `lz78Parse`. -/
theorem lz78Parse_def [DecidableEq α] (xs : List α) :
    lz78Parse xs = xs.foldl lz78Step ⟨[], []⟩ := by
  rfl

/-- Parsing the empty list yields the empty LZ78 state. -/
@[simp, grind =]
theorem lz78Parse_nil [DecidableEq α] : lz78Parse ([] : List α) = ⟨[], []⟩ := by
  rfl

/-- Appending a single symbol `a` advances `lz78Parse` by one `lz78Step`. -/
@[simp, grind =]
theorem lz78Parse_append_singleton [DecidableEq α] (xs : List α) (a : α) :
    lz78Parse (xs ++ [a]) = lz78Step (lz78Parse xs) a := by
  simp [lz78Parse_def]

/-- Parsing a concatenation `xs ++ ys` folds `lz78Step` over `ys` starting at `lz78Parse xs`. -/
theorem lz78Parse_append [DecidableEq α] (xs ys : List α) :
    lz78Parse (xs ++ ys) = ys.foldl lz78Step (lz78Parse xs) := by
  simp [lz78Parse_def, List.foldl_append]

/-- Ordered list of completed LZ78 phrases parsed from `xs`. -/
def lz78Phrases [DecidableEq α] (xs : List α) : List (List α) :=
  (lz78Parse xs).revPhrases.reverse

/-- Explicit unfolding equation for `lz78Phrases`. -/
theorem lz78Phrases_def [DecidableEq α] (xs : List α) :
    lz78Phrases xs = (lz78Parse xs).revPhrases.reverse := by
  rfl

/-- The empty string produces no completed LZ78 phrases. -/
@[simp, grind =]
theorem lz78Phrases_nil [DecidableEq α] : lz78Phrases ([] : List α) = [] := by
  rfl

/-- LZ78 prefix dictionary `Z(x^n)`, consisting of the root `[]` followed by all completed phrases
of `xs`. -/
def lz78Dict [DecidableEq α] (xs : List α) : List (List α) :=
  [] :: lz78Phrases xs

/-- Explicit unfolding equation for `lz78Dict`. -/
theorem lz78Dict_def [DecidableEq α] (xs : List α) :
    lz78Dict xs = [] :: lz78Phrases xs := by
  rfl

/-- The LZ78 dictionary of the empty string consists solely of the empty root `[]`. -/
@[simp, grind =]
theorem lz78Dict_nil [DecidableEq α] : lz78Dict ([] : List α) = [[]] := by
  rfl

/-- Characterization of membership in `lz78Dict xs`. -/
theorem mem_lz78Dict_iff [DecidableEq α] {xs p : List α} :
    p ∈ lz78Dict xs ↔ p = [] ∨ p ∈ lz78Phrases xs := by
  rw [lz78Dict_def, List.mem_cons]

/-- The empty word `[]` always belongs to `lz78Dict xs`. -/
@[simp]
theorem nil_mem_lz78Dict [DecidableEq α] (xs : List α) : [] ∈ lz78Dict xs :=
  mem_lz78Dict_iff.mpr (Or.inl rfl)

/-- Total LZ78 dictionary size `C(x^n) = |Z(x^n)| = (lz78Phrases xs).length + 1`. -/
def lz78Count [DecidableEq α] (xs : List α) : ℕ :=
  (lz78Dict xs).length

/-- Explicit unfolding equation for `lz78Count`. -/
theorem lz78Count_def [DecidableEq α] (xs : List α) :
    lz78Count xs = (lz78Dict xs).length := by
  rfl

/-- The empty string has LZ78 dictionary size `1`. -/
@[simp, grind =]
theorem lz78Count_nil [DecidableEq α] : lz78Count ([] : List α) = 1 := by
  rfl

/-- `lz78Count xs` equals `(lz78Phrases xs).length + 1`. -/
theorem lz78Count_eq_succ [DecidableEq α] (xs : List α) :
    lz78Count xs = (lz78Phrases xs).length + 1 := by
  rw [lz78Count_def, lz78Dict_def, List.length_cons]

/-- Every string has LZ78 dictionary size at least `1`. -/
theorem one_le_lz78Count [DecidableEq α] (xs : List α) : 1 ≤ lz78Count xs := by
  rw [lz78Count_eq_succ]
  exact Nat.le_add_left 1 _

/-- Partition of `xs` into its completed phrases followed by the trailing `current` block. -/
def lz78Blocks [DecidableEq α] (xs : List α) : List (List α) :=
  lz78Phrases xs ++ [(lz78Parse xs).current]

/-- Explicit unfolding equation for `lz78Blocks`. -/
theorem lz78Blocks_def [DecidableEq α] (xs : List α) :
    lz78Blocks xs = lz78Phrases xs ++ [(lz78Parse xs).current] := by
  rfl

/-- On the empty string, `lz78Blocks` is `[[]]`. -/
@[simp, grind =]
theorem lz78Blocks_nil [DecidableEq α] : lz78Blocks ([] : List α) = [[]] := by
  rfl

/-- The number of blocks in `lz78Blocks xs` equals `lz78Count xs`. -/
@[simp]
theorem length_lz78Blocks [DecidableEq α] (xs : List α) :
    (lz78Blocks xs).length = lz78Count xs := by
  rw [lz78Blocks_def, List.length_append, List.length_singleton, lz78Count_eq_succ]

/-- LZ78 context `z_i` immediately prior to symbol index `i` of `xs`. -/
def lz78Context [DecidableEq α] (xs : List α) (i : ℕ) : List α :=
  (lz78Parse (xs.take i)).current

/-- Explicit unfolding equation for `lz78Context`. -/
theorem lz78Context_def [DecidableEq α] (xs : List α) (i : ℕ) :
    lz78Context xs i = (lz78Parse (xs.take i)).current := by
  rfl

/-- At position `0`, the LZ78 context is the empty word `[]`. -/
@[simp, grind =]
theorem lz78Context_zero [DecidableEq α] (xs : List α) :
    lz78Context xs 0 = [] := by
  simp [lz78Context_def]

/-- On a prefix `xs.take i`, every earlier index `j ≤ i` has the exact same LZ78 context as in
`xs`. -/
theorem lz78Context_take [DecidableEq α] (xs : List α) {i j : ℕ} (hji : j ≤ i) :
    lz78Context (xs.take i) j = lz78Context xs j := by
  simp [lz78Context_def, List.take_take, hji]

/-- Context-conditioned subsequence `Y(x^n, z)`: ordered list of symbols `xs[i]` at positions
`i` where `lz78Context xs i = z`. -/
def lz78Subseq [DecidableEq α] (xs : List α) (z : List α) : List α :=
  ((List.finRange xs.length).filter (fun i : Fin xs.length ↦ lz78Context xs i.1 = z)).map
    (fun i : Fin xs.length ↦ xs[i.1]'i.2)

/-- Explicit unfolding equation for `lz78Subseq`. -/
theorem lz78Subseq_def [DecidableEq α] (xs : List α) (z : List α) :
    lz78Subseq xs z =
      ((List.finRange xs.length).filter (fun i : Fin xs.length ↦ lz78Context xs i.1 = z)).map
        (fun i : Fin xs.length ↦ xs[i.1]'i.2) := by
  rfl

/-- On the empty string, every context-conditioned subsequence is empty. -/
@[simp, grind =]
theorem lz78Subseq_nil [DecidableEq α] (z : List α) :
    lz78Subseq ([] : List α) z = [] := by
  simp [lz78Subseq_def]

/-- Appending one symbol `a` to `ys` appends `a` solely to the subsequence at context
`(lz78Parse ys).current`. -/
theorem lz78Subseq_append_singleton [DecidableEq α] (ys : List α) (a : α) (z : List α) :
    lz78Subseq (ys ++ [a]) z =
      if z = (lz78Parse ys).current then lz78Subseq ys z ++ [a] else lz78Subseq ys z := by
  have hlen : ys.length + 1 = (ys ++ [a]).length := by simp
  have hfin : List.finRange (ys ++ [a]).length =
      ((List.finRange ys.length).map Fin.castSucc ++ [Fin.last ys.length]).map (Fin.cast hlen) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      rw [List.getElem_finRange, List.getElem_map, Fin.ext_iff, Fin.val_cast]
      have hi1' : i < ys.length + 1 := by simpa using hi1
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi1') with hi | rfl
      · rw [List.getElem_append_left (by simp [hi]), List.getElem_map, List.getElem_finRange]
        rfl
      · rw [List.getElem_append_right (by simp)]
        simp
  rw [lz78Subseq_def, hfin, List.filter_map, List.map_map, List.filter_append, List.map_append]
  simp only [Function.comp_def, Fin.val_cast]
  have hcast :
      (((List.finRange ys.length).map Fin.castSucc).filter
          (fun i : Fin (ys.length + 1) ↦ decide (lz78Context (ys ++ [a]) i.1 = z))).map
          (fun i : Fin (ys.length + 1) ↦ (ys ++ [a])[i.1]'(by omega)) =
        lz78Subseq ys z := by
    rw [lz78Subseq_def, List.filter_map, List.map_map]
    simp only [Function.comp_def, Fin.val_castSucc]
    have hpred :
        (fun i : Fin ys.length ↦ decide (lz78Context (ys ++ [a]) i.1 = z)) =
        (fun i : Fin ys.length ↦ decide (lz78Context ys i.1 = z)) := by
      funext i
      rw [lz78Context_def, lz78Context_def, List.take_append_of_le_length i.2.le]
    have hval :
        (fun i : Fin ys.length ↦ (ys ++ [a])[i.1]'(by omega)) =
        (fun i : Fin ys.length ↦ ys[i.1]'i.2) := by
      funext i
      exact List.getElem_append_left i.2
    rw [hpred, hval]
  have hlast :
      (([Fin.last ys.length] : List (Fin (ys.length + 1))).filter
          (fun i : Fin (ys.length + 1) ↦ decide (lz78Context (ys ++ [a]) i.1 = z))).map
          (fun i : Fin (ys.length + 1) ↦ (ys ++ [a])[i.1]'(by omega)) =
        if z = (lz78Parse ys).current then [a] else [] := by
    have hctx : lz78Context (ys ++ [a]) ys.length = (lz78Parse ys).current := by
      simp [lz78Context_def]
    by_cases hz : z = (lz78Parse ys).current
    · simp [hz, hctx]
    · simp [hz, hctx, Ne.symm hz]
  rw [hcast, hlast]
  split_ifs <;> simp

/-- Multiplicity of symbol `a` in `xs : List α`. -/
def symbolCount [DecidableEq α] (a : α) (xs : List α) : ℕ :=
  xs.count a

/-- Explicit unfolding equation for `symbolCount`. -/
theorem symbolCount_def [DecidableEq α] (a : α) (xs : List α) :
    symbolCount a xs = xs.count a := by
  rfl

/-- The symbol count in the empty list is `0`. -/
@[simp, grind =]
theorem symbolCount_nil [DecidableEq α] (a : α) : symbolCount a ([] : List α) = 0 := by
  rfl

/-- Symbol count recurrence on `b :: xs`. -/
@[simp]
theorem symbolCount_cons [DecidableEq α] (a b : α) (xs : List α) :
    symbolCount a (b :: xs) = symbolCount a xs + if b = a then 1 else 0 := by
  simp [symbolCount_def, List.count_cons]

/-- Additivity of `symbolCount` under list concatenation. -/
theorem symbolCount_append [DecidableEq α] (a : α) (xs ys : List α) :
    symbolCount a (xs ++ ys) = symbolCount a xs + symbolCount a ys := by
  simp [symbolCount_def, List.count_append]

/-- Any symbol's count is at most the list length. -/
theorem symbolCount_le_length [DecidableEq α] (a : α) (xs : List α) :
    symbolCount a xs ≤ xs.length := by
  rw [symbolCount_def]
  exact List.count_le_length

/-- Over a finite alphabet, the symbol counts of `xs` sum to `xs.length`. -/
theorem sum_symbolCount [Fintype α] [DecidableEq α] (xs : List α) :
    ∑ a : α, symbolCount a xs = xs.length := by
  induction xs with
  | nil => simp
  | cons b t ih =>
    simp only [symbolCount_cons, Finset.sum_add_distrib, ih, List.length_cons]
    simp

end ParserDefs

/-! ### Phrase-tree invariants and block coordinates -/

section TreeInvariants

variable {α : Type*}

private def LZ78Inv (st : LZ78State α) : Prop :=
  st.revPhrases.Nodup ∧
    (∀ p ∈ st.revPhrases, p ≠ []) ∧
    (st.current = [] ∨ st.current ∈ st.revPhrases) ∧
    (∀ p ∈ st.revPhrases, ∀ k : ℕ, p.take k = [] ∨ p.take k ∈ st.revPhrases)

private lemma lz78Inv_init : LZ78Inv (⟨[], []⟩ : LZ78State α) := by
  refine ⟨List.nodup_nil, fun p hp ↦ by simp at hp, Or.inl rfl, fun p hp ↦ by simp at hp⟩

private lemma lz78Inv_step [DecidableEq α] {st : LZ78State α} (h : LZ78Inv st) (a : α) :
    LZ78Inv (lz78Step st a) := by
  rcases h with ⟨hnodup, hne, hcur, hpref⟩
  by_cases hmem : st.current ++ [a] ∈ st.revPhrases
  · rw [lz78Step_of_mem hmem]
    exact ⟨hnodup, hne, Or.inr hmem, hpref⟩
  · rw [lz78Step_of_notMem hmem]
    refine ⟨List.nodup_cons.mpr ⟨hmem, hnodup⟩, ?_, Or.inl rfl, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil a [])
      · exact hne p hp'
    · intro p hp k
      rcases List.mem_cons.mp hp with rfl | hp'
      · by_cases hk : k ≤ st.current.length
        · rw [List.take_append_of_le_length hk]
          rcases hcur with hcur_nil | hcur_mem
          · rw [hcur_nil, List.take_nil]
            exact Or.inl rfl
          · rcases hpref st.current hcur_mem k with htk | htk
            · exact Or.inl htk
            · exact Or.inr (List.mem_cons_of_mem _ htk)
        · have hk' : st.current.length + 1 ≤ k := by omega
          rw [List.take_of_length_le (by simp [hk'])]
          exact Or.inr List.mem_cons_self
      · rcases hpref p hp' k with htk | htk
        · exact Or.inl htk
        · exact Or.inr (List.mem_cons_of_mem _ htk)

private lemma lz78Inv_parse [DecidableEq α] (xs : List α) : LZ78Inv (lz78Parse xs) := by
  induction xs using List.reverseRecOn with
  | nil => simpa using lz78Inv_init
  | append_singleton ys a ih =>
    rw [lz78Parse_append_singleton]
    exact lz78Inv_step ih a

/-- The completed LZ78 phrases of `xs` are pairwise distinct. -/
theorem lz78Phrases_nodup [DecidableEq α] (xs : List α) : (lz78Phrases xs).Nodup := by
  rw [lz78Phrases_def, List.nodup_reverse]
  exact (lz78Inv_parse xs).1

/-- Every completed LZ78 phrase of `xs` is nonempty. -/
theorem ne_nil_of_mem_lz78Phrases [DecidableEq α] {xs p : List α}
    (hp : p ∈ lz78Phrases xs) : p ≠ [] := by
  rw [lz78Phrases_def, List.mem_reverse] at hp
  exact (lz78Inv_parse xs).2.1 p hp

/-- The empty word `[]` is never a completed LZ78 phrase. -/
theorem nil_notMem_lz78Phrases [DecidableEq α] (xs : List α) : [] ∉ lz78Phrases xs :=
  fun h ↦ ne_nil_of_mem_lz78Phrases h rfl

/-- The LZ78 dictionary `lz78Dict xs` has no duplicate entries. -/
theorem lz78Dict_nodup [DecidableEq α] (xs : List α) : (lz78Dict xs).Nodup := by
  rw [lz78Dict_def]
  exact List.nodup_cons.mpr ⟨nil_notMem_lz78Phrases xs, lz78Phrases_nodup xs⟩

/-- The LZ78 dictionary `lz78Dict xs` is prefix-closed: every prefix `p.take k` of a dictionary
phrase `p` also belongs to `lz78Dict xs`. -/
theorem take_mem_lz78Dict [DecidableEq α] {xs p : List α} (hp : p ∈ lz78Dict xs) (k : ℕ) :
    p.take k ∈ lz78Dict xs := by
  rw [mem_lz78Dict_iff] at hp ⊢
  rcases hp with rfl | hp'
  · left
    simp
  · rw [lz78Phrases_def, List.mem_reverse] at hp'
    simpa [lz78Phrases_def, List.mem_reverse] using (lz78Inv_parse xs).2.2.2 p hp' k

/-- The active parser buffer `(lz78Parse xs).current` always belongs to `lz78Dict xs`. -/
theorem lz78Parse_current_mem_dict [DecidableEq α] (xs : List α) :
    (lz78Parse xs).current ∈ lz78Dict xs := by
  rw [mem_lz78Dict_iff, lz78Phrases_def, List.mem_reverse]
  exact (lz78Inv_parse xs).2.2.1

private lemma lz78Phrases_prefix_append_singleton [DecidableEq α] (xs : List α) (a : α) :
    lz78Phrases xs <+: lz78Phrases (xs ++ [a]) := by
  rw [lz78Phrases_def, lz78Phrases_def, lz78Parse_append_singleton]
  by_cases hmem : (lz78Parse xs).current ++ [a] ∈ (lz78Parse xs).revPhrases
  · rw [lz78Step_of_mem hmem]
  · rw [lz78Step_of_notMem hmem, List.reverse_cons]
    exact List.prefix_append _ _

private lemma lz78Phrases_prefix_of_prefix [DecidableEq α] {xs ys : List α} (h : xs <+: ys) :
    lz78Phrases xs <+: lz78Phrases ys := by
  rcases h with ⟨zs, rfl⟩
  induction zs using List.reverseRecOn with
  | nil => simp
  | append_singleton ws a ih =>
    rw [← List.append_assoc]
    exact ih.trans (lz78Phrases_prefix_append_singleton (xs ++ ws) a)

/-- The LZ78 dictionary of any prefix `xs.take i` is a subset of `lz78Dict xs`. -/
theorem lz78Dict_take_subset [DecidableEq α] (xs : List α) (i : ℕ) :
    lz78Dict (xs.take i) ⊆ lz78Dict xs := by
  intro p hp
  rw [mem_lz78Dict_iff] at hp ⊢
  rcases hp with rfl | hp'
  · exact Or.inl rfl
  · exact Or.inr ((lz78Phrases_prefix_of_prefix (List.take_prefix i xs)).subset hp')

/-- Every LZ78 context `lz78Context xs i` belongs to `lz78Dict xs`. -/
theorem lz78Context_mem_dict [DecidableEq α] (xs : List α) (i : ℕ) :
    lz78Context xs i ∈ lz78Dict xs :=
  lz78Dict_take_subset xs i (lz78Parse_current_mem_dict (xs.take i))

/-- Concatenating all completed phrases in `lz78Phrases xs` with `(lz78Parse xs).current`
recovers `xs` identically. -/
theorem lz78Phrases_flatten_append_current [DecidableEq α] (xs : List α) :
    (lz78Phrases xs).flatten ++ (lz78Parse xs).current = xs := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton ys a ih =>
    rw [lz78Phrases_def, lz78Parse_append_singleton]
    by_cases hmem : (lz78Parse ys).current ++ [a] ∈ (lz78Parse ys).revPhrases
    · rw [lz78Step_of_mem hmem]
      dsimp only
      rw [← lz78Phrases_def, ← List.append_assoc, ih]
    · rw [lz78Step_of_notMem hmem]
      dsimp only
      rw [List.reverse_cons, List.flatten_append, List.flatten_singleton, List.append_nil,
        ← lz78Phrases_def, ← List.append_assoc, ih]

/-- Flattening `lz78Blocks xs` recovers `xs` identically. -/
@[simp]
theorem lz78Blocks_flatten [DecidableEq α] (xs : List α) :
    (lz78Blocks xs).flatten = xs := by
  rw [lz78Blocks_def, List.flatten_append, List.flatten_singleton,
    lz78Phrases_flatten_append_current]

/-- Every block in `lz78Blocks xs` belongs to `lz78Dict xs`. -/
theorem mem_lz78Dict_of_mem_lz78Blocks [DecidableEq α] {xs p : List α}
    (hp : p ∈ lz78Blocks xs) : p ∈ lz78Dict xs := by
  rw [lz78Blocks_def, List.mem_append, List.mem_singleton] at hp
  rcases hp with hp | rfl
  · exact mem_lz78Dict_iff.mpr (Or.inr hp)
  · exact lz78Parse_current_mem_dict xs

private lemma length_flatten_take_add_le {B : List (List α)} {b : ℕ} (hb : b < B.length) :
    (B.take b).flatten.length + B[b].length ≤ B.flatten.length := by
  have hsplit : B = B.take b ++ B[b] :: B.drop (b + 1) := by
    rw [← List.drop_eq_getElem_cons hb, List.take_append_drop]
  conv_rhs => rw [hsplit]
  simp only [List.flatten_append, List.flatten_cons, List.length_append]
  omega

private lemma block_pos_inj {B : List (List α)} {b₁ b₂ r₁ r₂ : ℕ}
    (hb₁ : b₁ < B.length) (hr₁ : r₁ < B[b₁].length)
    (hb₂ : b₂ < B.length) (hr₂ : r₂ < B[b₂].length)
    (heq : (B.take b₁).flatten.length + r₁ = (B.take b₂).flatten.length + r₂) :
    b₁ = b₂ ∧ r₁ = r₂ := by
  have hlt : ∀ {a c s t : ℕ} (ha : a < B.length), a < c → c < B.length → s < B[a].length →
      (B.take a).flatten.length + s < (B.take c).flatten.length + t := by
    intro a c s t ha hac _ hs
    have htake : (B.take a).flatten.length + B[a].length ≤ (B.take c).flatten.length := by
      have ha_take : a < (B.take c).length := by simp [hac, ha]
      have hsub := length_flatten_take_add_le ha_take
      simpa [List.take_take, Nat.min_eq_left hac.le, List.getElem_take] using hsub
    omega
  rcases lt_trichotomy b₁ b₂ with h12 | rfl | h21
  · exact False.elim ((hlt hb₁ h12 hb₂ hr₁).ne heq)
  · exact ⟨rfl, by omega⟩
  · exact False.elim ((hlt hb₂ h21 hb₁ hr₂).ne heq.symm)

private lemma exists_block_offset_of_lt_length_flatten {B : List (List α)} {i : ℕ}
    (hi : i < B.flatten.length) :
    ∃ b : ℕ, ∃ hb : b < B.length, ∃ r : ℕ, r < B[b].length ∧
      i = (B.take b).flatten.length + r := by
  induction B generalizing i with
  | nil => simp at hi
  | cons p Bs ih =>
    simp only [List.flatten_cons, List.length_append] at hi
    by_cases hip : i < p.length
    · exact ⟨0, Nat.succ_pos _, i, hip, by simp⟩
    · have hi' : i - p.length < Bs.flatten.length := by omega
      obtain ⟨b, hb, r, hr, hpos⟩ := ih hi'
      refine ⟨b + 1, Nat.succ_lt_succ hb, r, hr, ?_⟩
      simp only [List.take_succ_cons, List.flatten_cons, List.length_append]
      omega

/-- Exact block-coordinate context identity: at offset `r` inside block `b` of `lz78Blocks xs`,
`lz78Context xs` equals the `r`-prefix `(lz78Blocks xs)[b].take r`. -/
theorem lz78Context_eq_take_of_block [DecidableEq α] (xs : List α) {b : ℕ}
    (hb : b < (lz78Blocks xs).length) {r : ℕ} (hr : r < (lz78Blocks xs)[b].length) :
    lz78Context xs (((lz78Blocks xs).take b).flatten.length + r) = (lz78Blocks xs)[b].take r := by
  induction xs using List.reverseRecOn generalizing b r with
  | nil =>
    simp only [lz78Blocks_nil, List.length_singleton] at hb
    have hb0 : b = 0 := by omega
    subst hb0
    simp at hr
  | append_singleton ys a ih =>
    let P := lz78Phrases ys
    let c := (lz78Parse ys).current
    have hys_len : P.flatten.length + c.length = ys.length := by
      have := congrArg List.length (lz78Phrases_flatten_append_current ys)
      simpa [P, c, List.length_append] using this
    by_cases hmem : c ++ [a] ∈ (lz78Parse ys).revPhrases
    · have hblocks : lz78Blocks (ys ++ [a]) = P ++ [c ++ [a]] := by
        simp [lz78Blocks_def, lz78Phrases_def, lz78Parse_append_singleton, lz78Step_of_mem hmem,
          P, c]
      have hb' : b < (P ++ [c ++ [a]]).length := by simpa [hblocks] using hb
      rw [List.length_append, List.length_singleton] at hb'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hb' with hbp | rfl
      · have hb_ys : b < (lz78Blocks ys).length := by
          rw [lz78Blocks_def, List.length_append, List.length_singleton]
          exact Nat.lt_succ_of_lt hbp
        have hget : (lz78Blocks (ys ++ [a]))[b] = (lz78Blocks ys)[b] := by
          simp [hblocks, lz78Blocks_def, List.getElem_append_left hbp, P]
        have htake_eq : ((lz78Blocks (ys ++ [a])).take b).flatten.length =
            ((lz78Blocks ys).take b).flatten.length := by
          simp [hblocks, lz78Blocks_def, List.take_append_of_le_length hbp.le, P]
        have hr_ys : r < (lz78Blocks ys)[b].length := by simpa [hget] using hr
        have hpos_lt : ((lz78Blocks ys).take b).flatten.length + r < ys.length := by
          have := length_flatten_take_add_le hb_ys
          rw [lz78Blocks_flatten] at this
          omega
        rw [htake_eq, hget, lz78Context_def, List.take_append_of_le_length hpos_lt.le]
        exact ih hb_ys hr_ys
      · have hget : (lz78Blocks (ys ++ [a]))[P.length] = c ++ [a] := by
          simp [hblocks]
        have htake_eq :
            ((lz78Blocks (ys ++ [a])).take P.length).flatten.length = P.flatten.length := by
          simp [hblocks]
        have hr' : r < c.length + 1 := by simpa [hget, List.length_append] using hr
        rw [htake_eq, hget]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr' with hrc | rfl
        · have hb_ys : P.length < (lz78Blocks ys).length := by
            simp [lz78Blocks_def, P]
          have hget_ys : (lz78Blocks ys)[P.length] = c := by simp [lz78Blocks_def, P, c]
          have htake_ys : ((lz78Blocks ys).take P.length).flatten.length = P.flatten.length := by
            simp [lz78Blocks_def, P]
          have hpos_lt : P.flatten.length + r < ys.length := by omega
          rw [lz78Context_def, List.take_append_of_le_length hpos_lt.le,
            List.take_append_of_le_length hrc.le]
          simpa [lz78Context_def, htake_ys, hget_ys] using ih hb_ys (by simpa [hget_ys] using hrc)
        · rw [hys_len, lz78Context_def, List.take_left, List.take_left]
    · have hblocks : lz78Blocks (ys ++ [a]) = P ++ [c ++ [a], []] := by
        simp [lz78Blocks_def, lz78Phrases_def, lz78Parse_append_singleton,
          lz78Step_of_notMem hmem, List.reverse_cons, List.append_assoc, P, c]
      have hb' : b < (P ++ [c ++ [a], []]).length := by simpa [hblocks] using hb
      rw [List.length_append] at hb'
      simp only [List.length_cons, List.length_nil] at hb'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hb' with hb1 | rfl
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hb1 with hbp | rfl
        · have hb_ys : b < (lz78Blocks ys).length := by
            rw [lz78Blocks_def, List.length_append, List.length_singleton]
            exact Nat.lt_succ_of_lt hbp
          have hget : (lz78Blocks (ys ++ [a]))[b] = (lz78Blocks ys)[b] := by
            simp [hblocks, lz78Blocks_def, List.getElem_append_left hbp, P]
          have htake_eq : ((lz78Blocks (ys ++ [a])).take b).flatten.length =
              ((lz78Blocks ys).take b).flatten.length := by
            simp [hblocks, lz78Blocks_def, List.take_append_of_le_length hbp.le, P]
          have hr_ys : r < (lz78Blocks ys)[b].length := by simpa [hget] using hr
          have hpos_lt : ((lz78Blocks ys).take b).flatten.length + r < ys.length := by
            have := length_flatten_take_add_le hb_ys
            rw [lz78Blocks_flatten] at this
            omega
          rw [htake_eq, hget, lz78Context_def, List.take_append_of_le_length hpos_lt.le]
          exact ih hb_ys hr_ys
        · have hget : (lz78Blocks (ys ++ [a]))[P.length] = c ++ [a] := by
            simp [hblocks]
          have htake_eq :
              ((lz78Blocks (ys ++ [a])).take P.length).flatten.length = P.flatten.length := by
            simp [hblocks]
          have hr' : r < c.length + 1 := by simpa [hget, List.length_append] using hr
          rw [htake_eq, hget]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hr' with hrc | rfl
          · have hb_ys : P.length < (lz78Blocks ys).length := by
              simp [lz78Blocks_def, P]
            have hget_ys : (lz78Blocks ys)[P.length] = c := by simp [lz78Blocks_def, P, c]
            have htake_ys :
                ((lz78Blocks ys).take P.length).flatten.length = P.flatten.length := by
              simp [lz78Blocks_def, P]
            have hpos_lt : P.flatten.length + r < ys.length := by omega
            rw [lz78Context_def, List.take_append_of_le_length hpos_lt.le,
              List.take_append_of_le_length hrc.le]
            simpa [lz78Context_def, htake_ys, hget_ys] using ih hb_ys (by simpa [hget_ys] using hrc)
          · rw [hys_len, lz78Context_def, List.take_left, List.take_left]
      · have hget : (lz78Blocks (ys ++ [a]))[P.length + 1] = [] := by
          simp [hblocks]
        rw [hget] at hr
        simp at hr

end TreeInvariants

/-! ### Context-subsequence partition and tail bounds -/

section SubsequenceBounds

variable {α : Type*}

/-- The length of `lz78Subseq xs z` equals the cardinality of the fiber
`{i : Fin xs.length | lz78Context xs i = z}`. -/
theorem length_lz78Subseq_eq_card_filter [DecidableEq α] (xs z : List α) :
    (lz78Subseq xs z).length =
      ((Finset.univ : Finset (Fin xs.length)).filter
        fun i : Fin xs.length ↦ lz78Context xs i.1 = z).card := by
  rw [lz78Subseq_def]
  classical
  let l := (List.finRange xs.length).filter (fun i ↦ decide (lz78Context xs i.1 = z))
  have hnodup : l.Nodup := (List.nodup_finRange xs.length).filter _
  have hset : l.toFinset = (Finset.univ : Finset (Fin xs.length)).filter
      fun i : Fin xs.length ↦ lz78Context xs i.1 = z := by
    ext i
    simp [l]
  rw [List.length_map, ← List.toFinset_card_of_nodup hnodup, hset]

/-- The lengths of all context-conditioned subsequences `lz78Subseq xs z` over `z ∈ lz78Dict xs`
sum to `xs.length`. -/
theorem sum_length_lz78Subseq [DecidableEq α] (xs : List α) :
    ∑ z ∈ (lz78Dict xs).toFinset, (lz78Subseq xs z).length = xs.length := by
  simp_rw [length_lz78Subseq_eq_card_filter]
  rw [← Finset.card_eq_sum_card_fiberwise (f := fun i : Fin xs.length ↦ lz78Context xs i)
    (s := Finset.univ) (t := (lz78Dict xs).toFinset)
    (fun i _ ↦ List.mem_toFinset.mpr (lz78Context_mem_dict xs i)), Finset.card_univ,
    Fintype.card_fin]

/-- The length of `lz78Subseq xs z` equals the number of blocks in `lz78Blocks xs` having `z` as
a strict prefix. -/
theorem length_lz78Subseq_eq_card_blocks [DecidableEq α] (xs z : List α) :
    (lz78Subseq xs z).length =
      ((Finset.univ : Finset (Fin (lz78Blocks xs).length)).filter
        fun b : Fin (lz78Blocks xs).length ↦
          z.length < (lz78Blocks xs)[b.1].length ∧
            (lz78Blocks xs)[b.1].take z.length = z).card := by
  rw [length_lz78Subseq_eq_card_filter]
  let B := lz78Blocks xs
  have hBflat : B.flatten.length = xs.length := by simp [B]
  let S₁ : Finset (Fin xs.length) :=
    Finset.univ.filter fun i : Fin xs.length ↦ lz78Context xs i.1 = z
  let S₂ : Finset (Fin B.length) :=
    Finset.univ.filter fun b : Fin B.length ↦
      z.length < B[b.1].length ∧ B[b.1].take z.length = z
  change S₁.card = S₂.card
  refine (Finset.card_bij (s := S₂) (t := S₁)
    (fun (b : Fin B.length) hb ↦
      ⟨(B.take b.1).flatten.length + z.length, by
        have hb' := (Finset.mem_filter.mp hb).2
        have hle := length_flatten_take_add_le b.2
        rw [hBflat] at hle
        omega⟩)
    ?_ ?_ ?_).symm
  · intro b hb
    have hb' := (Finset.mem_filter.mp hb).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simpa [B, hb'.2] using lz78Context_eq_take_of_block xs b.2 hb'.1
  · intro b₁ hb₁ b₂ hb₂ heq
    have h₁ := (Finset.mem_filter.mp hb₁).2
    have h₂ := (Finset.mem_filter.mp hb₂).2
    have hinj := block_pos_inj b₁.2 h₁.1 b₂.2 h₂.1 (congrArg Fin.val heq)
    exact Fin.ext hinj.1
  · intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    have hi_flat : i.1 < B.flatten.length := by omega
    obtain ⟨b, hb, r, hr, hpos⟩ := exists_block_offset_of_lt_length_flatten hi_flat
    have hctx : lz78Context xs i.1 = B[b].take r := by
      simpa [B, hpos] using lz78Context_eq_take_of_block xs hb hr
    have htake : B[b].take r = z := hctx.symm.trans hi'
    have hr_len : r = z.length := by
      have := congrArg List.length htake
      simpa [Nat.min_eq_left hr.le] using this
    subst hr_len
    refine ⟨⟨b, hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr, htake⟩, ?_⟩
    exact Fin.ext hpos.symm

/-- For every cutoff `k`, at most `k * lz78Count xs` positions in `xs` have LZ78 context of length
strictly less than `k`. -/
theorem card_filter_length_lz78Context_lt [DecidableEq α] (xs : List α) (k : ℕ) :
    ((Finset.univ : Finset (Fin xs.length)).filter
      fun i : Fin xs.length ↦ (lz78Context xs i.1).length < k).card ≤ k * lz78Count xs := by
  let B := lz78Blocks xs
  have hBflat : B.flatten.length = xs.length := by simp [B]
  let S : Finset (Fin xs.length) :=
    Finset.univ.filter fun i : Fin xs.length ↦ (lz78Context xs i.1).length < k
  let T : Finset (Fin B.length × ℕ) := Finset.univ ×ˢ Finset.range k
  let f : Fin xs.length → Fin B.length × ℕ := fun i ↦
    let h := exists_block_offset_of_lt_length_flatten (by omega : i.1 < B.flatten.length)
    (⟨h.choose, h.choose_spec.choose⟩, (lz78Context xs i.1).length)
  have hf_mem : ∀ i ∈ S, f i ∈ T := by
    intro i hi
    have hik : (lz78Context xs i.1).length < k := (Finset.mem_filter.mp hi).2
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hik⟩
  have hf_inj : Set.InjOn f S := by
    intro i₁ _ i₂ _ heq
    have h1 := exists_block_offset_of_lt_length_flatten (by omega : i₁.1 < B.flatten.length)
    have h2 := exists_block_offset_of_lt_length_flatten (by omega : i₂.1 < B.flatten.length)
    have hb1 : h1.choose < B.length := h1.choose_spec.choose
    have hr1 : h1.choose_spec.choose_spec.choose < B[h1.choose].length :=
      h1.choose_spec.choose_spec.choose_spec.1
    have hpos1 : i₁.1 = (B.take h1.choose).flatten.length + h1.choose_spec.choose_spec.choose :=
      h1.choose_spec.choose_spec.choose_spec.2
    have hb2 : h2.choose < B.length := h2.choose_spec.choose
    have hr2 : h2.choose_spec.choose_spec.choose < B[h2.choose].length :=
      h2.choose_spec.choose_spec.choose_spec.1
    have hpos2 : i₂.1 = (B.take h2.choose).flatten.length + h2.choose_spec.choose_spec.choose :=
      h2.choose_spec.choose_spec.choose_spec.2
    have hlen1 : (lz78Context xs i₁.1).length = h1.choose_spec.choose_spec.choose := by
      have hctx := lz78Context_eq_take_of_block xs hb1 hr1
      rw [← hpos1] at hctx
      have hlen := congrArg List.length hctx
      rw [List.length_take] at hlen
      exact hlen.trans (Nat.min_eq_left hr1.le)
    have hlen2 : (lz78Context xs i₂.1).length = h2.choose_spec.choose_spec.choose := by
      have hctx := lz78Context_eq_take_of_block xs hb2 hr2
      rw [← hpos2] at hctx
      have hlen := congrArg List.length hctx
      rw [List.length_take] at hlen
      exact hlen.trans (Nat.min_eq_left hr2.le)
    have hbeq : h1.choose = h2.choose := congrArg (fun p ↦ p.1.1) heq
    have hreq : h1.choose_spec.choose_spec.choose = h2.choose_spec.choose_spec.choose := by
      rw [← hlen1, ← hlen2]
      exact congrArg Prod.snd heq
    have htake_eq : (B.take h1.choose).flatten.length = (B.take h2.choose).flatten.length :=
      congrArg (fun k ↦ (B.take k).flatten.length) hbeq
    exact Fin.ext (by omega)
  have hle := Finset.card_le_card_of_injOn f hf_mem hf_inj
  simpa [S, T, Finset.card_product, Finset.card_univ, Fintype.card_fin, Finset.card_range, B,
    length_lz78Blocks, mul_comm] using hle

/-- Every context-conditioned subsequence has length at most that of the root subsequence
`lz78Subseq xs []`. -/
theorem length_lz78Subseq_le_root [DecidableEq α] (xs z : List α) :
    (lz78Subseq xs z).length ≤ (lz78Subseq xs []).length := by
  rw [length_lz78Subseq_eq_card_blocks, length_lz78Subseq_eq_card_blocks]
  refine Finset.card_le_card fun b hb ↦ ?_
  have hb' := (Finset.mem_filter.mp hb).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by simp⟩
  have hzero : ([] : List α).length = 0 := rfl
  omega

/-- Every context-conditioned subsequence has length at most `lz78Count xs`. -/
theorem length_lz78Subseq_le_count [DecidableEq α] (xs z : List α) :
    (lz78Subseq xs z).length ≤ lz78Count xs := by
  rw [length_lz78Subseq_eq_card_blocks]
  calc
    ((Finset.univ : Finset (Fin (lz78Blocks xs).length)).filter _).card
      ≤ (Finset.univ : Finset (Fin (lz78Blocks xs).length)).card := Finset.card_filter_le _ _
    _ = lz78Count xs := by simp

private lemma length_lz78Subseq_take_succ_lt [DecidableEq α] (xs : List α) {b : ℕ}
    (hb : b < (lz78Blocks xs).length) {r : ℕ} (hr : r + 1 < (lz78Blocks xs)[b].length) :
    (lz78Subseq xs ((lz78Blocks xs)[b].take (r + 1))).length + 1 ≤
      (lz78Subseq xs ((lz78Blocks xs)[b].take r)).length := by
  let B := lz78Blocks xs
  have hrB : r + 1 < B[b].length := hr
  let z₁ := B[b].take r
  let z₂ := B[b].take (r + 1)
  have hz₁_len : z₁.length = r := by simp [z₁, Nat.min_eq_left (by omega : r ≤ B[b].length)]
  have hz₂_len : z₂.length = r + 1 := by simp [z₂, hrB.le]
  have hz₂_mem_dict : z₂ ∈ lz78Dict xs :=
    take_mem_lz78Dict (mem_lz78Dict_of_mem_lz78Blocks (List.getElem_mem hb)) (r + 1)
  have hz₂_ne : z₂ ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    rw [hz₂_len] at hlen
    simp at hlen
  have hz₂_mem_phrases : z₂ ∈ lz78Phrases xs := by
    rcases mem_lz78Dict_iff.mp hz₂_mem_dict with h | h
    · exact False.elim (hz₂_ne h)
    · exact h
  have hz₂_mem_blocks : z₂ ∈ B := by
    dsimp [B]
    rw [lz78Blocks_def]
    exact List.mem_append_left _ hz₂_mem_phrases
  obtain ⟨b₀, hb₀, hb₀_eq⟩ := List.mem_iff_getElem.mp hz₂_mem_blocks
  rw [length_lz78Subseq_eq_card_blocks, length_lz78Subseq_eq_card_blocks]
  let S₁ := (Finset.univ : Finset (Fin B.length)).filter
    fun b' : Fin B.length ↦ z₁.length < B[b'.1].length ∧ B[b'.1].take z₁.length = z₁
  let S₂ := (Finset.univ : Finset (Fin B.length)).filter
    fun b' : Fin B.length ↦ z₂.length < B[b'.1].length ∧ B[b'.1].take z₂.length = z₂
  let b₀' : Fin B.length := ⟨b₀, hb₀⟩
  have hb₀_not_S₂ : b₀' ∉ S₂ := by
    intro hmem
    have hlt := (Finset.mem_filter.mp hmem).2.1
    change z₂.length < B[b₀].length at hlt
    rw [hb₀_eq] at hlt
    exact Nat.lt_irrefl _ hlt
  have hb₀_S₁ : b₀' ∈ S₁ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · change z₁.length < B[b₀].length
      rw [hb₀_eq, hz₁_len, hz₂_len]
      omega
    · change B[b₀].take z₁.length = z₁
      rw [hb₀_eq, hz₁_len]
      simp [z₁, z₂, List.take_take]
  have hsub : insert b₀' S₂ ⊆ S₁ := by
    intro b' hb'
    rcases Finset.mem_insert.mp hb' with rfl | hb₂
    · exact hb₀_S₁
    · have h₂ := (Finset.mem_filter.mp hb₂).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · omega
      · have htake : B[b'.1].take r = z₁ := by
          have htake2 : B[b'.1].take (r + 1) = z₂ := by simpa [hz₂_len] using h₂.2
          calc
            B[b'.1].take r = (B[b'.1].take (r + 1)).take r := by
              simp [List.take_take]
            _ = z₂.take r := by rw [htake2]
            _ = z₁ := by simp [z₁, z₂, List.take_take]
        simpa [hz₁_len] using htake
  calc
    S₂.card + 1 = (insert b₀' S₂).card := (Finset.card_insert_of_notMem hb₀_not_S₂).symm
    _ ≤ S₁.card := Finset.card_le_card hsub

/-- Lower bound on `lz78Subseq` length along a block: at offset `r` inside block `b`, the
subsequence at context `B[b].take r` has length at least `B[b].length - r`. -/
theorem le_length_lz78Subseq_of_block [DecidableEq α] (xs : List α) {b : ℕ}
    (hb : b < (lz78Blocks xs).length) {r : ℕ} (hr : r < (lz78Blocks xs)[b].length) :
    (lz78Blocks xs)[b].length - r ≤ (lz78Subseq xs ((lz78Blocks xs)[b].take r)).length := by
  let B := lz78Blocks xs
  have hrB : r < B[b].length := hr
  have hbase : ∀ s, s < B[b].length → 1 ≤ (lz78Subseq xs (B[b].take s)).length := by
    intro s hs
    rw [length_lz78Subseq_eq_card_blocks]
    refine Finset.card_pos.mpr ⟨⟨b, hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · change (B[b].take s).length < B[b].length
      simp [Nat.min_eq_left hs.le, hs]
    · change B[b].take (B[b].take s).length = B[b].take s
      simp [Nat.min_eq_left hs.le]
  have hind : ∀ k s, s < B[b].length → B[b].length - s = k + 1 →
      k + 1 ≤ (lz78Subseq xs (B[b].take s)).length := by
    intro k
    induction k with
    | zero =>
      intro s hs _
      exact hbase s hs
    | succ k ih =>
      intro s hs hdiff
      have hs1 : s + 1 < B[b].length := by omega
      have hih := ih (s + 1) hs1 (by omega)
      have hstep := length_lz78Subseq_take_succ_lt xs hb hs1
      change (lz78Subseq xs (B[b].take (s + 1))).length + 1 ≤
        (lz78Subseq xs (B[b].take s)).length at hstep
      omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : B[b].length - r ≠ 0)
  have res := hind k r hrB hk
  dsimp [B] at res hk
  omega

/-- If a word `z` is a strict prefix of block `b` in `lz78Blocks xs`, then
`B[b].length - z.length ≤ (lz78Subseq xs z).length`. -/
theorem le_length_lz78Subseq_of_mem_dict [DecidableEq α] (xs : List α) {b : ℕ}
    (hb : b < (lz78Blocks xs).length) {z : List α}
    (hz : z.length < (lz78Blocks xs)[b].length) (hpref : (lz78Blocks xs)[b].take z.length = z) :
    (lz78Blocks xs)[b].length - z.length ≤ (lz78Subseq xs z).length := by
  simpa [hpref] using le_length_lz78Subseq_of_block xs hb hz

/-- Inside any single block `b`, at most `M` offsets `r` have context-conditioned subsequence
length strictly below `M`. -/
theorem card_filter_lz78Blocks_subseq_le [DecidableEq α] (xs : List α) {b : ℕ}
    (hb : b < (lz78Blocks xs).length) (M : ℕ) :
    ((Finset.univ : Finset (Fin (lz78Blocks xs)[b].length)).filter
      fun r : Fin (lz78Blocks xs)[b].length ↦
        (lz78Subseq xs ((lz78Blocks xs)[b].take r.1)).length < M).card ≤ M := by
  let len := (lz78Blocks xs)[b].length
  let S : Finset (Fin len) := Finset.univ.filter
    fun r : Fin len ↦ (lz78Subseq xs ((lz78Blocks xs)[b].take r.1)).length < M
  change S.card ≤ M
  have hsub : S.image Fin.val ⊆ Finset.Ico (len - M) len := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨r, hr, rfl⟩
    have hr_lt : (lz78Subseq xs ((lz78Blocks xs)[b].take r.1)).length < M :=
      (Finset.mem_filter.mp hr).2
    have hle := le_length_lz78Subseq_of_block xs hb r.2
    exact Finset.mem_Ico.mpr ⟨by omega, r.2⟩
  calc
    S.card = (S.image Fin.val).card := (Finset.card_image_of_injective S Fin.val_injective).symm
    _ ≤ (Finset.Ico (len - M) len).card := Finset.card_le_card hsub
    _ ≤ M := by rw [Nat.card_Ico]; omega

private lemma sum_length_blocks [DecidableEq α] (xs : List α) :
    ∑ b : Fin (lz78Blocks xs).length, (lz78Blocks xs)[b].length = xs.length := by
  have hsum : (∑ b : Fin (lz78Blocks xs).length, (lz78Blocks xs)[b].length) =
      (lz78Blocks xs).flatten.length := by
    rw [List.length_flatten, ← List.sum_ofFn]
    congr 1
    exact List.ext_getElem (by simp) fun i hi _ ↦ by simp
  simpa using hsum

/-- Total number of positions in `xs` whose context-conditioned subsequence has length `< M` is
bounded by `M * (xs.length / L) + L * ((∑ ℓ ∈ Finset.Ico 1 L, |α|^ℓ) + 1)` for any cutoff
`1 ≤ L`. -/
theorem card_filter_length_lz78Subseq_le_add [Fintype α] [DecidableEq α] (xs : List α)
    (M : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    ((Finset.univ : Finset (Fin xs.length)).filter
      fun i : Fin xs.length ↦ (lz78Subseq xs (lz78Context xs i.1)).length < M).card ≤
      M * (xs.length / L) + L * ((∑ ℓ ∈ Finset.Ico 1 L, (Fintype.card α) ^ ℓ) + 1) := by
  classical
  let B := lz78Blocks xs
  have hBflat : B.flatten.length = xs.length := by simp [B]
  let S : Finset (Fin xs.length) := Finset.univ.filter
    fun i : Fin xs.length ↦ (lz78Subseq xs (lz78Context xs i.1)).length < M
  change S.card ≤ _
  let longB : Finset (Fin B.length) := Finset.univ.filter fun b : Fin B.length ↦ L ≤ B[b.1].length
  let shortB : Finset (Fin B.length) := Finset.univ.filter fun b : Fin B.length ↦ B[b.1].length < L
  let posOf : (Σ b : Fin B.length, Fin B[b.1].length) → Fin xs.length := fun p ↦
    ⟨(B.take p.1.1).flatten.length + p.2.1, by
      have hle := length_flatten_take_add_le p.1.2
      have hp := p.2.2
      omega⟩
  let longTarget : Finset (Σ b : Fin B.length, Fin B[b.1].length) :=
    longB.sigma fun b ↦
      (Finset.univ : Finset (Fin B[b.1].length)).filter fun r : Fin B[b.1].length ↦
        (lz78Subseq xs (B[b.1].take r.1)).length < M
  let shortTarget : Finset (Σ b : Fin B.length, Fin B[b.1].length) :=
    shortB.sigma fun _ ↦ Finset.univ
  have hS_sub : S ⊆ (longTarget ∪ shortTarget).image posOf := by
    intro i hi
    have hi_flat : i.1 < B.flatten.length := by omega
    obtain ⟨b, hb, r, hr, hpos⟩ := exists_block_offset_of_lt_length_flatten hi_flat
    have hctx : lz78Context xs i.1 = B[b].take r := by
      simpa [B, hpos] using lz78Context_eq_take_of_block xs hb hr
    have hltM : (lz78Subseq xs (B[b].take r)).length < M := by
      rw [← hctx]
      exact (Finset.mem_filter.mp hi).2
    refine Finset.mem_image.mpr ⟨⟨⟨b, hb⟩, ⟨r, hr⟩⟩, ?_, Fin.ext hpos.symm⟩
    by_cases hlong : L ≤ B[b].length
    · exact Finset.mem_union_left _ (Finset.mem_sigma.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlong⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, hltM⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sigma.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_not_le hlong⟩, Finset.mem_univ _⟩)
  have hS_le : S.card ≤ longTarget.card + shortTarget.card := by
    calc
      S.card ≤ ((longTarget ∪ shortTarget).image posOf).card := Finset.card_le_card hS_sub
      _ ≤ (longTarget ∪ shortTarget).card := Finset.card_image_le
      _ ≤ longTarget.card + shortTarget.card := Finset.card_union_le _ _
  have hlong_card : longB.card ≤ xs.length / L := by
    rw [Nat.le_div_iff_mul_le hL, mul_comm]
    calc
      L * longB.card = ∑ _ ∈ longB, L := by simp [Finset.sum_const, mul_comm]
      _ ≤ ∑ b ∈ longB, B[b.1].length :=
        Finset.sum_le_sum fun b hb ↦ (Finset.mem_filter.mp hb).2
      _ ≤ ∑ b : Fin B.length, B[b.1].length :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = xs.length := sum_length_blocks xs
  have hlongTarget : longTarget.card ≤ M * (xs.length / L) := by
    rw [Finset.card_sigma]
    calc
      ∑ b ∈ longB, ((Finset.univ : Finset (Fin B[b.1].length)).filter
          fun r : Fin B[b.1].length ↦ (lz78Subseq xs (B[b.1].take r.1)).length < M).card
        ≤ ∑ _ ∈ longB, M := Finset.sum_le_sum fun b _ ↦ card_filter_lz78Blocks_subseq_le xs b.2 M
      _ = M * longB.card := by simp [Finset.sum_const, mul_comm]
      _ ≤ M * (xs.length / L) := Nat.mul_le_mul_left M hlong_card
  let shortPhrases : Finset (Fin (lz78Phrases xs).length) :=
    Finset.univ.filter fun b : Fin (lz78Phrases xs).length ↦ (lz78Phrases xs)[b.1].length < L
  have hshortB_le : shortB.card ≤ shortPhrases.card + 1 := by
    let g : Fin B.length → Option (Fin (lz78Phrases xs).length) := fun b ↦
      if h : b.1 < (lz78Phrases xs).length then some ⟨b.1, h⟩ else none
    have hg_mem : ∀ b ∈ shortB, g b ∈ (shortPhrases.image some ∪ {none}) := by
      intro b hb
      have hblen : B[b.1].length < L := (Finset.mem_filter.mp hb).2
      by_cases hlt : b.1 < (lz78Phrases xs).length
      · have hB_eq : B[b.1] = (lz78Phrases xs)[b.1] := by
          simp [B, lz78Blocks_def, List.getElem_append_left hlt]
        refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨b.1, hlt⟩, ?_, ?_⟩)
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hB_eq] using hblen⟩
        · simp [g, hlt]
      · refine Finset.mem_union_right _ (Finset.mem_singleton.mpr ?_)
        simp [g, hlt]
    have hg_inj : Set.InjOn g shortB := by
      intro b₁ _ b₂ _ heq
      dsimp [g] at heq
      split_ifs at heq with h₁ h₂
      · exact Fin.ext (by simpa using congrArg Fin.val (Option.some.inj heq))
      · have hb₁_eq : b₁.1 = (lz78Phrases xs).length := by
          have := b₁.2
          simp [B, lz78Blocks_def] at this
          omega
        have hb₂_eq : b₂.1 = (lz78Phrases xs).length := by
          have := b₂.2
          simp [B, lz78Blocks_def] at this
          omega
        exact Fin.ext (hb₁_eq.trans hb₂_eq.symm)
    calc
      shortB.card ≤ (shortPhrases.image some ∪ {none}).card :=
        Finset.card_le_card_of_injOn g hg_mem hg_inj
      _ ≤ (shortPhrases.image some).card + ({none} : Finset (Option _)).card :=
        Finset.card_union_le _ _
      _ ≤ shortPhrases.card + 1 := Nat.add_le_add Finset.card_image_le (by simp)
  have hshortPhrases : shortPhrases.card ≤ ∑ ℓ ∈ Finset.Ico 1 L, (Fintype.card α) ^ ℓ := by
    let enc : Fin (lz78Phrases xs).length → Σ ℓ : ℕ, (Fin ℓ → α) := fun b ↦
      ⟨(lz78Phrases xs)[b.1].length, fun j ↦ (lz78Phrases xs)[b.1][j.1]⟩
    let target : Finset (Σ ℓ : ℕ, (Fin ℓ → α)) :=
      (Finset.Ico 1 L).sigma fun _ ↦ Finset.univ
    have henc_mem : ∀ b ∈ shortPhrases, enc b ∈ target := by
      intro b hb
      have hblen : (lz78Phrases xs)[b.1].length < L := (Finset.mem_filter.mp hb).2
      have hne : (lz78Phrases xs)[b.1] ≠ [] :=
        ne_nil_of_mem_lz78Phrases (List.getElem_mem b.2)
      have hpos : 1 ≤ (lz78Phrases xs)[b.1].length := List.length_pos_of_ne_nil hne
      exact Finset.mem_sigma.mpr ⟨Finset.mem_Ico.mpr ⟨hpos, hblen⟩, Finset.mem_univ _⟩
    have henc_inj : Set.InjOn enc shortPhrases := by
      intro b₁ _ b₂ _ heq
      have hlist : List.ofFn (enc b₁).2 = List.ofFn (enc b₂).2 := by
        cases h : enc b₁
        cases h' : enc b₂
        rw [h, h'] at heq
        cases heq
        rfl
      have hget : (lz78Phrases xs)[b₁.1] = (lz78Phrases xs)[b₂.1] := by
        simpa [enc] using hlist
      exact Fin.ext ((lz78Phrases_nodup xs).getElem_inj_iff.mp hget)
    calc
      shortPhrases.card ≤ target.card := Finset.card_le_card_of_injOn enc henc_mem henc_inj
      _ = ∑ ℓ ∈ Finset.Ico 1 L, (Fintype.card α) ^ ℓ := by
        simp [target, Finset.card_sigma]
  have hshortTarget :
      shortTarget.card ≤ L * ((∑ ℓ ∈ Finset.Ico 1 L, (Fintype.card α) ^ ℓ) + 1) := by
    rw [Finset.card_sigma]
    calc
      ∑ b ∈ shortB, (Finset.univ : Finset (Fin B[b.1].length)).card
        = ∑ b ∈ shortB, B[b.1].length := by simp
      _ ≤ ∑ _ ∈ shortB, L :=
        Finset.sum_le_sum fun b hb ↦ (Finset.mem_filter.mp hb).2.le
      _ = L * shortB.card := by simp [Finset.sum_const, mul_comm]
      _ ≤ L * (shortPhrases.card + 1) := Nat.mul_le_mul_left L hshortB_le
      _ ≤ L * ((∑ ℓ ∈ Finset.Ico 1 L, (Fintype.card α) ^ ℓ) + 1) :=
        Nat.mul_le_mul_left L (Nat.add_le_add_right hshortPhrases 1)
  exact hS_le.trans (Nat.add_le_add hlongTarget hshortTarget)

end SubsequenceBounds

/-! ### Concrete binary witness -/

section BinaryWitness

/-- Concrete binary witness (`00011001`): verifies the LZ78 phrases `[[0], [0, 0], [1], [1, 0],
[0, 1]]`, empty trailing buffer, phrase count `6`, and context subsequences at `[]` and `[0]`. -/
private theorem lz78Parse_binary_witness :
    lz78Phrases ([0, 0, 0, 1, 1, 0, 0, 1] : List (Fin 2)) =
        [[0], [0, 0], [1], [1, 0], [0, 1]] ∧
      (lz78Parse ([0, 0, 0, 1, 1, 0, 0, 1] : List (Fin 2))).current = [] ∧
      lz78Count ([0, 0, 0, 1, 1, 0, 0, 1] : List (Fin 2)) = 6 ∧
      lz78Subseq ([0, 0, 0, 1, 1, 0, 0, 1] : List (Fin 2)) [] = [0, 0, 1, 1, 0] ∧
      lz78Subseq ([0, 0, 0, 1, 1, 0, 0, 1] : List (Fin 2)) [0] = [0, 1] := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · simp [lz78Subseq_def, lz78Context_def, List.finRange]
    rfl
  · simp [lz78Subseq_def, lz78Context_def, List.finRange]
    rfl

end BinaryWitness

end PaperLib.InformationTheory
