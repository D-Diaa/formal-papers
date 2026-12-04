module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.Set.Card

import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fractional Deletion Channels, List-Decodable Deletion Codes, Concatenation, and the Binary Barrier

This module develops the foundational carrier and structural theory of fractional unique-decoding
and list-decodable adversarial deletion codes on fixed-length words `Fin m → α`, together with
code rate, code concatenation, index labeling, and the sharp $1/2$-deletion zero-rate barrier for
binary alphabets:

1. **Longest common subsequence on fixed-length words (`TauCeti.wordCommonSubseqs`,
   `TauCeti.wordLcsLen`)**: defines the set of common subsequences of `u : Fin m → α` and
   `v : Fin n → α` and its attained supremum length without requiring `[DecidableEq α]`, proves
   symmetry, length bounds, exact attainment, and computable finset evaluation when
   `[DecidableEq α]` is available.
2. **Fractional deletion outputs and unique-decoding deletion codes
   (`TauCeti.fracDeletionOutputs`, `TauCeti.IsFracDeletionCode`, `TauCeti.decodeFracDeletion`)**:
   characterizes unique decodability against a `δ`-fraction of worst-case deletions via pairwise
   disjointness of surviving subword sets, proves the exact equivalence with
   `(wordLcsLen u v : ℝ) < (1 - δ) * m` (and integer ceiling form `wordLcsLen u v < ⌈(1 - δ) * m⌉₊`
   when `δ ≤ 1`), and constructs an explicit total recovery map `decodeFracDeletion`.
3. **List-decodable deletion codes (`TauCeti.IsListDeletionCode`, `TauCeti.listDecodeDeletion`)**:
   defines `(δ, L)` list-decodability from deletions via `Set.encard ≤ L` (avoiding infinite-set
   cardinality junk on arbitrary alphabets), proves exact equivalence with fixed-length subword
   queries of length `⌈(1 - δ) * m⌉₊` when `δ ≤ 1`, establishes equivalence of `(δ, 1)`
   list-decodability with `IsFracDeletionCode δ`, and constructs the explicit finset list decoder
   `listDecodeDeletion`.
4. **Normalized block-code rate, concatenation, and index labeling (`TauCeti.blockCodeRate`,
   `TauCeti.concatWord`, `TauCeti.concatCode`, `TauCeti.indexLabelWord`)**: defines base-$2$
   normalized code rate $\frac{\log_2 |C|}{m \log_2 |\Sigma|}$, block concatenation into
   `Fin (n * m) → α` with flatten characterization `ofFn (concatWord w) = (ofFn ...).flatten`,
   multiplicativity of concatenated rates for injective encoders, and coordinate-index pairing
   `i ↦ (i, c i)`.
5. **Binary $1/2$-deletion pigeonhole barrier and concrete `[Nontrivial]` witnesses**: proves that
   every binary word `u : Fin m → Bool` contains either `0^{⌈m/2⌉}` or `1^{⌈m/2⌉}` in its
   `(1 / 2)`-deletion output set, yielding `C.encard ≤ 2` for every `(1 / 2)`-unique-decodable
   binary code and `C.encard ≤ 2 * L` for every `(1 / 2, L)`-list-decodable binary code, together
   with non-degenerate binary witnesses separating unique and list decoding.

## Main declarations

- `TauCeti.wordCommonSubseqs`, `TauCeti.wordLcsLen`,
  `TauCeti.exists_mem_wordCommonSubseqs_length_eq`, `TauCeti.le_wordLcsLen_iff`,
  `TauCeti.wordLcsLen_lt_iff`
- `TauCeti.fracDeletionOutputs`, `TauCeti.IsFracDeletionCode`,
  `TauCeti.isFracDeletionCode_iff_forall_wordLcsLen_lt`, `TauCeti.decodeFracDeletion`,
  `TauCeti.decodeFracDeletion_eq`
- `TauCeti.IsListDeletionCode`, `TauCeti.isListDeletionCode_iff_forall_length_eq_ceil`,
  `TauCeti.isListDeletionCode_one_iff_isFracDeletionCode`, `TauCeti.listDecodeDeletion`,
  `TauCeti.card_listDecodeDeletion_le`
- `TauCeti.blockCodeRate`, `TauCeti.concatWord`, `TauCeti.ofFn_concatWord`, `TauCeti.concatCode`,
  `TauCeti.indexLabelWord`, `TauCeti.blockCodeRate_concat_eq`
- `TauCeti.replicate_false_or_true_mem_fracDeletionOutputs_half`,
  `TauCeti.encard_le_two_of_isFracDeletionCode_half`,
  `TauCeti.encard_le_two_mul_of_isListDeletionCode_half`
-/

@[expose] public section

open Finset Function Set
open scoped List

namespace TauCeti

/-! ### Longest common subsequence on fixed-length words -/

section WordLCS

variable {α : Type*}

/-- The set of all lists `s : List α` appearing as a subsequence of both `List.ofFn u` and
`List.ofFn v`. -/
def wordCommonSubseqs {m n : ℕ} (u : Fin m → α) (v : Fin n → α) : Set (List α) :=
  {s : List α | s <+ List.ofFn u ∧ s <+ List.ofFn v}

/-- Definitional unfolding of `TauCeti.wordCommonSubseqs`. -/
theorem wordCommonSubseqs_def {m n : ℕ} (u : Fin m → α) (v : Fin n → α) :
    wordCommonSubseqs u v = {s : List α | s <+ List.ofFn u ∧ s <+ List.ofFn v} := rfl

/-- Membership characterization for `wordCommonSubseqs u v`. -/
@[simp, grind =]
theorem mem_wordCommonSubseqs_iff {m n : ℕ} {u : Fin m → α} {v : Fin n → α} {s : List α} :
    s ∈ wordCommonSubseqs u v ↔ s <+ List.ofFn u ∧ s <+ List.ofFn v := Iff.rfl

/-- The empty list is always a common subsequence of `u` and `v`. -/
theorem nil_mem_wordCommonSubseqs {m n : ℕ} (u : Fin m → α) (v : Fin n → α) :
    [] ∈ wordCommonSubseqs u v :=
  ⟨List.nil_sublist _, List.nil_sublist _⟩

private lemma bddAbove_image_length_wordCommonSubseqs {m n : ℕ} (u : Fin m → α) (v : Fin n → α) :
    BddAbove (List.length '' wordCommonSubseqs u v) := by
  refine ⟨min m n, ?_⟩
  rintro _ ⟨s, ⟨hsu, hsv⟩, rfl⟩
  exact le_min ((hsu.length_le).trans_eq List.length_ofFn)
    ((hsv.length_le).trans_eq List.length_ofFn)

private lemma nonempty_image_length_wordCommonSubseqs {m n : ℕ} (u : Fin m → α) (v : Fin n → α) :
    (List.length '' wordCommonSubseqs u v).Nonempty :=
  ⟨0, [], nil_mem_wordCommonSubseqs u v, rfl⟩

/-- Length of a longest common subsequence of two fixed-length words `u : Fin m → α` and
`v : Fin n → α`, defined without decidable equality as the supremum of lengths over
`wordCommonSubseqs u v`. -/
noncomputable def wordLcsLen {m n : ℕ} (u : Fin m → α) (v : Fin n → α) : ℕ :=
  sSup (List.length '' wordCommonSubseqs u v)

/-- Definitional unfolding of `TauCeti.wordLcsLen`. -/
theorem wordLcsLen_def {m n : ℕ} (u : Fin m → α) (v : Fin n → α) :
    wordLcsLen u v = sSup (List.length '' wordCommonSubseqs u v) := rfl

/-- Every common subsequence of `u` and `v` has length at most `wordLcsLen u v`. -/
theorem length_le_wordLcsLen_of_sublist {m n : ℕ} {u : Fin m → α} {v : Fin n → α} {s : List α}
    (hsu : s <+ List.ofFn u) (hsv : s <+ List.ofFn v) :
    s.length ≤ wordLcsLen u v :=
  le_csSup (bddAbove_image_length_wordCommonSubseqs u v) ⟨s, ⟨hsu, hsv⟩, rfl⟩

/-- There exists a common subsequence of `u` and `v` whose length equals `wordLcsLen u v`. -/
theorem exists_mem_wordCommonSubseqs_length_eq {m n : ℕ} (u : Fin m → α) (v : Fin n → α) :
    ∃ s ∈ wordCommonSubseqs u v, s.length = wordLcsLen u v := by
  rcases Nat.sSup_mem (nonempty_image_length_wordCommonSubseqs u v)
    (bddAbove_image_length_wordCommonSubseqs u v) with ⟨s, hs, hlen⟩
  exact ⟨s, hs, hlen⟩

/-- `wordLcsLen u v` is bounded by `m`. -/
theorem wordLcsLen_le_left {m n : ℕ} (u : Fin m → α) (v : Fin n → α) :
    wordLcsLen u v ≤ m := by
  rcases exists_mem_wordCommonSubseqs_length_eq u v with ⟨s, ⟨hsu, -⟩, hlen⟩
  exact hlen ▸ (hsu.length_le.trans_eq List.length_ofFn)

/-- `wordLcsLen u v` is bounded by `n`. -/
theorem wordLcsLen_le_right {m n : ℕ} (u : Fin m → α) (v : Fin n → α) :
    wordLcsLen u v ≤ n := by
  rcases exists_mem_wordCommonSubseqs_length_eq u v with ⟨s, ⟨-, hsv⟩, hlen⟩
  exact hlen ▸ (hsv.length_le.trans_eq List.length_ofFn)

/-- Symmetry of `TauCeti.wordLcsLen`. -/
theorem wordLcsLen_comm {m n : ℕ} (u : Fin m → α) (v : Fin n → α) :
    wordLcsLen u v = wordLcsLen v u := by
  have hset : wordCommonSubseqs u v = wordCommonSubseqs v u := by
    ext s
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
  rw [wordLcsLen_def, wordLcsLen_def, hset]

/-- The longest common subsequence of a word `u : Fin m → α` with itself has length `m`. -/
@[simp]
theorem wordLcsLen_self {m : ℕ} (u : Fin m → α) : wordLcsLen u u = m := by
  apply le_antisymm (wordLcsLen_le_left u u)
  have h := length_le_wordLcsLen_of_sublist (u := u) (v := u) (s := List.ofFn u)
    (List.Sublist.refl _) (List.Sublist.refl _)
  simpa using h

/-- `k ≤ wordLcsLen u v` if and only if `u` and `v` share a common subsequence of length `k`. -/
theorem le_wordLcsLen_iff {m n : ℕ} {u : Fin m → α} {v : Fin n → α} {k : ℕ} :
    k ≤ wordLcsLen u v ↔ ∃ s : List α, s <+ List.ofFn u ∧ s <+ List.ofFn v ∧ s.length = k := by
  constructor
  · intro hk
    rcases exists_mem_wordCommonSubseqs_length_eq u v with ⟨s, ⟨hsu, hsv⟩, hlen⟩
    refine ⟨s.take k, (List.take_sublist k s).trans hsu, (List.take_sublist k s).trans hsv, ?_⟩
    rw [List.length_take, hlen, Nat.min_eq_left hk]
  · rintro ⟨s, hsu, hsv, rfl⟩
    exact length_le_wordLcsLen_of_sublist hsu hsv

/-- `wordLcsLen u v < k` if and only if every common subsequence of `u` and `v` has length
strictly less than `k`. -/
theorem wordLcsLen_lt_iff {m n : ℕ} {u : Fin m → α} {v : Fin n → α} {k : ℕ} :
    wordLcsLen u v < k ↔ ∀ s : List α, s <+ List.ofFn u → s <+ List.ofFn v → s.length < k := by
  constructor
  · intro hlt s hsu hsv
    exact (length_le_wordLcsLen_of_sublist hsu hsv).trans_lt hlt
  · intro hall
    rcases exists_mem_wordCommonSubseqs_length_eq u v with ⟨s, ⟨hsu, hsv⟩, hlen⟩
    exact hlen ▸ hall s hsu hsv

/-- Computable longest common subsequence length on words over an alphabet with `[DecidableEq α]`,
given by taking the maximum length over `(List.ofFn u).sublists` that are sublists of
`List.ofFn v`. -/
def computableWordLcsLen [DecidableEq α] {m n : ℕ} (u : Fin m → α) (v : Fin n → α) : ℕ :=
  (((List.ofFn u).sublists.filter fun s ↦ decide (s <+ List.ofFn v)).map List.length).foldr max 0

/-- Definitional unfolding of `TauCeti.computableWordLcsLen`. -/
theorem computableWordLcsLen_def [DecidableEq α] {m n : ℕ} (u : Fin m → α) (v : Fin n → α) :
    computableWordLcsLen u v =
      (((List.ofFn u).sublists.filter fun s ↦ decide (s <+ List.ofFn v)).map
        List.length).foldr max 0 := rfl

private lemma foldr_max_zero_le_iff (l : List ℕ) (k : ℕ) :
    l.foldr max 0 ≤ k ↔ ∀ x ∈ l, x ≤ k := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons, max_le_iff, List.mem_cons, forall_eq_or_imp, ih]

private lemma le_foldr_max_zero_of_mem {l : List ℕ} {x : ℕ} (hx : x ∈ l) :
    x ≤ l.foldr max 0 :=
  (foldr_max_zero_le_iff l (l.foldr max 0)).mp le_rfl x hx

/-- `computableWordLcsLen` agrees identically with `wordLcsLen`. -/
theorem computableWordLcsLen_eq_wordLcsLen [DecidableEq α] {m n : ℕ}
    (u : Fin m → α) (v : Fin n → α) :
    computableWordLcsLen u v = wordLcsLen u v := by
  apply le_antisymm
  · rw [computableWordLcsLen_def, foldr_max_zero_le_iff]
    intro x hx
    rcases List.mem_map.mp hx with ⟨s, hs, rfl⟩
    rw [List.mem_filter, List.mem_sublists, decide_eq_true_eq] at hs
    exact length_le_wordLcsLen_of_sublist hs.1 hs.2
  · rcases exists_mem_wordCommonSubseqs_length_eq u v with ⟨s, ⟨hsu, hsv⟩, hlen⟩
    rw [← hlen, computableWordLcsLen_def]
    apply le_foldr_max_zero_of_mem
    refine List.mem_map.mpr ⟨s, ?_, rfl⟩
    rw [List.mem_filter, List.mem_sublists, decide_eq_true_eq]
    exact ⟨hsu, hsv⟩

end WordLCS

/-! ### Fractional deletion channels and unique-decoding deletion codes -/

section FracDeletionCode

variable {α : Type*}

/-- The set of received words `y : List α` obtainable from `u : Fin m → α` after deleting at most a
`δ`-fraction of positions, i.e., sublists of `List.ofFn u` of length at least `(1 - δ) * m`. -/
def fracDeletionOutputs {m : ℕ} (δ : ℝ) (u : Fin m → α) : Set (List α) :=
  {y : List α | y <+ List.ofFn u ∧ (1 - δ) * (m : ℝ) ≤ (y.length : ℝ)}

/-- Definitional unfolding of `TauCeti.fracDeletionOutputs`. -/
theorem fracDeletionOutputs_def {m : ℕ} (δ : ℝ) (u : Fin m → α) :
    fracDeletionOutputs δ u =
      {y : List α | y <+ List.ofFn u ∧ (1 - δ) * (m : ℝ) ≤ (y.length : ℝ)} := rfl

/-- Membership characterization for `fracDeletionOutputs δ u`. -/
@[simp, grind =]
theorem mem_fracDeletionOutputs_iff {m : ℕ} {δ : ℝ} {u : Fin m → α} {y : List α} :
    y ∈ fracDeletionOutputs δ u ↔ y <+ List.ofFn u ∧ (1 - δ) * (m : ℝ) ≤ (y.length : ℝ) :=
  Iff.rfl

/-- For `0 ≤ δ`, the uncorrupted word `List.ofFn u` belongs to `fracDeletionOutputs δ u`. -/
theorem ofFn_mem_fracDeletionOutputs {m : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (u : Fin m → α) :
    List.ofFn u ∈ fracDeletionOutputs δ u := by
  rw [mem_fracDeletionOutputs_iff, List.length_ofFn]
  refine ⟨List.Sublist.refl _, ?_⟩
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

/-- For `0 ≤ δ`, `fracDeletionOutputs δ u` is nonempty. -/
theorem fracDeletionOutputs_nonempty {m : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (u : Fin m → α) :
    (fracDeletionOutputs δ u).Nonempty :=
  ⟨List.ofFn u, ofFn_mem_fracDeletionOutputs hδ u⟩

/-- Monotonicity of `fracDeletionOutputs` in the deletion fraction `δ`. -/
theorem fracDeletionOutputs_mono {m : ℕ} {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (u : Fin m → α) :
    fracDeletionOutputs δ₁ u ⊆ fracDeletionOutputs δ₂ u := by
  intro y hy
  rw [mem_fracDeletionOutputs_iff] at hy ⊢
  refine ⟨hy.1, ?_⟩
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith [hy.2]

/-- A code `C : Set (Fin m → α)` corrects a `δ`-fraction of worst-case adversarial deletions if
distinct codewords in `C` have disjoint `δ`-fraction deletion output sets. -/
def IsFracDeletionCode {m : ℕ} (δ : ℝ) (C : Set (Fin m → α)) : Prop :=
  ∀ ⦃u : Fin m → α⦄, u ∈ C → ∀ ⦃v : Fin m → α⦄, v ∈ C → u ≠ v →
    Disjoint (fracDeletionOutputs δ u) (fracDeletionOutputs δ v)

/-- Definitional unfolding of `TauCeti.IsFracDeletionCode`. -/
theorem isFracDeletionCode_def {m : ℕ} (δ : ℝ) (C : Set (Fin m → α)) :
    IsFracDeletionCode δ C ↔
      ∀ ⦃u : Fin m → α⦄, u ∈ C → ∀ ⦃v : Fin m → α⦄, v ∈ C → u ≠ v →
        Disjoint (fracDeletionOutputs δ u) (fracDeletionOutputs δ v) := Iff.rfl

/-- Antitone property of `IsFracDeletionCode` with respect to the deletion fraction `δ`. -/
theorem IsFracDeletionCode.anti {m : ℕ} {δ₁ δ₂ : ℝ} {C : Set (Fin m → α)}
    (hδ : δ₁ ≤ δ₂) (hC : IsFracDeletionCode δ₂ C) : IsFracDeletionCode δ₁ C :=
  fun _ hu _ hv huv ↦ (hC hu hv huv).mono
    (fracDeletionOutputs_mono hδ _) (fracDeletionOutputs_mono hδ _)

/-- Subset closure of `IsFracDeletionCode`. -/
theorem IsFracDeletionCode.subset {m : ℕ} {δ : ℝ} {C₁ C₂ : Set (Fin m → α)}
    (hsub : C₁ ⊆ C₂) (hC : IsFracDeletionCode δ C₂) : IsFracDeletionCode δ C₁ :=
  fun _ hu _ hv huv ↦ hC (hsub hu) (hsub hv) huv

/-- **LCS characterization of fractional deletion codes**: a code `C : Set (Fin m → α)` corrects a
`δ`-fraction of worst-case deletions if and only if every pair of distinct codewords `u, v ∈ C`
satisfies `(wordLcsLen u v : ℝ) < (1 - δ) * m`. -/
theorem isFracDeletionCode_iff_forall_wordLcsLen_lt {m : ℕ} (δ : ℝ) (C : Set (Fin m → α)) :
    IsFracDeletionCode δ C ↔
      ∀ ⦃u : Fin m → α⦄, u ∈ C → ∀ ⦃v : Fin m → α⦄, v ∈ C → u ≠ v →
        (wordLcsLen u v : ℝ) < (1 - δ) * (m : ℝ) := by
  constructor
  · intro hC u hu v hv huv
    by_contra hge
    push Not at hge
    rcases exists_mem_wordCommonSubseqs_length_eq u v with ⟨s, ⟨hsu, hsv⟩, hlen⟩
    have hs_len : (1 - δ) * (m : ℝ) ≤ (s.length : ℝ) := by
      rwa [hlen]
    exact Set.disjoint_left.mp (hC hu hv huv) ⟨hsu, hs_len⟩ ⟨hsv, hs_len⟩
  · intro hC u hu v hv huv
    rw [Set.disjoint_left]
    rintro y ⟨hyu, hlen⟩ ⟨hyv, -⟩
    have hle : (y.length : ℝ) ≤ (wordLcsLen u v : ℝ) := by
      exact_mod_cast length_le_wordLcsLen_of_sublist hyu hyv
    linarith [hC hu hv huv]

/-- Integer ceiling form of the LCS characterization when `δ ≤ 1`: `IsFracDeletionCode δ C` holds
if and only if every pair of distinct codewords has `wordLcsLen u v < ⌈(1 - δ) * m⌉₊`. -/
theorem isFracDeletionCode_iff_forall_wordLcsLen_lt_ceil {m : ℕ} {δ : ℝ} (hδ : δ ≤ 1)
    (C : Set (Fin m → α)) :
    IsFracDeletionCode δ C ↔
      ∀ ⦃u : Fin m → α⦄, u ∈ C → ∀ ⦃v : Fin m → α⦄, v ∈ C → u ≠ v →
        wordLcsLen u v < ⌈(1 - δ) * (m : ℝ)⌉₊ := by
  have hnn : 0 ≤ (1 - δ) * (m : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg m)
  rw [isFracDeletionCode_iff_forall_wordLcsLen_lt]
  refine forall₄_congr fun u _ v _ ↦ imp_congr_right fun _ ↦ ?_
  exact (Nat.lt_ceil).symm

/-- Total unique-decoding map for a fractional deletion code `C : Set (Fin m → α)`: returns a
codeword `u ∈ C` containing `y` as a subsequence when one exists, and `default` otherwise. -/
noncomputable def decodeFracDeletion [Inhabited α] {m : ℕ} (C : Set (Fin m → α))
    (y : List α) : Fin m → α :=
  @dite _ (∃ u ∈ C, y <+ List.ofFn u) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ default)

/-- Definitional unfolding of `TauCeti.decodeFracDeletion`. -/
theorem decodeFracDeletion_def [Inhabited α] {m : ℕ} (C : Set (Fin m → α)) (y : List α) :
    decodeFracDeletion C y =
      @dite _ (∃ u ∈ C, y <+ List.ofFn u) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ default) := rfl

/-- Exact recovery characterization of `decodeFracDeletion`: if `C` is a `δ`-fraction deletion
code, `u ∈ C`, and `y ∈ fracDeletionOutputs δ u`, then `decodeFracDeletion C y = u`. -/
theorem decodeFracDeletion_eq [Inhabited α] {m : ℕ} {δ : ℝ} {C : Set (Fin m → α)}
    (hC : IsFracDeletionCode δ C) {u : Fin m → α} (hu : u ∈ C) {y : List α}
    (hy : y ∈ fracDeletionOutputs δ u) :
    decodeFracDeletion C y = u := by
  have hex : ∃ w ∈ C, y <+ List.ofFn w := ⟨u, hu, hy.1⟩
  classical
  have hdef : decodeFracDeletion C y = hex.choose := by
    rw [decodeFracDeletion_def]
    simp [hex]
  rw [hdef]
  rcases hex.choose_spec with ⟨hwC, hyw⟩
  by_contra hne
  exact Set.disjoint_left.mp (hC hwC hu hne) ⟨hyw, hy.2⟩ hy

/-- Finset-based unique decoder returning `some u` for the unique codeword `u ∈ C` containing `y`
as a subsequence (and `none` if none exists). -/
noncomputable def finsetDecodeDeletion [DecidableEq α] {m : ℕ} (C : Finset (Fin m → α))
    (y : List α) : Option (Fin m → α) :=
  (C.filter fun u ↦ y <+ List.ofFn u).toList.head?

/-- Definitional unfolding of `TauCeti.finsetDecodeDeletion`. -/
theorem finsetDecodeDeletion_def [DecidableEq α] {m : ℕ} (C : Finset (Fin m → α)) (y : List α) :
    finsetDecodeDeletion C y = (C.filter fun u ↦ y <+ List.ofFn u).toList.head? := rfl

/-- Exact recovery guarantee for `TauCeti.finsetDecodeDeletion`: if `C` is a `δ`-fraction deletion
code, `u ∈ C`, and `y ∈ fracDeletionOutputs δ u`, then `finsetDecodeDeletion C y = some u`. -/
theorem finsetDecodeDeletion_eq_some [DecidableEq α] {m : ℕ} {δ : ℝ} {C : Finset (Fin m → α)}
    (hC : IsFracDeletionCode δ (C : Set (Fin m → α))) {u : Fin m → α} (hu : u ∈ C)
    {y : List α} (hy : y ∈ fracDeletionOutputs δ u) :
    finsetDecodeDeletion C y = some u := by
  have hflt : C.filter (fun w ↦ y <+ List.ofFn w) = {u} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hwC, hyw⟩
      by_contra hne
      exact Set.disjoint_left.mp (hC hwC hu hne) ⟨hyw, hy.2⟩ hy
    · rintro rfl
      exact ⟨hu, hy.1⟩
  rw [finsetDecodeDeletion_def, hflt, Finset.toList_singleton, List.head?_cons]

end FracDeletionCode

/-! ### List-decodable deletion codes -/

section ListDeletionCode

variable {α : Type*}

/-- A code `C : Set (Fin m → α)` is `(δ, L)` list-decodable from deletions if every word
`y : List α` of length at least `(1 - δ) * m` appears as a subsequence of at most `L` codewords of
`C` (measured via `Set.encard` so infinite sets have cardinality `⊤` rather than `0`). -/
def IsListDeletionCode {m : ℕ} (δ : ℝ) (L : ℕ) (C : Set (Fin m → α)) : Prop :=
  ∀ y : List α, (1 - δ) * (m : ℝ) ≤ (y.length : ℝ) →
    {u ∈ C | y <+ List.ofFn u}.encard ≤ (L : ℕ∞)

/-- Definitional unfolding of `TauCeti.IsListDeletionCode`. -/
theorem isListDeletionCode_def {m : ℕ} (δ : ℝ) (L : ℕ) (C : Set (Fin m → α)) :
    IsListDeletionCode δ L C ↔
      ∀ y : List α, (1 - δ) * (m : ℝ) ≤ (y.length : ℝ) →
        {u ∈ C | y <+ List.ofFn u}.encard ≤ (L : ℕ∞) := Iff.rfl

/-- Monotonicity of `IsListDeletionCode` in the list size bound `L`. -/
theorem IsListDeletionCode.mono_list {m : ℕ} {δ : ℝ} {L₁ L₂ : ℕ} {C : Set (Fin m → α)}
    (hL : L₁ ≤ L₂) (hC : IsListDeletionCode δ L₁ C) : IsListDeletionCode δ L₂ C :=
  fun y hy ↦ (hC y hy).trans (Nat.cast_le.mpr hL)

/-- Antitone property of `IsListDeletionCode` in the deletion fraction `δ`. -/
theorem IsListDeletionCode.anti_frac {m : ℕ} {δ₁ δ₂ : ℝ} {L : ℕ} {C : Set (Fin m → α)}
    (hδ : δ₁ ≤ δ₂) (hC : IsListDeletionCode δ₂ L C) : IsListDeletionCode δ₁ L C := by
  intro y hy
  apply hC y
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

/-- Subset closure of `IsListDeletionCode`. -/
theorem IsListDeletionCode.subset {m : ℕ} {δ : ℝ} {L : ℕ} {C₁ C₂ : Set (Fin m → α)}
    (hsub : C₁ ⊆ C₂) (hC : IsListDeletionCode δ L C₂) : IsListDeletionCode δ L C₁ := by
  intro y hy
  refine (Set.encard_le_encard ?_).trans (hC y hy)
  exact fun u hu ↦ ⟨hsub hu.1, hu.2⟩

/-- When `δ ≤ 1`, `(δ, L)` list-decodability is equivalent to requiring that every word of exact
integer length `⌈(1 - δ) * m⌉₊` is a subsequence of at most `L` codewords in `C`. -/
theorem isListDeletionCode_iff_forall_length_eq_ceil {m : ℕ} {δ : ℝ} (hδ : δ ≤ 1) (L : ℕ)
    (C : Set (Fin m → α)) :
    IsListDeletionCode δ L C ↔
      ∀ y : List α, y.length = ⌈(1 - δ) * (m : ℝ)⌉₊ →
        {u ∈ C | y <+ List.ofFn u}.encard ≤ (L : ℕ∞) := by
  have hnn : 0 ≤ (1 - δ) * (m : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg m)
  constructor
  · intro hC y hy
    apply hC y
    rw [hy]
    exact Nat.le_ceil _
  · intro hceil y hy
    set ℓ := ⌈(1 - δ) * (m : ℝ)⌉₊
    have hℓ_le : ℓ ≤ y.length := Nat.ceil_le.mpr hy
    have hlen : (y.take ℓ).length = ℓ := by rw [List.length_take, Nat.min_eq_left hℓ_le]
    refine (Set.encard_le_encard ?_).trans (hceil (y.take ℓ) hlen)
    exact fun u ⟨hu, hyu⟩ ↦ ⟨hu, (List.take_sublist ℓ y).trans hyu⟩

/-- List-decodability with list size `L = 1` is equivalent to unique decodability
(`IsFracDeletionCode`). -/
theorem isListDeletionCode_one_iff_isFracDeletionCode {m : ℕ} (δ : ℝ) (C : Set (Fin m → α)) :
    IsListDeletionCode δ 1 C ↔ IsFracDeletionCode δ C := by
  constructor
  · intro hL u hu v hv huv
    rw [Set.disjoint_left]
    rintro y ⟨hyu, hlen⟩ ⟨hyv, -⟩
    have hcard := hL y hlen
    have htwo : (2 : ℕ∞) ≤ {w ∈ C | y <+ List.ofFn w}.encard := by
      have hsub : ({u, v} : Set (Fin m → α)) ⊆ {w ∈ C | y <+ List.ofFn w} := by
        intro w hw
        cases Set.mem_insert_iff.mp hw with
        | inl hwu =>
          rw [hwu]
          exact ⟨hu, hyu⟩
        | inr hwv =>
          rw [Set.mem_singleton_iff.mp hwv]
          exact ⟨hv, hyv⟩
      refine (show (2 : ℕ∞) ≤ ({u, v} : Set (Fin m → α)).encard from ?_).trans
        (Set.encard_le_encard hsub)
      rw [Set.encard_pair huv]
    exact absurd (htwo.trans hcard) (by norm_num)
  · intro hC y hy
    rw [Nat.cast_one, Set.encard_le_one_iff]
    rintro u v ⟨hu, hyu⟩ ⟨hv, hyv⟩
    by_contra huv
    exact Set.disjoint_left.mp (hC hu hv huv) ⟨hyu, hy⟩ ⟨hyv, hy⟩

/-- Computable finset list decoder returning the exact finset of codewords in `C` containing `y` as
a subsequence. -/
def listDecodeDeletion [DecidableEq α] {m : ℕ} (C : Finset (Fin m → α))
    (y : List α) : Finset (Fin m → α) :=
  C.filter fun u ↦ y <+ List.ofFn u

/-- Definitional unfolding of `TauCeti.listDecodeDeletion`. -/
theorem listDecodeDeletion_def [DecidableEq α] {m : ℕ} (C : Finset (Fin m → α)) (y : List α) :
    listDecodeDeletion C y = C.filter fun u ↦ y <+ List.ofFn u := rfl

/-- Membership characterization for `listDecodeDeletion C y`. -/
@[simp, grind =]
theorem mem_listDecodeDeletion_iff [DecidableEq α] {m : ℕ} {C : Finset (Fin m → α)} {y : List α}
    {u : Fin m → α} :
    u ∈ listDecodeDeletion C y ↔ u ∈ C ∧ y <+ List.ofFn u :=
  Finset.mem_filter

/-- Finset characterization of `IsListDeletionCode`. -/
theorem isListDeletionCode_coe_iff [DecidableEq α] {m : ℕ} (δ : ℝ) (L : ℕ)
    (C : Finset (Fin m → α)) :
    IsListDeletionCode δ L (C : Set (Fin m → α)) ↔
      ∀ y : List α, (1 - δ) * (m : ℝ) ≤ (y.length : ℝ) →
        (listDecodeDeletion C y).card ≤ L := by
  rw [isListDeletionCode_def]
  refine forall₂_congr fun y _ ↦ ?_
  have hset : {u ∈ (C : Set (Fin m → α)) | y <+ List.ofFn u} =
      ((listDecodeDeletion C y : Finset (Fin m → α)) : Set (Fin m → α)) := by
    ext u
    simp
  rw [hset, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]

/-- Every valid received word `y` of length at least `(1 - δ) * m` produces at most `L` candidate
codewords under `listDecodeDeletion` when `C` is `(δ, L)` list-decodable. -/
theorem card_listDecodeDeletion_le [DecidableEq α] {m : ℕ} {δ : ℝ} {L : ℕ}
    {C : Finset (Fin m → α)} (hC : IsListDeletionCode δ L (C : Set (Fin m → α)))
    {y : List α} (hy : (1 - δ) * (m : ℝ) ≤ (y.length : ℝ)) :
    (listDecodeDeletion C y).card ≤ L :=
  (isListDeletionCode_coe_iff δ L C).mp hC y hy

end ListDeletionCode

/-! ### Normalized block-code rate, concatenation, and index labeling -/

section RateAndConcatenation

/-- Normalized base-$2$ information rate $\frac{\log_2 |C|}{m \log_2 |\Sigma|}$ of a finite block
code `C : Finset (Fin m → α)`. -/
noncomputable def blockCodeRate {α : Type*} [Fintype α] {m : ℕ} (C : Finset (Fin m → α)) : ℝ :=
  Real.logb 2 (C.card : ℝ) / ((m : ℝ) * Real.logb 2 (Fintype.card α : ℝ))

/-- Definitional unfolding of `TauCeti.blockCodeRate`. -/
theorem blockCodeRate_def {α : Type*} [Fintype α] {m : ℕ} (C : Finset (Fin m → α)) :
    blockCodeRate C =
      Real.logb 2 (C.card : ℝ) / ((m : ℝ) * Real.logb 2 (Fintype.card α : ℝ)) := rfl

/-- For a binary alphabet (`Fintype.card α = 2`), `blockCodeRate C = log₂ |C| / m`. -/
theorem blockCodeRate_of_card_two {α : Type*} [Fintype α] (hα : Fintype.card α = 2) {m : ℕ}
    (C : Finset (Fin m → α)) :
    blockCodeRate C = Real.logb 2 (C.card : ℝ) / (m : ℝ) := by
  rw [blockCodeRate_def, hα]
  have hlog : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
  rw [Nat.cast_ofNat, hlog, mul_one]

/-- Every finite block code over an alphabet of size `≥ 2` and positive length has rate at most
`1`. -/
theorem blockCodeRate_le_one {α : Type*} [Fintype α] (hα : 2 ≤ Fintype.card α) {m : ℕ}
    (hm : 1 ≤ m) (C : Finset (Fin m → α)) :
    blockCodeRate C ≤ 1 := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · rw [blockCodeRate_def, Finset.card_empty, Nat.cast_zero, Real.logb_zero, zero_div]
    exact zero_le_one
  · rw [blockCodeRate_def]
    have hlogα : 0 < Real.logb 2 (Fintype.card α : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < Fintype.card α))
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    rw [div_le_one (mul_pos hm_pos hlogα)]
    have hcard : C.card ≤ (Fintype.card α) ^ m := by
      simpa [Fintype.card_fin] using C.card_le_univ
    have hpos : (0 : ℝ) < C.card := by exact_mod_cast hne.card_pos
    have hle : Real.logb 2 (C.card : ℝ) ≤ Real.logb 2 (((Fintype.card α : ℝ)) ^ m) := by
      apply Real.logb_le_logb_of_le (by norm_num) hpos
      exact_mod_cast hcard
    simpa [Real.logb_pow] using hle

/-- Concatenation of `n` inner words of length `m` into a single word of length `n * m`. -/
def concatWord {α : Type*} {n m : ℕ} (w : Fin n → Fin m → α) : Fin (n * m) → α :=
  fun idx ↦
    have hm : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at idx; exact idx.elim0
    w ⟨idx.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr idx.2⟩ ⟨idx.1 % m, Nat.mod_lt _ hm⟩

/-- Definitional unfolding of `TauCeti.concatWord`. -/
theorem concatWord_def {α : Type*} {n m : ℕ} (w : Fin n → Fin m → α) :
    concatWord w = fun idx ↦
      have hm : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at idx; exact idx.elim0
      w ⟨idx.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr idx.2⟩ ⟨idx.1 % m, Nat.mod_lt _ hm⟩ := rfl

/-- Evaluation of `TauCeti.concatWord` at block `i : Fin n` and offset `j : Fin m`. -/
@[simp, grind =]
theorem concatWord_mul_add {α : Type*} {n m : ℕ} (w : Fin n → Fin m → α) (i : Fin n) (j : Fin m) :
    concatWord w ⟨i.1 * m + j.1, by nlinarith [i.2, j.2]⟩ = w i j := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact j.elim0
  simp only [concatWord]
  have hdiv : (i.1 * m + j.1) / m = i.1 := by
    rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_zero_iff.mpr (Or.inr j.2), add_zero]
  have hmod : (i.1 * m + j.1) % m = j.1 := by
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt j.2]
  congr 1
  · exact Fin.ext hdiv
  · exact Fin.ext hmod

/-- `List.ofFn (concatWord w)` equals the flattened list of blocks `(List.ofFn w).map List.ofFn`. -/
theorem ofFn_concatWord {α : Type*} {n m : ℕ} (w : Fin n → Fin m → α) :
    List.ofFn (concatWord w) = ((List.ofFn w).map List.ofFn).flatten := by
  induction n with
  | zero =>
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha
    rcases List.mem_ofFn.mp ha with ⟨idx, _⟩
    exact Fin.elim0 (Fin.cast (Nat.zero_mul m) idx)
  | succ n ih =>
    apply List.ext_getElem?
    intro k
    rw [List.ofFn_succ, List.map_cons, List.flatten_cons]
    by_cases hlt : k < m
    · have hk1 : k < (n + 1) * m := by
        have : m ≤ (n + 1) * m := Nat.le_mul_of_pos_left m (Nat.succ_pos n)
        omega
      simp only [List.getElem?_ofFn, hk1, ↓reduceDIte]
      rw [List.getElem?_append_left (by simpa using hlt)]
      simp only [List.getElem?_ofFn, hlt, ↓reduceDIte]
      have hidx : (⟨k, hk1⟩ : Fin ((n + 1) * m)) =
          ⟨(0 : Fin (n + 1)).1 * m + (⟨k, hlt⟩ : Fin m).1, by simpa using hk1⟩ := by
        ext; simp
      rw [hidx, concatWord_mul_add]
    · push Not at hlt
      rw [List.getElem?_append_right (by simpa using hlt)]
      simp only [List.length_ofFn]
      let wTail : Fin n → Fin m → α := fun i ↦ w i.succ
      have htail := congrArg (fun l ↦ l[k - m]?) (ih wTail)
      have hmap : List.map List.ofFn (List.ofFn fun i : Fin n ↦ w i.succ) =
          List.map List.ofFn (List.ofFn wTail) := rfl
      rw [hmap, ← htail]
      by_cases hk1 : k < (n + 1) * m
      · have hk'_lt : k - m < n * m := by
          have hmul : (n + 1) * m = n * m + m := Nat.succ_mul n m
          have hsub : k - m + m = k := Nat.sub_add_cancel hlt
          omega
        have hm : 0 < m := by
          by_contra hm0
          have hm0' : m = 0 := by omega
          subst hm0'; simp at hk1
        simp only [List.getElem?_ofFn, hk1, hk'_lt, ↓reduceDIte]
        congr 1
        have hk_eq : k = (k - m) + m := by omega
        have hdiv : k / m = (k - m) / m + 1 := by
          conv_lhs => rw [hk_eq]
          exact Nat.add_div_right (k - m) hm
        have hmod : k % m = (k - m) % m := by
          conv_lhs => rw [hk_eq]
          exact Nat.add_mod_right (k - m) m
        simp only [concatWord, wTail]
        congr 1
        · exact Fin.ext hdiv
        · exact Fin.ext hmod
      · have hk'_ge : ¬ (k - m < n * m) := by
          intro hlt'
          apply hk1
          have hmul : (n + 1) * m = n * m + m := Nat.succ_mul n m
          have hsub : k - m + m = k := Nat.sub_add_cancel hlt
          omega
        simp only [List.getElem?_ofFn, hk1, hk'_ge, ↓reduceDIte]

/-- Concatenated block code `(Cout ∘ Ein) ⊆ Fin (n * m) → α` obtained by applying an inner encoder
`Ein : β → Fin m → α` symbolwise to every outer codeword `c ∈ Cout`. -/
def concatCode {α β : Type*} {n m : ℕ} (Cout : Set (Fin n → β)) (Ein : β → Fin m → α) :
    Set (Fin (n * m) → α) :=
  (fun c : Fin n → β ↦ concatWord fun i ↦ Ein (c i)) '' Cout

/-- Definitional unfolding of `TauCeti.concatCode`. -/
theorem concatCode_def {α β : Type*} {n m : ℕ} (Cout : Set (Fin n → β)) (Ein : β → Fin m → α) :
    concatCode Cout Ein = (fun c : Fin n → β ↦ concatWord fun i ↦ Ein (c i)) '' Cout := rfl

/-- Membership characterization for `concatCode Cout Ein`. -/
@[simp, grind =]
theorem mem_concatCode_iff {α β : Type*} {n m : ℕ} {Cout : Set (Fin n → β)}
    {Ein : β → Fin m → α} {x : Fin (n * m) → α} :
    x ∈ concatCode Cout Ein ↔ ∃ c ∈ Cout, concatWord (fun i ↦ Ein (c i)) = x := Iff.rfl

/-- If `Ein : β → Fin m → α` is injective, the symbolwise concatenation map
`c ↦ concatWord (fun i ↦ Ein (c i))` is injective on `Fin n → β`. -/
theorem concatWord_comp_injective {α β : Type*} {n m : ℕ} {Ein : β → Fin m → α}
    (hEin : Function.Injective Ein) :
    Function.Injective (fun c : Fin n → β ↦ concatWord fun i ↦ Ein (c i)) := by
  intro c₁ c₂ h
  funext i
  apply hEin
  funext j
  have h1 := congrFun h ⟨i.1 * m + j.1, by nlinarith [i.2, j.2]⟩
  simpa only [concatWord_mul_add] using h1

/-- Coordinate-index pairing `c ↦ (fun i ↦ (i, c i))`, augmenting each symbol of an outer codeword
with its coordinate index `i : Fin n`. -/
def indexLabelWord {β : Type*} {n : ℕ} (c : Fin n → β) : Fin n → Fin n × β :=
  fun i ↦ (i, c i)

/-- Definitional unfolding of `TauCeti.indexLabelWord`. -/
theorem indexLabelWord_def {β : Type*} {n : ℕ} (c : Fin n → β) :
    indexLabelWord c = fun i ↦ (i, c i) := rfl

/-- Coordinate evaluation of `indexLabelWord c` at `i`. -/
@[simp, grind =]
theorem indexLabelWord_apply {β : Type*} {n : ℕ} (c : Fin n → β) (i : Fin n) :
    indexLabelWord c i = (i, c i) := rfl

/-- Coordinate-index pairing is unconditionally injective. -/
theorem indexLabelWord_injective {β : Type*} {n : ℕ} :
    Function.Injective (indexLabelWord (β := β) (n := n)) := by
  intro c₁ c₂ h
  funext i
  exact congrArg Prod.snd (congrFun h i)

/-- Rate identity for finite concatenated codes under an injective inner encoder `Ein`:
`blockCodeRate (Cout.image ...) = blockCodeRate Cout * (log₂ |β| / (m * log₂ |α|))`. -/
theorem blockCodeRate_concat_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (hβ : 2 ≤ Fintype.card β) {n m : ℕ} (Cout : Finset (Fin n → β)) (Ein : β → Fin m → α)
    (hEin : Function.Injective Ein) :
    blockCodeRate (Cout.image fun c ↦ concatWord fun i ↦ Ein (c i)) =
      blockCodeRate Cout *
        (Real.logb 2 (Fintype.card β : ℝ) / ((m : ℝ) * Real.logb 2 (Fintype.card α : ℝ))) := by
  have hcard : (Cout.image fun c ↦ concatWord fun i ↦ Ein (c i)).card = Cout.card :=
    Finset.card_image_of_injective Cout (concatWord_comp_injective hEin)
  have hlogβ : Real.logb 2 (Fintype.card β : ℝ) ≠ 0 :=
    (Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < Fintype.card β))).ne'
  rw [blockCodeRate_def, blockCodeRate_def, hcard]
  push_cast
  field_simp [hlogβ]

end RateAndConcatenation

/-! ### Binary $1/2$-deletion pigeonhole barrier and concrete `[Nontrivial]` witnesses -/

section BinaryHalfBarrier

private lemma replicate_sublist_of_le {k n : ℕ} (h : k ≤ n) (b : Bool) :
    List.replicate k b <+ List.replicate n b := by
  induction h with
  | refl => exact List.Sublist.refl _
  | step _ ih =>
    rw [List.replicate_succ]
    exact ih.cons b

private lemma replicate_count_sublist (b : Bool) (l : List Bool) :
    List.replicate (l.count b) b <+ l := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases h : a = b
    · subst h
      rw [List.count_cons_self, List.replicate_succ]
      exact ih.cons_cons a
    · rw [List.count_cons_of_ne h]
      exact ih.cons a

private lemma count_false_add_count_true (l : List Bool) :
    l.count false + l.count true = l.length := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    cases b <;> simp [ ← ih] <;> omega

/-- **Majority-run subsequence lemma**: for every binary word `u : Fin m → Bool`, either the
all-`false` word of length `(m + 1) / 2` or the all-`true` word of length `(m + 1) / 2` belongs to
`fracDeletionOutputs (1 / 2) u`. -/
theorem replicate_false_or_true_mem_fracDeletionOutputs_half {m : ℕ} (u : Fin m → Bool) :
    List.replicate ((m + 1) / 2) false ∈ fracDeletionOutputs (1 / 2) u ∨
      List.replicate ((m + 1) / 2) true ∈ fracDeletionOutputs (1 / 2) u := by
  set l := List.ofFn u
  have hsum : l.count false + l.count true = m := by
    simpa [l] using count_false_add_count_true l
  have hlen_ge : (1 - (1 / 2 : ℝ)) * (m : ℝ) ≤ (((m + 1) / 2 : ℕ) : ℝ) := by
    have hnat : m ≤ 2 * ((m + 1) / 2) := by omega
    have hreal : (m : ℝ) ≤ 2 * (((m + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  by_cases hfalse : (m + 1) / 2 ≤ l.count false
  · left
    rw [mem_fracDeletionOutputs_iff, List.length_replicate]
    exact ⟨(replicate_sublist_of_le hfalse false).trans (replicate_count_sublist false l),
      hlen_ge⟩
  · right
    have htrue : (m + 1) / 2 ≤ l.count true := by omega
    rw [mem_fracDeletionOutputs_iff, List.length_replicate]
    exact ⟨(replicate_sublist_of_le htrue true).trans (replicate_count_sublist true l),
      hlen_ge⟩

/-- **Binary $1/2$-deletion unique-decoding barrier**: every binary code `C : Set (Fin m → Bool)`
that uniquely corrects a `1 / 2` fraction of deletions has size `C.encard ≤ 2`. -/
theorem encard_le_two_of_isFracDeletionCode_half {m : ℕ} {C : Set (Fin m → Bool)}
    (hC : IsFracDeletionCode (1 / 2) C) :
    C.encard ≤ 2 := by
  have hcov : C ⊆ {u ∈ C | List.replicate ((m + 1) / 2) false <+ List.ofFn u} ∪
      {u ∈ C | List.replicate ((m + 1) / 2) true <+ List.ofFn u} := by
    intro u hu
    rcases replicate_false_or_true_mem_fracDeletionOutputs_half u with hf | ht
    · exact Or.inl ⟨hu, hf.1⟩
    · exact Or.inr ⟨hu, ht.1⟩
  have hlen : (1 - (1 / 2 : ℝ)) * (m : ℝ) ≤ (((m + 1) / 2 : ℕ) : ℝ) := by
    have hnat : m ≤ 2 * ((m + 1) / 2) := by omega
    have hreal : (m : ℝ) ≤ 2 * (((m + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hL1 : IsListDeletionCode (1 / 2) 1 C :=
    (isListDeletionCode_one_iff_isFracDeletionCode (1 / 2) C).mpr hC
  have h0 := hL1 (List.replicate ((m + 1) / 2) false) (by simpa using hlen)
  have h1 := hL1 (List.replicate ((m + 1) / 2) true) (by simpa using hlen)
  calc
    C.encard ≤ ({u ∈ C | List.replicate ((m + 1) / 2) false <+ List.ofFn u} ∪
        {u ∈ C | List.replicate ((m + 1) / 2) true <+ List.ofFn u}).encard :=
      Set.encard_le_encard hcov
    _ ≤ {u ∈ C | List.replicate ((m + 1) / 2) false <+ List.ofFn u}.encard +
        {u ∈ C | List.replicate ((m + 1) / 2) true <+ List.ofFn u}.encard :=
      Set.encard_union_le _ _
    _ ≤ 1 + 1 := add_le_add h0 h1
    _ = 2 := by norm_num

/-- **Binary $1/2$-deletion list-decoding barrier**: every binary code `C : Set (Fin m → Bool)`
that is `(1 / 2, L)` list-decodable from deletions satisfies `C.encard ≤ 2 * L`. -/
theorem encard_le_two_mul_of_isListDeletionCode_half {m L : ℕ} {C : Set (Fin m → Bool)}
    (hC : IsListDeletionCode (1 / 2) L C) :
    C.encard ≤ (2 * L : ℕ) := by
  have hcov : C ⊆ {u ∈ C | List.replicate ((m + 1) / 2) false <+ List.ofFn u} ∪
      {u ∈ C | List.replicate ((m + 1) / 2) true <+ List.ofFn u} := by
    intro u hu
    rcases replicate_false_or_true_mem_fracDeletionOutputs_half u with hf | ht
    · exact Or.inl ⟨hu, hf.1⟩
    · exact Or.inr ⟨hu, ht.1⟩
  have hlen : (1 - (1 / 2 : ℝ)) * (m : ℝ) ≤ (((m + 1) / 2 : ℕ) : ℝ) := by
    have hnat : m ≤ 2 * ((m + 1) / 2) := by omega
    have hreal : (m : ℝ) ≤ 2 * (((m + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have h0 := hC (List.replicate ((m + 1) / 2) false) (by simpa using hlen)
  have h1 := hC (List.replicate ((m + 1) / 2) true) (by simpa using hlen)
  calc
    C.encard ≤ ({u ∈ C | List.replicate ((m + 1) / 2) false <+ List.ofFn u} ∪
        {u ∈ C | List.replicate ((m + 1) / 2) true <+ List.ofFn u}).encard :=
      Set.encard_le_encard hcov
    _ ≤ {u ∈ C | List.replicate ((m + 1) / 2) false <+ List.ofFn u}.encard +
        {u ∈ C | List.replicate ((m + 1) / 2) true <+ List.ofFn u}.encard :=
      Set.encard_union_le _ _
    _ ≤ (L : ℕ∞) + (L : ℕ∞) := add_le_add h0 h1
    _ = ((2 * L : ℕ) : ℕ∞) := by push_cast; ring

/-- Concrete `4`-codeword binary code `{0000, 0110, 1001, 1111}` in `Fin 4 → Bool`. -/
def concreteFourBinaryCode : Finset (Fin 4 → Bool) :=
  {![false, false, false, false], ![false, true, true, false],
   ![true, false, false, true], ![true, true, true, true]}

/-- Definitional unfolding of `TauCeti.concreteFourBinaryCode`. -/
theorem concreteFourBinaryCode_def :
    concreteFourBinaryCode =
      {![false, false, false, false], ![false, true, true, false],
       ![true, false, false, true], ![true, true, true, true]} := rfl

/-- `concreteFourBinaryCode` has exact cardinality `4` (hence `Nontrivial` subtype). -/
theorem card_concreteFourBinaryCode : concreteFourBinaryCode.card = 4 := by decide

/-- `[Nontrivial]` instance for `concreteFourBinaryCode`. -/
instance instNontrivialConcreteFourBinaryCode :
    Nontrivial {u : Fin 4 → Bool // u ∈ concreteFourBinaryCode} := by
  refine ⟨⟨![false, false, false, false], by decide⟩, ⟨![true, true, true, true], by decide⟩, ?_⟩
  intro h
  have := congrFun (congrArg Subtype.val h) 0
  simp at this

/-- Non-vacuity witness separating list decoding from unique decoding at deletion fraction `1 / 2`:
`concreteFourBinaryCode` is `(1 / 4, 2)`-list-decodable from deletions, whereas it cannot be
`(1 / 2)`-uniquely decodable since `4 > 2`. -/
theorem isListDeletionCode_concreteFourBinaryCode :
    IsListDeletionCode (1 / 4) 2 (concreteFourBinaryCode : Set (Fin 4 → Bool)) ∧
      ¬ IsFracDeletionCode (1 / 2) (concreteFourBinaryCode : Set (Fin 4 → Bool)) := by
  constructor
  · rw [isListDeletionCode_iff_forall_length_eq_ceil (by norm_num)]
    have hceil : ⌈(1 - (1 / 4 : ℝ)) * ((4 : ℕ) : ℝ)⌉₊ = 3 := by norm_num
    rw [hceil]
    intro y hy
    have hfin : ∀ v : Fin 3 → Bool,
        (listDecodeDeletion concreteFourBinaryCode (List.ofFn v)).card ≤ 2 := by decide
    let v : Fin 3 → Bool := fun i ↦ y[i.1]'(by omega)
    have hyv : List.ofFn v = y :=
      List.ext_getElem (by rw [List.length_ofFn, hy]) fun i _ _ ↦ by rw [List.getElem_ofFn]
    have hset : {u ∈ (concreteFourBinaryCode : Set (Fin 4 → Bool)) | y <+ List.ofFn u} =
        ((listDecodeDeletion concreteFourBinaryCode (List.ofFn v) : Finset (Fin 4 → Bool)) :
          Set (Fin 4 → Bool)) := by
      rw [← hyv]
      ext u
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_listDecodeDeletion_iff]
    rw [hset, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
    exact hfin v
  · intro hfrac
    have hle := encard_le_two_of_isFracDeletionCode_half hfrac
    rw [Set.encard_coe_eq_coe_finsetCard, card_concreteFourBinaryCode] at hle
    exact absurd hle (by norm_num)

end BinaryHalfBarrier

end TauCeti
