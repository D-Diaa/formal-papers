module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Sublists
public import Mathlib.Order.Fin.Basic

/-!
# Common Subsequences and Maximal Common Subsequences of Finite Words

This module develops the foundational combinatorics of common subsequences and inclusion-maximal
common subsequences of finite families of words (`List α`), proved under standard Lean axioms.
A word `X` is a subsequence of `T` when `X <+ T` (`List.Sublist`). Given a finite family
`S : List (List α)`, `X` is a common subsequence of `S` if `X <+ T` for every `T ∈ S`, and a
maximal common subsequence (MCS) if no common subsequence of `S` strictly contains `X` as a
subsequence.

## Main definitions

- `PaperLib.Words.IsCommonSubseq`: `X` is a subsequence of every word in `S`.
- `PaperLib.Words.IsMaximalCommonSubseq`: `X` is an inclusion-maximal common subsequence of `S`.
- `PaperLib.Words.isCommonSubseqBool`, `PaperLib.Words.isMaximalCommonSubseqBool`: executable
  Boolean decision procedures for common and maximal common subsequences over `[DecidableEq α]`.
- `PaperLib.Words.mcsFinset`: the finite set of all maximal common subsequences of a nonempty word
  family `S`.
- `PaperLib.Words.commonAlphabet`, `PaperLib.Words.filterCommonAlphabet`: the set of symbols
  appearing in every word of `S` and the projection of `S` onto that common alphabet.

## Main results

- `PaperLib.Words.sublist_iff_exists_strictMono`: a word `X` is a subsequence of `T` if and only if
  there exists a strictly monotone index embedding `Fin X.length → Fin T.length` matching symbols.
- `PaperLib.Words.sublist_iff_drop_sublist_of_take`: prefix-peeling equivalence for subsequences
  when `T.take j <+ S.take i` but `¬(T.take (j + 1) <+ S.take i)`.
- `PaperLib.Words.strict_sublist_iff_exists_insert`,
  `PaperLib.Words.isMaximalCommonSubseq_iff_forall_insert`,
  `PaperLib.Words.isMaximalCommonSubseq_iff_forall_insert_mem`: a common subsequence is maximal if
  and only if no single-symbol insertion produces a common subsequence.
- `PaperLib.Words.mem_mcsFinset_iff`, `PaperLib.Words.card_mcsFinset_le_two_pow`: exact
  characterization of `mcsFinset S` for nonempty `S` and the `2 ^ T.length` upper bound for every
  `T ∈ S`.
- `PaperLib.Words.isCommonSubseq_filterCommonAlphabet_iff`,
  `PaperLib.Words.isMaximalCommonSubseq_filterCommonAlphabet_iff`: restricting every word in a
  nonempty family `S` to `commonAlphabet S` preserves both common and maximal common subsequences.

## References

- M. Lothaire, *Combinatorics on Words*, Cambridge Mathematical Library, Cambridge University
  Press, 1997, ISBN 978-0-521-59924-5, doi:10.1017/CBO9780511566097.
- D. Maier, "The complexity of some problems on subsequences and supersequences", *Journal of the
  ACM* 25(2) (1978), 322–336, doi:10.1145/322063.322075.
- Y. Sakai, "Maximal common subsequence algorithms", *Theoretical Computer Science* 793 (2019),
  132–139, doi:10.1016/j.tcs.2019.06.020.
- A. Conte, R. Grossi, G. Punzi, and T. Uno, "Enumeration of maximal common subsequences between
  two strings", *Algorithmica* 84(3) (2022), 757–783, doi:10.1007/s00453-021-00906-4.

## Tags

combinatorics on words, subsequence, common subsequence, maximal common subsequence
-/

public section

open scoped List

namespace PaperLib.Words

section Core

variable {α : Type*}

/-- A word `X : List α` is a *common subsequence* of a finite family of words `S : List (List α)`
if `X` is a subsequence (`List.Sublist`) of every word `T ∈ S`. -/
@[expose] def IsCommonSubseq (S : List (List α)) (X : List α) : Prop :=
  ∀ T ∈ S, X <+ T

/-- Unfolding characterization of `PaperLib.Words.IsCommonSubseq`. -/
theorem isCommonSubseq_iff {S : List (List α)} {X : List α} :
    IsCommonSubseq S X ↔ ∀ T ∈ S, X <+ T :=
  Iff.rfl

/-- Every word is vacuously a common subsequence of the empty word family. -/
@[simp]
theorem isCommonSubseq_nil_left (X : List α) : IsCommonSubseq [] X :=
  fun _ hT ↦ False.elim (List.not_mem_nil hT)

/-- The empty word `[]` is a common subsequence of every family of words. -/
@[simp]
theorem nil_isCommonSubseq (S : List (List α)) : IsCommonSubseq S [] :=
  fun T _ ↦ List.nil_sublist T

/-- Common subsequence condition on a cons-family `T :: S`. -/
theorem isCommonSubseq_cons {T : List α} {S : List (List α)} {X : List α} :
    IsCommonSubseq (T :: S) X ↔ X <+ T ∧ IsCommonSubseq S X := by
  simp only [IsCommonSubseq, List.mem_cons, forall_eq_or_imp]

/-- Common subsequences are downward-closed under the subsequence relation. -/
theorem IsCommonSubseq.sublist {S : List (List α)} {X Y : List α}
    (hY : IsCommonSubseq S Y) (hXY : X <+ Y) : IsCommonSubseq S X :=
  fun T hT ↦ hXY.trans (hY T hT)

/-- Every symbol occurring in a common subsequence `X` of `S` occurs in every word `T ∈ S`. -/
theorem IsCommonSubseq.mem_of_mem {S : List (List α)} {X : List α}
    (hX : IsCommonSubseq S X) {c : α} (hc : c ∈ X) {T : List α} (hT : T ∈ S) : c ∈ T :=
  (hX T hT).subset hc

/-- A word `X : List α` is an *inclusion-maximal common subsequence* (MCS) of `S : List (List α)`
if `X` is a common subsequence of `S` and no common subsequence `Y` of `S` strictly contains `X` as
a subsequence. -/
@[expose] def IsMaximalCommonSubseq (S : List (List α)) (X : List α) : Prop :=
  IsCommonSubseq S X ∧ ∀ Y : List α, IsCommonSubseq S Y → X <+ Y → X = Y

/-- Unfolding characterization of `PaperLib.Words.IsMaximalCommonSubseq`. -/
theorem isMaximalCommonSubseq_iff {S : List (List α)} {X : List α} :
    IsMaximalCommonSubseq S X ↔
      IsCommonSubseq S X ∧ ∀ Y : List α, IsCommonSubseq S Y → X <+ Y → X = Y :=
  Iff.rfl

/-- Over a nonempty alphabet, the empty family `[]` admits no maximal common subsequence because
every word can be strictly extended by appending one symbol. -/
theorem not_isMaximalCommonSubseq_nil [Nonempty α] (X : List α) :
    ¬IsMaximalCommonSubseq [] X := by
  intro ⟨_, hmax⟩
  obtain ⟨a⟩ := ‹Nonempty α›
  have heq : X = X ++ [a] :=
    hmax (X ++ [a]) (isCommonSubseq_nil_left _) (List.sublist_append_left X [a])
  have hlen := congrArg List.length heq
  simp only [List.length_append, List.length_singleton] at hlen
  omega

/-- No strict supersequence of a maximal common subsequence of `S` can be a common subsequence of
`S`. -/
theorem IsMaximalCommonSubseq.not_isCommonSubseq_of_strict {S : List (List α)} {X Y : List α}
    (hX : IsMaximalCommonSubseq S X) (hXY : X <+ Y) (hne : X ≠ Y) :
    ¬IsCommonSubseq S Y :=
  fun hY ↦ hne (hX.2 Y hY hXY)

/-! ### Index embeddings, prefix peeling, and single-symbol insertions -/

/-- A word `X` is a subsequence of `T` if and only if there is a strictly monotone index map
`f : Fin X.length → Fin T.length` matching every symbol of `X` in `T`. -/
theorem sublist_iff_exists_strictMono {X T : List α} :
    X <+ T ↔ ∃ f : Fin X.length → Fin T.length, StrictMono f ∧
      ∀ r : Fin X.length, T[(f r).val] = X[r.val] := by
  induction T generalizing X with
  | nil =>
    constructor
    · intro h
      cases List.eq_nil_of_sublist_nil h
      exact ⟨fun r ↦ r.elim0, fun r ↦ r.elim0, fun r ↦ r.elim0⟩
    · rintro ⟨f, -, -⟩
      cases X with
      | nil => exact List.Sublist.slnil
      | cons a X' => exact (f ⟨0, Nat.zero_lt_succ _⟩).elim0
  | cons b T' ih =>
    constructor
    · intro h
      cases h with
      | cons _ h' =>
        obtain ⟨f', hf', heq'⟩ := ih.mp h'
        refine ⟨fun r ↦ (f' r).succ, fun r₁ r₂ hlt ↦ Fin.succ_lt_succ_iff.mpr (hf' hlt),
          fun r ↦ ?_⟩
        simpa only [Fin.val_succ, List.getElem_cons_succ] using heq' r
      | cons_cons _ h' =>
        obtain ⟨f', hf', heq'⟩ := ih.mp h'
        let f : Fin (b :: _).length → Fin (b :: T').length
          | ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ _⟩
          | ⟨r + 1, hr⟩ =>
            ⟨(f' ⟨r, Nat.lt_of_succ_lt_succ hr⟩).val + 1,
              Nat.succ_lt_succ (f' ⟨r, Nat.lt_of_succ_lt_succ hr⟩).isLt⟩
        refine ⟨f, ?_, ?_⟩
        · rintro ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ hlt
          cases r₁ with
          | zero =>
            cases r₂ with
            | zero => exact False.elim (Nat.lt_irrefl 0 hlt)
            | succ r₂' =>
              change (0 : ℕ) < (f' ⟨r₂', Nat.lt_of_succ_lt_succ hr₂⟩).val + 1
              exact Nat.zero_lt_succ _
          | succ r₁' =>
            cases r₂ with
            | zero => exact False.elim (Nat.not_lt_zero _ hlt)
            | succ r₂' =>
              have hrlt : (⟨r₁', Nat.lt_of_succ_lt_succ hr₁⟩ : Fin _) <
                  ⟨r₂', Nat.lt_of_succ_lt_succ hr₂⟩ :=
                Nat.lt_of_succ_lt_succ hlt
              exact Nat.succ_lt_succ (hf' hrlt)
        · rintro ⟨r, hr⟩
          cases r with
          | zero => rfl
          | succ r' =>
            simpa only [f, List.getElem_cons_succ] using
              heq' ⟨r', Nat.lt_of_succ_lt_succ hr⟩
    · rintro ⟨f, hf, heq⟩
      cases X with
      | nil => exact List.nil_sublist _
      | cons a X' =>
        let i₀ := f ⟨0, Nat.zero_lt_succ _⟩
        by_cases hi₀ : i₀.val = 0
        · have hab : b = a := by
            have h0 := heq ⟨0, Nat.zero_lt_succ _⟩
            simpa only [i₀, hi₀, List.getElem_cons_zero] using h0
          subst hab
          have hpos (r : Fin X'.length) :
              0 < (f ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩).val := by
            have hlt : (⟨0, Nat.zero_lt_succ _⟩ : Fin (b :: X').length) <
                ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ := Nat.zero_lt_succ _
            have hflt : i₀ < f ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ := hf hlt
            change i₀.val < _ at hflt
            omega
          let f' (r : Fin X'.length) : Fin T'.length :=
            ⟨(f ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩).val - 1, by
              have hlt := (f ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩).isLt
              have hp := hpos r
              simp only [List.length_cons] at hlt
              omega⟩
          refine (ih.mpr ⟨f', fun r₁ r₂ hlt ↦ ?_, fun r ↦ ?_⟩).cons_cons b
          · have hlt' : (⟨r₁.val + 1, Nat.succ_lt_succ r₁.isLt⟩ : Fin (b :: X').length) <
                ⟨r₂.val + 1, Nat.succ_lt_succ r₂.isLt⟩ := Nat.succ_lt_succ hlt
            have hflt : (f ⟨r₁.val + 1, Nat.succ_lt_succ r₁.isLt⟩).val <
                (f ⟨r₂.val + 1, Nat.succ_lt_succ r₂.isLt⟩).val := hf hlt'
            have hp₁ := hpos r₁
            change (f' r₁).val < (f' r₂).val
            dsimp only [f']
            omega
          · have hp := hpos r
            have hval := heq ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩
            have hidx : (f' r).val + 1 = (f ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩).val := by
              dsimp only [f']
              omega
            have hcons : (b :: T')[(f' r).val + 1] = T'[(f' r).val] := List.getElem_cons_succ ..
            rw [← hcons]
            simpa only [hidx, List.getElem_cons_succ] using hval
        · have hpos (r : Fin (a :: X').length) : 0 < (f r).val := by
            have hle : i₀ ≤ f r := hf.monotone (Nat.zero_le r.val)
            change i₀.val ≤ (f r).val at hle
            omega
          let f' (r : Fin (a :: X').length) : Fin T'.length :=
            ⟨(f r).val - 1, by
              have hlt := (f r).isLt
              have hp := hpos r
              simp only [List.length_cons] at hlt
              omega⟩
          refine List.sublist_cons_of_sublist b (ih.mpr ⟨f', fun r₁ r₂ hlt ↦ ?_, fun r ↦ ?_⟩)
          · have hflt : (f r₁).val < (f r₂).val := hf hlt
            have hp₁ := hpos r₁
            change (f' r₁).val < (f' r₂).val
            dsimp only [f']
            omega
          · have hp := hpos r
            have hval := heq r
            have hidx : (f' r).val + 1 = (f r).val := by
              dsimp only [f']
              omega
            have hcons : (b :: T')[(f' r).val + 1] = T'[(f' r).val] := List.getElem_cons_succ ..
            rw [← hcons]
            simpa only [hidx] using hval

private lemma sublist_append_split {X L₁ L₂ : List α} (h : X <+ L₁ ++ L₂) :
    ∃ X₁ X₂ : List α, X = X₁ ++ X₂ ∧ X₁ <+ L₁ ∧ X₂ <+ L₂ := by
  induction L₁ generalizing X with
  | nil => exact ⟨[], X, rfl, List.Sublist.slnil, h⟩
  | cons a L₁ ih =>
    simp only [List.cons_append] at h
    cases h with
    | cons _ h' =>
      obtain ⟨X₁, X₂, rfl, h₁, h₂⟩ := ih h'
      exact ⟨X₁, X₂, rfl, List.sublist_cons_of_sublist a h₁, h₂⟩
    | cons_cons _ h' =>
      obtain ⟨X₁, X₂, rfl, h₁, h₂⟩ := ih h'
      exact ⟨a :: X₁, X₂, rfl, h₁.cons_cons a, h₂⟩

/-- **Prefix-peeling lemma for subsequences**: if `T.take j` embeds into `S.take i` as a
subsequence, whereas `T.take (j + 1)` does not embed into `S.take i`, then `T` is a subsequence of
`S` if and only if the remaining suffix `T.drop j` is a subsequence of `S.drop i`. -/
theorem sublist_iff_drop_sublist_of_take {T S : List α} {j i : ℕ}
    (h₁ : T.take j <+ S.take i) (h₂ : ¬(T.take (j + 1) <+ S.take i)) :
    T <+ S ↔ T.drop j <+ S.drop i := by
  constructor
  · intro hTS
    rw [← List.take_append_drop i S] at hTS
    obtain ⟨T₁, T₂, hT, hT₁, hT₂⟩ := sublist_append_split hTS
    have hlen : T₁.length ≤ j := by
      by_contra hgt
      have hle : j + 1 ≤ T₁.length := by omega
      have htake : T.take (j + 1) = T₁.take (j + 1) := by
        rw [hT, List.take_append_of_le_length hle]
      exact h₂ (htake ▸ (List.take_sublist (j + 1) T₁).trans hT₁)
    have hdrop : T.drop j = T₂.drop (j - T₁.length) := by
      rw [hT, ← Nat.add_sub_of_le hlen, ← List.drop_drop, List.drop_left]
      simp only [Nat.add_sub_cancel_left]
    exact hdrop ▸ (List.drop_sublist (j - T₁.length) T₂).trans hT₂
  · intro hdrop
    rw [← List.take_append_drop j T, ← List.take_append_drop i S]
    exact h₁.append hdrop

/-- A word `Y` strictly contains `X` as a subsequence if and only if `Y` contains a single-symbol
insertion `X.take p ++ c :: X.drop p` (`p ≤ X.length`) as a subsequence. -/
theorem strict_sublist_iff_exists_insert {X Y : List α} :
    (X <+ Y ∧ X ≠ Y) ↔
      ∃ Z : List α, (∃ p ≤ X.length, ∃ c : α, Z = X.take p ++ c :: X.drop p) ∧ Z <+ Y := by
  constructor
  · rintro ⟨hXY, hne⟩
    induction hXY with
    | slnil => exact False.elim (hne rfl)
    | @cons X' Y' a h ih =>
      exact ⟨a :: X', ⟨0, Nat.zero_le _, a, rfl⟩, h.cons_cons a⟩
    | @cons_cons X' Y' a h ih =>
      have hne' : X' ≠ Y' := fun heq ↦ hne (congrArg (a :: ·) heq)
      obtain ⟨Z', ⟨p', hp', c, rfl⟩, hZ'⟩ := ih hne'
      refine ⟨a :: (X'.take p' ++ c :: X'.drop p'), ⟨p' + 1, Nat.succ_le_succ hp', c, ?_⟩,
        hZ'.cons_cons a⟩
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append]
  · rintro ⟨Z, ⟨p, _, c, rfl⟩, hZY⟩
    have hXZ : X <+ X.take p ++ c :: X.drop p := by
      conv_lhs => rw [← List.take_append_drop p X]
      exact (List.Sublist.refl (X.take p)).append (List.sublist_cons_self c (X.drop p))
    refine ⟨hXZ.trans hZY, fun heq ↦ ?_⟩
    have hlen := hZY.length_le
    rw [← heq] at hlen
    have hsum : (X.take p).length + (X.drop p).length = X.length := by
      rw [← List.length_append, List.take_append_drop]
    simp only [List.length_append, List.length_cons] at hlen
    omega

/-- **Single-symbol insertion characterization of maximal common subsequences**: `X` is a maximal
common subsequence of `S` if and only if `X` is a common subsequence of `S` and no single-symbol
insertion `X.take p ++ c :: X.drop p` (`p ≤ X.length`) is a common subsequence of `S`. -/
theorem isMaximalCommonSubseq_iff_forall_insert {S : List (List α)} {X : List α} :
    IsMaximalCommonSubseq S X ↔
      IsCommonSubseq S X ∧
        ∀ p ≤ X.length, ∀ c : α, ¬IsCommonSubseq S (X.take p ++ c :: X.drop p) := by
  constructor
  · rintro ⟨hX, hmax⟩
    refine ⟨hX, fun p hp c hins ↦ ?_⟩
    have hstrict : X <+ X.take p ++ c :: X.drop p ∧ X ≠ X.take p ++ c :: X.drop p :=
      strict_sublist_iff_exists_insert.mpr ⟨_, ⟨p, hp, c, rfl⟩, List.Sublist.refl _⟩
    exact hstrict.2 (hmax _ hins hstrict.1)
  · rintro ⟨hX, hno⟩
    refine ⟨hX, fun Y hY hXY ↦ ?_⟩
    by_contra hne
    obtain ⟨Z, ⟨p, hp, c, rfl⟩, hZY⟩ := strict_sublist_iff_exists_insert.mp ⟨hXY, hne⟩
    exact hno p hp c (hY.sublist hZY)

/-- When `T₀ ∈ S`, testing maximality of a common subsequence `X` of `S` only requires checking
insertions of symbols `c ∈ T₀`. -/
theorem isMaximalCommonSubseq_iff_forall_insert_mem {S : List (List α)} {T₀ : List α}
    (hT₀ : T₀ ∈ S) {X : List α} :
    IsMaximalCommonSubseq S X ↔
      IsCommonSubseq S X ∧
        ∀ p ≤ X.length, ∀ c ∈ T₀, ¬IsCommonSubseq S (X.take p ++ c :: X.drop p) := by
  rw [isMaximalCommonSubseq_iff_forall_insert]
  refine and_congr_right fun _ ↦ ⟨fun h p hp c _ ↦ h p hp c, fun h p hp c hins ↦ ?_⟩
  have hcT₀ : c ∈ T₀ :=
    hins.mem_of_mem (List.mem_append_right _ (List.mem_cons_self ..)) hT₀
  exact h p hp c hcT₀ hins

private lemma filter_sublist_self (p : α → Bool) : ∀ L : List α, L.filter p <+ L
  | [] => List.Sublist.slnil
  | a :: L => by
    rw [List.filter_cons]
    split_ifs
    · exact (filter_sublist_self p L).cons_cons a
    · exact List.sublist_cons_of_sublist a (filter_sublist_self p L)

private lemma sublist_filter_of_sublist (p : α → Bool) :
    ∀ {X T : List α}, X <+ T → X.filter p <+ T.filter p
  | _, _, .slnil => List.Sublist.slnil
  | _, _, .cons a h => by
    rw [List.filter_cons]
    split_ifs
    · exact List.sublist_cons_of_sublist a (sublist_filter_of_sublist p h)
    · exact sublist_filter_of_sublist p h
  | _, _, .cons_cons a h => by
    simp only [List.filter_cons]
    split_ifs
    · exact (sublist_filter_of_sublist p h).cons_cons a
    · exact sublist_filter_of_sublist p h

end Core

section Decidable

variable {α : Type*} [DecidableEq α]

/-- Executable Boolean decision procedure for `PaperLib.Words.IsCommonSubseq`. -/
@[expose] def isCommonSubseqBool (S : List (List α)) (X : List α) : Bool :=
  S.all fun T ↦ decide (X <+ T)

/-- Correctness of `PaperLib.Words.isCommonSubseqBool`. -/
theorem isCommonSubseqBool_eq_true_iff (S : List (List α)) (X : List α) :
    isCommonSubseqBool S X = true ↔ IsCommonSubseq S X := by
  simp only [isCommonSubseqBool, List.all_eq_true, decide_eq_true_eq, IsCommonSubseq]

/-- Executable Boolean decision procedure for `PaperLib.Words.IsMaximalCommonSubseq` on nonempty
word families `S`: tests `isCommonSubseqBool S X` and checks that inserting any symbol `c` from the
first word of `S` at any position `0 ≤ p ≤ X.length` fails to remain a common subsequence. -/
@[expose] def isMaximalCommonSubseqBool (S : List (List α)) (X : List α) : Bool :=
  match S with
  | [] => false
  | T₀ :: rest =>
    isCommonSubseqBool (T₀ :: rest) X &&
      (List.range (X.length + 1)).all fun p ↦
        T₀.all fun c ↦ !isCommonSubseqBool (T₀ :: rest) (X.take p ++ c :: X.drop p)

/-- Correctness of `PaperLib.Words.isMaximalCommonSubseqBool` on nonempty word families `S ≠ []`. -/
theorem isMaximalCommonSubseqBool_eq_true_iff {S : List (List α)} (hS : S ≠ []) (X : List α) :
    isMaximalCommonSubseqBool S X = true ↔ IsMaximalCommonSubseq S X := by
  cases S with
  | nil => exact False.elim (hS rfl)
  | cons T₀ rest =>
    rw [isMaximalCommonSubseq_iff_forall_insert_mem (List.mem_cons_self ..)]
    simp only [isMaximalCommonSubseqBool, Bool.and_eq_true, isCommonSubseqBool_eq_true_iff,
      List.all_eq_true, List.mem_range, Bool.not_eq_true', ← Bool.not_eq_true, Nat.lt_succ_iff]

/-- The finite set of all maximal common subsequences of a word family `S` (empty when `S = []`). -/
@[expose] def mcsFinset (S : List (List α)) : Finset (List α) :=
  match S with
  | [] => ∅
  | T₀ :: rest => T₀.sublists.toFinset.filter fun X ↦ isMaximalCommonSubseqBool (T₀ :: rest) X

/-- For any nonempty word family `S ≠ []`, membership in `mcsFinset S` coincides with
`IsMaximalCommonSubseq S`. -/
theorem mem_mcsFinset_iff {S : List (List α)} (hS : S ≠ []) {X : List α} :
    X ∈ mcsFinset S ↔ IsMaximalCommonSubseq S X := by
  cases S with
  | nil => exact False.elim (hS rfl)
  | cons T₀ rest =>
    simp only [mcsFinset, Finset.mem_filter, List.mem_toFinset, List.mem_sublists,
      isMaximalCommonSubseqBool_eq_true_iff hS]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1 T₀ (List.mem_cons_self ..), h⟩⟩

/-- For every word `T ∈ S`, a word family `S` has at most `2 ^ T.length` maximal common
subsequences. -/
theorem card_mcsFinset_le_two_pow {S : List (List α)} {T : List α} (hT : T ∈ S) :
    (mcsFinset S).card ≤ 2 ^ T.length := by
  have hS : S ≠ [] := List.ne_nil_of_mem hT
  have hsub : mcsFinset S ⊆ T.sublists.toFinset := by
    intro X hX
    rw [List.mem_toFinset, List.mem_sublists]
    exact ((mem_mcsFinset_iff hS).mp hX).1 T hT
  calc
    (mcsFinset S).card ≤ T.sublists.toFinset.card := Finset.card_le_card hsub
    _ ≤ T.sublists.length := List.toFinset_card_le T.sublists
    _ = 2 ^ T.length := List.length_sublists T

/-! ### Common alphabet projection -/

/-- The finite set of symbols occurring in every word of `S` (empty when `S = []`). -/
@[expose] def commonAlphabet (S : List (List α)) : Finset α :=
  match S with
  | [] => ∅
  | T₀ :: rest => T₀.toFinset.filter fun c ↦ rest.all fun T ↦ decide (c ∈ T)

/-- For any nonempty word family `S ≠ []`, a symbol belongs to `commonAlphabet S` if and only if it
occurs in every word `T ∈ S`. -/
theorem mem_commonAlphabet_iff {S : List (List α)} (hS : S ≠ []) {c : α} :
    c ∈ commonAlphabet S ↔ ∀ T ∈ S, c ∈ T := by
  cases S with
  | nil => exact False.elim (hS rfl)
  | cons T₀ rest =>
    simp only [commonAlphabet, Finset.mem_filter, List.mem_toFinset, List.all_eq_true,
      decide_eq_true_eq, List.mem_cons, forall_eq_or_imp]

/-- For every word `T ∈ S`, the cardinality of `commonAlphabet S` is at most `T.length`. -/
theorem card_commonAlphabet_le_length {S : List (List α)} {T : List α} (hT : T ∈ S) :
    (commonAlphabet S).card ≤ T.length := by
  have hS : S ≠ [] := List.ne_nil_of_mem hT
  have hsub : commonAlphabet S ⊆ T.toFinset := fun c hc ↦
    List.mem_toFinset.mpr (((mem_commonAlphabet_iff hS).mp hc) T hT)
  exact (Finset.card_le_card hsub).trans (List.toFinset_card_le T)

/-- Restrict every word in `S` to symbols belonging to `commonAlphabet S`. -/
@[expose] def filterCommonAlphabet (S : List (List α)) : List (List α) :=
  S.map fun T ↦ T.filter (· ∈ commonAlphabet S)

/-- Filtering every word in a nonempty family `S` to `commonAlphabet S` preserves the set of common
subsequences identically. -/
theorem isCommonSubseq_filterCommonAlphabet_iff {S : List (List α)} (hS : S ≠ []) {X : List α} :
    IsCommonSubseq (filterCommonAlphabet S) X ↔ IsCommonSubseq S X := by
  constructor
  · intro hfilt T hT
    have hmem : T.filter (· ∈ commonAlphabet S) ∈ filterCommonAlphabet S :=
      List.mem_map_of_mem hT
    exact (hfilt _ hmem).trans (filter_sublist_self _ T)
  · intro hX T' hT'
    obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hT'
    have hXeq : X.filter (· ∈ commonAlphabet S) = X :=
      List.filter_eq_self.mpr fun c hc ↦
        decide_eq_true ((mem_commonAlphabet_iff hS).mpr fun U hU ↦ hX.mem_of_mem hc hU)
    rw [← hXeq]
    exact sublist_filter_of_sublist (· ∈ commonAlphabet S) (hX T hT)

/-- Filtering every word in a nonempty family `S` to `commonAlphabet S` preserves the set of
maximal common subsequences identically. -/
theorem isMaximalCommonSubseq_filterCommonAlphabet_iff {S : List (List α)} (hS : S ≠ [])
    {X : List α} :
    IsMaximalCommonSubseq (filterCommonAlphabet S) X ↔ IsMaximalCommonSubseq S X := by
  simp only [IsMaximalCommonSubseq, isCommonSubseq_filterCommonAlphabet_iff hS]

end Decidable

/- Non-degeneracy witness: on `[[0, 1, 2], [2, 1, 0]]`, `[0]`, `[1]`, and `[2]` are maximal
   common subsequences while `[]` is not maximal. -/
example :
    IsMaximalCommonSubseq [[(0 : ℕ), 1, 2], [2, 1, 0]] [0] ∧
      IsMaximalCommonSubseq [[(0 : ℕ), 1, 2], [2, 1, 0]] [1] ∧
      IsMaximalCommonSubseq [[(0 : ℕ), 1, 2], [2, 1, 0]] [2] ∧
      ¬IsMaximalCommonSubseq [[(0 : ℕ), 1, 2], [2, 1, 0]] [] := by
  simp only [← isMaximalCommonSubseqBool_eq_true_iff (by simp : [[(0 : ℕ), 1, 2], [2, 1, 0]] ≠ [])]
  decide

end PaperLib.Words
