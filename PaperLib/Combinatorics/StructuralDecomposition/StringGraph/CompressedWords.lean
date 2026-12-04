module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.List.Infix
public import Mathlib.Tactic
public import PaperLib.Combinatorics.StructuralDecomposition.StringGraph.CompressedWordsCore1

@[expose] public section

namespace PaperLib.Combinatorics.StructuralDecomposition.StringGraph.CompressedWords

/-!
# Straight-Line Programs, Compressed Words, and Non-Crossing Curve Words

This module develops the theory of straight-line programs (SLPs) over arbitrary alphabets,
establishing:
1. SLP definitions, evaluation semantics, exact evaluation length, exponential compression
   bounds and explicit witnesses (power-of-two and Fibonacci SLPs).
2. Linear-size (polynomial-time) closure under concatenation, reversal, alphabet homomorphisms,
   prefixes, suffixes, arbitrary subwords (factors), and $O(|G|)$ random symbol access.
3. Word periodicity (the Fine–Wilf periodicity lemma), finite arithmetic progressions, and
   the two-arithmetic-progression decomposition of crossing occurrences, yielding polynomial-size
   crossing-occurrence tables for compressed equality and pattern matching.
4. Polynomial-time compressed pattern-occurrence queries (symbol membership, exact symbol counts,
   first occurrence positions, and arbitrary-length pattern infix queries) and compressed
   consistency characterization for non-crossing curve words across triangle boundaries.
-/

/-! ## Section 1: Straight-Line Programs, Evaluation, and Length Bounds -/

lemma firstPosCharAt_spec {α : Type*} [DecidableEq α] (G : SLP α) (a : α) (i : Fin G.size) :
    match firstPosCharAt G a i with
    | none => a ∉ evalAt G i
    | some p => (evalAt G i)[p]? = some a ∧ ∀ q < p, (evalAt G i)[q]? ≠ some a := by
  induction hn : i.1 using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    rw [firstPosCharAt, evalAt]
    cases hr : G.rule i with
    | empty =>
      simp
    | lit b =>
      by_cases hba : b = a
      · subst hba
        simp
      · simp [hba, Ne.symm hba]
    | concat l r =>
      dsimp only
      set l' : Fin G.size := ⟨l.1, lt_trans l.2 i.2⟩
      set r' : Fin G.size := ⟨r.1, lt_trans r.2 i.2⟩
      have ihl := ih l.1 (by omega) l' rfl
      have ihr := ih r.1 (by omega) r' rfl
      cases hfl : firstPosCharAt G a l' with
      | some p =>
        rw [hfl] at ihl
        obtain ⟨hp, hmin⟩ := ihl
        have hplt : p < (evalAt G l').length := by
          by_contra hge
          push Not at hge
          rw [List.getElem?_eq_none hge] at hp
          cases hp
        refine ⟨?_, ?_⟩
        · rw [List.getElem?_append_left hplt]
          exact hp
        · intro q hq
          rw [List.getElem?_append_left (lt_trans hq hplt)]
          exact hmin q hq
      | none =>
        rw [hfl] at ihl
        cases hfr : firstPosCharAt G a r' with
        | none =>
          rw [hfr] at ihr
          simp [ihl, ihr]
        | some p =>
          rw [hfr] at ihr
          obtain ⟨hp, hmin⟩ := ihr
          dsimp only [Option.map_some]
          refine ⟨?_, ?_⟩
          · rw [← length_evalAt G l', List.getElem?_append_right (Nat.le_add_right _ _)]
            simpa using hp
          · intro q hq
            by_cases hql : q < (evalAt G l').length
            · rw [List.getElem?_append_left hql]
              intro hmem
              exact ihl (List.mem_of_getElem? hmem)
            · push Not at hql
              rw [List.getElem?_append_right hql]
              have hq' : q - (evalAt G l').length < p := by
                rw [length_evalAt] at hql ⊢
                omega
              exact hmin (q - (evalAt G l').length) hq'

/-- `firstPosCharSLP G a` returns the exact minimum index of `a` in `eval G`, or `none` if
`a ∉ eval G`. -/
theorem firstPosCharSLP_spec {α : Type*} [DecidableEq α] (G : SLP α) (a : α) :
    match firstPosCharSLP G a with
    | none => a ∉ eval G
    | some p => (eval G)[p]? = some a ∧ ∀ q < p, (eval G)[q]? ≠ some a := by
  unfold firstPosCharSLP eval
  split_ifs with h
  · exact firstPosCharAt_spec G a ⟨G.size - 1, by omega⟩
  · simp

/-- Suffix of `w` of length at most `k`. -/
def takeRight {α : Type*} (k : ℕ) (w : List α) : List α :=
  w.drop (w.length - k)

/-- Bounded-length boundary summary used for polynomial-time compressed pattern matching:
stores the prefix and suffix of length at most `p.length - 1` together with whether `p` occurs
as a contiguous factor. -/
structure PatternSummary (α : Type*) where
  /-- Prefix of bounded length `≤ p.length - 1`. -/
  pref : List α
  /-- Suffix of bounded length `≤ p.length - 1`. -/
  suff : List α
  /-- Whether the pattern occurs as a contiguous factor. -/
  found : Bool

/-- Bottom-up boundary-summary DP for checking whether a nonempty pattern `p` occurs as a
contiguous factor of `evalAt G i`. At each nonterminal, only strings of length at most
`2 * (p.length - 1)` are inspected. -/
def patternSummaryAt {α : Type*} [DecidableEq α] (G : SLP α) (p : List α) (i : Fin G.size) :
    PatternSummary α :=
  let k := p.length - 1
  match G.rule i with
  | .empty => ⟨[], [], false⟩
  | .lit a => ⟨[a].take k, takeRight k [a], decide (p = [a])⟩
  | .concat l r =>
    let sl := patternSummaryAt G p ⟨l.1, lt_trans l.2 i.2⟩
    let sr := patternSummaryAt G p ⟨r.1, lt_trans r.2 i.2⟩
    ⟨(sl.pref ++ sr.pref).take k,
      takeRight k (sl.suff ++ sr.suff),
      sl.found || sr.found || decide (p <:+: (sl.suff ++ sr.pref))⟩
termination_by i.1
decreasing_by
  · exact l.2
  · exact r.2

/-- Compressed pattern-occurrence query: tests whether `p` occurs as a contiguous factor of
`eval G` without expanding `G`. -/
def containsPatternSLP {α : Type*} [DecidableEq α] (G : SLP α) (p : List α) : Bool :=
  if p.isEmpty then true
  else if h : 0 < G.size then (patternSummaryAt G p ⟨G.size - 1, by omega⟩).found
  else false

lemma infix_append_iff_window {α : Type*} (p u v : List α) (hp : p ≠ []) :
    p <:+: (u ++ v) ↔
      p <:+: u ∨ p <:+: v ∨ p <:+: (takeRight (p.length - 1) u ++ v.take (p.length - 1)) := by
  constructor
  · rintro ⟨s, t, hst⟩
    have hp0 : 0 < p.length := by
      cases p with
      | nil => exact absurd rfl hp
      | cons _ _ => simp
    by_cases h1 : s.length + p.length ≤ u.length
    · left
      refine ⟨s, t.take (u.length - (s ++ p).length), ?_⟩
      have htake := congrArg (List.take u.length) hst
      rw [List.take_left, List.take_append,
        List.take_of_length_le (by simp; omega)] at htake
      exact htake
    · by_cases h2 : u.length ≤ s.length
      · right; left
        refine ⟨s.drop u.length, t, ?_⟩
        have hdrop := congrArg (List.drop u.length) hst
        rw [List.drop_left, List.append_assoc, List.drop_append,
          show u.length - s.length = 0 by omega, List.drop_zero,
          ← List.append_assoc] at hdrop
        exact hdrop
      · right; right
        set d := u.length - (p.length - 1)
        have hd_le_u : d ≤ u.length := Nat.sub_le _ _
        have hd_le_s : d ≤ s.length := by omega
        have hdrop := congrArg (List.drop d) hst
        rw [List.append_assoc, List.drop_append,
          show d - s.length = 0 by omega, List.drop_zero,
          List.drop_append, show d - u.length = 0 by omega,
          List.drop_zero, ← List.append_assoc] at hdrop
        set m := (u.drop d).length + (p.length - 1)
        have hlen_le : (s.drop d ++ p).length ≤ m := by
          simp only [m, List.length_append, List.length_drop]
          omega
        refine ⟨s.drop d, t.take (m - (s.drop d ++ p).length), ?_⟩
        have htake := congrArg (List.take m) hdrop
        rw [List.take_append, List.take_of_length_le hlen_le,
          List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left] at htake
        simpa [takeRight, d] using htake
  · rintro (⟨s, t, rfl⟩ | ⟨s, t, rfl⟩ | ⟨s, t, hst⟩)
    · exact ⟨s, t ++ v, by simp only [List.append_assoc]⟩
    · exact ⟨u ++ s, t, by simp only [List.append_assoc]⟩
    · refine ⟨u.take (u.length - (p.length - 1)) ++ s, t ++ v.drop (p.length - 1), ?_⟩
      calc
        (u.take (u.length - (p.length - 1)) ++ s) ++ p ++ (t ++ v.drop (p.length - 1))
            = u.take (u.length - (p.length - 1)) ++ (s ++ p ++ t) ++ v.drop (p.length - 1) := by
                simp only [List.append_assoc]
        _ = u.take (u.length - (p.length - 1)) ++
              (takeRight (p.length - 1) u ++ v.take (p.length - 1)) ++ v.drop (p.length - 1) := by
                rw [hst]
        _ = (u.take (u.length - (p.length - 1)) ++ u.drop (u.length - (p.length - 1))) ++
              (v.take (p.length - 1) ++ v.drop (p.length - 1)) := by
                simp only [takeRight, List.append_assoc]
        _ = u ++ v := by
                rw [List.take_append_drop, List.take_append_drop]

lemma patternSummaryAt_spec {α : Type*} [DecidableEq α] (G : SLP α) (p : List α) (hp : p ≠ [])
    (i : Fin G.size) :
    (patternSummaryAt G p i).pref = (evalAt G i).take (p.length - 1) ∧
    (patternSummaryAt G p i).suff = takeRight (p.length - 1) (evalAt G i) ∧
    ((patternSummaryAt G p i).found = true ↔ p <:+: evalAt G i) := by
  induction hn : i.1 using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    rw [patternSummaryAt, evalAt]
    cases hrule : G.rule i with
    | empty =>
      simp [takeRight, hp]
    | lit a =>
      refine ⟨rfl, rfl, ?_⟩
      simp only [decide_eq_true_eq]
      constructor
      · rintro rfl
        exact List.infix_rfl
      · rintro ⟨s, t, hst⟩
        have hlen := congrArg List.length hst
        simp at hlen
        have hp0 : 0 < p.length := List.length_pos_of_ne_nil hp
        have hs : s = [] := List.eq_nil_of_length_eq_zero (by omega)
        have ht : t = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hs
        subst ht
        simpa using hst
    | concat l r =>
      dsimp only
      have hl := ih l.1 (by omega) ⟨l.1, lt_trans l.2 i.2⟩ rfl
      have hr := ih r.1 (by omega) ⟨r.1, lt_trans r.2 i.2⟩ rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [hl.1, hr.1, List.take_append, List.take_append, List.take_take, List.take_take,
          List.length_take]
        congr 1
        · simp
        · congr 1
          omega
      · rw [hl.2.1, hr.2.1]
        simp only [takeRight, List.length_append, List.length_drop, List.drop_append,
          List.drop_drop]
        by_cases hv : p.length - 1 ≤ (evalAt G ⟨r.1, lt_trans r.2 i.2⟩).length
        · congr 1
          · rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
          · congr 1
            omega
        · congr 1
          · congr 1
            omega
          · congr 1
            omega
      · simp only [Bool.or_eq_true, decide_eq_true_eq, hl.2.2, hr.2.2, hl.2.1, hr.1, or_assoc]
        exact (infix_append_iff_window p _ _ hp).symm

/-- `containsPatternSLP G p` decides whether `p` occurs as a contiguous factor of `eval G`. -/
theorem containsPatternSLP_eq_true_iff {α : Type*} [DecidableEq α] (G : SLP α) (p : List α) :
    containsPatternSLP G p = true ↔ p <:+: eval G := by
  unfold containsPatternSLP eval
  cases p with
  | nil => simp
  | cons a t =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    split_ifs with h
    · exact (patternSummaryAt_spec G (a :: t) (List.cons_ne_nil a t) ⟨G.size - 1, by omega⟩).2.2
    · simp

/-! ## Section 6: Non-Crossing Curve Words Across Triangle Boundaries -/

/-- Three boundary words `(w₁, w₂, w₃)` of a triangle are realizable by a collection of
non-crossing normal arcs (no arc connecting a side to itself) iff they decompose into three
arc-bundle words `(u₁₂, u₂₃, u₃₁)` meeting each pair of distinct sides in opposite order. -/
def IsNonCrossingTriangleWords {α : Type*} (w₁ w₂ w₃ : List α) : Prop :=
  ∃ u₁₂ u₂₃ u₃₁ : List α,
    w₁ = u₁₂ ++ u₃₁.reverse ∧
    w₂ = u₂₃ ++ u₁₂.reverse ∧
    w₃ = u₃₁ ++ u₂₃.reverse

/-- Normal-coordinate length consistency conditions for three triangle boundary lengths. -/
def TriangleLengthsValid (n₁ n₂ n₃ : ℕ) : Prop :=
  n₃ ≤ n₁ + n₂ ∧ n₁ ≤ n₂ + n₃ ∧ n₂ ≤ n₃ + n₁ ∧ 2 ∣ (n₁ + n₂ + n₃)

/-- **Normal-Coordinate Characterization of Non-Crossing Triangle Words**:
three words `(w₁, w₂, w₃)` are realizable by non-crossing normal arcs inside a triangle
iff their lengths satisfy the triangle inequalities and even-sum parity, and the three
corresponding prefix/reversed-suffix equations hold. -/
theorem isNonCrossingTriangleWords_iff_normalCoords {α : Type*} (w₁ w₂ w₃ : List α) :
    IsNonCrossingTriangleWords w₁ w₂ w₃ ↔
      TriangleLengthsValid w₁.length w₂.length w₃.length ∧
      (w₁.take ((w₁.length + w₂.length - w₃.length) / 2)).reverse =
        w₂.drop ((w₂.length + w₃.length - w₁.length) / 2) ∧
      (w₂.take ((w₂.length + w₃.length - w₁.length) / 2)).reverse =
        w₃.drop ((w₃.length + w₁.length - w₂.length) / 2) ∧
      (w₃.take ((w₃.length + w₁.length - w₂.length) / 2)).reverse =
        w₁.drop ((w₁.length + w₂.length - w₃.length) / 2) := by
  constructor
  · rintro ⟨u₁₂, u₂₃, u₃₁, rfl, rfl, rfl⟩
    have hvalid : TriangleLengthsValid
        (u₁₂ ++ u₃₁.reverse).length (u₂₃ ++ u₁₂.reverse).length (u₃₁ ++ u₂₃.reverse).length := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [List.length_append, List.length_reverse] <;> omega
    refine ⟨hvalid, ?_⟩
    have ha₁₂ : ((u₁₂ ++ u₃₁.reverse).length + (u₂₃ ++ u₁₂.reverse).length -
        (u₃₁ ++ u₂₃.reverse).length) / 2 = u₁₂.length := by
      simp only [List.length_append, List.length_reverse]; omega
    have ha₂₃ : ((u₂₃ ++ u₁₂.reverse).length + (u₃₁ ++ u₂₃.reverse).length -
        (u₁₂ ++ u₃₁.reverse).length) / 2 = u₂₃.length := by
      simp only [List.length_append, List.length_reverse]; omega
    have ha₃₁ : ((u₃₁ ++ u₂₃.reverse).length + (u₁₂ ++ u₃₁.reverse).length -
        (u₂₃ ++ u₁₂.reverse).length) / 2 = u₃₁.length := by
      simp only [List.length_append, List.length_reverse]; omega
    rw [ha₁₂, ha₂₃, ha₃₁]
    simp
  · rintro ⟨_, h₁₂, h₂₃, h₃₁⟩
    refine ⟨w₁.take ((w₁.length + w₂.length - w₃.length) / 2),
            w₂.take ((w₂.length + w₃.length - w₁.length) / 2),
            w₃.take ((w₃.length + w₁.length - w₂.length) / 2), ?_, ?_, ?_⟩
    · rw [h₃₁, List.take_append_drop]
    · rw [h₁₂, List.take_append_drop]
    · rw [h₂₃, List.take_append_drop]

/-- **Compressed Non-Crossing Triangle Consistency**:
for three SLPs `(W₁, W₂, W₃)`, non-crossing normal-arc consistency of their exponentially long
boundary words reduces to checking length parity/inequalities on `(len W₁, len W₂, len W₃)`
and three compressed equality checks on linear-size derived SLPs. -/
theorem isNonCrossingTriangleWords_slp_iff {α : Type*} (W₁ W₂ W₃ : SLP α) :
    IsNonCrossingTriangleWords (eval W₁) (eval W₂) (eval W₃) ↔
      TriangleLengthsValid (len W₁) (len W₂) (len W₃) ∧
      eval (prefixSLP W₁ ((len W₁ + len W₂ - len W₃) / 2)) =
        eval (reverseSLP (suffixSLP W₂ ((len W₂ + len W₃ - len W₁) / 2))) ∧
      eval (prefixSLP W₂ ((len W₂ + len W₃ - len W₁) / 2)) =
        eval (reverseSLP (suffixSLP W₃ ((len W₃ + len W₁ - len W₂) / 2))) ∧
      eval (prefixSLP W₃ ((len W₃ + len W₁ - len W₂) / 2)) =
        eval (reverseSLP (suffixSLP W₁ ((len W₁ + len W₂ - len W₃) / 2))) := by
  rw [isNonCrossingTriangleWords_iff_normalCoords]
  simp only [length_eval, eval_prefixSLP, eval_reverseSLP, eval_suffixSLP, List.reverse_eq_iff]

end PaperLib.Combinatorics.StructuralDecomposition.StringGraph.CompressedWords
