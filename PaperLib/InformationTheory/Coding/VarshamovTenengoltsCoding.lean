module

public import PaperLib.InformationTheory.Coding.VarshamovTenengoltsEdit

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Linear-Time Decoders for Varshamov–Tenengolts Codes

This module constructs explicit linear-time ($O(k)$) decoders for generalized binary
Varshamov–Tenengolts codes $VT_a(m; k)$, complementing the uniqueness theorems in
`PaperLib.InformationTheory.Coding.VarshamovTenengoltsEdit`.

Each decoding algorithm is implemented directly over binary words `List (ZMod 2)` with a coupled
step counter returning `(output, steps)` so that both correctness against
`CodingTheory.vtCodeMod m k a` and explicit linear operation bounds hold on the same computation.

## Main declarations

* `CodingTheory.vtOnes`, `CodingTheory.vtZeros`, `CodingTheory.vtSyndromeList`,
  `CodingTheory.vtSyndromeList_ofFn`: list-level Hamming weight and first-order VT syndrome.
* `CodingTheory.vtSingleDelDecode`, `CodingTheory.vtSingleDelDecode_eq`: $O(k)$ single-deletion
  VT decoder for $k + 1 \le m$.
* `CodingTheory.vtSingleInsDecode`, `CodingTheory.vtSingleInsDecode_eq`: $O(k)$ single-insertion
  VT decoder for $k + 1 \le m$.
* `CodingTheory.vtSingleInsdelDecode`, `CodingTheory.vtSingleInsdelDecode_eq`,
  `CodingTheory.vtSingleInsdelDecodeSteps_le`: combined $O(k)$ single-insdel VT decoder and step
  bound for $k + 1 \le m$.
* `CodingTheory.vtSingleSubDecode`, `CodingTheory.vtSingleSubDecode_eq`,
  `CodingTheory.vtSingleEditDecode`, `CodingTheory.vtSingleEditDecode_eq`,
  `CodingTheory.vtSingleEditDecodeSteps_le`: $O(k)$ single-substitution and single-edit VT
  decoders and step bound for $2 k \le m$.
-/

public section

open scoped List

namespace CodingTheory

section ListSyndrome

/-- Number of `1`s (Hamming weight) in a binary list `l : List (ZMod 2)`. -/
@[expose] def vtOnes : List (ZMod 2) → ℕ
  | [] => 0
  | b :: l => b.val + vtOnes l

/-- Number of `0`s in a binary list `l : List (ZMod 2)`. -/
@[expose] def vtZeros (l : List (ZMod 2)) : ℕ :=
  l.length - vtOnes l

/-- First-order Varshamov–Tenengolts syndrome $\sum_{i=0}^{|l|-1} (i + 1) l_i \in \mathbb{N}$
computed directly by structural recursion on `l : List (ZMod 2)`. -/
@[expose] def vtSyndromeList : List (ZMod 2) → ℕ
  | [] => 0
  | b :: l => b.val + vtSyndromeList l + vtOnes l

@[simp]
theorem vtOnes_nil : vtOnes [] = 0 := rfl

@[simp]
theorem vtOnes_cons (b : ZMod 2) (l : List (ZMod 2)) :
    vtOnes (b :: l) = b.val + vtOnes l := rfl

@[simp]
theorem vtSyndromeList_nil : vtSyndromeList [] = 0 := rfl

@[simp]
theorem vtSyndromeList_cons (b : ZMod 2) (l : List (ZMod 2)) :
    vtSyndromeList (b :: l) = b.val + vtSyndromeList l + vtOnes l := rfl

private lemma zmod2_val_le_one' (b : ZMod 2) : b.val ≤ 1 := by
  fin_cases b <;> decide

private lemma zmod2_cases (b : ZMod 2) :
    (b = 0 ∧ b.val = 0) ∨ (b = 1 ∧ b.val = 1) := by
  revert b; decide

theorem vtOnes_le_length : ∀ l : List (ZMod 2), vtOnes l ≤ l.length
  | [] => le_rfl
  | b :: l => by
    have hb := zmod2_val_le_one' b
    have ih := vtOnes_le_length l
    simp only [vtOnes_cons, List.length_cons]
    omega

theorem vtOnes_add_vtZeros (l : List (ZMod 2)) : vtOnes l + vtZeros l = l.length := by
  have h := vtOnes_le_length l
  simp only [vtZeros]
  omega

@[simp]
theorem vtZeros_nil : vtZeros [] = 0 := rfl

theorem vtZeros_cons (b : ZMod 2) (l : List (ZMod 2)) :
    vtZeros (b :: l) = (if b = 0 then 1 else 0) + vtZeros l := by
  have h := vtOnes_le_length l
  rcases zmod2_cases b with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · simp [vtZeros]; omega
  · have hne : (1 : ZMod 2) ≠ 0 := by decide
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    simp [vtZeros, hne, hv1]; omega

theorem vtOnes_append (l₁ l₂ : List (ZMod 2)) :
    vtOnes (l₁ ++ l₂) = vtOnes l₁ + vtOnes l₂ := by
  induction l₁ with
  | nil => simp
  | cons b l₁ ih => simp [ih, add_assoc]

theorem vtZeros_append (l₁ l₂ : List (ZMod 2)) :
    vtZeros (l₁ ++ l₂) = vtZeros l₁ + vtZeros l₂ := by
  have h1 := vtOnes_add_vtZeros l₁
  have h2 := vtOnes_add_vtZeros l₂
  have h12 := vtOnes_add_vtZeros (l₁ ++ l₂)
  rw [vtOnes_append, List.length_append] at h12
  omega

theorem vtOnes_ofFn {k : ℕ} (x : Fin k → ZMod 2) :
    vtOnes (List.ofFn x) = ∑ i : Fin k, (x i).val := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, vtOnes_cons, ih (fun i ↦ x i.succ), Fin.sum_univ_succ]

theorem vtSyndromeList_ofFn {k : ℕ} (x : Fin k → ZMod 2) :
    vtSyndromeList (List.ofFn x) = TauCeti.vtSyndrome 1 x := by
  rw [TauCeti.vtSyndrome_one_eq]
  induction k with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, vtSyndromeList_cons, ih (fun i ↦ x i.succ), vtOnes_ofFn,
      Fin.sum_univ_succ]
    simp only [Fin.val_zero, zero_add, one_mul, Fin.val_succ]
    have hsplit : (∑ i : Fin n, (i.val + 1 + 1) * (x i.succ).val) =
        (∑ i : Fin n, (i.val + 1) * (x i.succ).val) + ∑ i : Fin n, (x i.succ).val := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    omega

/-- Single-pass $O(|l|)$ evaluator computing `(vtSyndromeList l, vtOnes l)` and the exact number
of visited coordinates. -/
def vtScanWithCost : List (ZMod 2) → (ℕ × ℕ) × ℕ
  | [] => ((0, 0), 0)
  | b :: l =>
    let r := vtScanWithCost l
    ((b.val + r.1.1 + r.1.2, b.val + r.1.2), r.2 + 1)

theorem vtScanWithCost_fst : ∀ l : List (ZMod 2),
    (vtScanWithCost l).1 = (vtSyndromeList l, vtOnes l)
  | [] => rfl
  | b :: l => by
    have ih := vtScanWithCost_fst l
    simp only [vtScanWithCost, ih, vtSyndromeList_cons, vtOnes_cons]

theorem vtScanWithCost_snd : ∀ l : List (ZMod 2), (vtScanWithCost l).2 = l.length
  | [] => rfl
  | _ :: l => by simp [vtScanWithCost, vtScanWithCost_snd l]

end ListSyndrome

/-! ### Constructive linear-time single-deletion, single-insertion, and single-insdel decoders -/

section InsdelDecoders

/-- Inserts `0` after skipping `t` ones from the left, returning `(result, steps)`. -/
def skipOnesInsertZeroCost : ℕ → List (ZMod 2) → List (ZMod 2) × ℕ
  | 0, l => (0 :: l, 1)
  | _ + 1, [] => ([0], 1)
  | t + 1, c :: l =>
    let r := skipOnesInsertZeroCost (if c = 1 then t else t + 1) l
    (c :: r.1, r.2 + 1)

/-- Inserts `1` after skipping `t` zeros from the left, returning `(result, steps)`. -/
def skipZerosInsertOneCost : ℕ → List (ZMod 2) → List (ZMod 2) × ℕ
  | 0, l => (1 :: l, 1)
  | _ + 1, [] => ([1], 1)
  | t + 1, c :: l =>
    let r := skipZerosInsertOneCost (if c = 0 then t else t + 1) l
    (c :: r.1, r.2 + 1)

/-- Deletes the first `0` after skipping `t` ones, returning `(result, steps)`. -/
def delZeroAfterOnesCost : ℕ → List (ZMod 2) → List (ZMod 2) × ℕ
  | _, [] => ([], 0)
  | 0, c :: l =>
    if c = 0 then (l, 1)
    else
      let r := delZeroAfterOnesCost 0 l
      (c :: r.1, r.2 + 1)
  | t + 1, c :: l =>
    let r := delZeroAfterOnesCost (if c = 1 then t else t + 1) l
    (c :: r.1, r.2 + 1)

/-- Deletes the first `1` after skipping `t` zeros, returning `(result, steps)`. -/
def delOneAfterZerosCost : ℕ → List (ZMod 2) → List (ZMod 2) × ℕ
  | _, [] => ([], 0)
  | 0, c :: l =>
    if c = 1 then (l, 1)
    else
      let r := delOneAfterZerosCost 0 l
      (c :: r.1, r.2 + 1)
  | t + 1, c :: l =>
    let r := delOneAfterZerosCost (if c = 0 then t else t + 1) l
    (c :: r.1, r.2 + 1)

/-- Drops the final element of a list in one linear pass, returning `(result, steps)`. -/
def dropLastWithCost {α : Type*} : List α → List α × ℕ
  | [] => ([], 0)
  | [_] => ([], 1)
  | b :: c :: l =>
    let r := dropLastWithCost (c :: l)
    (b :: r.1, r.2 + 1)

private lemma skipOnesInsertZeroCost_steps_le (l : List (ZMod 2)) (t : ℕ) :
    (skipOnesInsertZeroCost t l).2 ≤ l.length + 1 := by
  induction l generalizing t with
  | nil => cases t <;> simp [skipOnesInsertZeroCost]
  | cons c l ih =>
    cases t with
    | zero => simp [skipOnesInsertZeroCost]
    | succ u =>
      simp only [skipOnesInsertZeroCost, List.length_cons]
      have := ih (if c = 1 then u else u + 1)
      omega

private lemma skipZerosInsertOneCost_steps_le (l : List (ZMod 2)) (t : ℕ) :
    (skipZerosInsertOneCost t l).2 ≤ l.length + 1 := by
  induction l generalizing t with
  | nil => cases t <;> simp [skipZerosInsertOneCost]
  | cons c l ih =>
    cases t with
    | zero => simp [skipZerosInsertOneCost]
    | succ u =>
      simp only [skipZerosInsertOneCost, List.length_cons]
      have := ih (if c = 0 then u else u + 1)
      omega

private lemma delZeroAfterOnesCost_steps_le (l : List (ZMod 2)) (t : ℕ) :
    (delZeroAfterOnesCost t l).2 ≤ l.length := by
  induction l generalizing t with
  | nil => simp [delZeroAfterOnesCost]
  | cons c l ih =>
    cases t with
    | zero =>
      by_cases hc : c = 0
      · simp [delZeroAfterOnesCost, hc]
      · simp only [delZeroAfterOnesCost, hc, ↓reduceIte, List.length_cons]
        have := ih 0
        omega
    | succ u =>
      simp only [delZeroAfterOnesCost, List.length_cons]
      have := ih (if c = 1 then u else u + 1)
      omega

private lemma delOneAfterZerosCost_steps_le (l : List (ZMod 2)) (t : ℕ) :
    (delOneAfterZerosCost t l).2 ≤ l.length := by
  induction l generalizing t with
  | nil => simp [delOneAfterZerosCost]
  | cons c l ih =>
    cases t with
    | zero =>
      by_cases hc : c = 1
      · simp [delOneAfterZerosCost, hc]
      · simp only [delOneAfterZerosCost, hc, ↓reduceIte, List.length_cons]
        have := ih 0
        omega
    | succ u =>
      simp only [delOneAfterZerosCost, List.length_cons]
      have := ih (if c = 0 then u else u + 1)
      omega

private lemma dropLastWithCost_spec {l : List (ZMod 2)} (hl : 0 < l.length) :
    let r := dropLastWithCost l
    r.1.length + 1 = l.length ∧
      PaperLib.List.SingleInsdelStep r.1 l ∧
      ∃ b : ZMod 2, l = r.1 ++ [b] := by
  induction l with
  | nil => simp at hl
  | cons a t ih =>
    cases t with
    | nil =>
      simp [dropLastWithCost, PaperLib.List.SingleInsdelStep.insert]
    | cons b u =>
      have hlen : 0 < (b :: u).length := by simp
      obtain ⟨hl1, hstep, c, hsplit⟩ := ih hlen
      simp only [dropLastWithCost, List.length_cons] at hl1 hstep ⊢
      exact ⟨by omega, PaperLib.List.SingleInsdelStep.cons a hstep, c,
        by simpa using congrArg (a :: ·) hsplit⟩

private lemma dropLastWithCost_steps_le {α : Type*} (l : List α) :
    (dropLastWithCost l).2 ≤ l.length := by
  induction l with
  | nil => simp [dropLastWithCost]
  | cons a t ih =>
    cases t with
    | nil => simp [dropLastWithCost]
    | cons b u =>
      simp only [dropLastWithCost, List.length_cons] at ih ⊢
      omega

private lemma vtSyndromeList_append_singleton (l : List (ZMod 2)) (b : ZMod 2) :
    vtSyndromeList (l ++ [b]) = vtSyndromeList l + (l.length + 1) * b.val := by
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [List.cons_append, vtSyndromeList_cons, ih, vtOnes_append, vtOnes_cons,
      vtOnes_nil, add_zero, List.length_cons]
    ring

private lemma skipOnesInsertZeroCost_spec (l : List (ZMod 2)) (t : ℕ) (ht : t ≤ vtOnes l) :
    let r := skipOnesInsertZeroCost t l
    r.1.length = l.length + 1 ∧
      vtOnes r.1 = vtOnes l ∧
      vtSyndromeList r.1 = vtSyndromeList l + (vtOnes l - t) ∧
      PaperLib.List.SingleInsdelStep l r.1 := by
  induction l generalizing t with
  | nil =>
    have ht0 : t = 0 := by simpa using ht
    subst ht0
    simp [skipOnesInsertZeroCost, PaperLib.List.SingleInsdelStep.insert]
  | cons c l ih =>
    cases t with
    | zero =>
      simp only [skipOnesInsertZeroCost, List.length_cons, vtOnes_cons, vtSyndromeList_cons,
        Nat.sub_zero]
      have h0 : (0 : ZMod 2).val = 0 := rfl
      exact ⟨trivial, by omega, by omega, PaperLib.List.SingleInsdelStep.insert 0 (c :: l)⟩
    | succ u =>
      rcases zmod2_cases c with ⟨rfl, hc0⟩ | ⟨rfl, hc1⟩
      · have hne : (0 : ZMod 2) ≠ 1 := by decide
        have hu : u + 1 ≤ vtOnes l := by
          simp only [vtOnes_cons, hc0, zero_add] at ht; exact ht
        obtain ⟨hl, ho, hs, hstep⟩ := ih (u + 1) hu
        simp only [skipOnesInsertZeroCost, hne, ↓reduceIte, List.length_cons, vtOnes_cons,
          vtSyndromeList_cons]
        exact ⟨by omega, by omega, by omega, PaperLib.List.SingleInsdelStep.cons 0 hstep⟩
      · have hu : u ≤ vtOnes l := by
          simp only [vtOnes_cons, hc1] at ht; omega
        obtain ⟨hl, ho, hs, hstep⟩ := ih u hu
        simp only [skipOnesInsertZeroCost, ↓reduceIte, List.length_cons, vtOnes_cons,
          vtSyndromeList_cons]
        exact ⟨by omega, by omega, by omega, PaperLib.List.SingleInsdelStep.cons 1 hstep⟩

private lemma skipZerosInsertOneCost_spec (l : List (ZMod 2)) (t : ℕ) (ht : t ≤ vtZeros l) :
    let r := skipZerosInsertOneCost t l
    r.1.length = l.length + 1 ∧
      vtOnes r.1 = vtOnes l + 1 ∧
      vtSyndromeList r.1 = vtSyndromeList l + vtOnes l + t + 1 ∧
      PaperLib.List.SingleInsdelStep l r.1 := by
  induction l generalizing t with
  | nil =>
    have ht0 : t = 0 := by simpa using ht
    subst ht0
    have h1 : (1 : ZMod 2).val = 1 := rfl
    simp [skipZerosInsertOneCost, h1, PaperLib.List.SingleInsdelStep.insert]
  | cons c l ih =>
    cases t with
    | zero =>
      simp only [skipZerosInsertOneCost, List.length_cons, vtOnes_cons, vtSyndromeList_cons]
      have h1 : (1 : ZMod 2).val = 1 := rfl
      exact ⟨trivial, by omega, by omega, PaperLib.List.SingleInsdelStep.insert 1 (c :: l)⟩
    | succ u =>
      rcases zmod2_cases c with ⟨rfl, hc0⟩ | ⟨rfl, hc1⟩
      · have hu : u ≤ vtZeros l := by
          rw [vtZeros_cons] at ht; simp only [↓reduceIte] at ht; omega
        obtain ⟨hl, ho, hs, hstep⟩ := ih u hu
        simp only [skipZerosInsertOneCost, ↓reduceIte, List.length_cons, vtOnes_cons,
          vtSyndromeList_cons]
        exact ⟨by omega, by omega, by omega, PaperLib.List.SingleInsdelStep.cons 0 hstep⟩
      · have hne : (1 : ZMod 2) ≠ 0 := by decide
        have hu : u + 1 ≤ vtZeros l := by
          rw [vtZeros_cons] at ht; simp only [hne, ↓reduceIte, zero_add] at ht; exact ht
        obtain ⟨hl, ho, hs, hstep⟩ := ih (u + 1) hu
        simp only [skipZerosInsertOneCost, hne, ↓reduceIte, List.length_cons, vtOnes_cons,
          vtSyndromeList_cons]
        exact ⟨by omega, by omega, by omega, PaperLib.List.SingleInsdelStep.cons 1 hstep⟩

private lemma delZeroAfterOnesCost_spec (l : List (ZMod 2)) (t : ℕ)
    (hp : ∃ p, p < l.length ∧ l[p]? = some 0 ∧ vtOnes (l.take p) = t) :
    let r := delZeroAfterOnesCost t l
    r.1.length + 1 = l.length ∧
      vtOnes r.1 = vtOnes l ∧
      vtSyndromeList r.1 + (vtOnes l - t) = vtSyndromeList l ∧
      PaperLib.List.SingleInsdelStep r.1 l := by
  induction l generalizing t with
  | nil =>
    rcases hp with ⟨p, hlt, _⟩
    simp at hlt
  | cons c l ih =>
    rcases hp with ⟨p, hlt, hget, htake⟩
    cases t with
    | zero =>
      have hc0 : c = 0 := by
        cases p with
        | zero => simpa using hget
        | succ q =>
          simp only [List.take_succ_cons, vtOnes_cons, Nat.add_eq_zero_iff] at htake
          rcases zmod2_cases c with ⟨rfl, _⟩ | ⟨rfl, h1⟩
          · rfl
          · exfalso; omega
      subst hc0
      have h0 : (0 : ZMod 2).val = 0 := rfl
      simp only [delZeroAfterOnesCost, ↓reduceIte, List.length_cons, vtOnes_cons,
        vtSyndromeList_cons, Nat.sub_zero]
      exact ⟨trivial, by omega, by omega, PaperLib.List.SingleInsdelStep.insert 0 l⟩
    | succ u =>
      have hp_pos : p ≠ 0 := by
        intro hp0
        subst hp0
        simp at htake
      obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp_pos
      have hq_lt : q < l.length := by simpa using hlt
      have hq_get : l[q]? = some 0 := by simpa using hget
      have hle_take : vtOnes (l.take q) ≤ vtOnes l := by
        conv_rhs => rw [← List.take_append_drop q l, vtOnes_append]
        omega
      rcases zmod2_cases c with ⟨rfl, hc0⟩ | ⟨rfl, hc1⟩
      · have hne : (0 : ZMod 2) ≠ 1 := by decide
        have hq_take : vtOnes (l.take q) = u + 1 := by
          simp only [List.take_succ_cons, vtOnes_cons, hc0, zero_add] at htake; exact htake
        obtain ⟨hl, ho, hs, hstep⟩ := ih (u + 1) ⟨q, hq_lt, hq_get, hq_take⟩
        simp only [delZeroAfterOnesCost, hne, ↓reduceIte, List.length_cons, vtOnes_cons,
          vtSyndromeList_cons]
        exact ⟨by omega, by omega, by omega, PaperLib.List.SingleInsdelStep.cons 0 hstep⟩
      · have hq_take : vtOnes (l.take q) = u := by
          simp only [List.take_succ_cons, vtOnes_cons, hc1] at htake; omega
        obtain ⟨hl, ho, hs, hstep⟩ := ih u ⟨q, hq_lt, hq_get, hq_take⟩
        simp only [delZeroAfterOnesCost, ↓reduceIte, List.length_cons, vtOnes_cons,
          vtSyndromeList_cons]
        exact ⟨by omega, by omega, by omega, PaperLib.List.SingleInsdelStep.cons 1 hstep⟩

private lemma delOneAfterZerosCost_spec (l : List (ZMod 2)) (t : ℕ)
    (hp : ∃ p, p < l.length ∧ l[p]? = some 1 ∧ vtZeros (l.take p) = t) :
    let r := delOneAfterZerosCost t l
    r.1.length + 1 = l.length ∧
      vtOnes r.1 + 1 = vtOnes l ∧
      vtSyndromeList r.1 + vtOnes l + t = vtSyndromeList l ∧
      PaperLib.List.SingleInsdelStep r.1 l := by
  induction l generalizing t with
  | nil =>
    rcases hp with ⟨p, hlt, _⟩
    simp at hlt
  | cons c l ih =>
    rcases hp with ⟨p, hlt, hget, htake⟩
    cases t with
    | zero =>
      have hc1 : c = 1 := by
        cases p with
        | zero => simpa using hget
        | succ q =>
          rw [List.take_succ_cons, vtZeros_cons] at htake
          rcases zmod2_cases c with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · simp only [↓reduceIte] at htake; exfalso; omega
          · rfl
      subst hc1
      have h1 : (1 : ZMod 2).val = 1 := rfl
      simp only [delOneAfterZerosCost, ↓reduceIte, List.length_cons, vtOnes_cons,
        vtSyndromeList_cons, add_zero]
      exact ⟨trivial, by omega, by omega, PaperLib.List.SingleInsdelStep.insert 1 l⟩
    | succ u =>
      have hp_pos : p ≠ 0 := by
        intro hp0
        subst hp0
        simp at htake
      obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp_pos
      have hq_lt : q < l.length := by simpa using hlt
      have hq_get : l[q]? = some 1 := by simpa using hget
      have hones_pos : 1 ≤ vtOnes l := by
        have hsplit := List.take_append_drop q l
        have hdrop : l.drop q = 1 :: l.drop (q + 1) := by
          have : l[q] = 1 := by simpa [List.getElem?_eq_getElem hq_lt] using hq_get
          rw [← List.cons_getElem_drop_succ (h := hq_lt), this]
        have ho := congrArg vtOnes hsplit
        rw [vtOnes_append, hdrop, vtOnes_cons] at ho
        have h1 : (1 : ZMod 2).val = 1 := rfl
        omega
      rcases zmod2_cases c with ⟨rfl, hc0⟩ | ⟨rfl, hc1⟩
      · have hq_take : vtZeros (l.take q) = u := by
          rw [List.take_succ_cons, vtZeros_cons] at htake
          simp only [↓reduceIte] at htake; omega
        obtain ⟨hl, ho, hs, hstep⟩ := ih u ⟨q, hq_lt, hq_get, hq_take⟩
        simp only [delOneAfterZerosCost, ↓reduceIte, List.length_cons, vtOnes_cons,
          vtSyndromeList_cons]
        exact ⟨by omega, by omega, by omega, PaperLib.List.SingleInsdelStep.cons 0 hstep⟩
      · have hne : (1 : ZMod 2) ≠ 0 := by decide
        have hq_take : vtZeros (l.take q) = u + 1 := by
          rw [List.take_succ_cons, vtZeros_cons] at htake
          simp only [hne, ↓reduceIte, zero_add] at htake; exact htake
        obtain ⟨hl, ho, hs, hstep⟩ := ih (u + 1) ⟨q, hq_lt, hq_get, hq_take⟩
        simp only [delOneAfterZerosCost, hne, ↓reduceIte, List.length_cons, vtOnes_cons,
          vtSyndromeList_cons]
        exact ⟨by omega, by omega, by omega, PaperLib.List.SingleInsdelStep.cons 1 hstep⟩

private lemma singleInsdel_del_syndrome_bounds :
    ∀ {u y : List (ZMod 2)}, PaperLib.List.SingleInsdelStep u y → y.length + 1 = u.length →
      vtSyndromeList y ≤ vtSyndromeList u ∧
        vtSyndromeList u ≤ vtSyndromeList y + u.length ∧
        ((vtOnes u = vtOnes y ∧ vtSyndromeList u - vtSyndromeList y ≤ vtOnes y) ∨
          (vtOnes u = vtOnes y + 1 ∧ vtOnes y < vtSyndromeList u - vtSyndromeList y ∧
            vtSyndromeList u - vtSyndromeList y - vtOnes y - 1 ≤ vtZeros y))
  | u, y, hstep, hlen => by
    induction hstep with
    | delete a w =>
      have hw := vtOnes_le_length w
      simp only [vtSyndromeList_cons, vtOnes_cons, List.length_cons]
      rcases zmod2_cases a with ⟨rfl, ha⟩ | ⟨rfl, ha⟩
      · exact ⟨by omega, by omega, Or.inl ⟨by omega, by omega⟩⟩
      · exact ⟨by omega, by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
    | insert a w =>
      simp only [List.length_cons] at hlen
      omega
    | @cons a u' y' hsub ih =>
      have hlen' : y'.length + 1 = u'.length := by simpa using hlen
      obtain ⟨h1, h2, h3⟩ := ih hlen'
      simp only [vtSyndromeList_cons, vtOnes_cons, List.length_cons]
      rcases zmod2_cases a with ⟨rfl, ha⟩ | ⟨rfl, ha⟩
      · have hz : vtZeros (0 :: y') = vtZeros y' + 1 := by
          rw [vtZeros_cons]; simp only [↓reduceIte]; omega
        rcases h3 with ⟨hoy, hle⟩ | ⟨hoy, hgt, hle⟩
        · exact ⟨by omega, by omega, Or.inl ⟨by omega, by omega⟩⟩
        · exact ⟨by omega, by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
      · have hne : (1 : ZMod 2) ≠ 0 := by decide
        have hz : vtZeros (1 :: y') = vtZeros y' := by
          rw [vtZeros_cons]; simp only [hne, ↓reduceIte, zero_add]
        rcases h3 with ⟨hoy, hle⟩ | ⟨hoy, hgt, hle⟩
        · exact ⟨by omega, by omega, Or.inl ⟨by omega, by omega⟩⟩
        · exact ⟨by omega, by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩

private lemma singleInsdel_ins_syndrome_witness :
    ∀ {u y : List (ZMod 2)}, PaperLib.List.SingleInsdelStep u y → y.length = u.length + 1 →
      ∃ p, p < y.length ∧
        ((y[p]? = some 0 ∧ vtOnes y = vtOnes u ∧
            vtSyndromeList y = vtSyndromeList u + (vtOnes y - vtOnes (y.take p)) ∧
            vtOnes (y.take p) ≤ vtOnes y) ∨
          (y[p]? = some 1 ∧ vtOnes y = vtOnes u + 1 ∧
            vtSyndromeList y = vtSyndromeList u + vtZeros (y.take p) + vtOnes y))
  | u, y, hstep, hlen => by
    induction hstep with
    | delete a w =>
      simp only [List.length_cons] at hlen
      omega
    | insert a w =>
      refine ⟨0, by simp, ?_⟩
      rcases zmod2_cases a with ⟨rfl, ha⟩ | ⟨rfl, ha⟩
      · left; simp [vtSyndromeList_cons, ha]
      · right; simp [vtSyndromeList_cons, vtOnes_cons, ha]; omega
    | @cons a u' y' hsub ih =>
      have hlen' : y'.length = u'.length + 1 := by simpa using hlen
      obtain ⟨q, hq_lt, hq_cases⟩ := ih hlen'
      refine ⟨q + 1, by simpa using hq_lt, ?_⟩
      rcases hq_cases with ⟨hq0, hoy, hsy, htake⟩ | ⟨hq1, hoy, hsy⟩
      · left
        simp only [List.getElem?_cons_succ, List.take_succ_cons, vtOnes_cons,
          vtSyndromeList_cons]
        exact ⟨hq0, by omega, by omega, by omega⟩
      · right
        simp only [List.getElem?_cons_succ, List.take_succ_cons, vtOnes_cons,
          vtSyndromeList_cons, vtZeros_cons]
        rcases zmod2_cases a with ⟨rfl, ha⟩ | ⟨rfl, ha⟩
        · exact ⟨hq1, by omega, by simp; omega⟩
        · have hne0 : (1 : ZMod 2) ≠ 0 := by decide
          exact ⟨hq1, by omega, by simp [hne0, ha]; omega⟩

private lemma mod_sub_of_add_lt {m s0 s1 d a0 : ℕ} (hm : 0 < m) (hdm : d < m)
    (hs0 : s0 % m = a0) (hadd : s0 + d = s1) :
    (s1 % m + m - a0) % m = d := by
  have ha0_lt : a0 < m := by rw [← hs0]; exact Nat.mod_lt _ hm
  have hs1_mod : s1 % m = (a0 + d) % m := by
    calc s1 % m = (s0 + d) % m := congrArg (· % m) hadd.symm
      _ = (s0 % m + d) % m := (Nat.mod_add_mod s0 m d).symm
      _ = (a0 + d) % m := by rw [hs0]
  rw [hs1_mod]
  by_cases hlt : a0 + d < m
  · rw [Nat.mod_eq_of_lt hlt]
    have heq : a0 + d + m - a0 = d + m := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hdm]
  · have hlt2 : a0 + d - m < m := by omega
    have hm1 : (a0 + d) % m = (a0 + d - m) % m := by
      conv_lhs => rw [show a0 + d = (a0 + d - m) + m by omega]
      rw [Nat.add_mod_right]
    rw [hm1, Nat.mod_eq_of_lt hlt2]
    have heq : a0 + d - m + m - a0 = d := by omega
    rw [heq, Nat.mod_eq_of_lt hdm]

private lemma mod_inv_of_add_lt {m s0 s1 d a1 : ℕ} (hm : 0 < m) (hdm : d < m)
    (hs1 : s1 % m = a1) (hadd : s0 + d = s1) :
    (a1 + m - s0 % m) % m = d := by
  have ha1_lt : a1 < m := by rw [← hs1]; exact Nat.mod_lt _ hm
  have hsm : s0 % m < m := Nat.mod_lt _ hm
  have hmod : (s0 % m + d) % m = a1 := by
    calc (s0 % m + d) % m = (s0 + d) % m := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      _ = s1 % m := congrArg (· % m) hadd
      _ = a1 := hs1
  by_cases hlt : s0 % m + d < m
  · rw [Nat.mod_eq_of_lt hlt] at hmod
    have heq : a1 + m - s0 % m = d + m := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hdm]
  · have hlt2 : s0 % m + d - m < m := by omega
    have hm1 : (s0 % m + d) % m = (s0 % m + d - m) % m := by
      conv_lhs => rw [show s0 % m + d = (s0 % m + d - m) + m by omega]
      rw [Nat.add_mod_right]
    rw [hm1, Nat.mod_eq_of_lt hlt2] at hmod
    have heq : a1 + m - s0 % m = d := by omega
    rw [heq, Nat.mod_eq_of_lt hdm]

private lemma syndrome_mod_of_mem {m k : ℕ} {a : ZMod m} {x : Fin k → ZMod 2}
    (hx : x ∈ vtCodeMod m k a) : vtSyndromeList (List.ofFn x) % m = a.val := by
  have h1 := mem_vtCodeMod_iff a x |>.mp hx
  rw [← vtSyndromeList_ofFn x] at h1
  have h2 := congrArg ZMod.val h1
  rwa [ZMod.val_natCast] at h2

private lemma finish_insdel_unique {m k : ℕ} {a : ZMod m} (hm : k + 1 ≤ m)
    {x : Fin k → ZMod 2} (hx : x ∈ vtCodeMod m k a) {y res : List (ZMod 2)}
    (hstep_x : PaperLib.List.HasInsdelSeq (List.ofFn x) y 1)
    (hlen : res.length = k) (hsyn : vtSyndromeList res % m = a.val)
    (hstep_res : PaperLib.List.SingleInsdelStep res y) :
    res = List.ofFn x := by
  have hm_pos : 0 < m := by omega
  let _ : NeZero m := ⟨by omega⟩
  let x' : Fin k → ZMod 2 := fun i ↦ res[i.val]'(by omega)
  have hx'_ofFn : List.ofFn x' = res := List.ext_getElem (by simp [hlen]) fun i _ _ ↦ by
    simp [x']
  have hx'_mem : x' ∈ vtCodeMod m k a := by
    rw [mem_vtCodeMod_iff, ← vtSyndromeList_ofFn x', hx'_ofFn]
    exact ZMod.val_injective m (by rw [ZMod.val_natCast, hsyn])
  have hseq2 : PaperLib.List.HasInsdelSeq (List.ofFn x') y 1 := by
    rw [hx'_ofFn]
    exact PaperLib.List.HasInsdelSeq.step hstep_res (.refl y)
  have heq := vtCodeMod_single_insdel_unique hm hx hx'_mem le_rfl le_rfl hstep_x hseq2
  rw [← hx'_ofFn, heq]

/-- Cost-instrumented $O(|y|)$ single-deletion decoder for `vtCodeMod m k a` when $k + 1 \le m$,
returning `(decoded, steps)`. -/
def vtSingleDelDecodeWithCost (m : ℕ) (a : ZMod m) (y : List (ZMod 2)) : List (ZMod 2) × ℕ :=
  let sc := vtScanWithCost y
  let S := sc.1.1
  let W := sc.1.2
  let delta := (a.val + m - S % m) % m
  let res :=
    if delta ≤ W then skipOnesInsertZeroCost (W - delta) y
    else skipZerosInsertOneCost (delta - W - 1) y
  (res.1, sc.2 + res.2)

/-- Constructive $O(|y|)$ single-deletion VT decoder for `vtCodeMod m k a` ($k + 1 \le m$). -/
def vtSingleDelDecode (m : ℕ) (a : ZMod m) (y : List (ZMod 2)) : List (ZMod 2) :=
  (vtSingleDelDecodeWithCost m a y).1

theorem vtSingleDelDecodeWithCost_steps_le (m : ℕ) (a : ZMod m) (y : List (ZMod 2)) :
    (vtSingleDelDecodeWithCost m a y).2 ≤ 2 * y.length + 1 := by
  simp only [vtSingleDelDecodeWithCost, vtScanWithCost_snd]
  split_ifs
  · have := skipOnesInsertZeroCost_steps_le y
      ((vtScanWithCost y).1.2 - (a.val + m - (vtScanWithCost y).1.1 % m) % m)
    omega
  · have := skipZerosInsertOneCost_steps_le y
      ((a.val + m - (vtScanWithCost y).1.1 % m) % m - (vtScanWithCost y).1.2 - 1)
    omega

theorem vtSingleDelDecode_eq {m k : ℕ} {a : ZMod m} (hm : k + 1 ≤ m)
    {x : Fin k → ZMod 2} (hx : x ∈ vtCodeMod m k a) {y : List (ZMod 2)}
    (hstep : PaperLib.List.SingleInsdelStep (List.ofFn x) y) (hlen : y.length + 1 = k) :
    vtSingleDelDecode m a y = List.ofFn x := by
  have hm_pos : 0 < m := by omega
  let _ : NeZero m := ⟨by omega⟩
  have hxlen : (List.ofFn x).length = k := List.length_ofFn
  obtain ⟨hle, hupper, hcases⟩ :=
    singleInsdel_del_syndrome_bounds hstep (by simpa [hxlen] using hlen)
  have hSx := syndrome_mod_of_mem hx
  set d : ℕ := vtSyndromeList (List.ofFn x) - vtSyndromeList y
  have hd_lt : d < m := by omega
  have hadd : vtSyndromeList y + d = vtSyndromeList (List.ofFn x) := by omega
  have hmod_inv : (a.val + m - vtSyndromeList y % m) % m = d :=
    mod_inv_of_add_lt hm_pos hd_lt hSx hadd
  simp only [vtSingleDelDecode, vtSingleDelDecodeWithCost, vtScanWithCost_fst]
  rw [hmod_inv]
  by_cases hdw : d ≤ vtOnes y
  · obtain ⟨rl, _, rsy, rstep⟩ := skipOnesInsertZeroCost_spec y (vtOnes y - d) (by omega)
    simp only [hdw, ↓reduceIte]
    have rsyn : vtSyndromeList (skipOnesInsertZeroCost (vtOnes y - d) y).1 % m = a.val := by
      have heq : vtOnes y - (vtOnes y - d) = d := by omega
      rw [rsy, heq, hadd, hSx]
    exact finish_insdel_unique hm hx (PaperLib.List.HasInsdelSeq.step hstep (.refl y))
      (by omega) rsyn rstep.symm
  · have hgt : vtOnes y < d := Nat.lt_of_not_ge hdw
    rcases hcases with ⟨_, hle'⟩ | ⟨_, _, hzeros⟩
    · exact absurd hle' (not_le_of_gt hgt)
    · obtain ⟨rl, _, rsy, rstep⟩ := skipZerosInsertOneCost_spec y (d - vtOnes y - 1) hzeros
      simp only [hdw, ↓reduceIte]
      have rsyn : vtSyndromeList (skipZerosInsertOneCost (d - vtOnes y - 1) y).1 % m = a.val := by
        have heq : vtSyndromeList y + vtOnes y + (d - vtOnes y - 1) + 1 =
            vtSyndromeList (List.ofFn x) := by omega
        rw [rsy, heq, hSx]
      exact finish_insdel_unique hm hx (PaperLib.List.HasInsdelSeq.step hstep (.refl y))
        (by omega) rsyn rstep.symm

/-- Cost-instrumented $O(|y|)$ single-insertion decoder for `vtCodeMod m k a` when $k + 1 \le m$,
returning `(decoded, steps)`. -/
def vtSingleInsDecodeWithCost (m : ℕ) (a : ZMod m) (y : List (ZMod 2)) : List (ZMod 2) × ℕ :=
  let sc := vtScanWithCost y
  let S := sc.1.1
  let W := sc.1.2
  let delta := (S % m + m - a.val) % m
  let res :=
    if delta = 0 then dropLastWithCost y
    else if delta < W then delZeroAfterOnesCost (W - delta) y
    else if delta = W then (y.tail, 1)
    else delOneAfterZerosCost (delta - W) y
  (res.1, sc.2 + res.2)

/-- Constructive $O(|y|)$ single-insertion VT decoder for `vtCodeMod m k a` ($k + 1 \le m$). -/
def vtSingleInsDecode (m : ℕ) (a : ZMod m) (y : List (ZMod 2)) : List (ZMod 2) :=
  (vtSingleInsDecodeWithCost m a y).1

theorem vtSingleInsDecodeWithCost_steps_le (m : ℕ) (a : ZMod m) (y : List (ZMod 2)) :
    (vtSingleInsDecodeWithCost m a y).2 ≤ 2 * y.length + 1 := by
  simp only [vtSingleInsDecodeWithCost, vtScanWithCost_snd]
  split_ifs
  · have := dropLastWithCost_steps_le y; omega
  · have := delZeroAfterOnesCost_steps_le y
      ((vtScanWithCost y).1.2 - ((vtScanWithCost y).1.1 % m + m - a.val) % m)
    omega
  · omega
  · have := delOneAfterZerosCost_steps_le y
      (((vtScanWithCost y).1.1 % m + m - a.val) % m - (vtScanWithCost y).1.2)
    omega

theorem vtSingleInsDecode_eq {m k : ℕ} {a : ZMod m} (hm : k + 1 ≤ m)
    {x : Fin k → ZMod 2} (hx : x ∈ vtCodeMod m k a) {y : List (ZMod 2)}
    (hstep : PaperLib.List.SingleInsdelStep (List.ofFn x) y) (hlen : y.length = k + 1) :
    vtSingleInsDecode m a y = List.ofFn x := by
  have hm_pos : 0 < m := by omega
  let _ : NeZero m := ⟨by omega⟩
  have hSx := syndrome_mod_of_mem hx
  obtain ⟨p, hp_lt, hp_cases⟩ := singleInsdel_ins_syndrome_witness hstep (by simpa using hlen)
  simp only [vtSingleInsDecode, vtSingleInsDecodeWithCost, vtScanWithCost_fst]
  have hy_pos : 0 < y.length := by omega
  have htail_spec :
      vtSyndromeList y.tail + vtOnes y = vtSyndromeList y ∧
      y.tail.length = k ∧
      PaperLib.List.SingleInsdelStep y.tail y := by
    cases y with
    | nil => simp at hy_pos
    | cons b ys =>
      simp only [List.tail_cons, vtSyndromeList_cons, vtOnes_cons, List.length_cons] at hlen ⊢
      exact ⟨by omega, by omega, PaperLib.List.SingleInsdelStep.insert b ys⟩
  rcases hp_cases with ⟨hp0, hoy, hsy, htake_le⟩ | ⟨hp1, hoy, hsy⟩
  · have hy_split := List.take_append_drop p y
    have hdrop_cons : y.drop p = 0 :: y.drop (p + 1) := by
      have : y[p] = 0 := by simpa [List.getElem?_eq_getElem hp_lt] using hp0
      rw [← List.cons_getElem_drop_succ (h := hp_lt), this]
    have hy_ones_ub : vtOnes y ≤ k := by
      have ho := congrArg vtOnes hy_split
      rw [vtOnes_append, hdrop_cons, vtOnes_cons] at ho
      have h0 : (0 : ZMod 2).val = 0 := rfl
      have ht1 := vtOnes_le_length (y.take p)
      have ht2 := vtOnes_le_length (y.drop (p + 1))
      have hlp : (y.take p).length = p := List.length_take_of_le (Nat.le_of_lt hp_lt)
      have hld : (y.drop (p + 1)).length = y.length - (p + 1) := List.length_drop
      omega
    set d : ℕ := vtOnes y - vtOnes (y.take p)
    have hd_lt : d < m := by omega
    have hadd : vtSyndromeList (List.ofFn x) + d = vtSyndromeList y := hsy.symm
    have hdelta : (vtSyndromeList y % m + m - a.val) % m = d :=
      mod_sub_of_add_lt hm_pos hd_lt hSx hadd
    simp_rw [hdelta]
    by_cases hd0 : d = 0
    · simp only [hd0, ↓reduceIte]
      obtain ⟨rlen, rstep, b, hsplit⟩ := dropLastWithCost_spec hy_pos
      have hdrop_eq : y.drop p = (dropLastWithCost y).1.drop p ++ [b] := by
        conv_lhs => rw [hsplit]
        rw [List.drop_append_of_le_length (by omega)]
      have ho_split : vtOnes y = vtOnes (y.take p) + vtOnes (y.drop p) := by
        conv_lhs => rw [← List.take_append_drop p y, vtOnes_append]
      have ho_drop : vtOnes (y.drop p) = 0 := by omega
      rw [hdrop_eq, vtOnes_append, vtOnes_cons, vtOnes_nil] at ho_drop
      have hb0 : b.val = 0 := by omega
      have hsyn_r : vtSyndromeList (dropLastWithCost y).1 = vtSyndromeList (List.ofFn x) := by
        have hsy_y := congrArg vtSyndromeList hsplit
        rw [vtSyndromeList_append_singleton, hb0, mul_zero, add_zero] at hsy_y
        omega
      exact finish_insdel_unique hm hx (PaperLib.List.HasInsdelSeq.step hstep (.refl y))
        (by omega) (by rw [hsyn_r, hSx]) rstep
    · simp only [hd0, ↓reduceIte]
      by_cases hdw : d < vtOnes y
      · simp only [hdw, ↓reduceIte]
        obtain ⟨rl, _, rsy, rstep⟩ :=
          delZeroAfterOnesCost_spec y (vtOnes y - d) ⟨p, hp_lt, hp0, by omega⟩
        have hsyn_r : vtSyndromeList (delZeroAfterOnesCost (vtOnes y - d) y).1 =
            vtSyndromeList (List.ofFn x) := by
          have heq : vtOnes y - (vtOnes y - d) = d := by omega
          omega
        exact finish_insdel_unique hm hx (PaperLib.List.HasInsdelSeq.step hstep (.refl y))
          (by omega) (by rw [hsyn_r, hSx]) rstep
      · have hdw_eq : d = vtOnes y := by omega
        simp only [hdw, ↓reduceIte]
        rw [hdw_eq]
        simp only [↓reduceIte]
        obtain ⟨tsyn, tlen, tstep⟩ := htail_spec
        have hsyn_r : vtSyndromeList y.tail = vtSyndromeList (List.ofFn x) := by omega
        exact finish_insdel_unique hm hx (PaperLib.List.HasInsdelSeq.step hstep (.refl y))
          tlen (by rw [hsyn_r, hSx]) tstep
  · have hy_split := List.take_append_drop p y
    have hdrop_cons : y.drop p = 1 :: y.drop (p + 1) := by
      have : y[p] = 1 := by simpa [List.getElem?_eq_getElem hp_lt] using hp1
      rw [← List.cons_getElem_drop_succ (h := hp_lt), this]
    have hones_drop_pos : 1 ≤ vtOnes (y.drop p) := by
      rw [hdrop_cons, vtOnes_cons]
      have h1 : (1 : ZMod 2).val = 1 := rfl
      omega
    have hones_split : vtOnes y = vtOnes (y.take p) + vtOnes (y.drop p) := by
      conv_lhs => rw [← hy_split, vtOnes_append]
    have hzeros_take : vtZeros (y.take p) + vtOnes (y.take p) = p := by
      have hzt := vtOnes_add_vtZeros (y.take p)
      have hlt := List.length_take_of_le (Nat.le_of_lt hp_lt)
      omega
    have hones_drop_le : vtOnes (y.drop p) ≤ y.length - p := by
      have := vtOnes_le_length (y.drop p)
      simpa [List.length_drop] using this
    set d : ℕ := vtZeros (y.take p) + vtOnes y
    have hd_ge : vtOnes y ≤ d := by omega
    have hd_pos : 1 ≤ d := by omega
    have hd_le_m : d ≤ m := by omega
    have hadd : vtSyndromeList (List.ofFn x) + d = vtSyndromeList y := by omega
    rcases Nat.eq_or_lt_of_le hd_le_m with hdm | hdm
    · have hmod0 : (vtSyndromeList y % m + m - a.val) % m = 0 := by
        have h1 : vtSyndromeList y % m = a.val := by
          rw [← hadd, hdm, Nat.add_mod_right, hSx]
        rw [h1]
        have heq : a.val + m - a.val = m := by omega
        rw [heq, Nat.mod_self]
      rw [hmod0]
      simp only [↓reduceIte]
      obtain ⟨rlen, rstep, b, hsplit⟩ := dropLastWithCost_spec hy_pos
      have hdrop_eq : y.drop p = (dropLastWithCost y).1.drop p ++ [b] := by
        conv_lhs => rw [hsplit]
        rw [List.drop_append_of_le_length (by omega)]
      have ho_full : vtOnes (y.drop p) = y.length - p := by omega
      rw [hdrop_eq, vtOnes_append, vtOnes_cons, vtOnes_nil] at ho_full
      have hld : ((dropLastWithCost y).1.drop p).length = (dropLastWithCost y).1.length - p :=
        List.length_drop
      have hle_drop := vtOnes_le_length ((dropLastWithCost y).1.drop p)
      have hb1 : b.val = 1 := by
        have := zmod2_val_le_one' b
        omega
      have hsyn_r : vtSyndromeList (dropLastWithCost y).1 = vtSyndromeList (List.ofFn x) := by
        have hsy_y := congrArg vtSyndromeList hsplit
        rw [vtSyndromeList_append_singleton, hb1, mul_one] at hsy_y
        omega
      exact finish_insdel_unique hm hx (PaperLib.List.HasInsdelSeq.step hstep (.refl y))
        (by omega) (by rw [hsyn_r, hSx]) rstep
    · have hdelta : (vtSyndromeList y % m + m - a.val) % m = d :=
        mod_sub_of_add_lt hm_pos hdm hSx hadd
      rw [hdelta]
      have hd_ne : d ≠ 0 := by omega
      have hnot_lt : ¬ (d < vtOnes y) := by omega
      simp only [hd_ne, ↓reduceIte, hnot_lt]
      by_cases hdw : d = vtOnes y
      · simp only [hdw, ↓reduceIte]
        obtain ⟨tsyn, tlen, tstep⟩ := htail_spec
        have hsyn_r : vtSyndromeList y.tail = vtSyndromeList (List.ofFn x) := by omega
        exact finish_insdel_unique hm hx (PaperLib.List.HasInsdelSeq.step hstep (.refl y))
          tlen (by rw [hsyn_r, hSx]) tstep
      · simp only [hdw, ↓reduceIte]
        have htake_eq : vtZeros (y.take p) = d - vtOnes y := by omega
        obtain ⟨rl, _, rsy, rstep⟩ :=
          delOneAfterZerosCost_spec y (d - vtOnes y) ⟨p, hp_lt, hp1, htake_eq⟩
        have hsyn_r : vtSyndromeList (delOneAfterZerosCost (d - vtOnes y) y).1 =
            vtSyndromeList (List.ofFn x) := by omega
        exact finish_insdel_unique hm hx (PaperLib.List.HasInsdelSeq.step hstep (.refl y))
          (by omega) (by rw [hsyn_r, hSx]) rstep

/-- Cost-instrumented $O(k)$ single-insdel VT decoder returning `(decoded, steps)`. -/
def vtSingleInsdelDecodeWithCost (m k : ℕ) (a : ZMod m) (y : List (ZMod 2)) :
    List (ZMod 2) × ℕ :=
  if y.length + 1 = k then vtSingleDelDecodeWithCost m a y
  else if y.length = k + 1 then vtSingleInsDecodeWithCost m a y
  else (y, 0)

/-- Constructive $O(k)$ single-insdel VT decoder for `vtCodeMod m k a` ($k + 1 \le m$). -/
def vtSingleInsdelDecode (m k : ℕ) (a : ZMod m) (y : List (ZMod 2)) : List (ZMod 2) :=
  (vtSingleInsdelDecodeWithCost m k a y).1

theorem vtSingleInsdelDecodeSteps_le (m k : ℕ) (a : ZMod m) (y : List (ZMod 2)) :
    (vtSingleInsdelDecodeWithCost m k a y).2 ≤ 2 * y.length + 1 := by
  simp only [vtSingleInsdelDecodeWithCost]
  split_ifs
  · exact vtSingleDelDecodeWithCost_steps_le m a y
  · exact vtSingleInsDecodeWithCost_steps_le m a y
  · omega

private lemma singleInsdelStep_length_ne {α : Type*} :
    ∀ {u w : List α}, PaperLib.List.SingleInsdelStep u w → u.length ≠ w.length
  | _, _, .delete _ _ => by simp
  | _, _, .insert _ _ => by simp
  | _, _, .cons _ h => by have := singleInsdelStep_length_ne h; simp; omega

theorem vtSingleInsdelDecode_eq {m k : ℕ} {a : ZMod m} (hm : k + 1 ≤ m)
    {x : Fin k → ZMod 2} (hx : x ∈ vtCodeMod m k a) {y : List (ZMod 2)} {r : ℕ}
    (hr : r ≤ 1) (hseq : PaperLib.List.HasInsdelSeq (List.ofFn x) y r) :
    vtSingleInsdelDecode m k a y = List.ofFn x := by
  simp only [vtSingleInsdelDecode, vtSingleInsdelDecodeWithCost]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
  · have hy := (PaperLib.List.hasInsdelSeq_zero_iff.mp hseq).symm
    subst hy
    have hlen : (List.ofFn x).length = k := List.length_ofFn
    split_ifs <;> try omega
    rfl
  · rw [PaperLib.List.hasInsdelSeq_succ_iff] at hseq
    rcases hseq with ⟨w, hstep, hw⟩
    rw [PaperLib.List.hasInsdelSeq_zero_iff] at hw
    subst hw
    have hlen : (List.ofFn x).length = k := List.length_ofFn
    have hbounds := hstep.length_sub_le
    rcases Nat.lt_trichotomy w.length k with hlt | heq | hgt
    · have hlen_del : w.length + 1 = k := by omega
      simp only [hlen_del, ↓reduceIte]
      exact vtSingleDelDecode_eq hm hx hstep hlen_del
    · exact absurd (hlen.trans heq.symm) (singleInsdelStep_length_ne hstep)
    · have hlen_ins : w.length = k + 1 := by omega
      split_ifs <;> try omega
      exact vtSingleInsDecode_eq hm hx hstep hlen_ins

end InsdelDecoders

/-! ### Constructive linear-time single-substitution and single-edit decoders -/

section EditDecoders

/-- Complements the coordinate at 0-based index `idx` in a binary list, returning
`(result, steps)`. -/
def flipAtListCost : ℕ → List (ZMod 2) → List (ZMod 2) × ℕ
  | _, [] => ([], 0)
  | 0, b :: l => ((b + 1) :: l, 1)
  | n + 1, b :: l =>
    let r := flipAtListCost n l
    (b :: r.1, r.2 + 1)

private lemma flipAtListCost_steps_le (n : ℕ) (l : List (ZMod 2)) :
    (flipAtListCost n l).2 ≤ l.length := by
  induction l generalizing n with
  | nil => simp [flipAtListCost]
  | cons b l ih =>
    cases n with
    | zero => simp [flipAtListCost]
    | succ m =>
      simp only [flipAtListCost, List.length_cons]
      have := ih m
      omega

private lemma flipAtListCost_ofFn {k : ℕ} (x : Fin k → ZMod 2) (e : Fin k) :
    (flipAtListCost e.val (List.ofFn x)).1 = List.ofFn (TauCeti.flipAt x e) := by
  induction k with
  | zero => exact Fin.elim0 e
  | succ n ih =>
    rw [List.ofFn_succ]
    refine Fin.cases ?_ ?_ e
    · refine List.ext_getElem (by simp [flipAtListCost]) fun i hi _ ↦ ?_
      cases i with
      | zero => simp [flipAtListCost]
      | succ j => simp [flipAtListCost]
    · intro e'
      simp only [Fin.val_succ, flipAtListCost]
      rw [ih (fun j ↦ x j.succ) e', List.ofFn_succ]
      refine congrArg₂ List.cons
        (TauCeti.flipAt_apply_ne x (Fin.succ_ne_zero e').symm).symm (congrArg List.ofFn ?_)
      ext j
      by_cases hje : j = e'
      · subst hje; rw [TauCeti.flipAt_apply_self, TauCeti.flipAt_apply_self]
      · rw [TauCeti.flipAt_apply_ne _ hje,
          TauCeti.flipAt_apply_ne _ (fun h ↦ hje (Fin.succ_inj.mp h))]

private lemma singleEditStep_same_length_flip :
    ∀ {k : ℕ} (x : Fin k → ZMod 2) {y : List (ZMod 2)},
      List.SingleEditStep (List.ofFn x) y → y.length = k →
      y = List.ofFn x ∨ ∃ e : Fin k, y = List.ofFn (TauCeti.flipAt x e)
  | 0, x, y, _, hy =>
    Or.inl ((List.eq_nil_of_length_eq_zero hy).trans (List.eq_nil_of_length_eq_zero (by simp)).symm)
  | m + 1, x, y, hs, hy => by
    rw [List.ofFn_succ] at hs
    cases hs with
    | delete a _ => simp only [List.length_ofFn] at hy; omega
    | insert a _ => simp only [List.length_cons, List.length_ofFn] at hy; omega
    | substitute a b _ =>
      have hcases : b = x 0 ∨ b = x 0 + 1 := by
        rcases zmod2_cases b with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
          rcases zmod2_cases (x 0) with ⟨hx0, _⟩ | ⟨hx0, _⟩
        · exact Or.inl hx0.symm
        · exact Or.inr (by rw [hx0]; decide)
        · exact Or.inr (by rw [hx0]; decide)
        · exact Or.inl hx0.symm
      rcases hcases with rfl | rfl
      · left; rw [List.ofFn_succ]
      · right
        refine ⟨0, List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_⟩
        cases i with
        | zero => simp
        | succ j =>
          simp only [List.getElem_cons_succ, List.getElem_ofFn]
          exact (TauCeti.flipAt_apply_ne _ (Fin.succ_ne_zero ⟨j, by simpa using hi₁⟩)).symm
    | @cons _ _ y' hs' =>
      have hy' : y'.length = m := by simpa using hy
      rcases singleEditStep_same_length_flip (fun j ↦ x j.succ) hs' hy' with heq | ⟨e, he⟩
      · left; rw [heq, List.ofFn_succ]
      · right
        refine ⟨e.succ, ?_⟩
        rw [he, List.ofFn_succ]
        refine congrArg₂ List.cons
          (TauCeti.flipAt_apply_ne x (Fin.succ_ne_zero e).symm).symm (congrArg List.ofFn ?_)
        ext j
        by_cases hje : j = e
        · subst hje; rw [TauCeti.flipAt_apply_self, TauCeti.flipAt_apply_self]
        · rw [TauCeti.flipAt_apply_ne _ hje,
            TauCeti.flipAt_apply_ne _ (fun h ↦ hje (Fin.succ_inj.mp h))]

private lemma singleEditStep_insdel_of_length_ne :
    ∀ {u y : List (ZMod 2)}, List.SingleEditStep u y → u.length ≠ y.length →
      PaperLib.List.SingleInsdelStep u y
  | _, _, .delete a w, _ => .delete a w
  | _, _, .insert a w, _ => .insert a w
  | _, _, .substitute _ _ _, hlen => absurd rfl hlen
  | _, _, .cons a h, hlen => .cons a (singleEditStep_insdel_of_length_ne h (by simpa using hlen))

/-- Cost-instrumented $O(k)$ single-substitution VT decoder for `vtCodeMod m k a` when
$2 k \le m$, returning `(decoded, steps)`. -/
def vtSingleSubDecodeWithCost (m k : ℕ) (a : ZMod m) (y : List (ZMod 2)) : List (ZMod 2) × ℕ :=
  let sc := vtScanWithCost y
  let S := sc.1.1
  let delta := (S % m + m - a.val) % m
  let res :=
    if delta = 0 then (y, 0)
    else if delta ≤ k then flipAtListCost (delta - 1) y
    else flipAtListCost (m - delta - 1) y
  (res.1, sc.2 + res.2)

/-- Constructive $O(k)$ single-substitution VT decoder for `vtCodeMod m k a` ($2 k \le m$). -/
def vtSingleSubDecode (m k : ℕ) (a : ZMod m) (y : List (ZMod 2)) : List (ZMod 2) :=
  (vtSingleSubDecodeWithCost m k a y).1

theorem vtSingleSubDecodeWithCost_steps_le (m k : ℕ) (a : ZMod m) (y : List (ZMod 2)) :
    (vtSingleSubDecodeWithCost m k a y).2 ≤ 2 * y.length := by
  simp only [vtSingleSubDecodeWithCost, vtScanWithCost_snd]
  split_ifs
  · omega
  · have := flipAtListCost_steps_le (((vtScanWithCost y).1.1 % m + m - a.val) % m - 1) y; omega
  · have := flipAtListCost_steps_le (m - ((vtScanWithCost y).1.1 % m + m - a.val) % m - 1) y; omega

theorem vtSingleSubDecode_eq {m k : ℕ} {a : ZMod m} (hm : 2 * k ≤ m)
    {x : Fin k → ZMod 2} (hx : x ∈ vtCodeMod m k a) {y : List (ZMod 2)} {r : ℕ}
    (hr : r ≤ 1) (hseq : List.HasEditSeq (List.ofFn x) y r) (hlen : y.length = k) :
    vtSingleSubDecode m k a y = List.ofFn x := by
  cases k with
  | zero =>
    have hy0 : y = [] := List.eq_nil_of_length_eq_zero hlen
    subst hy0
    have hx0 : List.ofFn x = [] := List.eq_nil_of_length_eq_zero (by simp)
    rw [hx0]
    simp only [vtSingleSubDecode, vtSingleSubDecodeWithCost, flipAtListCost]
    split_ifs <;> rfl
  | succ k' =>
    have hm_pos : 0 < m := by omega
    let _ : NeZero m := ⟨by omega⟩
    have hSx := syndrome_mod_of_mem hx
    have hcases : y = List.ofFn x ∨ ∃ e : Fin (k' + 1), y = List.ofFn (TauCeti.flipAt x e) := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
      · left; exact (List.hasEditSeq_zero_iff.mp hseq).symm
      · rw [List.hasEditSeq_succ_iff] at hseq
        rcases hseq with ⟨w, hstep, hw⟩
        rw [List.hasEditSeq_zero_iff] at hw
        subst hw
        exact singleEditStep_same_length_flip x hstep hlen
    simp only [vtSingleSubDecode, vtSingleSubDecodeWithCost, vtScanWithCost_fst]
    rcases hcases with rfl | ⟨e, rfl⟩
    · have hdelta0 : (vtSyndromeList (List.ofFn x) % m + m - a.val) % m = 0 := by
        rw [hSx]
        have heq : a.val + m - a.val = m := by omega
        rw [heq, Nat.mod_self]
      simp only [hdelta0, ↓reduceIte]
    · have hdiff := TauCeti.vtSyndrome_flipAt_sub x e
      rw [← vtSyndromeList_ofFn x, ← vtSyndromeList_ofFn (TauCeti.flipAt x e)] at hdiff
      have he_lt : e.val + 1 ≤ k' + 1 := e.isLt
      rcases zmod2_cases (x e) with ⟨_, hx0⟩ | ⟨_, hx1⟩
      · have hadd : vtSyndromeList (List.ofFn x) + (e.val + 1) =
            vtSyndromeList (List.ofFn (TauCeti.flipAt x e)) := by
          rw [hx0] at hdiff; omega
        have hdm : e.val + 1 < m := by omega
        have hdelta : (vtSyndromeList (List.ofFn (TauCeti.flipAt x e)) % m + m - a.val) % m =
            e.val + 1 :=
          mod_sub_of_add_lt hm_pos hdm hSx hadd
        have hne0 : e.val + 1 ≠ 0 := by omega
        rw [hdelta]
        simp only [hne0, ↓reduceIte, he_lt]
        have hsub : e.val + 1 - 1 = (⟨e.val, e.isLt⟩ : Fin (k' + 1)).val := rfl
        rw [hsub, flipAtListCost_ofFn (TauCeti.flipAt x e) ⟨e.val, e.isLt⟩]
        exact congrArg List.ofFn (TauCeti.flipAt_flipAt x e)
      · have hadd : vtSyndromeList (List.ofFn (TauCeti.flipAt x e)) + (e.val + 1) =
            vtSyndromeList (List.ofFn x) := by
          rw [hx1] at hdiff; omega
        have hdm : e.val + 1 < m := by omega
        have hdelta : (vtSyndromeList (List.ofFn (TauCeti.flipAt x e)) % m + m - a.val) % m =
            m - (e.val + 1) := by
          have hs_lt : vtSyndromeList (List.ofFn (TauCeti.flipAt x e)) % m < m :=
            Nat.mod_lt _ hm_pos
          have heq_m : (vtSyndromeList (List.ofFn (TauCeti.flipAt x e)) % m + (e.val + 1)) % m =
              a.val := by
            calc (vtSyndromeList (List.ofFn (TauCeti.flipAt x e)) % m + (e.val + 1)) % m
              _ = (vtSyndromeList (List.ofFn (TauCeti.flipAt x e)) + (e.val + 1)) % m := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              _ = a.val := by rw [hadd, hSx]
          by_cases hsum : vtSyndromeList (List.ofFn (TauCeti.flipAt x e)) % m + (e.val + 1) < m
          · rw [Nat.mod_eq_of_lt hsum] at heq_m
            have : vtSyndromeList (List.ofFn (TauCeti.flipAt x e)) % m + m - a.val =
                m - (e.val + 1) := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          · have hlt2 : vtSyndromeList (List.ofFn (TauCeti.flipAt x e)) % m + (e.val + 1) - m < m :=
              by omega
            have hm1 :
                (vtSyndromeList (List.ofFn (TauCeti.flipAt x e)) % m + (e.val + 1)) % m =
                  (vtSyndromeList (List.ofFn (TauCeti.flipAt x e)) % m + (e.val + 1) - m) % m := by
              conv_lhs =>
                rw [show vtSyndromeList (List.ofFn (TauCeti.flipAt x e)) % m + (e.val + 1) =
                  (vtSyndromeList (List.ofFn (TauCeti.flipAt x e)) % m + (e.val + 1) - m) + m by
                    omega]
              rw [Nat.add_mod_right]
            rw [hm1, Nat.mod_eq_of_lt hlt2] at heq_m
            have : vtSyndromeList (List.ofFn (TauCeti.flipAt x e)) % m + m - a.val =
                m + (m - (e.val + 1)) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hne0 : m - (e.val + 1) ≠ 0 := by omega
        simp_rw [hdelta]
        simp only [hne0, ↓reduceIte]
        split_ifs with hle
        · have hsub : m - (e.val + 1) - 1 = e.val := by omega
          rw [hsub, flipAtListCost_ofFn (TauCeti.flipAt x e) e]
          exact congrArg List.ofFn (TauCeti.flipAt_flipAt x e)
        · have hsub : m - (m - (e.val + 1)) - 1 = e.val := by omega
          rw [hsub, flipAtListCost_ofFn (TauCeti.flipAt x e) e]
          exact congrArg List.ofFn (TauCeti.flipAt_flipAt x e)

/-- Cost-instrumented $O(k)$ single-edit VT decoder for `vtCodeMod m k a` when $2 k \le m$,
returning `(decoded, steps)`. -/
def vtSingleEditDecodeWithCost (m k : ℕ) (a : ZMod m) (y : List (ZMod 2)) : List (ZMod 2) × ℕ :=
  if y.length + 1 = k then vtSingleDelDecodeWithCost m a y
  else if y.length = k then vtSingleSubDecodeWithCost m k a y
  else if y.length = k + 1 then vtSingleInsDecodeWithCost m a y
  else (y, 0)

/-- Constructive $O(k)$ single-edit VT decoder for `vtCodeMod m k a` ($2 k \le m$). -/
def vtSingleEditDecode (m k : ℕ) (a : ZMod m) (y : List (ZMod 2)) : List (ZMod 2) :=
  (vtSingleEditDecodeWithCost m k a y).1

theorem vtSingleEditDecodeSteps_le (m k : ℕ) (a : ZMod m) (y : List (ZMod 2)) :
    (vtSingleEditDecodeWithCost m k a y).2 ≤ 2 * y.length + 1 := by
  simp only [vtSingleEditDecodeWithCost]
  split_ifs
  · exact vtSingleDelDecodeWithCost_steps_le m a y
  · have := vtSingleSubDecodeWithCost_steps_le m k a y; omega
  · exact vtSingleInsDecodeWithCost_steps_le m a y
  · omega

theorem vtSingleEditDecode_eq {m k : ℕ} {a : ZMod m} (hk : 1 ≤ k) (hm : 2 * k ≤ m)
    {x : Fin k → ZMod 2} (hx : x ∈ vtCodeMod m k a) {y : List (ZMod 2)} {r : ℕ}
    (hr : r ≤ 1) (hseq : List.HasEditSeq (List.ofFn x) y r) :
    vtSingleEditDecode m k a y = List.ofFn x := by
  have hm1 : k + 1 ≤ m := by omega
  simp only [vtSingleEditDecode, vtSingleEditDecodeWithCost]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
  · have hy := (List.hasEditSeq_zero_iff.mp hseq).symm
    subst hy
    have hlen : (List.ofFn x).length = k := List.length_ofFn
    split_ifs <;> try omega
    exact vtSingleSubDecode_eq hm hx (Nat.zero_le 1) (List.HasEditSeq.refl _) hlen
  · rw [List.hasEditSeq_succ_iff] at hseq
    rcases hseq with ⟨w, hstep, hw⟩
    rw [List.hasEditSeq_zero_iff] at hw
    subst hw
    have hlen : (List.ofFn x).length = k := List.length_ofFn
    by_cases heq : w.length = k
    · split_ifs <;> try omega
      exact vtSingleSubDecode_eq hm hx le_rfl (List.HasEditSeq.step hstep (.refl w)) heq
    · have hinsdel : PaperLib.List.SingleInsdelStep (List.ofFn x) w :=
        singleEditStep_insdel_of_length_ne hstep (by simpa [hlen] using Ne.symm heq)
      have hbounds := hinsdel.length_sub_le
      rcases lt_or_gt_of_ne heq with hlt | hgt
      · have hdel : w.length + 1 = k := by omega
        simp only [hdel, ↓reduceIte]
        exact vtSingleDelDecode_eq hm1 hx hinsdel hdel
      · have hins : w.length = k + 1 := by omega
        have hne1 : ¬ (k + 1 + 1 = k) := by omega
        have hne2 : ¬ (k + 1 = k) := by omega
        rw [hins]
        simp only [hne1, hne2, ↓reduceIte]
        exact vtSingleInsDecode_eq hm1 hx hinsdel hins

end EditDecoders

end CodingTheory
