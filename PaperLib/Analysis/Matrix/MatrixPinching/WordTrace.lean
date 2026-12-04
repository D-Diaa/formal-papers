module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Matrix.Order

/-!
# Two-Letter Noncommutative Word Ensembles and Matrix Word-Trace Averages

This file develops the algebraic, combinatorial, and order-theoretic foundations of two-letter
noncommutative word ensembles and normalized matrix word-trace averages. Given integers `n, m : ℕ`
and square matrices `A, B : Matrix d d 𝕜`, the finite ensemble `PaperLib.List.wordsOfCount n m`
consists of all words `w : List Bool` containing `n` occurrences of `false` (evaluated as `A`) and
`m` occurrences of `true` (evaluated as `B`). Summing and averaging
`PaperLib.List.evalWord w A B` and its trace over the `(n + m).choose n` words yields
`PaperLib.Matrix.wordSum`, `PaperLib.Matrix.wordAvg`, and `PaperLib.Matrix.wordTraceAvg`,
interpolating between noncommutative matrix products and the commutative product `A ^ n * B ^ m`.

## Main declarations

* `PaperLib.List.wordsOfCount`, `PaperLib.List.mem_wordsOfCount`,
  `PaperLib.List.length_of_mem_wordsOfCount`, `PaperLib.List.card_wordsOfCount`,
  `PaperLib.List.reverse_mem_wordsOfCount`, `PaperLib.List.map_not_mem_wordsOfCount`:
  finite ensemble of two-letter words with prescribed letter counts, cardinality `(n + m).choose n`,
  and reversal and letter-negation symmetries.
* `PaperLib.List.evalWord`, `PaperLib.List.evalWord_def`, `PaperLib.List.map_evalWord`,
  `PaperLib.List.star_evalWord`, `PaperLib.List.evalWord_map_not`, `PaperLib.Commute.evalWord_eq`:
  evaluation of a two-letter word in a monoid, functoriality, `⋆`-anti-homomorphism reversal,
  letter-swap symmetry, and evaluation on commuting elements.
* `PaperLib.Matrix.wordSum`, `PaperLib.Matrix.wordSum_def`, `PaperLib.Matrix.wordSum_succ_succ`,
  `PaperLib.Matrix.wordSum_succ_succ_right`, `PaperLib.Matrix.wordSum_swap`,
  `PaperLib.Commute.wordSum_eq`, `PaperLib.Matrix.conjTranspose_wordSum`,
  `PaperLib.Matrix.IsHermitian.wordSum`, `PaperLib.Matrix.map_wordSum`,
  `PaperLib.Matrix.wordSum_conj_units`, `PaperLib.Matrix.wordSum_unitary_conj`:
  noncommutative matrix word sums, left and right dynamic-programming recurrences, conjugate
  transpose and Hermitian preservation, ring-homomorphism functoriality, and similarity/unitary
  conjugation equivariance.
* `PaperLib.Matrix.coeff_C_add_X_mul_C_pow`, `PaperLib.Matrix.coeff_C_add_X_smul_C_pow`,
  `PaperLib.Matrix.add_pow_eq_sum_wordSum`, `PaperLib.Matrix.add_smul_pow_eq_sum_wordSum`,
  `PaperLib.Matrix.trace_add_smul_pow_eq_sum_trace_wordSum`,
  `PaperLib.Matrix.wordSum_one_right_eq_sum`, `PaperLib.Matrix.wordSum_one_left_eq_sum`,
  `PaperLib.Matrix.trace_wordSum_one_right`, `PaperLib.Matrix.trace_wordSum_one_left`:
  noncommutative binomial generating-polynomial identities and cyclic trace evaluations for
  single-letter perturbations.
* `PaperLib.Matrix.wordAvg`, `PaperLib.Matrix.wordTraceAvg`, `PaperLib.Matrix.trace_wordAvg`,
  `PaperLib.Matrix.wordAvg_swap`, `PaperLib.Matrix.wordAvg_conj_units`,
  `PaperLib.Matrix.wordAvg_unitary_conj`, `PaperLib.Commute.wordAvg_eq`,
  `PaperLib.Matrix.wordTraceAvg_eq_inv_choose_mul_trace_wordSum`,
  `PaperLib.Matrix.choose_mul_wordTraceAvg`, `PaperLib.Matrix.wordTraceAvg_zero_right`,
  `PaperLib.Matrix.wordTraceAvg_zero_left`, `PaperLib.Matrix.wordTraceAvg_one_right`,
  `PaperLib.Matrix.wordTraceAvg_one_left`, `PaperLib.Commute.wordTraceAvg_eq`,
  `PaperLib.Matrix.wordTraceAvg_swap`, `PaperLib.Matrix.wordTraceAvg_map_ofReal`,
  `PaperLib.Matrix.wordTraceAvg_conj_units`, `PaperLib.Matrix.wordTraceAvg_unitary_conj`,
  `PaperLib.Matrix.wordTraceAvg_star_unitary_conj`: normalized matrix word averages and word-trace
  averages, boundary and commuting specializations, scalar extension, and similarity/unitary
  equivariance and invariance.
* `PaperLib.Matrix.IsHermitian.isHermitian_wordAvg`,
  `PaperLib.Matrix.IsHermitian.im_wordTraceAvg_eq_zero`,
  `PaperLib.Matrix.IsHermitian.coe_re_wordTraceAvg`,
  `PaperLib.Matrix.IsHermitian.im_trace_pow_mul_pow_eq_zero`,
  `PaperLib.Matrix.IsHermitian.coe_re_trace_pow_mul_pow`,
  `PaperLib.Matrix.IsHermitian.wordTraceAvg_le_wordTraceAvg_iff_re`,
  `PaperLib.Matrix.IsHermitian.wordTraceAvg_le_trace_pow_mul_pow_iff_re`,
  `PaperLib.Matrix.IsHermitian.trace_pow_mul_pow_le_wordTraceAvg_iff_re`: reality of word-trace
  averages and power-product traces for Hermitian matrices, and `ComplexOrder`-to-`ℝ` order
  bridges.
* `PaperLib.Matrix.PosSemidef.trace_mul_nonneg_of_posSemidef`,
  `PaperLib.Matrix.PosSemidef.re_trace_mul_nonneg_of_posSemidef`,
  `PaperLib.Matrix.PosSemidef.trace_pow_mul_pow_nonneg`,
  `PaperLib.Matrix.PosSemidef.re_trace_pow_mul_pow_nonneg`: nonnegativity of traces of products
  and power products of positive semidefinite matrices over `RCLike` fields.
* `PaperLib.Matrix.finTwoWordTraceA`, `PaperLib.Matrix.finTwoWordTraceB`,
  `PaperLib.Matrix.posSemidef_finTwoWordTraceA`, `PaperLib.Matrix.posSemidef_finTwoWordTraceB`,
  `PaperLib.Matrix.not_commute_finTwoWordTrace`,
  `PaperLib.Matrix.wordTraceAvg_two_two_finTwoWordTrace`,
  `PaperLib.Matrix.trace_sq_mul_sq_finTwoWordTrace`,
  `PaperLib.Matrix.wordTraceAvg_lt_trace_sq_mul_sq_finTwoWordTrace`,
  `PaperLib.Matrix.exists_fin_two_posSemidef_wordTraceAvg_lt`: explicit `2 × 2` positive
  semidefinite noncommuting witness with `wordTraceAvg 2 2 A B = 5 / 3 < 2 = (A ^ 2 * B ^ 2).trace`.
-/

public section

/-! ### 1. Two-letter word ensembles and monoid word evaluation -/

namespace PaperLib.List

open _root_.List

/-- The finite set of Boolean words containing exactly `n` occurrences of `false` and `m`
occurrences of `true`, defined recursively by prepending the leading letter. -/
def wordsOfCount : ℕ → ℕ → Finset (List Bool)
  | 0, 0 => {[]}
  | n + 1, 0 => {replicate (n + 1) false}
  | 0, m + 1 => {replicate (m + 1) true}
  | n + 1, m + 1 =>
    (wordsOfCount n (m + 1)).map ⟨cons false, cons_injective⟩ ∪
      (wordsOfCount (n + 1) m).map ⟨cons true, cons_injective⟩

@[simp, grind =]
theorem wordsOfCount_zero_zero : wordsOfCount 0 0 = {[]} := by
  rw [wordsOfCount]

@[simp, grind =]
theorem wordsOfCount_succ_zero (n : ℕ) :
    wordsOfCount (n + 1) 0 = {replicate (n + 1) false} := by
  rw [wordsOfCount]

@[simp, grind =]
theorem wordsOfCount_zero_succ (m : ℕ) :
    wordsOfCount 0 (m + 1) = {replicate (m + 1) true} := by
  rw [wordsOfCount]

@[simp, grind =]
theorem wordsOfCount_succ_succ (n m : ℕ) :
    wordsOfCount (n + 1) (m + 1) =
      (wordsOfCount n (m + 1)).map ⟨cons false, cons_injective⟩ ∪
        (wordsOfCount (n + 1) m).map ⟨cons true, cons_injective⟩ := by
  rw [wordsOfCount]

/-- When `m = 0`, `wordsOfCount n 0` consists solely of `replicate n false`. -/
theorem wordsOfCount_zero_right (n : ℕ) : wordsOfCount n 0 = {replicate n false} := by
  cases n <;> simp

/-- When `n = 0`, `wordsOfCount 0 m` consists solely of `replicate m true`. -/
theorem wordsOfCount_zero_left (m : ℕ) : wordsOfCount 0 m = {replicate m true} := by
  cases m <;> simp

private lemma disjoint_map_cons_false_true (s t : Finset (List Bool)) :
    _root_.Disjoint (s.map ⟨cons false, cons_injective⟩) (t.map ⟨cons true, cons_injective⟩) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
    rcases Finset.mem_map.mp h₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp h₂ with ⟨_, _, h⟩
    cases h

private lemma count_false_add_count_true (w : List Bool) :
    w.count false + w.count true = w.length := by
  induction w with
  | nil => rfl
  | cons b l ih => cases b <;> simp <;> omega

/-- A Boolean word belongs to `wordsOfCount n m` if and only if it has `n` occurrences of `false`
and `m` occurrences of `true`. -/
@[simp, grind =]
theorem mem_wordsOfCount {w : List Bool} {n m : ℕ} :
    w ∈ wordsOfCount n m ↔ w.count false = n ∧ w.count true = m := by
  induction w generalizing n m with
  | nil =>
    cases n <;> cases m <;> simp [replicate_succ]
  | cons b l ih =>
    cases b
    · cases n with
      | zero =>
        cases m <;> simp [replicate_succ]
      | succ n =>
        cases m with
        | zero =>
          have h0 : l ∈ wordsOfCount n 0 ↔ l.count false = n ∧ l.count true = 0 := ih
          rw [wordsOfCount_zero_right, Finset.mem_singleton] at h0
          simp [replicate_succ, h0]
        | succ m =>
          simp [ih]
    · cases m with
      | zero =>
        cases n <;> simp [replicate_succ]
      | succ m =>
        cases n with
        | zero =>
          have h0 : l ∈ wordsOfCount 0 m ↔ l.count false = 0 ∧ l.count true = m := ih
          rw [wordsOfCount_zero_left, Finset.mem_singleton] at h0
          simp [replicate_succ, h0]
        | succ n =>
          simp [ih]

/-- Every word in `wordsOfCount n m` has length `n + m`. -/
theorem length_of_mem_wordsOfCount {w : List Bool} {n m : ℕ} (hw : w ∈ wordsOfCount n m) :
    w.length = n + m := by
  rw [mem_wordsOfCount] at hw
  have hlen := count_false_add_count_true w
  omega

/-- The number of words with `n` occurrences of `false` and `m` occurrences of `true` is the
binomial coefficient `(n + m).choose n`. -/
@[simp, grind =]
theorem card_wordsOfCount (n m : ℕ) : (wordsOfCount n m).card = (n + m).choose n := by
  induction n generalizing m with
  | zero =>
    rw [wordsOfCount_zero_left, Finset.card_singleton, Nat.choose_zero_right]
  | succ n ih_n =>
    induction m with
    | zero =>
      rw [wordsOfCount_succ_zero, Finset.card_singleton, add_zero, Nat.choose_self]
    | succ m ih_m =>
      rw [wordsOfCount_succ_succ, Finset.card_union_of_disjoint (disjoint_map_cons_false_true _ _),
        Finset.card_map, Finset.card_map, ih_n (m + 1), ih_m]
      have h1 : n + (m + 1) = n + m + 1 := by omega
      have h2 : n + 1 + m = n + m + 1 := by omega
      have h3 : n + 1 + (m + 1) = (n + m + 1) + 1 := by omega
      rw [h1, h2, h3, Nat.choose_succ_succ (n + m + 1) n]

/-- Reversing a word preserves membership in `wordsOfCount n m`. -/
@[simp high, grind =]
theorem reverse_mem_wordsOfCount {w : List Bool} {n m : ℕ} :
    w.reverse ∈ wordsOfCount n m ↔ w ∈ wordsOfCount n m := by
  simp only [mem_wordsOfCount, count_reverse]

/-- Flipping every letter swaps the letter counts in `wordsOfCount`. -/
@[simp high, grind =]
theorem map_not_mem_wordsOfCount {w : List Bool} {n m : ℕ} :
    w.map (!·) ∈ wordsOfCount m n ↔ w ∈ wordsOfCount n m := by
  have hcount : ∀ (l : List Bool) (b : Bool), (l.map (!·)).count b = l.count (!b) := by
    intro l b
    induction l with
    | nil => rfl
    | cons c l ih => cases b <;> cases c <;> simp [ih]
  simp only [mem_wordsOfCount, hcount, Bool.not_false, Bool.not_true, and_comm]

section EvalWord

variable {M : Type*} [Monoid M]

/-- Evaluate a Boolean word `w : List Bool` in a monoid `M` by sending `false ↦ A` and
`true ↦ B`, then taking the ordered list product. -/
def evalWord (w : List Bool) (A B : M) : M :=
  (w.map fun b ↦ bif b then B else A).prod

/-- Definitional unfolding of `PaperLib.List.evalWord`. -/
theorem evalWord_def (w : List Bool) (A B : M) :
    evalWord w A B = (w.map fun b ↦ bif b then B else A).prod := by rfl

@[simp, grind =]
theorem evalWord_nil (A B : M) : evalWord ([] : List Bool) A B = 1 := by rfl

@[simp, grind =]
theorem evalWord_cons_false (w : List Bool) (A B : M) :
    evalWord (false :: w) A B = A * evalWord w A B := by
  simp [evalWord_def]

@[simp, grind =]
theorem evalWord_cons_true (w : List Bool) (A B : M) :
    evalWord (true :: w) A B = B * evalWord w A B := by
  simp [evalWord_def]

@[simp, grind =]
theorem evalWord_append (w₁ w₂ : List Bool) (A B : M) :
    evalWord (w₁ ++ w₂) A B = evalWord w₁ A B * evalWord w₂ A B := by
  simp [evalWord_def]

@[simp, grind =]
theorem evalWord_replicate_false (n : ℕ) (A B : M) :
    evalWord (replicate n false) A B = A ^ n := by
  simp [evalWord_def]

@[simp, grind =]
theorem evalWord_replicate_true (m : ℕ) (A B : M) :
    evalWord (replicate m true) A B = B ^ m := by
  simp [evalWord_def]

/-- Monoid homomorphisms commute with `PaperLib.List.evalWord`. -/
theorem map_evalWord {F N : Type*} [Monoid N] [FunLike F M N] [MonoidHomClass F M N]
    (f : F) (w : List Bool) (A B : M) :
    f (evalWord w A B) = evalWord w (f A) (f B) := by
  induction w with
  | nil => simp
  | cons b w ih => cases b <;> simp [map_mul, ih]

/-- In a monoid with an anti-multiplicative star operation, starring
`PaperLib.List.evalWord w A B` reverses the word and stars each generator. -/
theorem star_evalWord [StarMul M] (w : List Bool) (A B : M) :
    star (evalWord w A B) = evalWord w.reverse (star A) (star B) := by
  induction w with
  | nil => simp
  | cons b w ih => cases b <;> simp [star_mul, ih]

/-- Negating every Boolean letter in `w` swaps the roles of `A` and `B` in
`PaperLib.List.evalWord w A B`. -/
theorem evalWord_map_not (w : List Bool) (A B : M) :
    evalWord (w.map (!·)) A B = evalWord w B A := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [ih]

end EvalWord

end PaperLib.List

namespace PaperLib.Commute

open _root_.List PaperLib.List

/-- When `A` and `B` commute, `PaperLib.List.evalWord w A B` depends only on the letter counts of
`w`. -/
theorem evalWord_eq {M : Type*} [Monoid M] {A B : M} (h : _root_.Commute A B)
    (w : _root_.List Bool) :
    evalWord w A B = A ^ w.count false * B ^ w.count true := by
  induction w with
  | nil => simp
  | cons b w ih =>
    cases b
    · rw [evalWord_cons_false, ih]
      simp [pow_succ', mul_assoc]
    · rw [evalWord_cons_true, ih]
      have hc : (true :: w).count false = w.count false := by simp
      have ht : (true :: w).count true = w.count true + 1 := by simp
      rw [hc, ht, pow_succ', ← mul_assoc, (h.pow_left (w.count false)).symm.eq, mul_assoc]

end PaperLib.Commute

/-! ### 2. Matrix word sums, word averages, and word-trace averages -/

namespace PaperLib.Matrix

open _root_.Matrix

section Semiring

variable {d R : Type*} [Fintype d] [DecidableEq d] [Semiring R]

/-- The sum of all matrix words in `A` and `B` having `n` factors of `A` and `m` factors of `B`. -/
def wordSum (n m : ℕ) (A B : Matrix d d R) : Matrix d d R :=
  ∑ w ∈ PaperLib.List.wordsOfCount n m, PaperLib.List.evalWord w A B

/-- Definitional unfolding of `PaperLib.Matrix.wordSum`. -/
theorem wordSum_def (n m : ℕ) (A B : Matrix d d R) :
    wordSum n m A B =
      ∑ w ∈ PaperLib.List.wordsOfCount n m, PaperLib.List.evalWord w A B := by rfl

@[simp, grind =]
theorem wordSum_zero_zero (A B : Matrix d d R) : wordSum 0 0 A B = 1 := by
  simp [wordSum_def]

@[simp, grind =]
theorem wordSum_succ_zero (n : ℕ) (A B : Matrix d d R) :
    wordSum (n + 1) 0 A B = A ^ (n + 1) := by
  simp [wordSum_def]

@[simp, grind =]
theorem wordSum_zero_succ (m : ℕ) (A B : Matrix d d R) :
    wordSum 0 (m + 1) A B = B ^ (m + 1) := by
  simp [wordSum_def]

/-- When `m = 0`, `wordSum n 0 A B` reduces to `A ^ n`. -/
theorem wordSum_zero_right (n : ℕ) (A B : Matrix d d R) : wordSum n 0 A B = A ^ n := by
  cases n <;> simp

/-- When `n = 0`, `wordSum 0 m A B` reduces to `B ^ m`. -/
theorem wordSum_zero_left (m : ℕ) (A B : Matrix d d R) : wordSum 0 m A B = B ^ m := by
  cases m <;> simp

/-- Dynamic-programming recurrence for `PaperLib.Matrix.wordSum` by conditioning on the first
letter. -/
@[simp, grind =]
theorem wordSum_succ_succ (n m : ℕ) (A B : Matrix d d R) :
    wordSum (n + 1) (m + 1) A B =
      A * wordSum n (m + 1) A B + B * wordSum (n + 1) m A B := by
  rw [wordSum_def, PaperLib.List.wordsOfCount_succ_succ,
    Finset.sum_union (PaperLib.List.disjoint_map_cons_false_true _ _), Finset.sum_map,
    Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, PaperLib.List.evalWord_cons_false,
    PaperLib.List.evalWord_cons_true, ← Finset.mul_sum, ← wordSum_def]

/-- Right-hand dynamic-programming recurrence for `PaperLib.Matrix.wordSum` by conditioning on the
final letter. -/
theorem wordSum_succ_succ_right (n m : ℕ) (A B : Matrix d d R) :
    wordSum (n + 1) (m + 1) A B =
      wordSum n (m + 1) A B * A + wordSum (n + 1) m A B * B := by
  have hrev (p q : ℕ) :
      ∑ w ∈ PaperLib.List.wordsOfCount p q, PaperLib.List.evalWord w.reverse A B =
        wordSum p q A B :=
    Finset.sum_nbij _root_.List.reverse (fun _ hw ↦ PaperLib.List.reverse_mem_wordsOfCount.mpr hw)
      (fun _ _ _ _ h ↦ _root_.List.reverse_injective h)
      (fun w hw ↦
        ⟨w.reverse, PaperLib.List.reverse_mem_wordsOfCount.mpr hw, _root_.List.reverse_reverse w⟩)
      fun _ _ ↦ rfl
  rw [← hrev (n + 1) (m + 1), PaperLib.List.wordsOfCount_succ_succ,
    Finset.sum_union (PaperLib.List.disjoint_map_cons_false_true _ _), Finset.sum_map,
    Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, _root_.List.reverse_cons, PaperLib.List.evalWord_append,
    PaperLib.List.evalWord_cons_false, PaperLib.List.evalWord_cons_true, PaperLib.List.evalWord_nil,
    mul_one, ← Finset.sum_mul, hrev]

/-- Single-letter evaluation `wordSum 1 0 A B = A`. -/
theorem wordSum_one_zero (A B : Matrix d d R) : wordSum 1 0 A B = A := by
  simp

/-- Single-letter evaluation `wordSum 0 1 A B = B`. -/
theorem wordSum_zero_one (A B : Matrix d d R) : wordSum 0 1 A B = B := by
  simp

/-- Swapping the letter counts and matrices leaves `PaperLib.Matrix.wordSum` invariant. -/
theorem wordSum_swap (n m : ℕ) (A B : Matrix d d R) :
    wordSum n m A B = wordSum m n B A := by
  induction n generalizing m with
  | zero => rw [wordSum_zero_left, wordSum_zero_right]
  | succ n ih_n =>
    induction m with
    | zero => rw [wordSum_succ_zero, wordSum_zero_succ]
    | succ m ih_m => rw [wordSum_succ_succ, wordSum_succ_succ, ih_n (m + 1), ih_m, add_comm]

/-- Conjugate transposition distributes into the arguments of `PaperLib.Matrix.wordSum`. -/
@[simp, grind =]
theorem conjTranspose_wordSum [StarRing R] (n m : ℕ) (A B : Matrix d d R) :
    (wordSum n m A B)ᴴ = wordSum n m Aᴴ Bᴴ := by
  simp only [wordSum_def, ← star_eq_conjTranspose, star_sum, PaperLib.List.star_evalWord]
  refine Finset.sum_nbij _root_.List.reverse
    (fun _ hw ↦ PaperLib.List.reverse_mem_wordsOfCount.mpr hw)
    (fun _ _ _ _ h ↦ _root_.List.reverse_injective h)
    (fun w hw ↦
      ⟨w.reverse, PaperLib.List.reverse_mem_wordsOfCount.mpr hw, _root_.List.reverse_reverse w⟩)
    fun _ _ ↦ rfl

/-- If `A` and `B` are Hermitian, then every word sum `wordSum n m A B` is Hermitian. -/
theorem IsHermitian.wordSum [StarRing R] {A B : Matrix d d R}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (n m : ℕ) :
    (wordSum n m A B).IsHermitian := by
  rw [_root_.Matrix.IsHermitian, conjTranspose_wordSum, hA.eq, hB.eq]

/-- Ring homomorphisms commute entrywise with `PaperLib.Matrix.wordSum`. -/
theorem map_wordSum {S : Type*} [Semiring S] (f : R →+* S) (n m : ℕ) (A B : Matrix d d R) :
    (wordSum n m A B).map f = wordSum n m (A.map f) (B.map f) := by
  change f.mapMatrix (wordSum n m A B) = wordSum n m (f.mapMatrix A) (f.mapMatrix B)
  simp only [wordSum_def, map_sum, PaperLib.List.map_evalWord]

/-- Similarity conjugation by any invertible matrix `U : (Matrix d d R)ˣ` distributes into the
arguments of `PaperLib.Matrix.wordSum`. -/
theorem wordSum_conj_units (n m : ℕ) (U : (Matrix d d R)ˣ) (A B : Matrix d d R) :
    wordSum n m (U.val * A * U.inv) (U.val * B * U.inv) =
      U.val * wordSum n m A B * U.inv := by
  let f : Matrix d d R →* Matrix d d R :=
    { toFun := fun X ↦ U.val * X * U.inv
      map_one' := by simp
      map_mul' := fun X Y ↦ by
        calc
          U.val * (X * Y) * U.inv = U.val * X * (U.inv * U.val) * Y * U.inv := by
            simp only [U.inv_val, mul_one, mul_assoc]
          _ = (U.val * X * U.inv) * (U.val * Y * U.inv) := by simp only [mul_assoc] }
  rw [wordSum_def, wordSum_def, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun w _ ↦ (PaperLib.List.map_evalWord f w A B).symm

/-- Explicit expansion of `wordSum n 1 A B` as the discrete Fréchet-derivative sum
`∑ k ∈ Finset.range (n + 1), A ^ k * B * A ^ (n - k)`. -/
theorem wordSum_one_right_eq_sum (n : ℕ) (A B : Matrix d d R) :
    wordSum n 1 A B = ∑ k ∈ Finset.range (n + 1), A ^ k * B * A ^ (n - k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [wordSum_succ_succ, ih, wordSum_succ_zero, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.sub_zero]
    refine congrArg (· + B * A ^ (n + 1)) (Finset.sum_congr rfl fun k _ ↦ ?_)
    simp only [Nat.succ_sub_succ_eq_sub, pow_succ', mul_assoc]

/-- Explicit expansion of `wordSum 1 m A B` as the discrete Fréchet-derivative sum
`∑ k ∈ Finset.range (m + 1), B ^ k * A * B ^ (m - k)`. -/
theorem wordSum_one_left_eq_sum (m : ℕ) (A B : Matrix d d R) :
    wordSum 1 m A B = ∑ k ∈ Finset.range (m + 1), B ^ k * A * B ^ (m - k) := by
  rw [wordSum_swap, wordSum_one_right_eq_sum]

/-- The degree-`m` coefficient of the noncommutative matrix polynomial
`(C A + X * C B) ^ (n + m)` is `wordSum n m A B`. -/
theorem coeff_C_add_X_mul_C_pow (A B : Matrix d d R) (n m : ℕ) :
    ((Polynomial.C A + Polynomial.X * Polynomial.C B) ^ (n + m)).coeff m = wordSum n m A B := by
  suffices ∀ k j : ℕ, ((Polynomial.C A + Polynomial.X * Polynomial.C B) ^ k).coeff j =
      if j ≤ k then wordSum (k - j) j A B else 0 by
    simpa [Nat.le_add_left m n, Nat.add_sub_cancel_right] using this (n + m) m
  intro k
  induction k with
  | zero =>
    intro j
    cases j <;> simp [Polynomial.coeff_one]
  | succ k ih =>
    intro j
    rw [pow_succ', add_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    cases j with
    | zero =>
      rw [ih 0, Polynomial.coeff_X_mul_zero, add_zero]
      simp only [zero_le, ↓reduceIte, Nat.sub_zero, wordSum_zero_right, pow_succ']
    | succ j =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, ih (j + 1), ih j]
      by_cases hjk : j + 1 ≤ k
      · have hj : j ≤ k := Nat.le_of_succ_le hjk
        have hsub : k + 1 - (j + 1) = (k - (j + 1)) + 1 := by omega
        have hsub' : k - j = (k - (j + 1)) + 1 := by omega
        simp only [hjk, hj, Nat.succ_le_succ hj, ↓reduceIte, hsub, hsub', wordSum_succ_succ]
      · by_cases hjeq : j = k
        · subst hjeq
          simp only [hjk, ↓reduceIte, mul_zero, zero_add, le_refl, Nat.sub_self, wordSum_zero_left,
            pow_succ']
        · have hjgt : ¬ j ≤ k := by omega
          have hjgt' : ¬ j + 1 ≤ k + 1 := by omega
          simp only [hjk, hjgt, hjgt', ↓reduceIte, mul_zero, add_zero]

/-- The degree-`m` coefficient of the noncommutative matrix polynomial
`(C A + X • C B) ^ (n + m)` is `wordSum n m A B`. -/
theorem coeff_C_add_X_smul_C_pow (A B : Matrix d d R) (n m : ℕ) :
    ((Polynomial.C A + (Polynomial.X : Polynomial (Matrix d d R)) • Polynomial.C B) ^
      (n + m)).coeff m = wordSum n m A B := by
  simpa only [smul_eq_mul] using coeff_C_add_X_mul_C_pow A B n m

/-- Noncommutative binomial expansion of `(A + B) ^ k` into homogeneous matrix word sums
`wordSum (k - m) m A B`. -/
theorem add_pow_eq_sum_wordSum (A B : Matrix d d R) (k : ℕ) :
    (A + B) ^ k = ∑ m ∈ Finset.range (k + 1), wordSum (k - m) m A B := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ih, add_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_range_succ',
      Finset.sum_range_succ (fun m ↦ B * wordSum (k - m) m A B),
      Finset.sum_range_succ (fun m ↦ wordSum (k + 1 - m) m A B), Finset.sum_range_succ']
    simp only [Nat.sub_zero, wordSum_zero_right, ← pow_succ', Nat.sub_self, wordSum_zero_left]
    have hmid : (∑ j ∈ Finset.range k, A * wordSum (k - (j + 1)) (j + 1) A B) +
        ∑ j ∈ Finset.range k, B * wordSum (k - j) j A B =
        ∑ j ∈ Finset.range k, wordSum (k + 1 - (j + 1)) (j + 1) A B := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have h1 : k - j = (k - (j + 1)) + 1 := by omega
      have h2 : k + 1 - (j + 1) = (k - (j + 1)) + 1 := by omega
      rw [h1, h2, wordSum_succ_succ]
    rw [← hmid]
    ac_rfl

end Semiring

section CommSemiring

variable {d R : Type*} [Fintype d] [DecidableEq d] [CommSemiring R]

private lemma wordSum_smul_right (A B : Matrix d d R) (t : R) (n m : ℕ) :
    wordSum n m A (t • B) = (t ^ m) • wordSum n m A B := by
  induction n generalizing m with
  | zero => rw [wordSum_zero_left, wordSum_zero_left, smul_pow]
  | succ n ih_n =>
    induction m with
    | zero => simp
    | succ m ih_m =>
      rw [wordSum_succ_succ, ih_n (m + 1), ih_m, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
        smul_smul, ← pow_succ', ← smul_add, ← wordSum_succ_succ]

/-- Noncommutative binomial expansion of `(A + t • B) ^ k` into homogeneous matrix word sums
`wordSum (k - m) m A B`. -/
theorem add_smul_pow_eq_sum_wordSum (A B : Matrix d d R) (t : R) (k : ℕ) :
    (A + t • B) ^ k = ∑ m ∈ Finset.range (k + 1), (t ^ m) • wordSum (k - m) m A B := by
  simp_rw [← wordSum_smul_right, ← add_pow_eq_sum_wordSum]

/-- Trace expansion of `(A + t • B) ^ k` as a polynomial in `t` with coefficients
`(wordSum (k - m) m A B).trace`. -/
theorem trace_add_smul_pow_eq_sum_trace_wordSum (A B : Matrix d d R) (t : R) (k : ℕ) :
    ((A + t • B) ^ k).trace =
      ∑ m ∈ Finset.range (k + 1), t ^ m * (wordSum (k - m) m A B).trace := by
  rw [add_smul_pow_eq_sum_wordSum, trace_sum]
  simp only [trace_smul, smul_eq_mul]

/-- By trace cyclicity, `(wordSum n 1 A B).trace` equals `(n + 1) • (A ^ n * B).trace`. -/
theorem trace_wordSum_one_right (n : ℕ) (A B : Matrix d d R) :
    (wordSum n 1 A B).trace = (n + 1) • (A ^ n * B).trace := by
  rw [wordSum_one_right_eq_sum, trace_sum]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (A ^ k * B * A ^ (n - k)).trace = (A ^ n * B).trace := fun k hk ↦ by
    rw [Finset.mem_range] at hk
    rw [trace_mul_comm, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp hk)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range]

/-- By trace cyclicity, `(wordSum 1 m A B).trace` equals `(m + 1) • (A * B ^ m).trace`. -/
theorem trace_wordSum_one_left (m : ℕ) (A B : Matrix d d R) :
    (wordSum 1 m A B).trace = (m + 1) • (A * B ^ m).trace := by
  rw [wordSum_swap, trace_wordSum_one_right, trace_mul_comm]

end CommSemiring

section CommRing

variable {d R : Type*} [Fintype d] [DecidableEq d] [CommRing R] [StarRing R]

/-- Unitary conjugation `X ↦ U * X * star U` distributes into the arguments of
`PaperLib.Matrix.wordSum`. -/
theorem wordSum_unitary_conj (n m : ℕ) (U : unitaryGroup d R) (A B : Matrix d d R) :
    wordSum n m ((U : Matrix d d R) * A * star (U : Matrix d d R))
      ((U : Matrix d d R) * B * star (U : Matrix d d R)) =
      (U : Matrix d d R) * wordSum n m A B * star (U : Matrix d d R) :=
  wordSum_conj_units n m (Unitary.toUnits U) A B

end CommRing

/-! ### 3. Normalized word averages and word-trace averages over a field -/

section Field

variable {d 𝕜 : Type*} [Fintype d] [DecidableEq d] [Field 𝕜]

/-- The uniform average of all matrix words with `n` factors of `A` and `m` factors of `B`. -/
def wordAvg (n m : ℕ) (A B : Matrix d d 𝕜) : Matrix d d 𝕜 :=
  (((n + m).choose n : 𝕜)⁻¹) • wordSum n m A B

/-- The uniform average of `(PaperLib.List.evalWord w A B).trace` over all words
`w ∈ PaperLib.List.wordsOfCount n m`. -/
def wordTraceAvg (n m : ℕ) (A B : Matrix d d 𝕜) : 𝕜 :=
  (((n + m).choose n : 𝕜)⁻¹) *
    ∑ w ∈ PaperLib.List.wordsOfCount n m, (PaperLib.List.evalWord w A B).trace

/-- Definitional unfolding of `PaperLib.Matrix.wordAvg`. -/
theorem wordAvg_def (n m : ℕ) (A B : Matrix d d 𝕜) :
    wordAvg n m A B = (((n + m).choose n : 𝕜)⁻¹) • wordSum n m A B := by rfl

/-- Definitional unfolding of `PaperLib.Matrix.wordTraceAvg`. -/
theorem wordTraceAvg_def (n m : ℕ) (A B : Matrix d d 𝕜) :
    wordTraceAvg n m A B =
      (((n + m).choose n : 𝕜)⁻¹) *
        ∑ w ∈ PaperLib.List.wordsOfCount n m, (PaperLib.List.evalWord w A B).trace := by rfl

/-- `PaperLib.Matrix.wordTraceAvg` equals the normalized trace of `PaperLib.Matrix.wordSum`. -/
theorem wordTraceAvg_eq_inv_choose_mul_trace_wordSum (n m : ℕ) (A B : Matrix d d 𝕜) :
    wordTraceAvg n m A B = (((n + m).choose n : 𝕜)⁻¹) * (wordSum n m A B).trace := by
  rw [wordTraceAvg_def, wordSum_def, trace_sum]

/-- The trace of the normalized matrix word average `PaperLib.Matrix.wordAvg` equals
`PaperLib.Matrix.wordTraceAvg`. -/
@[simp, grind =]
theorem trace_wordAvg (n m : ℕ) (A B : Matrix d d 𝕜) :
    (wordAvg n m A B).trace = wordTraceAvg n m A B := by
  rw [wordAvg_def, trace_smul, smul_eq_mul, wordTraceAvg_eq_inv_choose_mul_trace_wordSum]

/-- Swapping counts and matrices preserves `PaperLib.Matrix.wordAvg`. -/
theorem wordAvg_swap (n m : ℕ) (A B : Matrix d d 𝕜) :
    wordAvg n m A B = wordAvg m n B A := by
  have hchoose : (n + m).choose n = (m + n).choose m := by
    rw [add_comm, Nat.choose_symm_add]
  rw [wordAvg_def, wordAvg_def, wordSum_swap, hchoose]

/-- Similarity conjugation by any invertible matrix `U : (Matrix d d 𝕜)ˣ` distributes into the
arguments of `PaperLib.Matrix.wordAvg`. -/
theorem wordAvg_conj_units (n m : ℕ) (U : (Matrix d d 𝕜)ˣ) (A B : Matrix d d 𝕜) :
    wordAvg n m (U.val * A * U.inv) (U.val * B * U.inv) =
      U.val * wordAvg n m A B * U.inv := by
  rw [wordAvg_def, wordAvg_def, wordSum_conj_units, mul_smul_comm, smul_mul_assoc]

/-- Unitary conjugation `X ↦ U * X * star U` distributes into the arguments of
`PaperLib.Matrix.wordAvg`. -/
theorem wordAvg_unitary_conj [StarRing 𝕜] (n m : ℕ) (U : unitaryGroup d 𝕜)
    (A B : Matrix d d 𝕜) :
    wordAvg n m ((U : Matrix d d 𝕜) * A * star (U : Matrix d d 𝕜))
      ((U : Matrix d d 𝕜) * B * star (U : Matrix d d 𝕜)) =
      (U : Matrix d d 𝕜) * wordAvg n m A B * star (U : Matrix d d 𝕜) :=
  wordAvg_conj_units n m (Unitary.toUnits U) A B

/-- When `m = 0`, `wordTraceAvg n 0 A B` reduces to `(A ^ n).trace`. -/
@[simp, grind =]
theorem wordTraceAvg_zero_right (n : ℕ) (A B : Matrix d d 𝕜) :
    wordTraceAvg n 0 A B = (A ^ n).trace := by
  rw [wordTraceAvg_eq_inv_choose_mul_trace_wordSum, add_zero, Nat.choose_self, Nat.cast_one,
    inv_one, one_mul, wordSum_zero_right]

/-- When `n = 0`, `wordTraceAvg 0 m A B` reduces to `(B ^ m).trace`. -/
@[simp, grind =]
theorem wordTraceAvg_zero_left (m : ℕ) (A B : Matrix d d 𝕜) :
    wordTraceAvg 0 m A B = (B ^ m).trace := by
  rw [wordTraceAvg_eq_inv_choose_mul_trace_wordSum, zero_add, Nat.choose_zero_right, Nat.cast_one,
    inv_one, one_mul, wordSum_zero_left]

/-- Swapping counts and matrices preserves `PaperLib.Matrix.wordTraceAvg`. -/
theorem wordTraceAvg_swap (n m : ℕ) (A B : Matrix d d 𝕜) :
    wordTraceAvg n m A B = wordTraceAvg m n B A := by
  rw [← trace_wordAvg, wordAvg_swap, trace_wordAvg]

/-- `PaperLib.Matrix.wordTraceAvg` is invariant under simultaneous similarity conjugation by any
invertible matrix `U : (Matrix d d 𝕜)ˣ`. -/
theorem wordTraceAvg_conj_units (n m : ℕ) (U : (Matrix d d 𝕜)ˣ) (A B : Matrix d d 𝕜) :
    wordTraceAvg n m (U.val * A * U.inv) (U.val * B * U.inv) = wordTraceAvg n m A B := by
  rw [wordTraceAvg_eq_inv_choose_mul_trace_wordSum, wordTraceAvg_eq_inv_choose_mul_trace_wordSum,
    wordSum_conj_units, trace_mul_comm, ← mul_assoc, U.inv_val, one_mul]

/-- `PaperLib.Matrix.wordTraceAvg` is invariant under simultaneous unitary conjugation
`X ↦ U * X * star U`. -/
theorem wordTraceAvg_unitary_conj [StarRing 𝕜] (n m : ℕ) (U : unitaryGroup d 𝕜)
    (A B : Matrix d d 𝕜) :
    wordTraceAvg n m ((U : Matrix d d 𝕜) * A * star (U : Matrix d d 𝕜))
      ((U : Matrix d d 𝕜) * B * star (U : Matrix d d 𝕜)) = wordTraceAvg n m A B :=
  wordTraceAvg_conj_units n m (Unitary.toUnits U) A B

/-- `PaperLib.Matrix.wordTraceAvg` is invariant under simultaneous adjoint unitary conjugation
`X ↦ star U * X * U`. -/
theorem wordTraceAvg_star_unitary_conj [StarRing 𝕜] (n m : ℕ) (U : unitaryGroup d 𝕜)
    (A B : Matrix d d 𝕜) :
    wordTraceAvg n m (star (U : Matrix d d 𝕜) * A * (U : Matrix d d 𝕜))
      (star (U : Matrix d d 𝕜) * B * (U : Matrix d d 𝕜)) = wordTraceAvg n m A B := by
  simpa using wordTraceAvg_unitary_conj n m (star U) A B

end Field

section CharZeroField

variable {d 𝕜 : Type*} [Fintype d] [DecidableEq d] [Field 𝕜] [CharZero 𝕜]

/-- Clearing the binomial denominator in `PaperLib.Matrix.wordTraceAvg` over a characteristic-zero
field. -/
theorem choose_mul_wordTraceAvg (n m : ℕ) (A B : Matrix d d 𝕜) :
    ((n + m).choose n : 𝕜) * wordTraceAvg n m A B = (wordSum n m A B).trace := by
  have hne : ((n + m).choose n : 𝕜) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right n m)).ne'
  rw [wordTraceAvg_eq_inv_choose_mul_trace_wordSum, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- When `m = 1` over a characteristic-zero field, `wordTraceAvg n 1 A B` equals
`(A ^ n * B).trace`. -/
@[simp, grind =]
theorem wordTraceAvg_one_right (n : ℕ) (A B : Matrix d d 𝕜) :
    wordTraceAvg n 1 A B = (A ^ n * B).trace := by
  have hchoose : (n + 1).choose n = n + 1 := by simp
  have hne : ((n + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [wordTraceAvg_eq_inv_choose_mul_trace_wordSum, trace_wordSum_one_right, hchoose, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- When `n = 1` over a characteristic-zero field, `wordTraceAvg 1 m A B` equals
`(A * B ^ m).trace`. -/
@[simp, grind =]
theorem wordTraceAvg_one_left (m : ℕ) (A B : Matrix d d 𝕜) :
    wordTraceAvg 1 m A B = (A * B ^ m).trace := by
  rw [wordTraceAvg_swap, wordTraceAvg_one_right, trace_mul_comm]

end CharZeroField

end PaperLib.Matrix

namespace PaperLib.Commute

open _root_.Matrix PaperLib.Matrix

/-- For commuting matrices `A` and `B`, `wordSum n m A B` collapses to `(n + m).choose n` copies of
`A ^ n * B ^ m`. -/
theorem wordSum_eq {d R : Type*} [Fintype d] [DecidableEq d] [Semiring R]
    {A B : Matrix d d R} (h : _root_.Commute A B) (n m : ℕ) :
    wordSum n m A B = (n + m).choose n • (A ^ n * B ^ m) := by
  rw [wordSum_def, Finset.sum_congr rfl fun w hw ↦ ?_, Finset.sum_const,
    PaperLib.List.card_wordsOfCount]
  obtain ⟨hn, hm⟩ := PaperLib.List.mem_wordsOfCount.mp hw
  rw [PaperLib.Commute.evalWord_eq h, hn, hm]

/-- For commuting matrices over a characteristic-zero field, `wordAvg n m A B` collapses to
`A ^ n * B ^ m`. -/
theorem wordAvg_eq {d 𝕜 : Type*} [Fintype d] [DecidableEq d] [Field 𝕜] [CharZero 𝕜]
    {A B : Matrix d d 𝕜} (h : _root_.Commute A B) (n m : ℕ) :
    wordAvg n m A B = A ^ n * B ^ m := by
  have hne : ((n + m).choose n : 𝕜) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right n m)).ne'
  rw [wordAvg_def, wordSum_eq h, ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul, inv_mul_cancel₀ hne,
    one_smul]

/-- For commuting matrices over a characteristic-zero field, `wordTraceAvg n m A B` coincides with
`(A ^ n * B ^ m).trace`. -/
theorem wordTraceAvg_eq {d 𝕜 : Type*} [Fintype d] [DecidableEq d] [Field 𝕜] [CharZero 𝕜]
    {A B : Matrix d d 𝕜} (h : _root_.Commute A B) (n m : ℕ) :
    wordTraceAvg n m A B = (A ^ n * B ^ m).trace := by
  rw [← trace_wordAvg, wordAvg_eq h]

end PaperLib.Commute

/-! ### 4. Hermitian reality, order bridges, and positive semidefinite traces over `RCLike` -/

namespace PaperLib.Matrix

open _root_.Matrix

section RCLikePosSemidef

open scoped ComplexOrder

variable {d 𝕜 : Type*} [Fintype d] [RCLike 𝕜]

private lemma isHermitian_coe_re_trace {H : Matrix d d 𝕜} (hH : H.IsHermitian) :
    ((RCLike.re H.trace : ℝ) : 𝕜) = H.trace := by
  rw [← RCLike.conj_eq_iff_re, ← RCLike.star_def, ← trace_conjTranspose, hH.eq]

private lemma isHermitian_im_trace_eq_zero {H : Matrix d d 𝕜} (hH : H.IsHermitian) :
    RCLike.im H.trace = 0 := by
  rw [← RCLike.conj_eq_iff_im, ← RCLike.star_def, ← trace_conjTranspose, hH.eq]

/-- The trace of the product of two positive semidefinite matrices over `𝕜` is nonnegative in
`ComplexOrder`. -/
theorem PosSemidef.trace_mul_nonneg_of_posSemidef {A B : Matrix d d 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  classical
  open scoped MatrixOrder in
  let RA := CFC.sqrt A
  let RB := CFC.sqrt B
  have hRA : RA.IsHermitian := (_root_.Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian
  have hRB : RB.IsHermitian := (_root_.Matrix.LE.le.posSemidef (CFC.sqrt_nonneg B)).isHermitian
  have htr : ((RA * RB)ᴴ * (RA * RB)).trace = (A * B).trace := calc
    ((RA * RB)ᴴ * (RA * RB)).trace
      = (RB * ((RA * RA) * RB)).trace := by
          rw [conjTranspose_mul, hRB.eq, hRA.eq]
          simp only [_root_.Matrix.mul_assoc]
    _ = (RB * (A * RB)).trace := by rw [CFC.sqrt_mul_sqrt_self A hA.nonneg]
    _ = (A * (RB * RB)).trace := by rw [trace_mul_comm, _root_.Matrix.mul_assoc]
    _ = (A * B).trace := by rw [CFC.sqrt_mul_sqrt_self B hB.nonneg]
  rw [← htr]
  exact (posSemidef_conjTranspose_mul_self (RA * RB)).trace_nonneg

/-- The real part of the trace of the product of two positive semidefinite matrices is
nonnegative. -/
theorem PosSemidef.re_trace_mul_nonneg_of_posSemidef {A B : Matrix d d 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ RCLike.re (A * B).trace :=
  (RCLike.nonneg_iff.mp (PosSemidef.trace_mul_nonneg_of_posSemidef hA hB)).1

end RCLikePosSemidef

section RCLike

open scoped ComplexOrder

variable {d 𝕜 : Type*} [Fintype d] [DecidableEq d] [RCLike 𝕜]

/-- Scalar extension from `ℝ` to an `RCLike` field `𝕜` commutes with
`PaperLib.Matrix.wordTraceAvg`. -/
theorem wordTraceAvg_map_ofReal (n m : ℕ) (A B : Matrix d d ℝ) :
    wordTraceAvg n m (A.map (algebraMap ℝ 𝕜)) (B.map (algebraMap ℝ 𝕜)) =
      algebraMap ℝ 𝕜 (wordTraceAvg n m A B) := by
  have hmap_trace (M : Matrix d d ℝ) : (M.map (algebraMap ℝ 𝕜)).trace = algebraMap ℝ 𝕜 M.trace := by
    simp [trace]
  rw [wordTraceAvg_eq_inv_choose_mul_trace_wordSum, wordTraceAvg_eq_inv_choose_mul_trace_wordSum,
    ← map_wordSum, hmap_trace, map_mul, map_inv₀, map_natCast]

/-- If `A` and `B` are Hermitian, then their normalized word average `wordAvg n m A B` is
Hermitian. -/
theorem IsHermitian.isHermitian_wordAvg {A B : Matrix d d 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (n m : ℕ) :
    (wordAvg n m A B).IsHermitian := by
  rw [wordAvg_def]
  exact (IsHermitian.wordSum hA hB n m).smul (by simp [IsSelfAdjoint])

/-- For Hermitian `A` and `B`, `wordTraceAvg n m A B` has zero imaginary part. -/
theorem IsHermitian.im_wordTraceAvg_eq_zero {A B : Matrix d d 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (n m : ℕ) :
    RCLike.im (wordTraceAvg n m A B) = 0 := by
  rw [← trace_wordAvg]
  exact isHermitian_im_trace_eq_zero (IsHermitian.isHermitian_wordAvg hA hB n m)

/-- For Hermitian `A` and `B`, `wordTraceAvg n m A B` equals the cast of its real part. -/
theorem IsHermitian.coe_re_wordTraceAvg {A B : Matrix d d 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (n m : ℕ) :
    ((RCLike.re (wordTraceAvg n m A B) : ℝ) : 𝕜) = wordTraceAvg n m A B := by
  rw [← trace_wordAvg]
  exact isHermitian_coe_re_trace (IsHermitian.isHermitian_wordAvg hA hB n m)

private lemma conj_trace_pow_mul_pow {A B : Matrix d d 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (n m : ℕ) :
    (starRingEnd 𝕜) (A ^ n * B ^ m).trace = (A ^ n * B ^ m).trace := by
  rw [← RCLike.star_def, ← trace_conjTranspose, conjTranspose_mul, (hB.pow m).eq, (hA.pow n).eq,
    trace_mul_comm]

/-- For Hermitian `A` and `B`, `(A ^ n * B ^ m).trace` has zero imaginary part. -/
theorem IsHermitian.im_trace_pow_mul_pow_eq_zero {A B : Matrix d d 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (n m : ℕ) :
    RCLike.im (A ^ n * B ^ m).trace = 0 :=
  RCLike.conj_eq_iff_im.mp (conj_trace_pow_mul_pow hA hB n m)

/-- For Hermitian `A` and `B`, `(A ^ n * B ^ m).trace` equals the cast of its real part. -/
theorem IsHermitian.coe_re_trace_pow_mul_pow {A B : Matrix d d 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (n m : ℕ) :
    ((RCLike.re (A ^ n * B ^ m).trace : ℝ) : 𝕜) = (A ^ n * B ^ m).trace :=
  RCLike.conj_eq_iff_re.mp (conj_trace_pow_mul_pow hA hB n m)

private lemma le_iff_re_le_of_im_eq_zero {z w : 𝕜}
    (hz : RCLike.im z = 0) (hw : RCLike.im w = 0) :
    z ≤ w ↔ RCLike.re z ≤ RCLike.re w := by
  rw [RCLike.le_iff_re_im, hz, hw]
  simp

/-- Order bridge between `ComplexOrder` on `𝕜` and `ℝ` for two word-trace averages of Hermitian
matrices `A` and `B`. -/
theorem IsHermitian.wordTraceAvg_le_wordTraceAvg_iff_re {A B : Matrix d d 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {n₁ m₁ n₂ m₂ : ℕ} :
    wordTraceAvg n₁ m₁ A B ≤ wordTraceAvg n₂ m₂ A B ↔
      RCLike.re (wordTraceAvg n₁ m₁ A B) ≤ RCLike.re (wordTraceAvg n₂ m₂ A B) :=
  le_iff_re_le_of_im_eq_zero (IsHermitian.im_wordTraceAvg_eq_zero hA hB n₁ m₁)
    (IsHermitian.im_wordTraceAvg_eq_zero hA hB n₂ m₂)

/-- Order bridge between `ComplexOrder` on `𝕜` and `ℝ` for upper-bounding `wordTraceAvg` by a
power-product trace `(A ^ n₂ * B ^ m₂).trace` of Hermitian matrices. -/
theorem IsHermitian.wordTraceAvg_le_trace_pow_mul_pow_iff_re {A B : Matrix d d 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {n₁ m₁ n₂ m₂ : ℕ} :
    wordTraceAvg n₁ m₁ A B ≤ (A ^ n₂ * B ^ m₂).trace ↔
      RCLike.re (wordTraceAvg n₁ m₁ A B) ≤ RCLike.re (A ^ n₂ * B ^ m₂).trace :=
  le_iff_re_le_of_im_eq_zero (IsHermitian.im_wordTraceAvg_eq_zero hA hB n₁ m₁)
    (IsHermitian.im_trace_pow_mul_pow_eq_zero hA hB n₂ m₂)

/-- Order bridge between `ComplexOrder` on `𝕜` and `ℝ` for lower-bounding `wordTraceAvg` by a
power-product trace `(A ^ n₁ * B ^ m₁).trace` of Hermitian matrices. -/
theorem IsHermitian.trace_pow_mul_pow_le_wordTraceAvg_iff_re {A B : Matrix d d 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {n₁ m₁ n₂ m₂ : ℕ} :
    (A ^ n₁ * B ^ m₁).trace ≤ wordTraceAvg n₂ m₂ A B ↔
      RCLike.re (A ^ n₁ * B ^ m₁).trace ≤ RCLike.re (wordTraceAvg n₂ m₂ A B) :=
  le_iff_re_le_of_im_eq_zero (IsHermitian.im_trace_pow_mul_pow_eq_zero hA hB n₁ m₁)
    (IsHermitian.im_wordTraceAvg_eq_zero hA hB n₂ m₂)

/-- For positive semidefinite `A` and `B`, `(A ^ n * B ^ m).trace` is nonnegative in
`ComplexOrder`. -/
theorem PosSemidef.trace_pow_mul_pow_nonneg {A B : Matrix d d 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (n m : ℕ) :
    0 ≤ (A ^ n * B ^ m).trace :=
  PosSemidef.trace_mul_nonneg_of_posSemidef (hA.pow n) (hB.pow m)

/-- For positive semidefinite `A` and `B`, the real part of `(A ^ n * B ^ m).trace` is
nonnegative. -/
theorem PosSemidef.re_trace_pow_mul_pow_nonneg {A B : Matrix d d 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (n m : ℕ) :
    0 ≤ RCLike.re (A ^ n * B ^ m).trace :=
  PosSemidef.re_trace_mul_nonneg_of_posSemidef (hA.pow n) (hB.pow m)

end RCLike

/-! ### 5. Concrete `Fin 2` non-vacuity witness -/

section FinTwoWitness

open scoped ComplexOrder

/-- Rank-one positive semidefinite `2 × 2` matrix `e₀ e₀⋆` used in the strict word-trace
inequality witness. -/
def finTwoWordTraceA (𝕜 : Type*) [RCLike 𝕜] : Matrix (Fin 2) (Fin 2) 𝕜 :=
  _root_.Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

/-- Rank-one positive semidefinite `2 × 2` all-ones matrix `(e₀ + e₁)(e₀ + e₁)⋆` used in the
strict word-trace inequality witness. -/
def finTwoWordTraceB (𝕜 : Type*) [RCLike 𝕜] : Matrix (Fin 2) (Fin 2) 𝕜 :=
  _root_.Matrix.of fun _ _ ↦ 1

variable {𝕜 : Type*} [RCLike 𝕜]

/-- `PaperLib.Matrix.finTwoWordTraceA` is positive semidefinite. -/
theorem posSemidef_finTwoWordTraceA : (finTwoWordTraceA 𝕜).PosSemidef := by
  have heq : finTwoWordTraceA 𝕜 = vecMulVec ![1, 0] (star ![1, 0]) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [finTwoWordTraceA, vecMulVec_apply]
  rw [heq]
  exact posSemidef_vecMulVec_self_star _

/-- `PaperLib.Matrix.finTwoWordTraceB` is positive semidefinite. -/
theorem posSemidef_finTwoWordTraceB : (finTwoWordTraceB 𝕜).PosSemidef := by
  have heq : finTwoWordTraceB 𝕜 = vecMulVec ![1, 1] (star ![1, 1]) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [finTwoWordTraceB, vecMulVec_apply]
  rw [heq]
  exact posSemidef_vecMulVec_self_star _

/-- `PaperLib.Matrix.finTwoWordTraceA` and `PaperLib.Matrix.finTwoWordTraceB` do not commute. -/
theorem not_commute_finTwoWordTrace :
    ¬ _root_.Commute (finTwoWordTraceA 𝕜) (finTwoWordTraceB 𝕜) := by
  intro h
  have h01 := congr_fun (congr_fun h.eq 0) 1
  simp [finTwoWordTraceA, finTwoWordTraceB, _root_.Matrix.mul_apply] at h01

/-- Exact evaluation `wordTraceAvg 2 2 (finTwoWordTraceA 𝕜) (finTwoWordTraceB 𝕜) = 5 / 3`. -/
theorem wordTraceAvg_two_two_finTwoWordTrace :
    wordTraceAvg 2 2 (finTwoWordTraceA 𝕜) (finTwoWordTraceB 𝕜) = 5 / 3 := by
  rw [wordTraceAvg_eq_inv_choose_mul_trace_wordSum]
  have hchoose : (2 + 2).choose 2 = 6 := by decide
  rw [hchoose, Nat.cast_ofNat]
  simp only [wordSum_succ_succ, wordSum_succ_zero, wordSum_zero_succ, pow_succ, pow_zero, one_mul]
  simp only [finTwoWordTraceA, finTwoWordTraceB, trace, diag_apply, _root_.Matrix.add_apply,
    _root_.Matrix.mul_apply, _root_.Matrix.of_apply, Fin.sum_univ_two, Fin.isValue]
  norm_num

/-- Exact evaluation `((finTwoWordTraceA 𝕜) ^ 2 * (finTwoWordTraceB 𝕜) ^ 2).trace = 2`. -/
theorem trace_sq_mul_sq_finTwoWordTrace :
    ((finTwoWordTraceA 𝕜) ^ 2 * (finTwoWordTraceB 𝕜) ^ 2).trace = 2 := by
  simp only [pow_two, finTwoWordTraceA, finTwoWordTraceB, trace, diag_apply,
    _root_.Matrix.mul_apply, _root_.Matrix.of_apply, Fin.sum_univ_two, Fin.isValue]
  norm_num

/-- Strict inequality `wordTraceAvg 2 2 A B < (A ^ 2 * B ^ 2).trace` for the `2 × 2` positive
semidefinite noncommuting pair `(finTwoWordTraceA 𝕜, finTwoWordTraceB 𝕜)`. -/
theorem wordTraceAvg_lt_trace_sq_mul_sq_finTwoWordTrace :
    wordTraceAvg 2 2 (finTwoWordTraceA 𝕜) (finTwoWordTraceB 𝕜) <
      ((finTwoWordTraceA 𝕜) ^ 2 * (finTwoWordTraceB 𝕜) ^ 2).trace := by
  rw [wordTraceAvg_two_two_finTwoWordTrace, trace_sq_mul_sq_finTwoWordTrace]
  have hlt : ((5 / 3 : ℝ) : 𝕜) < ((2 : ℝ) : 𝕜) := RCLike.ofReal_lt_ofReal.mpr (by norm_num)
  push_cast at hlt
  exact hlt

/-- Non-vacuity witness: there exist two noncommuting `2 × 2` positive semidefinite matrices over
`𝕜` whose `(2, 2)` word-trace average is strictly smaller than `(A ^ 2 * B ^ 2).trace`. -/
theorem exists_fin_two_posSemidef_wordTraceAvg_lt :
    ∃ A B : Matrix (Fin 2) (Fin 2) 𝕜,
      A.PosSemidef ∧ B.PosSemidef ∧ ¬ _root_.Commute A B ∧
        wordTraceAvg 2 2 A B < (A ^ 2 * B ^ 2).trace :=
  ⟨finTwoWordTraceA 𝕜, finTwoWordTraceB 𝕜, posSemidef_finTwoWordTraceA,
    posSemidef_finTwoWordTraceB, not_commute_finTwoWordTrace,
    wordTraceAvg_lt_trace_sq_mul_sq_finTwoWordTrace⟩

end FinTwoWitness

end PaperLib.Matrix
