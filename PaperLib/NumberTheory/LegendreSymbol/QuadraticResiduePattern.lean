/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.List.Intervals
public import Mathlib.NumberTheory.LegendreSymbol.Basic

import PaperLib.NumberTheory.ExponentialSum.PerelmuterSum

/-!
# Conrad's Quadratic Residue Pattern Equidistribution Bound

This module develops finite binary pattern counting on boolean lists (`PaperLib.Nat.listWordCount`),
the Legendre-symbol quadratic residue binary word `b^{(q)}` modulo a prime `q`
(`PaperLib.ZMod.quadResSeq`), and a self-contained proof, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), of Conrad's quadratic residue pattern equidistribution bound via
the Weil character sum inequality (`ZMod.norm_sum_mulChar_prod_add_le` from
`PaperLib.NumberTheory.ExponentialSum.PerelmuterSum`).

For an odd prime `q` and any binary word `w` of length `n` satisfying `1 ≤ n ≤ q`, decomposing the
character-product indicator `PaperLib.ZMod.quadResIndicator` over the `q - n` interior shifts and
`n` boundary residue classes modulo `q`, expanding over subsets `S ⊆ Fin n`, bounding `|S| ≥ 2`
terms by `(|S| - 1) * √q`, and summing with the binomial identity
`∑ m ∈ Finset.Icc 2 n, n.choose m * (m - 1) = (n - 2) * 2 ^ (n - 1) + 1` yields the sharp bound
`|L(w, b^{(q)}) - q * 2 ^ (-n)| ≤ ((n - 2) / 2 + 2 ^ (-n)) * √q + n / 2`, which in particular
gives:
- `|L(w, b^{(q)}) - q * 2 ^ (-n)| ≤ (n - 1) * √q + n / 2` for `1 ≤ n ≤ q`,
- `|L(w, b^{(q)}) - q * 2 ^ (-n)| < (n - 1) * √q + n / 2` strictly for `2 ≤ n ≤ q`, and
- exact equality `|L(w, b^{(q)}) - q * 2 ^ (-1)| = 1 / 2 = (1 - 1) * √q + 1 / 2` when `n = 1`.

## Main declarations

- `PaperLib.Nat.listWordCount`, `PaperLib.Nat.listWordCount_def`,
  `PaperLib.Nat.listWordCount_nil_left`, `PaperLib.Nat.listWordCount_cons_nil`,
  `PaperLib.Nat.listWordCount_self`, `PaperLib.Nat.listWordCount_singleton`,
  `PaperLib.Nat.listWordCount_le`, `PaperLib.Nat.listWordCount_eq_zero_of_lt`,
  `PaperLib.Nat.listWordCount_eq_card_filter_take_drop`,
  `PaperLib.Nat.one_le_listWordCount_iff_isInfix`:
  contiguous pattern occurrence counter on `List Bool` and its API.
- `PaperLib.Nat.sum_Icc_two_choose_mul_sub_one`: weighted tail binomial identity
  `∑ m ∈ Finset.Icc 2 n, n.choose m * (m - 1) = (n - 2) * 2 ^ (n - 1) + 1` for `2 ≤ n`.
- `PaperLib.ZMod.quadResSeq`, `PaperLib.ZMod.quadResSeq_def`, `PaperLib.ZMod.quadResSeq_length`,
  `PaperLib.ZMod.quadResSeq_length_add_one`, `PaperLib.ZMod.quadResSeq_getElem`,
  `PaperLib.ZMod.quadResSeq_getElem?`:
  quadratic residue binary word `b^{(q)}` of length `q - 1` modulo a prime `q`.
- `PaperLib.ZMod.quadResIndicator`, `PaperLib.ZMod.quadResIndicator_def`,
  `PaperLib.ZMod.quadResIndicator_nonneg`, `PaperLib.ZMod.quadResIndicator_le_one`,
  `PaperLib.ZMod.quadResIndicator_le_half_of_boundary`,
  `PaperLib.ZMod.sum_quadResIndicator_interior`, `PaperLib.ZMod.sum_quadResIndicator_eq_expand`,
  `PaperLib.ZMod.abs_sum_quadraticChar_prod_add_le`:
  pattern-indicator function on `ZMod q`, boundary separation, and subset expansion bounded via
  `ZMod.norm_sum_mulChar_prod_add_le`.
- `PaperLib.ZMod.abs_listWordCount_quadResSeq_sub_le_binom`,
  `PaperLib.ZMod.abs_listWordCount_quadResSeq_sub_le`,
  `PaperLib.ZMod.abs_listWordCount_quadResSeq_sub_lt`,
  `PaperLib.ZMod.listWordCount_quadResSeq_eq_of_length_one`,
  `PaperLib.ZMod.listWordCount_quadResSeq_length_one`,
  `PaperLib.ZMod.pos_listWordCount_quadResSeq_of_lt`: Conrad's equidistribution bounds, exact
  length-one equality, and positive pattern-occurrence criterion.
- `PaperLib.ZMod.quadResSeq_nineteen`, `PaperLib.ZMod.counterexample_even_prime_two`,
  `PaperLib.ZMod.counterexample_empty_word_mod_three`:
  `q = 19` evaluation and hypothesis-necessity counterexamples (`q ≠ 2` and `1 ≤ w.length`).

## References

- R. Peralta, *On the Distribution of Quadratic Residues and Nonresidues Modulo a Prime Number*,
  *Math. Comp.* **58** (1992), no. 197, 433–440, `doi:10.1090/s0025-5718-1992-1106978-9`.
- H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*,
  Cambridge Studies in Advanced Mathematics **97**, Cambridge University Press, 2006,
  `doi:10.1017/cbo9780511618314`.
- H. Davenport, *Multiplicative Number Theory*, 2nd ed., Graduate Texts in Mathematics **74**,
  Springer, 1980, `doi:10.1007/978-1-4757-5927-3`.
- K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed., Graduate
  Texts in Mathematics **84**, Springer, 1990, `doi:10.1007/978-1-4757-2103-4`.

## Tags

Legendre symbol, quadratic residue, binary pattern, equidistribution, Weil bound
-/

public section

open scoped BigOperators

namespace PaperLib.Nat

/-! ### 1. Pattern occurrence count on boolean lists and weighted tail binomial sum -/

/-- The number of contiguous occurrences of a binary word `w` in `b`, counted by starting
indices `i < b.length + 1 - w.length` such that `b[i + j.1]? = some w[j.1]` for all
`j : Fin w.length`. -/
def listWordCount (w b : List Bool) : ℕ :=
  ((Finset.range (b.length + 1 - w.length)).filter
    (fun i ↦ ∀ j : Fin w.length, b[i + j.1]? = some (w[j.1]))).card

/-- Definitional unfolding of `PaperLib.Nat.listWordCount`. -/
theorem listWordCount_def (w b : List Bool) :
    listWordCount w b =
      ((Finset.range (b.length + 1 - w.length)).filter
        (fun i ↦ ∀ j : Fin w.length, b[i + j.1]? = some (w[j.1]))).card := by
  rfl

/-- The empty word `[]` occurs at every position `0, …, b.length`, giving count `b.length + 1`. -/
@[simp, grind =]
theorem listWordCount_nil_left (b : List Bool) : listWordCount [] b = b.length + 1 := by
  rw [listWordCount_def]
  simp

/-- A nonempty word never occurs inside the empty list `[]`. -/
@[simp, grind =]
theorem listWordCount_cons_nil (a : Bool) (w : List Bool) :
    listWordCount (a :: w) [] = 0 := by
  rw [listWordCount_def]
  simp

/-- Every list `w` occurs in itself exactly once (at starting index `0`). -/
@[simp, grind =]
theorem listWordCount_self (w : List Bool) : listWordCount w w = 1 := by
  rw [listWordCount_def]
  have hlen : w.length + 1 - w.length = 1 := by omega
  have hfilt :
      (Finset.range 1).filter (fun i ↦ ∀ j : Fin w.length, w[i + j.1]? = some (w[j.1])) =
        {0} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    exact ⟨fun ⟨hi, _⟩ ↦ by omega, fun hi ↦ ⟨by omega, fun j ↦ by simp [hi]⟩⟩
  rw [hlen, hfilt, Finset.card_singleton]

/-- A length-one word `[a]` occurs in `b` exactly `b.count a` times. -/
@[simp, grind =]
theorem listWordCount_singleton (a : Bool) (b : List Bool) :
    listWordCount [a] b = b.count a := by
  rw [listWordCount_def]
  induction b with
  | nil => simp
  | cons x xs ih =>
    have hlen : (x :: xs).length + 1 - ([a] : List Bool).length = xs.length + 1 := by simp
    rw [hlen, Finset.card_filter, Finset.sum_range_succ']
    have h0 :
        (if ∀ j : Fin ([a] : List Bool).length,
            (x :: xs)[0 + j.1]? = some ([a][j.1]) then 1 else 0) =
          if x = a then 1 else 0 := by
      have hiff :
          (∀ j : Fin ([a] : List Bool).length,
            (x :: xs)[0 + j.1]? = some ([a][j.1])) ↔ x = a := by
        refine ⟨fun h ↦ ?_, fun h j ↦ ?_⟩
        · simpa using h ⟨0, Nat.zero_lt_succ 0⟩
        · simp [h]
      rw [if_congr hiff rfl rfl]
    have hsucc :
        ∑ i ∈ Finset.range xs.length,
          (if ∀ j : Fin ([a] : List Bool).length,
              (x :: xs)[i + 1 + j.1]? = some ([a][j.1]) then 1 else 0) =
          ((Finset.range (xs.length + 1 - ([a] : List Bool).length)).filter
            (fun i ↦ ∀ j : Fin ([a] : List Bool).length,
              xs[i + j.1]? = some ([a][j.1]))).card := by
      rw [Finset.card_filter]
      have hxs : xs.length + 1 - ([a] : List Bool).length = xs.length := by simp
      rw [hxs]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hiff :
          (∀ j : Fin ([a] : List Bool).length, (x :: xs)[i + 1 + j.1]? = some ([a][j.1])) ↔
            ∀ j : Fin ([a] : List Bool).length, xs[i + j.1]? = some ([a][j.1]) := by
        refine ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
        · have hj : j.1 = 0 := Nat.lt_one_iff.mp j.isLt
          simpa [hj, Nat.add_assoc] using h j
        · have hj : j.1 = 0 := Nat.lt_one_iff.mp j.isLt
          simpa [hj, Nat.add_assoc] using h j
      simp_rw [hiff]
    rw [h0, hsucc, ih, List.count_cons]
    cases x <;> cases a <;> simp

/-- Upper bound `listWordCount w b ≤ b.length + 1 - w.length`. -/
theorem listWordCount_le (w b : List Bool) :
    listWordCount w b ≤ b.length + 1 - w.length := by
  rw [listWordCount_def]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

/-- If `w` is strictly longer than `b`, then `listWordCount w b = 0`. -/
theorem listWordCount_eq_zero_of_lt {w b : List Bool} (h : b.length < w.length) :
    listWordCount w b = 0 := by
  rw [listWordCount_def, Nat.sub_eq_zero_of_le (by omega)]
  simp

/-- Slice characterization of `Nat.listWordCount` via `(b.drop i).take w.length = w`. -/
theorem listWordCount_eq_card_filter_take_drop (w b : List Bool) :
    listWordCount w b =
      ((Finset.range (b.length + 1 - w.length)).filter
        (fun i ↦ (b.drop i).take w.length = w)).card := by
  rw [listWordCount_def]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
  intro hi
  constructor
  · intro h
    by_cases hw0 : w.length = 0
    · rw [List.length_eq_zero_iff.mp hw0]
      simp
    · have hlen : ((b.drop i).take w.length).length = w.length := by
        simp [Nat.min_eq_left (by omega : w.length ≤ b.length - i)]
      refine List.ext_getElem hlen fun j _ hj₂ ↦ ?_
      have hget := h ⟨j, hj₂⟩
      have hij : i + j < b.length := by omega
      simp only [List.getElem?_eq_getElem hij, Option.some.injEq] at hget
      simpa [List.getElem_take, List.getElem_drop] using hget
  · intro h j
    have hij : i + j.1 < b.length := by omega
    have htake : ((b.drop i).take w.length)[j.1]? = b[i + j.1]? := by
      rw [List.getElem?_take_of_lt j.isLt, List.getElem?_drop]
    have hwget : w[j.1]? = some w[j.1] := List.getElem?_eq_getElem j.isLt
    rw [← htake, h, hwget]

/-- A pattern `w` occurs at least once in `b` if and only if `w` is a contiguous infix of `b`. -/
theorem one_le_listWordCount_iff_isInfix {w b : List Bool} :
    1 ≤ listWordCount w b ↔ w <:+: b := by
  cases hw : w with
  | nil =>
    simp [listWordCount_nil_left]
  | cons a t =>
    rw [← hw, listWordCount_eq_card_filter_take_drop, Finset.one_le_card]
    constructor
    · rintro ⟨i, hi⟩
      rw [Finset.mem_filter, Finset.mem_range] at hi
      rw [← hi.2]
      exact (List.take_prefix w.length (b.drop i)).isInfix.trans (List.drop_suffix i b).isInfix
    · rintro ⟨s, r, hsr⟩
      have hlen_w : 1 ≤ w.length := by rw [hw]; simp
      have hlen_b : s.length + w.length + r.length = b.length := by
        have h := congrArg List.length hsr
        simpa [List.length_append, Nat.add_assoc] using h
      refine ⟨s.length, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
      have hdrop : b.drop s.length = w ++ r := by
        rw [← hsr, List.append_assoc, List.drop_left]
      rw [hdrop, List.take_left]

/-- **Weighted tail binomial identity**: for every natural number `n ≥ 2`,
`∑ m ∈ Finset.Icc 2 n, n.choose m * (m - 1) = (n - 2) * 2 ^ (n - 1) + 1`. -/
theorem sum_Icc_two_choose_mul_sub_one {n : ℕ} (hn : 2 ≤ n) :
    ∑ m ∈ Finset.Icc 2 n, n.choose m * (m - 1) = (n - 2) * 2 ^ (n - 1) + 1 := by
  have hint :
      ∑ m ∈ Finset.Icc 2 n, (n.choose m : ℤ) * ((m : ℤ) - 1) =
        ((n : ℤ) - 2) * 2 ^ (n - 1) + 1 := by
    have hfull :
        ∑ m ∈ Finset.range (n + 1), (n.choose m : ℤ) * ((m : ℤ) - 1) =
          ((n : ℤ) - 2) * 2 ^ (n - 1) := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
      have h1 :
          ∑ m ∈ Finset.range (n + 1), (n.choose m : ℤ) * (m : ℤ) = (n : ℤ) * 2 ^ (n - 1) := by
        have hnat := Nat.sum_range_mul_choose n
        have hcast := congrArg (Nat.cast : ℕ → ℤ) hnat
        simpa [mul_comm] using hcast
      have h2 : ∑ m ∈ Finset.range (n + 1), (n.choose m : ℤ) = 2 ^ n := by
        exact_mod_cast Nat.sum_range_choose n
      have hpow : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_add, pow_one, mul_comm]
      rw [h1, h2, hpow]
      ring
    have hsplit :
        Finset.range (n + 1) = insert 0 (insert 1 (Finset.Icc 2 n)) := by
      ext m
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at hfull
    simp only [Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, zero_sub, mul_neg, mul_one,
      Nat.choose_one_right, sub_self, mul_zero, zero_add] at hfull
    linarith
  have hcast :
      ((∑ m ∈ Finset.Icc 2 n, n.choose m * (m - 1) : ℕ) : ℤ) =
        ∑ m ∈ Finset.Icc 2 n, (n.choose m : ℤ) * ((m : ℤ) - 1) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
    rw [Nat.cast_mul, Nat.cast_sub hm1, Nat.cast_one]
  refine Int.ofNat.inj ?_
  change ((∑ m ∈ Finset.Icc 2 n, n.choose m * (m - 1) : ℕ) : ℤ) =
    (((n - 2) * 2 ^ (n - 1) + 1 : ℕ) : ℤ)
  rw [hcast, hint, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_pow]
  norm_num

end PaperLib.Nat

namespace PaperLib.ZMod

/-! ### 2. The quadratic residue binary word and character-indicator decomposition -/

/-- The binary word `b^{(q)}` of length `q - 1` associated to a prime `q`, whose entry at
`k ∈ {1, …, q - 1}` is `true` if `legendreSym q k = 1` and `false` otherwise. -/
def quadResSeq (q : ℕ) [Fact q.Prime] : List Bool :=
  (List.Ico 1 q).map (fun k : ℕ ↦ decide (legendreSym q (k : ℤ) = 1))

/-- Definitional unfolding of `PaperLib.ZMod.quadResSeq`. -/
theorem quadResSeq_def (q : ℕ) [Fact q.Prime] :
    quadResSeq q = (List.Ico 1 q).map (fun k : ℕ ↦ decide (legendreSym q (k : ℤ) = 1)) := by
  rfl

/-- Length of `PaperLib.ZMod.quadResSeq q`: for every prime `q` (in particular `1 ≤ q`),
`(quadResSeq q).length = q - 1`. -/
@[simp, grind =]
theorem quadResSeq_length (q : ℕ) [Fact q.Prime] : (quadResSeq q).length = q - 1 := by
  simp [quadResSeq_def]

/-- For every prime `q`, `(quadResSeq q).length + 1 = q`. -/
theorem quadResSeq_length_add_one (q : ℕ) [Fact q.Prime] : (quadResSeq q).length + 1 = q := by
  have hq : 1 ≤ q := (Fact.out : q.Prime).one_lt.le
  simp [hq]

/-- Element formula for `PaperLib.ZMod.quadResSeq q` at index `i < (quadResSeq q).length`. -/
@[simp, grind =]
theorem quadResSeq_getElem (q : ℕ) [Fact q.Prime] {i : ℕ}
    (hi : i < (quadResSeq q).length) :
    (quadResSeq q)[i] = decide (legendreSym q ((i : ℤ) + 1) = 1) := by
  have hi' : i < q - 1 := by simpa using hi
  simp only [quadResSeq_def, List.getElem_map]
  have hIco : (List.Ico 1 q)[i]'(by simpa [List.Ico.length] using hi') = i + 1 := by
    simp [List.Ico, Nat.add_comm]
  rw [hIco]
  simp

/-- Safe-indexing formula for `(PaperLib.ZMod.quadResSeq q)[i]?`. -/
theorem quadResSeq_getElem? (q : ℕ) [Fact q.Prime] (i : ℕ) :
    (quadResSeq q)[i]? =
      if i < q - 1 then some (decide (legendreSym q ((i : ℤ) + 1) = 1)) else none := by
  split_ifs with hi
  · have hi' : i < (quadResSeq q).length := by simpa using hi
    rw [List.getElem?_eq_getElem hi', quadResSeq_getElem q hi']
  · exact List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hi)

/-- Real-valued pattern-indicator weight on `ZMod q` associated to a binary word `w`:
`∏ j : Fin w.length, (1 + (if w[j.1] then 1 else -1) * quadraticChar (ZMod q) (x + j.1)) / 2`.
-/
noncomputable def quadResIndicator (q : ℕ) [Fact q.Prime] (w : List Bool) (x : ZMod q) : ℝ :=
  ∏ j : Fin w.length,
    (1 + (if w[j.1] then (1 : ℝ) else -1) *
      (quadraticChar (ZMod q) (x + (j.1 : ZMod q)) : ℝ)) / 2

/-- Definitional unfolding of `PaperLib.ZMod.quadResIndicator`. -/
theorem quadResIndicator_def (q : ℕ) [Fact q.Prime] (w : List Bool) (x : ZMod q) :
    quadResIndicator q w x =
      ∏ j : Fin w.length,
        (1 + (if w[j.1] then (1 : ℝ) else -1) *
          (quadraticChar (ZMod q) (x + (j.1 : ZMod q)) : ℝ)) / 2 := by
  rfl

private lemma quadResIndicator_factor_nonneg (q : ℕ) [Fact q.Prime] (b : Bool) (y : ZMod q) :
    0 ≤ (1 + (if b then (1 : ℝ) else -1) * (quadraticChar (ZMod q) y : ℝ)) / 2 := by
  have hbound : -1 ≤ (quadraticChar (ZMod q) y : ℝ) ∧ (quadraticChar (ZMod q) y : ℝ) ≤ 1 := by
    by_cases hy : y = 0
    · simp [hy]
    · rcases quadraticChar_dichotomy hy with h1 | h1 <;> simp [h1]
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith

private lemma quadResIndicator_factor_le_one (q : ℕ) [Fact q.Prime] (b : Bool) (y : ZMod q) :
    (1 + (if b then (1 : ℝ) else -1) * (quadraticChar (ZMod q) y : ℝ)) / 2 ≤ 1 := by
  have hbound : -1 ≤ (quadraticChar (ZMod q) y : ℝ) ∧ (quadraticChar (ZMod q) y : ℝ) ≤ 1 := by
    by_cases hy : y = 0
    · simp [hy]
    · rcases quadraticChar_dichotomy hy with h1 | h1 <;> simp [h1]
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith

/-- Every pattern-indicator weight `ZMod.quadResIndicator q w x` is nonnegative. -/
theorem quadResIndicator_nonneg (q : ℕ) [Fact q.Prime] (w : List Bool) (x : ZMod q) :
    0 ≤ quadResIndicator q w x := by
  rw [quadResIndicator_def]
  exact Finset.prod_nonneg fun j _ ↦ quadResIndicator_factor_nonneg q w[j.1] _

/-- Every pattern-indicator weight `ZMod.quadResIndicator q w x` is at most `1`. -/
theorem quadResIndicator_le_one (q : ℕ) [Fact q.Prime] (w : List Bool) (x : ZMod q) :
    quadResIndicator q w x ≤ 1 := by
  rw [quadResIndicator_def]
  exact Finset.prod_le_one₀ (fun j _ ↦ quadResIndicator_factor_nonneg q w[j.1] _)
    (fun j _ ↦ quadResIndicator_factor_le_one q w[j.1] _)

/-- At any boundary residue class `x : ZMod q` (meaning `x.val = 0` or `q - w.length < x.val`),
assuming `1 ≤ w.length ≤ q`, at least one factor in `ZMod.quadResIndicator q w x` vanishes its
character argument and hence contributes `1 / 2`, yielding `quadResIndicator q w x ≤ 1 / 2`. -/
theorem quadResIndicator_le_half_of_boundary {q : ℕ} [Fact q.Prime] {w : List Bool}
    (hw1 : 1 ≤ w.length) (hwq : w.length ≤ q) {x : ZMod q}
    (hx : ¬ (1 ≤ x.val ∧ x.val ≤ q - w.length)) :
    quadResIndicator q w x ≤ 1 / 2 := by
  have hxlt : x.val < q := ZMod.val_lt x
  have hex : ∃ j₀ : Fin w.length, x + (j₀.1 : ZMod q) = 0 := by
    rcases Nat.eq_zero_or_pos x.val with hx0 | hxpos
    · refine ⟨⟨0, hw1⟩, ?_⟩
      have hxzero : x = 0 := by rw [← ZMod.natCast_zmod_val x, hx0, Nat.cast_zero]
      simp [hxzero]
    · have hgt : q - w.length < x.val := by omega
      refine ⟨⟨q - x.val, by omega⟩, ?_⟩
      have hadd : (x.val : ZMod q) + ((q - x.val : ℕ) : ZMod q) = 0 := by
        rw [← Nat.cast_add, show x.val + (q - x.val) = q by omega, ZMod.natCast_self]
      simpa [ZMod.natCast_zmod_val] using hadd
  obtain ⟨j₀, hj₀⟩ := hex
  rw [quadResIndicator_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
  have hj₀_val :
      (1 + (if w[j₀.1] then (1 : ℝ) else -1) *
        (quadraticChar (ZMod q) (x + (j₀.1 : ZMod q)) : ℝ)) / 2 = 1 / 2 := by
    rw [hj₀, quadraticChar_zero]
    simp
  have hrest_nonneg :
      0 ≤ ∏ j ∈ Finset.univ.erase j₀,
        (1 + (if w[j.1] then (1 : ℝ) else -1) *
          (quadraticChar (ZMod q) (x + (j.1 : ZMod q)) : ℝ)) / 2 :=
    Finset.prod_nonneg fun j _ ↦ quadResIndicator_factor_nonneg q w[j.1] _
  have hrest_le :
      ∏ j ∈ Finset.univ.erase j₀,
        (1 + (if w[j.1] then (1 : ℝ) else -1) *
          (quadraticChar (ZMod q) (x + (j.1 : ZMod q)) : ℝ)) / 2 ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ ↦ quadResIndicator_factor_nonneg q w[j.1] _)
      (fun j _ ↦ quadResIndicator_factor_le_one q w[j.1] _)
  rw [hj₀_val]
  nlinarith

/-- On the interior residue classes `{x : ZMod q | 1 ≤ x.val ∧ x.val ≤ q - w.length}`,
`ZMod.quadResIndicator q w x` is the exact `{0, 1}`-indicator of an occurrence of `w` in
`ZMod.quadResSeq q` at offset `x.val - 1`, so its sum equals `Nat.listWordCount w (quadResSeq q)`.
-/
theorem sum_quadResIndicator_interior {q : ℕ} [Fact q.Prime] {w : List Bool}
    (hw1 : 1 ≤ w.length) (hwq : w.length ≤ q) :
    ∑ x ∈ Finset.univ.filter (fun x : ZMod q ↦ 1 ≤ x.val ∧ x.val ≤ q - w.length),
        quadResIndicator q w x =
      (Nat.listWordCount w (quadResSeq q) : ℝ) := by
  have hcard_len : (quadResSeq q).length + 1 - w.length = q - w.length := by
    rw [quadResSeq_length_add_one]
  rw [Nat.listWordCount_def, hcard_len, Finset.card_filter, Nat.cast_sum]
  refine (Finset.sum_bij (fun i _ ↦ ((i + 1 : ℕ) : ZMod q)) (fun i hi ↦ ?_)
    (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_) (fun x hx ↦ ?_) (fun i hi ↦ ?_)).symm
  · simp only [Finset.mem_range] at hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hlt : i + 1 < q := by omega
    rw [ZMod.val_natCast_of_lt hlt]
    omega
  · simp only [Finset.mem_range] at hi₁ hi₂
    have hlt₁ : i₁ + 1 < q := by omega
    have hlt₂ : i₂ + 1 < q := by omega
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hv
    omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨x.val - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
    rw [show x.val - 1 + 1 = x.val by omega, ZMod.natCast_zmod_val]
  · simp only [Finset.mem_range] at hi
    rw [quadResIndicator_def]
    have hfactor : ∀ j : Fin w.length,
        (1 + (if w[j.1] then (1 : ℝ) else -1) *
          (quadraticChar (ZMod q) (((i + 1 : ℕ) : ZMod q) + (j.1 : ZMod q)) : ℝ)) / 2 =
          if (quadResSeq q)[i + j.1]? = some (w[j.1]) then 1 else 0 := by
      intro j
      have hij_lt : i + j.1 < q - 1 := by omega
      have hij1_pos : 1 ≤ i + j.1 + 1 := by omega
      have hij1_lt : i + j.1 + 1 < q := by omega
      have hne0 : (((i : ℤ) + (j.1 : ℤ) + 1 : ℤ) : ZMod q) ≠ 0 := by
        intro h0
        have hv : (((i : ℤ) + (j.1 : ℤ) + 1 : ℤ) : ZMod q).val = 0 := by rw [h0, ZMod.val_zero]
        have hcast : (((i : ℤ) + (j.1 : ℤ) + 1 : ℤ) : ZMod q) = ((i + j.1 + 1 : ℕ) : ZMod q) := by
          push_cast; ring
        rw [hcast, ZMod.val_natCast_of_lt hij1_lt] at hv
        omega
      have hqchar :
          quadraticChar (ZMod q) (((i + 1 : ℕ) : ZMod q) + (j.1 : ZMod q)) =
            legendreSym q ((i : ℤ) + (j.1 : ℤ) + 1) := by
        have hcast :
            ((i + 1 : ℕ) : ZMod q) + (j.1 : ZMod q) = (((i : ℤ) + (j.1 : ℤ) + 1 : ℤ) : ZMod q) := by
          push_cast; ring
        rw [hcast]; rfl
      have hget :
          (quadResSeq q)[i + j.1]? =
            some (decide (legendreSym q ((i : ℤ) + (j.1 : ℤ) + 1) = 1)) := by
        simp [hij_lt]
      simp only [hget, Option.some.injEq, hqchar]
      rcases legendreSym.eq_one_or_neg_one q hne0 with hleg | hleg <;>
        cases hwj : w[j.1] <;> simp [hleg]
    by_cases hall : ∀ j : Fin w.length, (quadResSeq q)[i + j.1]? = some (w[j.1])
    · rw [show (if ∀ j : Fin w.length, (quadResSeq q)[i + j.1]? = some (w[j.1]) then 1 else 0) =
          1 from by split_ifs; rfl, Nat.cast_one]
      symm
      exact Finset.prod_eq_one fun j _ ↦ by
        rw [hfactor j]; split_ifs with hj
        · rfl
        · exact absurd (hall j) hj
    · rw [show (if ∀ j : Fin w.length, (quadResSeq q)[i + j.1]? = some (w[j.1]) then 1 else 0) =
          0 from by split_ifs; rfl, Nat.cast_zero]
      push Not at hall; obtain ⟨j₀, hj₀⟩ := hall; symm
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by
        rw [hfactor j₀]; split_ifs with hj
        · exact absurd hj hj₀
        · rfl)

private lemma sum_quadraticChar_add_eq_zero {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) (a : ZMod q) :
    ∑ x : ZMod q, (quadraticChar (ZMod q) (x + a) : ℝ) = 0 := by
  have hchar : ringChar (ZMod q) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have hsum :
      (∑ x : ZMod q, (quadraticChar (ZMod q) (x + a) : ℝ)) =
        ∑ y : ZMod q, (quadraticChar (ZMod q) y : ℝ) :=
    Fintype.sum_equiv (Equiv.addRight a)
      (fun x ↦ (quadraticChar (ZMod q) (x + a) : ℝ))
      (fun y ↦ (quadraticChar (ZMod q) y : ℝ)) (fun _ ↦ rfl)
  rw [hsum, ← Int.cast_sum, quadraticChar_sum_zero hchar, Int.cast_zero]

/-- Expansion of `∑ x : ZMod q, quadResIndicator q w x` over subsets `S : Finset (Fin w.length)`:
when `q ≠ 2`, the `S = ∅` term yields `q * 2 ^ (-w.length)`, all `|S| = 1` terms vanish, and the
remaining terms are `2 ≤ S.card`. -/
theorem sum_quadResIndicator_eq_expand {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) (w : List Bool) :
    ∑ x : ZMod q, quadResIndicator q w x =
      (q : ℝ) * (2 : ℝ) ^ (-(w.length : ℤ)) +
        (2 : ℝ) ^ (-(w.length : ℤ)) *
          ∑ S ∈ (Finset.univ : Finset (Fin w.length)).powerset with 2 ≤ S.card,
            (∏ j ∈ S, if w[j.1] then (1 : ℝ) else -1) *
              ∑ x : ZMod q, (quadraticChar (ZMod q) (∏ j ∈ S, (x + (j.1 : ZMod q))) : ℝ) := by
  set n := w.length
  let ε : Fin n → ℝ := fun j ↦ if w[j.1] then 1 else -1
  have hpow : ((2 : ℝ)⁻¹) ^ n = (2 : ℝ) ^ (-(n : ℤ)) := by rw [inv_pow, zpow_neg, zpow_natCast]
  have hpt : ∀ x : ZMod q,
      quadResIndicator q w x =
        (2 : ℝ) ^ (-(n : ℤ)) * ∑ S : Finset (Fin n),
          (∏ j ∈ S, ε j) * (quadraticChar (ZMod q) (∏ j ∈ S, (x + (j.1 : ZMod q))) : ℝ) := by
    intro x; rw [quadResIndicator_def]
    simp_rw [div_eq_mul_inv, mul_comm _ (2 : ℝ)⁻¹, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    change (2 : ℝ)⁻¹ ^ n * ∏ j : Fin n,
        (1 + ε j * (quadraticChar (ZMod q) (x + (j.1 : ZMod q)) : ℝ)) = _
    rw [hpow]; congr 1; rw [Finset.prod_one_add]
    change ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        ∏ j ∈ S, ε j * (quadraticChar (ZMod q) (x + (j.1 : ZMod q)) : ℝ) =
      ∑ S : Finset (Fin n),
        (∏ j ∈ S, ε j) * (quadraticChar (ZMod q) (∏ j ∈ S, (x + (j.1 : ZMod q))) : ℝ)
    rw [Finset.powerset_univ]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.prod_mul_distrib, map_prod, Int.cast_prod]
  simp_rw [hpt, ← Finset.mul_sum]; rw [Finset.sum_comm]
  have hswap :
      ∑ S : Finset (Fin n), ∑ x : ZMod q, (∏ j ∈ S, ε j) *
          (quadraticChar (ZMod q) (∏ j ∈ S, (x + (j.1 : ZMod q))) : ℝ) =
        ∑ S : Finset (Fin n), (∏ j ∈ S, ε j) *
          ∑ x : ZMod q, (quadraticChar (ZMod q) (∏ j ∈ S, (x + (j.1 : ZMod q))) : ℝ) :=
    Finset.sum_congr rfl fun S _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hswap]
  have hsplit :
      ∑ S : Finset (Fin n), (∏ j ∈ S, ε j) *
          ∑ x : ZMod q, (quadraticChar (ZMod q) (∏ j ∈ S, (x + (j.1 : ZMod q))) : ℝ) =
        (q : ℝ) + ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset with 2 ≤ S.card,
          (∏ j ∈ S, ε j) *
            ∑ x : ZMod q, (quadraticChar (ZMod q) (∏ j ∈ S, (x + (j.1 : ZMod q))) : ℝ) := by
    have hsplit_card :
        ∑ S : Finset (Fin n), (∏ j ∈ S, ε j) *
            ∑ x : ZMod q, (quadraticChar (ZMod q) (∏ j ∈ S, (x + (j.1 : ZMod q))) : ℝ) =
          (∑ S ∈ (Finset.univ : Finset (Fin n)).powerset with S.card < 2, (∏ j ∈ S, ε j) *
              ∑ x : ZMod q, (quadraticChar (ZMod q) (∏ j ∈ S, (x + (j.1 : ZMod q))) : ℝ)) +
            ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset with 2 ≤ S.card, (∏ j ∈ S, ε j) *
              ∑ x : ZMod q, (quadraticChar (ZMod q) (∏ j ∈ S, (x + (j.1 : ZMod q))) : ℝ) := by
      have huniv : (Finset.univ : Finset (Finset (Fin n))) =
          (Finset.univ : Finset (Fin n)).powerset := Finset.powerset_univ.symm
      conv_lhs => rw [huniv]
      simpa only [not_lt] using
        (Finset.sum_filter_add_sum_filter_not ((Finset.univ : Finset (Fin n)).powerset)
          (fun S ↦ S.card < 2) _).symm
    rw [hsplit_card]; congr 1
    have hsmall :
        ((Finset.univ : Finset (Fin n)).powerset.filter (fun S ↦ S.card < 2)) =
          insert ∅ (((Finset.univ : Finset (Fin n)).powerset.filter (fun S ↦ S.card = 1))) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        Finset.mem_insert]
      have hlt2 : S.card < 2 ↔ S.card = 0 ∨ S.card = 1 := by omega
      rw [hlt2, Finset.card_eq_zero]
    rw [hsmall, Finset.sum_insert (by simp)]
    have h0 :
        (∏ j ∈ (∅ : Finset (Fin n)), ε j) *
            ∑ x : ZMod q, (quadraticChar (ZMod q) (∏ j ∈ (∅ : Finset (Fin n)),
              (x + (j.1 : ZMod q))) : ℝ) = (q : ℝ) := by simp [ZMod.card]
    have h1 :
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset with S.card = 1, (∏ j ∈ S, ε j) *
            ∑ x : ZMod q, (quadraticChar (ZMod q) (∏ j ∈ S, (x + (j.1 : ZMod q))) : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      rw [Finset.mem_filter] at hS
      obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hS.2
      simp only [Finset.prod_singleton, sum_quadraticChar_add_eq_zero hq2, mul_zero]
    rw [h0, h1, add_zero]
  rw [hsplit, mul_add]; congr 1; ring

/-- **Weil character sum bound on distinct modular shifts**: for an odd prime `q`, `n ≤ q`, and a
subset `S : Finset (Fin n)` with `2 ≤ S.card`,
`|∑ x : ZMod q, (quadraticChar (ZMod q) (∏ j ∈ S, (x + j.1)) : ℝ)| ≤ (S.card - 1) * √q`. -/
theorem abs_sum_quadraticChar_prod_add_le {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2)
    {n : ℕ} (hn : n ≤ q) {S : Finset (Fin n)} (hS : 2 ≤ S.card) :
    |∑ x : ZMod q, (quadraticChar (ZMod q) (∏ j ∈ S, (x + (j.1 : ZMod q))) : ℝ)| ≤
      ((S.card : ℝ) - 1) * Real.sqrt q := by
  let χ : MulChar (ZMod q) ℂ := (quadraticChar (ZMod q)).ringHomComp (Int.castRingHom ℂ)
  have hχ : χ ≠ 1 := by
    have hchar : ringChar (ZMod q) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
    obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' hchar
    intro h1
    have ha1 := congrArg (fun ψ : MulChar (ZMod q) ℂ ↦ ψ a) h1
    simp only [χ, MulChar.ringHomComp_apply, Int.coe_castRingHom, ha, Int.cast_neg, Int.cast_one,
      MulChar.one_apply a.isUnit] at ha1
    norm_num at ha1
  have hinj : Set.InjOn (fun j : Fin n ↦ (j.1 : ZMod q)) (S : Set (Fin n)) := by
    intro j₁ _ j₂ _ heq
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le j₁.isLt hn),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le j₂.isLt hn)] at hv
    exact Fin.ext hv
  set A : Finset (ZMod q) := S.image (fun j : Fin n ↦ (j.1 : ZMod q))
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hA : A.Nonempty := hSne.image _
  have hcard : A.card = S.card := Finset.card_image_of_injOn hinj
  have hweil := ZMod.norm_sum_mulChar_prod_add_le hχ hA
  rw [hcard] at hweil
  have hcast :
      ((∑ x : ZMod q, (quadraticChar (ZMod q) (∏ j ∈ S, (x + (j.1 : ZMod q))) : ℝ) : ℝ) : ℂ) =
        ∑ x : ZMod q, χ (∏ a ∈ A, (x + a)) := by
    push_cast
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [χ, MulChar.ringHomComp_apply, Int.coe_castRingHom, A, Finset.prod_image hinj]
  have hnorm :
      |∑ x : ZMod q, (quadraticChar (ZMod q) (∏ j ∈ S, (x + (j.1 : ZMod q))) : ℝ)| =
        ‖∑ x : ZMod q, χ (∏ a ∈ A, (x + a))‖ := by
    rw [← hcast, Complex.norm_real, Real.norm_eq_abs]
  rwa [hnorm]

/-! ### 3. Conrad's quadratic residue pattern equidistribution bounds and sharpness -/

/-- **Conrad's sharper binomial-weight equidistribution bound**: for an odd prime `q` and a binary
word `w` with `1 ≤ w.length ≤ q`,
`|L(w, b^{(q)}) - q * 2 ^ (-|w|)| ≤ ((|w| - 2) / 2 + 2 ^ (-|w|)) * √q + |w| / 2`. -/
theorem abs_listWordCount_quadResSeq_sub_le_binom {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2)
    {w : List Bool} (hw1 : 1 ≤ w.length) (hwq : w.length ≤ q) :
    |(Nat.listWordCount w (quadResSeq q) : ℝ) - (q : ℝ) * (2 : ℝ) ^ (-(w.length : ℤ))| ≤
      (((w.length : ℝ) - 2) / 2 + (2 : ℝ) ^ (-(w.length : ℤ))) * Real.sqrt q +
        (w.length : ℝ) / 2 := by
  set n := w.length
  let I : Finset (ZMod q) := Finset.univ.filter (fun x : ZMod q ↦ 1 ≤ x.val ∧ x.val ≤ q - n)
  let B : Finset (ZMod q) := Finset.univ.filter (fun x : ZMod q ↦ ¬ (1 ≤ x.val ∧ x.val ≤ q - n))
  have hI_card : I.card = q - n := by
    rw [show q - n = (Finset.Icc 1 (q - n)).card by rw [Nat.card_Icc]; omega]
    refine Finset.card_bij (fun x _ ↦ x.val) (fun x hx ↦ ?_)
      (fun x₁ _ x₂ _ h ↦ ZMod.val_injective q h) (fun k hk ↦ ?_)
    · simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr hx)
    · simp only [Finset.mem_Icc] at hk
      refine ⟨(k : ZMod q), Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ?_⟩), ZMod.val_natCast_of_lt (by omega)⟩
      rw [ZMod.val_natCast_of_lt (by omega)]; exact hk
  have hB_card : B.card = n := by
    have hsum : I.card + B.card = q := by
      simpa [I, B, ZMod.card] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod q)))
          (fun x : ZMod q ↦ 1 ≤ x.val ∧ x.val ≤ q - n)
    omega
  have hB_sum_nonneg : 0 ≤ ∑ x ∈ B, quadResIndicator q w x :=
    Finset.sum_nonneg fun x _ ↦ quadResIndicator_nonneg q w x
  have hB_sum_le : ∑ x ∈ B, quadResIndicator q w x ≤ (n : ℝ) / 2 := by
    have hpt : ∀ x ∈ B, quadResIndicator q w x ≤ 1 / 2 := fun x hx ↦
      quadResIndicator_le_half_of_boundary hw1 hwq (Finset.mem_filter.mp hx).2
    calc ∑ x ∈ B, quadResIndicator q w x ≤ ∑ _ ∈ B, (1 / 2 : ℝ) := Finset.sum_le_sum hpt
      _ = (n : ℝ) / 2 := by simp [hB_card, div_eq_mul_inv]
  have hB_abs : |∑ x ∈ B, quadResIndicator q w x| ≤ (n : ℝ) / 2 := by
    rwa [abs_of_nonneg hB_sum_nonneg]
  have hdecomp :
      (Nat.listWordCount w (quadResSeq q) : ℝ) - (q : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) =
        (2 : ℝ) ^ (-(n : ℤ)) *
          (∑ S ∈ (Finset.univ : Finset (Fin n)).powerset with 2 ≤ S.card,
            (∏ j ∈ S, if w[j.1] then (1 : ℝ) else -1) *
              ∑ x : ZMod q, (quadraticChar (ZMod q) (∏ j ∈ S, (x + (j.1 : ZMod q))) : ℝ)) -
          ∑ x ∈ B, quadResIndicator q w x := by
    have hsplit_sum :
        (∑ x : ZMod q, quadResIndicator q w x) =
          (∑ x ∈ I, quadResIndicator q w x) + ∑ x ∈ B, quadResIndicator q w x := by
      simpa [I, B] using
        (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ZMod q))
          (fun x : ZMod q ↦ 1 ≤ x.val ∧ x.val ≤ q - n) (quadResIndicator q w)).symm
    have hI_sum := sum_quadResIndicator_interior (q := q) hw1 hwq
    have hexp := sum_quadResIndicator_eq_expand (q := q) hq2 w; linarith
  let E : ℝ :=
    (2 : ℝ) ^ (-(n : ℤ)) *
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset with 2 ≤ S.card,
        (∏ j ∈ S, if w[j.1] then (1 : ℝ) else -1) *
          ∑ x : ZMod q, (quadraticChar (ZMod q) (∏ j ∈ S, (x + (j.1 : ZMod q))) : ℝ)
  have hE_abs :
      |E| ≤ (((n : ℝ) - 2) / 2 + (2 : ℝ) ^ (-(n : ℤ))) * Real.sqrt q := by
    have hpow_nonneg : 0 ≤ (2 : ℝ) ^ (-(n : ℤ)) := by positivity
    have hsum_abs :
        |∑ S ∈ (Finset.univ : Finset (Fin n)).powerset with 2 ≤ S.card,
            (∏ j ∈ S, if w[j.1] then (1 : ℝ) else -1) *
              ∑ x : ZMod q, (quadraticChar (ZMod q) (∏ j ∈ S, (x + (j.1 : ZMod q))) : ℝ)| ≤
          (∑ S ∈ (Finset.univ : Finset (Fin n)).powerset with 2 ≤ S.card,
            ((S.card : ℝ) - 1)) * Real.sqrt q := by
      calc |∑ S ∈ (Finset.univ : Finset (Fin n)).powerset with 2 ≤ S.card,
              (∏ j ∈ S, if w[j.1] then (1 : ℝ) else -1) *
                ∑ x : ZMod q, (quadraticChar (ZMod q) (∏ j ∈ S, (x + (j.1 : ZMod q))) : ℝ)|
          ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset with 2 ≤ S.card,
              |(∏ j ∈ S, if w[j.1] then (1 : ℝ) else -1) *
                ∑ x : ZMod q, (quadraticChar (ZMod q) (∏ j ∈ S, (x + (j.1 : ZMod q))) : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset with 2 ≤ S.card,
              ((S.card : ℝ) - 1) * Real.sqrt q := by
            refine Finset.sum_le_sum fun S hS ↦ ?_
            have hS2 : 2 ≤ S.card := (Finset.mem_filter.mp hS).2
            have hε : |∏ j ∈ S, (if w[j.1] then (1 : ℝ) else -1)| = 1 := by
              rw [Finset.abs_prod]
              exact Finset.prod_eq_one fun j _ ↦ by cases w[j.1] <;> simp
            rw [abs_mul, hε, one_mul]
            exact abs_sum_quadraticChar_prod_add_le hq2 hwq hS2
        _ = (∑ S ∈ (Finset.univ : Finset (Fin n)).powerset with 2 ≤ S.card,
              ((S.card : ℝ) - 1)) * Real.sqrt q := (Finset.sum_mul _ _ _).symm
    have hcard_sum :
        (∑ S ∈ (Finset.univ : Finset (Fin n)).powerset with 2 ≤ S.card, ((S.card : ℝ) - 1)) =
          ((n : ℝ) - 2) * (2 : ℝ) ^ (n - 1) + 1 := by
      have hite :
          (∑ S ∈ (Finset.univ : Finset (Fin n)).powerset with 2 ≤ S.card, ((S.card : ℝ) - 1)) =
            ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
              (if 2 ≤ S.card then ((S.card : ℝ) - 1) else 0) := by
        rw [Finset.sum_filter]
      rw [hite, Finset.sum_powerset_apply_card (fun m ↦ if 2 ≤ m then ((m : ℝ) - 1) else 0)]
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rcases eq_or_lt_of_le hw1 with hn1_eq | hn2
      · rw [← hn1_eq]
        simp [Finset.sum_range_succ]
        norm_num
      · have hrange_split :
            (∑ m ∈ Finset.range (n + 1),
                (n.choose m : ℝ) * (if 2 ≤ m then ((m : ℝ) - 1) else 0)) =
              ∑ m ∈ Finset.Icc 2 n, (n.choose m : ℝ) * ((m : ℝ) - 1) := by
          have hsub : Finset.range (n + 1) = insert 0 (insert 1 (Finset.Icc 2 n)) := by
            ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
          rw [hsub, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
          simp only [show ¬ (2 ≤ (0 : ℕ)) by omega, ↓reduceIte, mul_zero, zero_add,
            show ¬ (2 ≤ (1 : ℕ)) by omega]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
          split_ifs; rfl
        rw [hrange_split]
        have hcast := congrArg (Nat.cast : ℕ → ℝ) (Nat.sum_Icc_two_choose_mul_sub_one hn2)
        rw [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ n),
          Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hcast
        have hIcc :
            (∑ m ∈ Finset.Icc 2 n, ((n.choose m * (m - 1) : ℕ) : ℝ)) =
              ∑ m ∈ Finset.Icc 2 n, (n.choose m : ℝ) * ((m : ℝ) - 1) := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
          rw [Nat.cast_mul, Nat.cast_sub hm1, Nat.cast_one]
        linarith
    have hpow_mul :
        (2 : ℝ) ^ (-(n : ℤ)) * (((n : ℝ) - 2) * (2 : ℝ) ^ (n - 1) + 1) =
          ((n : ℝ) - 2) / 2 + (2 : ℝ) ^ (-(n : ℤ)) := by
      have h2 : (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ (n - 1) = 1 / 2 := by
        rw [← zpow_natCast (2 : ℝ) (n - 1), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
          show -(n : ℤ) + ((n - 1 : ℕ) : ℤ) = -1 by omega, zpow_neg_one]
        norm_num
      linear_combination ((n : ℝ) - 2) * h2
    calc |E| = (2 : ℝ) ^ (-(n : ℤ)) *
            |∑ S ∈ (Finset.univ : Finset (Fin n)).powerset with 2 ≤ S.card,
              (∏ j ∈ S, if w[j.1] then (1 : ℝ) else -1) *
                ∑ x : ZMod q, (quadraticChar (ZMod q) (∏ j ∈ S, (x + (j.1 : ZMod q))) : ℝ)| := by
          dsimp [E]; rw [abs_mul, abs_of_nonneg hpow_nonneg]
      _ ≤ (2 : ℝ) ^ (-(n : ℤ)) * ((((n : ℝ) - 2) * (2 : ℝ) ^ (n - 1) + 1) * Real.sqrt q) := by
          refine mul_le_mul_of_nonneg_left ?_ hpow_nonneg; rwa [hcard_sum] at hsum_abs
      _ = (((n : ℝ) - 2) / 2 + (2 : ℝ) ^ (-(n : ℤ))) * Real.sqrt q := by rw [← mul_assoc, hpow_mul]
  rw [hdecomp]; exact (abs_sub E _).trans (add_le_add hE_abs hB_abs)

/-- **Conrad's quadratic residue pattern equidistribution bound (weak form for `1 ≤ |w| ≤ q`)**:
for an odd prime `q` and a binary word `w` with `1 ≤ w.length ≤ q`,
`|L(w, b^{(q)}) - q * 2 ^ (-|w|)| ≤ (|w| - 1) * √q + |w| / 2`. -/
theorem abs_listWordCount_quadResSeq_sub_le {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2)
    {w : List Bool} (hw1 : 1 ≤ w.length) (hwq : w.length ≤ q) :
    |(Nat.listWordCount w (quadResSeq q) : ℝ) - (q : ℝ) * (2 : ℝ) ^ (-(w.length : ℤ))| ≤
      ((w.length : ℝ) - 1) * Real.sqrt q + (w.length : ℝ) / 2 := by
  have hsharp := abs_listWordCount_quadResSeq_sub_le_binom hq2 hw1 hwq
  have hpow : (2 : ℝ) ^ (-(w.length : ℤ)) ≤ 1 / 2 := by
    rw [zpow_neg, zpow_natCast]
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ w.length := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (2 : ℝ) ^ w.length := by gcongr; norm_num
    exact (inv_le_inv₀ (by positivity) (by norm_num)).mpr h2 |>.trans (by norm_num)
  have hnw : (1 : ℝ) / 2 ≤ (w.length : ℝ) / 2 := by
    have : (1 : ℝ) ≤ w.length := Nat.one_le_cast.mpr hw1
    linarith
  have hcoeff : ((w.length : ℝ) - 2) / 2 + (2 : ℝ) ^ (-(w.length : ℤ)) ≤ (w.length : ℝ) - 1 := by
    linarith
  have hmul :
      (((w.length : ℝ) - 2) / 2 + (2 : ℝ) ^ (-(w.length : ℤ))) * Real.sqrt q ≤
        ((w.length : ℝ) - 1) * Real.sqrt q :=
    mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg q)
  linarith

/-- **Conrad's quadratic residue pattern equidistribution bound (strict form for `2 ≤ |w| ≤ q`)**:
for an odd prime `q` and a binary word `w` with `2 ≤ w.length ≤ q`,
`|L(w, b^{(q)}) - q * 2 ^ (-|w|)| < (|w| - 1) * √q + |w| / 2`. -/
theorem abs_listWordCount_quadResSeq_sub_lt {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2)
    {w : List Bool} (hw2 : 2 ≤ w.length) (hwq : w.length ≤ q) :
    |(Nat.listWordCount w (quadResSeq q) : ℝ) - (q : ℝ) * (2 : ℝ) ^ (-(w.length : ℤ))| <
      ((w.length : ℝ) - 1) * Real.sqrt q + (w.length : ℝ) / 2 := by
  have hsharp := abs_listWordCount_quadResSeq_sub_le_binom hq2 (by omega) hwq
  have hpow : (2 : ℝ) ^ (-(w.length : ℤ)) ≤ 1 / 4 := by
    rw [zpow_neg, zpow_natCast]
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ w.length := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ w.length := by gcongr; norm_num
    exact (inv_le_inv₀ (by positivity) (by norm_num)).mpr h4 |>.trans (by norm_num)
  have hnw : (1 : ℝ) ≤ (w.length : ℝ) / 2 := by
    have : (2 : ℝ) ≤ w.length := by exact_mod_cast hw2
    linarith
  have hcoeff : ((w.length : ℝ) - 2) / 2 + (2 : ℝ) ^ (-(w.length : ℤ)) < (w.length : ℝ) - 1 := by
    linarith
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Fact.out : q.Prime).pos)
  have hmul :
      (((w.length : ℝ) - 2) / 2 + (2 : ℝ) ^ (-(w.length : ℤ))) * Real.sqrt q <
        ((w.length : ℝ) - 1) * Real.sqrt q :=
    mul_lt_mul_of_pos_right hcoeff hsqrt_pos
  linarith

/-- Exact occurrence count of any length-one binary word `w` in `ZMod.quadResSeq q` for an odd
prime `q`: `Nat.listWordCount w (quadResSeq q) = (q - 1) / 2`. -/
theorem listWordCount_quadResSeq_eq_of_length_one {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2)
    {w : List Bool} (hw : w.length = 1) :
    Nat.listWordCount w (quadResSeq q) = (q - 1) / 2 := by
  have hq : 2 < q := lt_of_le_of_ne (Fact.out : q.Prime).two_le hq2.symm
  have hw1 : 1 ≤ w.length := by omega
  have hwq : w.length ≤ q := by omega
  let I : Finset (ZMod q) := Finset.univ.filter (fun x : ZMod q ↦ 1 ≤ x.val ∧ x.val ≤ q - 1)
  let B : Finset (ZMod q) := Finset.univ.filter (fun x : ZMod q ↦ ¬ (1 ≤ x.val ∧ x.val ≤ q - 1))
  have hB_eq : B = {0} := by
    ext x; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    have hxlt : x.val < q := ZMod.val_lt x
    refine ⟨fun hx ↦ ?_, by rintro rfl; simp⟩
    have hx0 : x.val = 0 := by omega
    rw [← ZMod.natCast_zmod_val x, hx0, Nat.cast_zero]
  have hB_sum : ∑ x ∈ B, quadResIndicator q w x = 1 / 2 := by
    rw [hB_eq, Finset.sum_singleton, quadResIndicator_def]
    have huniv1 : (Finset.univ : Finset (Fin w.length)) = {⟨0, by omega⟩} := by
      ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]
      have := j.isLt; omega
    rw [huniv1, Finset.prod_singleton]; simp
  have hpow_empty :
      ((Finset.univ : Finset (Fin w.length)).powerset.filter (fun S ↦ 2 ≤ S.card)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro S _; have hle : S.card ≤ 1 := (Finset.card_le_univ S).trans_eq (by simp [hw]); omega
  have hexp : ∑ x : ZMod q, quadResIndicator q w x = (q : ℝ) / 2 := by
    rw [sum_quadResIndicator_eq_expand hq2 w, hpow_empty, Finset.sum_empty, mul_zero, add_zero, hw]
    norm_num [div_eq_mul_inv]
  have hsplit :
      (∑ x : ZMod q, quadResIndicator q w x) =
        (∑ x ∈ I, quadResIndicator q w x) + ∑ x ∈ B, quadResIndicator q w x := by
    simpa [I, B] using
      (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ZMod q))
        (fun x : ZMod q ↦ 1 ≤ x.val ∧ x.val ≤ q - 1) (quadResIndicator q w)).symm
  have hI_sum := sum_quadResIndicator_interior (q := q) hw1 hwq
  rw [hw] at hI_sum
  have hreal : (Nat.listWordCount w (quadResSeq q) : ℝ) = ((q - 1 : ℕ) : ℝ) / 2 := by
    have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      have : 1 ≤ q := by omega
      push_cast [this]; rfl
    linarith
  have hodd : Odd q := (Fact.out : q.Prime).odd_of_ne_two hq2
  have hdvd : 2 ∣ q - 1 := even_iff_two_dvd.mp (Nat.Odd.sub_odd hodd odd_one)
  have hreal2 : (Nat.listWordCount w (quadResSeq q) : ℝ) = (((q - 1) / 2 : ℕ) : ℝ) := by
    rw [hreal, Nat.cast_div hdvd (by norm_num)]; norm_num
  exact_mod_cast hreal2

/-- **Exact sharpness at length one**: for an odd prime `q` and any binary word `w` with
`w.length = 1`, the discrepancy `|L(w, b^{(q)}) - q * 2 ^ (-1)|` equals `1 / 2` and therefore
attains `(w.length - 1) * √q + w.length / 2 = 1 / 2` with equality. -/
theorem listWordCount_quadResSeq_length_one {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2)
    {w : List Bool} (hw : w.length = 1) :
    |(Nat.listWordCount w (quadResSeq q) : ℝ) - (q : ℝ) * (2 : ℝ) ^ (-(w.length : ℤ))| =
        ((w.length : ℝ) - 1) * Real.sqrt q + (w.length : ℝ) / 2 ∧
      |(Nat.listWordCount w (quadResSeq q) : ℝ) - (q : ℝ) * (2 : ℝ) ^ (-(w.length : ℤ))| =
        1 / 2 := by
  have hcnt := listWordCount_quadResSeq_eq_of_length_one hq2 hw
  have hodd : Odd q := (Fact.out : q.Prime).odd_of_ne_two hq2
  have hdvd : 2 ∣ q - 1 := even_iff_two_dvd.mp (Nat.Odd.sub_odd hodd odd_one)
  have hq1 : 1 ≤ q := (Fact.out : q.Prime).one_lt.le
  have hdiv : (((q - 1) / 2 : ℕ) : ℝ) = ((q : ℝ) - 1) / 2 := by
    rw [Nat.cast_div hdvd (by norm_num)]
    push_cast [hq1]
    norm_num
  have habs :
      |(Nat.listWordCount w (quadResSeq q) : ℝ) - (q : ℝ) * (2 : ℝ) ^ (-(w.length : ℤ))| =
        1 / 2 := by
    rw [hcnt, hdiv, hw]
    simp only [Nat.cast_one, zpow_neg_one]
    rw [show ((q : ℝ) - 1) / 2 - (q : ℝ) * (2 : ℝ)⁻¹ = -(1 / 2 : ℝ) by ring, abs_neg,
      abs_of_nonneg (by norm_num)]
  have hrhs : ((w.length : ℝ) - 1) * Real.sqrt q + (w.length : ℝ) / 2 = 1 / 2 := by
    rw [hw]
    norm_num
  exact ⟨habs.trans hrhs.symm, habs⟩

/-- **Positive pattern occurrence criterion**: if `q` is an odd prime, `1 ≤ w.length ≤ q`, and
`(|w| - 1) * √q + |w| / 2 < q * 2 ^ (-|w|)`, then `w` occurs at least once in `quadResSeq q`. -/
theorem pos_listWordCount_quadResSeq_of_lt {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2)
    {w : List Bool} (hw1 : 1 ≤ w.length) (hwq : w.length ≤ q)
    (hlt : ((w.length : ℝ) - 1) * Real.sqrt q + (w.length : ℝ) / 2 <
      (q : ℝ) * (2 : ℝ) ^ (-(w.length : ℤ))) :
    0 < Nat.listWordCount w (quadResSeq q) := by
  have hle := abs_listWordCount_quadResSeq_sub_le hq2 hw1 hwq
  rw [abs_sub_le_iff] at hle
  have hpos : (0 : ℝ) < (Nat.listWordCount w (quadResSeq q) : ℝ) := by linarith
  exact_mod_cast hpos

/-! ### 4. Concrete `q = 19` witness and hypothesis-necessity counterexamples -/

private lemma legendreSym_eq_one_iff_pow {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) (a : ℤ) :
    legendreSym q a = 1 ↔ (a : ZMod q) ^ (q / 2) = 1 := by
  have hchar : ringChar (ZMod q) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  constructor
  · intro h; rw [← legendreSym.eq_pow, h, Int.cast_one]
  · intro h
    have hq3 : 3 ≤ q := by have := (Fact.out : q.Prime).two_le; omega
    have ha0 : (a : ZMod q) ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow (by omega : q / 2 ≠ 0)] at h; exact zero_ne_one h
    rcases legendreSym.eq_one_or_neg_one q ha0 with h1 | hneg
    · exact h1
    · exfalso; have hpow := legendreSym.eq_pow q a
      rw [h, hneg, Int.cast_neg, Int.cast_one] at hpow
      exact Ring.neg_one_ne_one_of_char_ne_two hchar hpow

/-- Explicit evaluation of `PaperLib.ZMod.quadResSeq 19`: the quadratic residues in `{1, …, 18}`
modulo `19` are `1, 4, 5, 6, 7, 9, 11, 16, 17`. -/
theorem quadResSeq_nineteen :
    have : Fact (Nat.Prime 19) := ⟨by decide⟩
    quadResSeq 19 =
      [true, false, false, true, true, true, true, false, true,
       false, true, false, false, false, false, true, true, false] := by
  intro _; rw [quadResSeq_def]
  have hmap :
      ((List.Ico 1 19).map fun k : ℕ ↦ decide (legendreSym 19 (k : ℤ) = 1)) =
        (List.Ico 1 19).map fun k : ℕ ↦ decide ((k : ZMod 19) ^ 9 = 1) :=
    List.map_congr_left fun k _ ↦ by simp [legendreSym_eq_one_iff_pow (by decide : (19 : ℕ) ≠ 2)]
  rw [hmap]; decide

/- Concrete `q = 19` pattern-count non-vacuity check: for `q = 19`, `[true]` and `[false]`
occur `9` times each, `[true, true]` occurs `4` times with
`|4 - 19 * 2 ^ (-2)| = 3 / 4 < √19 + 1`, `[true, true, true]` occurs `2` times, and
`[false, false, false, false]` occurs once. -/
example :
    have : Fact (Nat.Prime 19) := ⟨by decide⟩
    Nat.listWordCount [true] (quadResSeq 19) = 9 ∧
      Nat.listWordCount [false] (quadResSeq 19) = 9 ∧
      Nat.listWordCount [true, true] (quadResSeq 19) = 4 ∧
      Nat.listWordCount [true, true, true] (quadResSeq 19) = 2 ∧
      Nat.listWordCount [false, false, false, false] (quadResSeq 19) = 1 ∧
      |(Nat.listWordCount [true, true] (quadResSeq 19) : ℝ) -
          (19 : ℝ) * (2 : ℝ) ^ (-([true, true].length : ℤ))| <
        (([true, true].length : ℝ) - 1) * Real.sqrt 19 + ([true, true].length : ℝ) / 2 := by
  intro _; have h19 := quadResSeq_nineteen
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h19]; decide
  · rw [h19]; decide
  · rw [h19]; decide
  · rw [h19]; decide
  · rw [h19]; decide
  · exact abs_listWordCount_quadResSeq_sub_lt (q := 19) (by decide) (by decide) (by decide)

/-- **Necessity of `q ≠ 2`**: at `q = 2`, `quadResSeq 2 = [true]`, so the length-one word `[false]`
has `1 ≤ [false].length ≤ 2` and count `0`, giving discrepancy `1 > 1 / 2 = (1 - 1) * √2 + 1 / 2`.
-/
theorem counterexample_even_prime_two :
    have : Fact (Nat.Prime 2) := ⟨by decide⟩
    quadResSeq 2 = [true] ∧
      |(Nat.listWordCount [false] (quadResSeq 2) : ℝ) -
          (2 : ℝ) * (2 : ℝ) ^ (-([false].length : ℤ))| >
        (([false].length : ℝ) - 1) * Real.sqrt 2 + ([false].length : ℝ) / 2 := by
  intro _
  have h2 : quadResSeq 2 = [true] := by rw [quadResSeq_def]; simp [legendreSym.at_one]
  refine ⟨h2, ?_⟩; rw [h2]
  have hcnt : Nat.listWordCount [false] [true] = 0 := by decide
  rw [hcnt]; norm_num

/-- **Necessity of `1 ≤ w.length`**: at `q = 3` and `w = []`, `listWordCount [] (quadResSeq 3) = 3`
gives discrepancy `0 > -√3 = (0 - 1) * √3 + 0 / 2`. -/
theorem counterexample_empty_word_mod_three :
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    |(Nat.listWordCount ([] : List Bool) (quadResSeq 3) : ℝ) -
        (3 : ℝ) * (2 : ℝ) ^ (-(([] : List Bool).length : ℤ))| >
      ((([] : List Bool).length : ℝ) - 1) * Real.sqrt 3 + (([] : List Bool).length : ℝ) / 2 := by
  intro _
  have hcnt : Nat.listWordCount ([] : List Bool) (quadResSeq 3) = 3 := by
    rw [Nat.listWordCount_nil_left, quadResSeq_length]
  rw [hcnt]
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  simp only [List.length_nil, Nat.cast_zero, neg_zero, zpow_zero, mul_one, zero_sub, neg_mul,
    one_mul, zero_div, add_zero, Nat.cast_ofNat, sub_self, abs_zero]
  linarith

end PaperLib.ZMod
