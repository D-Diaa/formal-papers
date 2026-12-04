/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# List-Encoded Univariate Polynomials and Truncated Power Series

This module provides constructive list-encoded operations and exact algebraic specifications under
standard Lean axioms for fixed-length univariate polynomials over `E[X]` and truncated formal power
series over `E[[T]] / (T ^ N)`:

* polynomial interpretation `listToPoly` and fixed-length padding/truncation `padTrunc`;
* fixed-length polynomial arithmetic (`polyAdd`, `polySub`, `polyScale`, `polySum`,
  `polyMulTrunc`, `polyEval`, `polyDerivEval`, `polyMulLinTrunc`, `polyDivLin`);
* truncated power series primitives (`psOne`, `psVarT`, `psPowTrunc`, `psPowQTrunc`),
  iterative inversion `psInvOnePlus` for `(1 + g)⁻¹ mod T ^ N`, and the iterative Frobenius /
  Artin–Schreier coefficient recurrence solver `psSolveAS`.

## Main definitions

* `PaperLib.PowerSeries.listToPoly`: polynomial corresponding to a list of coefficients.
* `PaperLib.PowerSeries.padTrunc`, `PaperLib.PowerSeries.polyAdd`, `PaperLib.PowerSeries.polySub`,
  `PaperLib.PowerSeries.polyScale`, `PaperLib.PowerSeries.polySum`,
  `PaperLib.PowerSeries.polyMulTrunc`, `PaperLib.PowerSeries.polyEval`,
  `PaperLib.PowerSeries.polyDerivEval`, `PaperLib.PowerSeries.polyMulLinTrunc`,
  `PaperLib.PowerSeries.polyDivLin`: fixed-length polynomial arithmetic and Ruffini division by
  `X - C α`.
* `PaperLib.PowerSeries.psOne`, `PaperLib.PowerSeries.psVarT`,
  `PaperLib.PowerSeries.psPowTrunc`, `PaperLib.PowerSeries.psPowQTrunc`,
  `PaperLib.PowerSeries.psInvOnePlus`, `PaperLib.PowerSeries.psSolveAS`: truncated unit, variable
  `T`, powering, prime-power Frobenius powering, series inversion `(1 + g)⁻¹`, and
  coefficientwise Artin–Schreier recurrence solver.

## Main results

* `PaperLib.PowerSeries.listToPoly_polySum`: exactness of fixed-length polynomial summation.
* `PaperLib.PowerSeries.listToPoly_polyDivLin`: exactness of Ruffini division by `X - C α`.
* `PaperLib.PowerSeries.psInvOnePlus_spec`: `(1 + g) * psInvOnePlus N g ≡ 1 mod T ^ N`.
* `PaperLib.PowerSeries.psSolveAS_spec`: exact coefficientwise recurrence
  `f[k] + (if Q ∣ k then f[k / Q] ^ Q else 0) = r[k]` for `k < N` (modeling
  `f ^ Q + f ≡ r mod T ^ N` when `Q` is a power of the prime characteristic of `E`).

## References

* Joachim von zur Gathen and Jürgen Gerhard, *Modern Computer Algebra*, 3rd ed., Cambridge
  University Press, 2013, Chapters 8 and 9, `doi:10.1017/cbo9781139856065`,
  ISBN `978-1-107-03903-2`.
-/

public section

open Polynomial
open scoped BigOperators

namespace PaperLib.PowerSeries

private theorem getD_of_lt {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem getD_of_ge {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : l.length ≤ i) :
    l.getD i d = d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

private theorem list_sum_map_range {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

/-! ### 1. Fixed-Length Univariate Polynomials -/

section PolynomialPrimitives

/-- Interpret a coefficient list `[c_0, c_1, ..., c_{L-1}]` as the polynomial `∑ c_i X^i`. -/
noncomputable def listToPoly {E : Type*} [Semiring E] : List E → E[X]
  | [] => 0
  | c :: cs => Polynomial.C c + Polynomial.X * listToPoly cs

/-- The `k`-th coefficient of `listToPoly l` equals `l.getD k 0`. -/
theorem coeff_listToPoly {E : Type*} [Semiring E] :
    ∀ (l : List E) (k : ℕ), (listToPoly l).coeff k = l.getD k 0
  | [], k => by simp [listToPoly]
  | c :: cs, 0 => by simp [listToPoly]
  | c :: cs, k + 1 => by
    simp [listToPoly, Polynomial.coeff_X_mul, coeff_listToPoly cs k]

/-- For any nonempty coefficient list `l`, `(listToPoly l).natDegree < l.length`. -/
theorem natDegree_listToPoly_lt {E : Type*} [Semiring E] {l : List E} (h : 0 < l.length) :
    (listToPoly l).natDegree < l.length := by
  by_cases h0 : listToPoly l = 0
  · rw [h0, Polynomial.natDegree_zero]; exact h
  · rw [Polynomial.natDegree_lt_iff_degree_lt h0, Polynomial.degree_lt_iff_coeff_zero]
    intro k hk
    rw [coeff_listToPoly, List.getD_eq_getElem?_getD, List.getElem?_eq_none hk, Option.getD_none]

/-- Two coefficient lists represent the same polynomial iff all `getD k 0` entries agree. -/
theorem listToPoly_eq_iff {E : Type*} [Semiring E] (p q : List E) :
    listToPoly p = listToPoly q ↔ ∀ k : ℕ, p.getD k 0 = q.getD k 0 := by
  constructor
  · intro h k; rw [← coeff_listToPoly, ← coeff_listToPoly, h]
  · intro h; ext k; rw [coeff_listToPoly, coeff_listToPoly, h k]

/-- Pad or truncate a list of `E` to exact length `L`. -/
@[expose]
def padTrunc {E : Type*} [Zero E] (L : ℕ) (l : List E) : List E :=
  (l ++ List.replicate L 0).take L

/-- `padTrunc L l` has exact length `L`. -/
@[simp]
theorem length_padTrunc {E : Type*} [Zero E] (L : ℕ) (l : List E) : (padTrunc L l).length = L := by
  simp [padTrunc]

/-- Coefficient lookup for `padTrunc L l`. -/
theorem getD_padTrunc {E : Type*} [Zero E] (L : ℕ) (l : List E) (k : ℕ) :
    (padTrunc L l).getD k 0 = if k < L then l.getD k 0 else 0 := by
  by_cases hk : k < L
  · simp only [hk, ↓reduceIte]
    rw [getD_of_lt _ 0 (by rw [length_padTrunc]; exact hk)]
    simp only [padTrunc, List.getElem_take]
    by_cases hkl : k < l.length
    · rw [List.getElem_append_left hkl, getD_of_lt l 0 hkl]
    · rw [List.getElem_append_right (Nat.le_of_not_lt hkl), List.getElem_replicate,
        getD_of_ge l 0 (Nat.le_of_not_lt hkl)]
  · simp only [hk, ↓reduceIte]
    rw [getD_of_ge _ 0 (by rw [length_padTrunc]; omega)]

/-- Fixed-length polynomial addition. -/
@[expose]
def polyAdd {E : Type*} [Add E] [Zero E] (L : ℕ) (p q : List E) : List E :=
  (List.range L).map fun k => p.getD k 0 + q.getD k 0

/-- `polyAdd L p q` has exact length `L`. -/
theorem length_polyAdd {E : Type*} [Add E] [Zero E] (L : ℕ) (p q : List E) :
    (polyAdd L p q).length = L := by simp [polyAdd]

/-- Coefficient lookup for `polyAdd L p q`. -/
theorem getD_polyAdd {E : Type*} [Add E] [Zero E] (L : ℕ) (p q : List E) (k : ℕ) :
    (polyAdd L p q).getD k 0 = if k < L then p.getD k 0 + q.getD k 0 else 0 := by
  by_cases hk : k < L
  · simp only [hk, ↓reduceIte]
    rw [getD_of_lt _ 0 (by rw [length_polyAdd]; exact hk)]
    simp [polyAdd]
  · simp only [hk, ↓reduceIte]
    rw [getD_of_ge _ 0 (by rw [length_polyAdd]; omega)]

/-- Fixed-length polynomial subtraction. -/
@[expose]
def polySub {E : Type*} [Sub E] [Zero E] (L : ℕ) (p q : List E) : List E :=
  (List.range L).map fun k => p.getD k 0 - q.getD k 0

/-- `polySub L p q` has exact length `L`. -/
theorem length_polySub {E : Type*} [Sub E] [Zero E] (L : ℕ) (p q : List E) :
    (polySub L p q).length = L := by simp [polySub]

/-- Coefficient lookup for `polySub L p q`. -/
theorem getD_polySub {E : Type*} [Sub E] [Zero E] (L : ℕ) (p q : List E) (k : ℕ) :
    (polySub L p q).getD k 0 = if k < L then p.getD k 0 - q.getD k 0 else 0 := by
  by_cases hk : k < L
  · simp only [hk, ↓reduceIte]
    rw [getD_of_lt _ 0 (by rw [length_polySub]; exact hk)]
    simp [polySub]
  · simp only [hk, ↓reduceIte]
    rw [getD_of_ge _ 0 (by rw [length_polySub]; omega)]

/-- Fixed-length polynomial scalar multiplication. -/
@[expose]
def polyScale {E : Type*} [Mul E] [Zero E] (L : ℕ) (c : E) (p : List E) : List E :=
  (List.range L).map fun k => c * p.getD k 0

/-- `polyScale L c p` has exact length `L`. -/
theorem length_polyScale {E : Type*} [Mul E] [Zero E] (L : ℕ) (c : E) (p : List E) :
    (polyScale L c p).length = L := by simp [polyScale]

/-- Coefficient lookup for `polyScale L c p`. -/
theorem getD_polyScale {E : Type*} [Mul E] [Zero E] (L : ℕ) (c : E) (p : List E) (k : ℕ) :
    (polyScale L c p).getD k 0 = if k < L then c * p.getD k 0 else 0 := by
  by_cases hk : k < L
  · simp only [hk, ↓reduceIte]
    rw [getD_of_lt _ 0 (by rw [length_polyScale]; exact hk)]
    simp [polyScale]
  · simp only [hk, ↓reduceIte]
    rw [getD_of_ge _ 0 (by rw [length_polyScale]; omega)]

/-- Fixed-length polynomial summation modulo `X ^ L`. -/
@[expose]
def polySum {E : Type*} [Add E] [Zero E] (L : ℕ) (ps : List (List E)) : List E :=
  ps.foldl (polyAdd L) (List.replicate L 0)

/-- `polySum L ps` has exact length `L`. -/
@[simp]
theorem length_polySum {E : Type*} [Add E] [Zero E] (L : ℕ) (ps : List (List E)) :
    (polySum L ps).length = L := by
  have hfold : ∀ (acc : List E), acc.length = L → (ps.foldl (polyAdd L) acc).length = L := by
    intro acc hacc
    induction ps generalizing acc with
    | nil => exact hacc
    | cons p ps ih => exact ih (polyAdd L acc p) (length_polyAdd L acc p)
  exact hfold (List.replicate L 0) List.length_replicate

/-- Coefficient lookup for `polySum L ps`. -/
theorem getD_polySum {E : Type*} [AddMonoid E] (L : ℕ) (ps : List (List E)) (k : ℕ) :
    (polySum L ps).getD k 0 = if k < L then (ps.map fun p => p.getD k 0).sum else 0 := by
  by_cases hk : k < L
  · simp only [hk, ↓reduceIte]
    have hfold : ∀ (xs : List (List E)) (acc : List E),
        (xs.foldl (polyAdd L) acc).getD k 0 =
          acc.getD k 0 + (xs.map fun p => p.getD k 0).sum := by
      intro xs
      induction xs with
      | nil =>
        intro acc
        simp only [List.foldl_nil, List.map_nil, List.sum_nil, add_zero]
      | cons p xs ih =>
        intro acc
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        rw [ih (polyAdd L acc p), getD_polyAdd]
        simp only [hk, ↓reduceIte, add_assoc]
    rw [polySum, hfold ps (List.replicate L 0)]
    rw [getD_of_lt _ 0 (by simp only [List.length_replicate]; exact hk), List.getElem_replicate,
      zero_add]
  · simp only [hk, ↓reduceIte]
    rw [getD_of_ge _ 0 (by rw [length_polySum]; omega)]

/-- Exactness of `polySum L ps` when every summand vanishes from degree `L` onward. -/
theorem listToPoly_polySum {E : Type*} [Semiring E] {L : ℕ} {ps : List (List E)}
    (hdeg : ∀ p ∈ ps, ∀ k : ℕ, L ≤ k → p.getD k 0 = 0) :
    listToPoly (polySum L ps) = (ps.map listToPoly).sum := by
  ext k
  rw [coeff_listToPoly, getD_polySum]
  have hcoeff : ∀ (xs : List (List E)),
      ((xs.map listToPoly).sum).coeff k = (xs.map fun p => p.getD k 0).sum := by
    intro xs
    induction xs with
    | nil => simp only [List.map_nil, List.sum_nil, Polynomial.coeff_zero]
    | cons p xs ih =>
      simp only [List.map_cons, List.sum_cons, Polynomial.coeff_add, coeff_listToPoly, ih]
  rw [hcoeff ps]
  split_ifs with hk
  · rfl
  · symm
    have hk_ge : L ≤ k := Nat.le_of_not_lt hk
    induction ps with
    | nil => simp only [List.map_nil, List.sum_nil]
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [hdeg p List.mem_cons_self k hk_ge, zero_add]
      exact ih fun q hq => hdeg q (List.mem_cons_of_mem p hq)

/-- Fixed-length truncated polynomial / power series multiplication modulo `X ^ L`. -/
@[expose]
def polyMulTrunc {E : Type*} [Semiring E] (L : ℕ) (p q : List E) : List E :=
  (List.range L).map fun k =>
    ((List.range (k + 1)).map fun i => p.getD i 0 * q.getD (k - i) 0).sum

/-- `polyMulTrunc L p q` has exact length `L`. -/
theorem length_polyMulTrunc {E : Type*} [Semiring E] (L : ℕ) (p q : List E) :
    (polyMulTrunc L p q).length = L := by simp [polyMulTrunc]

/-- Coefficient lookup for `polyMulTrunc L p q` against `listToPoly p * listToPoly q`. -/
theorem getD_polyMulTrunc {E : Type*} [Semiring E] (L : ℕ) (p q : List E) (k : ℕ) :
    (polyMulTrunc L p q).getD k 0 =
      if k < L then ((listToPoly p) * (listToPoly q)).coeff k else 0 := by
  by_cases hk : k < L
  · simp only [hk, ↓reduceIte]
    rw [getD_of_lt _ 0 (by rw [length_polyMulTrunc]; exact hk)]
    simp only [polyMulTrunc, List.getElem_map, List.getElem_range]
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (listToPoly p).coeff i * (listToPoly q).coeff j) k]
    rw [list_sum_map_range]
    refine Finset.sum_congr rfl fun i _ => by rw [coeff_listToPoly, coeff_listToPoly]
  · simp only [hk, ↓reduceIte]
    rw [getD_of_ge _ 0 (by rw [length_polyMulTrunc]; omega)]

/-- Exactness of `polyMulTrunc L p q` when `listToPoly p * listToPoly q` has degree `< L`. -/
theorem listToPoly_polyMulTrunc_of_lt {E : Type*} [Semiring E] {L : ℕ} {p q : List E}
    (hdeg : ∀ k : ℕ, L ≤ k → ((listToPoly p) * (listToPoly q)).coeff k = 0) :
    listToPoly (polyMulTrunc L p q) = listToPoly p * listToPoly q := by
  ext k
  rw [coeff_listToPoly, getD_polyMulTrunc]
  split_ifs with hk
  · rfl
  · exact (hdeg k (Nat.le_of_not_lt hk)).symm

/-- Horner evaluation of a coefficient list at `α : E`. -/
@[expose]
def polyEval {E : Type*} [Semiring E] (α : E) (p : List E) : E :=
  p.foldr (fun c acc => c + α * acc) 0

/-- Reverse-fold expression for `polyEval α p`. -/
theorem polyEval_eq_foldl_reverse {E : Type*} [Semiring E] (α : E) (p : List E) :
    polyEval α p = p.reverse.foldl (fun acc c => c + α * acc) 0 := by
  simp only [polyEval, List.foldl_reverse]

/-- `polyEval α p` agrees with `(listToPoly p).eval α`. -/
theorem polyEval_eq_eval_listToPoly {E : Type*} [CommSemiring E] (α : E) :
    ∀ p : List E, polyEval α p = (listToPoly p).eval α
  | [] => by simp [polyEval, listToPoly]
  | c :: cs => by
    change c + α * polyEval α cs = (Polynomial.C c + Polynomial.X * listToPoly cs).eval α
    rw [polyEval_eq_eval_listToPoly α cs]
    simp

/-- Evaluation of the formal derivative `p'(α)` from a coefficient list. -/
@[expose]
def polyDerivEval {E : Type*} [Semiring E] (α : E) (p : List E) : E :=
  polyEval α ((p.tail.zipIdx).map fun q => ((q.snd + 1 : ℕ) : E) * q.fst)

/-- `polyDerivEval α p` agrees with `(listToPoly p).derivative.eval α`. -/
theorem polyDerivEval_eq_eval_derivative {E : Type*} [CommSemiring E] (α : E) (p : List E) :
    polyDerivEval α p = (listToPoly p).derivative.eval α := by
  rw [polyDerivEval, polyEval_eq_eval_listToPoly]
  congr 1
  ext k
  rw [coeff_listToPoly, Polynomial.coeff_derivative, coeff_listToPoly]
  cases p with
  | nil => simp
  | cons c cs =>
    simp only [List.tail_cons]
    by_cases hk : k < cs.length
    · rw [getD_of_lt _ 0 (by simp [hk]), getD_of_lt (c :: cs) 0 (by simp [hk])]
      simp only [List.getElem_map, List.getElem_zipIdx, zero_add, Nat.cast_add, Nat.cast_one,
        List.getElem_cons_succ]
      exact mul_comm _ _
    · rw [getD_of_ge _ 0 (by simp only [List.length_map, List.length_zipIdx]; omega),
        getD_of_ge (c :: cs) 0 (by simp only [List.length_cons]; omega)]
      simp

/-- Multiply a polynomial by `X - C α` truncated to length `L`. -/
@[expose]
def polyMulLinTrunc {E : Type*} [Ring E] (L : ℕ) (α : E) (p : List E) : List E :=
  (List.range L).map fun k =>
    (if k = 0 then 0 else p.getD (k - 1) 0) - α * p.getD k 0

/-- `polyMulLinTrunc L α p` has exact length `L`. -/
theorem length_polyMulLinTrunc {E : Type*} [Ring E] (L : ℕ) (α : E) (p : List E) :
    (polyMulLinTrunc L α p).length = L := by simp [polyMulLinTrunc]

/-- Exactness of `polyMulLinTrunc L α p` when `(X - C α) * listToPoly p` has degree `< L`. -/
theorem listToPoly_polyMulLinTrunc {E : Type*} [Ring E] {L : ℕ} (α : E) {p : List E}
    (hdeg : ∀ k : ℕ, L ≤ k → ((X - C α) * listToPoly p).coeff k = 0) :
    listToPoly (polyMulLinTrunc L α p) = (X - C α) * listToPoly p := by
  ext k
  rw [coeff_listToPoly]
  by_cases hk : k < L
  · rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [length_polyMulLinTrunc]; exact hk), Option.getD_some]
    simp only [polyMulLinTrunc, List.getElem_map, List.getElem_range]
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, coeff_listToPoly]
    cases k with
    | zero => simp
    | succ k => simp [Polynomial.coeff_X_mul, coeff_listToPoly]
  · rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by rw [length_polyMulLinTrunc]; omega), Option.getD_none]
    exact (hdeg k (Nat.le_of_not_lt hk)).symm

private def polyDivLinStep {E : Type*} [Ring E] (α : E) (st : List E × E) (c : E) :
    List E × E :=
  ((c + α * st.snd) :: st.fst, c + α * st.snd)

/-- Exact Ruffini / Horner division by `X - C α` on a fixed-length coefficient list `p` of length
`L`, producing a coefficient list `q` of exact length `L` such that when
`(listToPoly p).eval α = 0`, `(X - C α) * listToPoly q = listToPoly p`. -/
@[expose]
def polyDivLin {E : Type*} [Ring E] (L : ℕ) (α : E) (p : List E) : List E :=
  let rev := (padTrunc L p).reverse
  let coeffs := (rev.foldl (fun st c => ((c + α * st.snd) :: st.fst, c + α * st.snd)) ([], 0)).fst
  padTrunc L coeffs.tail

/-- `polyDivLin L α p` has exact length `L`. -/
theorem length_polyDivLin {E : Type*} [Ring E] (L : ℕ) (α : E) (p : List E) :
    (polyDivLin L α p).length = L := by simp [polyDivLin]

/-- Exactness of Ruffini division `polyDivLin L α p` when `(listToPoly p).eval α = 0`. -/
theorem listToPoly_polyDivLin {E : Type*} [CommRing E] {L : ℕ} (α : E) {p : List E}
    (hlen : p.length ≤ L) (hroot : (listToPoly p).eval α = 0) :
    (X - C α) * listToPoly (polyDivLin L α p) = listToPoly p := by
  have hpad : listToPoly (padTrunc L p) = listToPoly p := by
    ext k
    rw [coeff_listToPoly, coeff_listToPoly, getD_padTrunc]
    split_ifs with hk
    · rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
  rw [← hpad] at hroot ⊢
  set u := padTrunc L p
  have hu_len : u.length = L := length_padTrunc L p
  have hinv : ∀ (l : List E),
      let res := l.reverse.foldl (polyDivLinStep α) ([], 0)
      res.fst.length = l.length ∧
      res.snd = (listToPoly l).eval α ∧
      (X - C α) * listToPoly res.fst.tail + C res.snd = listToPoly l := by
    intro l
    induction l with
    | nil => simp [listToPoly]
    | cons c cs ih =>
      simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨hlen_cs, hval_cs, hdiv_cs⟩ := ih
      set r0 := cs.reverse.foldl (polyDivLinStep α) ([], 0)
      have hhead : r0.fst.length = cs.length := hlen_cs
      have hr0_poly : listToPoly r0.fst = C r0.snd + X * listToPoly r0.fst.tail := by
        cases cs with
        | nil => simp [r0, listToPoly]
        | cons c' cs' =>
          have hcons : r0.fst = r0.snd :: r0.fst.tail := by simp [r0, polyDivLinStep]
          conv_lhs => rw [hcons]
          rfl
      refine ⟨by simp [polyDivLinStep, hhead], ?_, ?_⟩
      · simp [polyDivLinStep, listToPoly, hval_cs]
      · simp only [polyDivLinStep, List.tail_cons]
        rw [hr0_poly]
        have h1 : (X - C α) * (C r0.snd + X * listToPoly r0.fst.tail) + C (c + α * r0.snd) =
            C c + X * ((X - C α) * listToPoly r0.fst.tail + C r0.snd) := by
          simp only [map_add, map_mul]; ring
        rw [h1, hdiv_cs]
        rfl
  obtain ⟨hlen_u, hval_u, hdiv_u⟩ := hinv u
  have htail_len : (u.reverse.foldl (polyDivLinStep α) ([], 0)).fst.tail.length ≤ L := by
    rw [List.length_tail, hlen_u, hu_len]; exact Nat.sub_le L 1
  have hstep_eq : ∀ (xs : List E) (st : List E × E),
      xs.foldl (fun s c => ((c + α * s.snd) :: s.fst, c + α * s.snd)) st =
        xs.foldl (polyDivLinStep α) st := fun xs => by
    induction xs with
    | nil => intro _; rfl
    | cons _ _ ih => intro _; exact ih _
  have hpad_tail : listToPoly (polyDivLin L α p) =
      listToPoly (u.reverse.foldl (polyDivLinStep α) ([], 0)).fst.tail := by
    ext k
    rw [polyDivLin, hstep_eq, coeff_listToPoly, coeff_listToPoly, getD_padTrunc]
    split_ifs with hk
    · rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
  rw [hpad_tail]
  rw [hval_u, hroot, map_zero, add_zero] at hdiv_u
  exact hdiv_u

end PolynomialPrimitives

/-! ### 2. Fixed-Length Truncated Power Series Operations -/

section TruncatedSeriesPrimitives

/-- Truncated power series unit `1` of length `N`. -/
@[expose]
def psOne {E : Type*} [Zero E] [One E] (N : ℕ) : List E :=
  (List.range N).map fun k => if k = 0 then 1 else 0

/-- `psOne N` has exact length `N`. -/
@[simp]
theorem length_psOne {E : Type*} [Zero E] [One E] (N : ℕ) : (psOne (E := E) N).length = N := by
  simp [psOne]

/-- Coefficient lookup for `psOne N`. -/
theorem getD_psOne {E : Type*} [Zero E] [One E] (N : ℕ) (k : ℕ) :
    (psOne (E := E) N).getD k 0 = if k < N then (if k = 0 then 1 else 0) else 0 := by
  by_cases hk : k < N
  · simp only [hk, ↓reduceIte]
    rw [getD_of_lt _ 0 (by rw [length_psOne]; exact hk)]
    simp [psOne]
  · simp only [hk, ↓reduceIte]
    rw [getD_of_ge _ 0 (by rw [length_psOne]; omega)]

/-- The truncated power series `T` of length `N`. -/
@[expose]
def psVarT (E : Type*) [Zero E] [One E] (N : ℕ) : List E :=
  (List.range N).map fun k => if k = 1 then 1 else 0

/-- `psVarT E N` has exact length `N`. -/
@[simp]
theorem length_psVarT (E : Type*) [Zero E] [One E] (N : ℕ) : (psVarT E N).length = N := by
  simp [psVarT]

/-- Coefficient lookup for `psVarT E N`. -/
theorem getD_psVarT (E : Type*) [Zero E] [One E] (N : ℕ) (k : ℕ) :
    (psVarT E N).getD k 0 = if k < N then (if k = 1 then 1 else 0) else 0 := by
  by_cases hk : k < N
  · simp only [hk, ↓reduceIte]
    rw [getD_of_lt _ 0 (by rw [length_psVarT]; exact hk)]
    simp [psVarT]
  · simp only [hk, ↓reduceIte]
    rw [getD_of_ge _ 0 (by rw [length_psVarT]; omega)]

/-- Fixed-length truncated power `f ^ k mod T ^ N`. -/
@[expose]
def psPowTrunc {E : Type*} [Semiring E] (N : ℕ) (f : List E) : ℕ → List E
  | 0 => psOne N
  | k + 1 => polyMulTrunc N f (psPowTrunc N f k)

/-- `psPowTrunc N f 0 = psOne N`. -/
theorem psPowTrunc_zero {E : Type*} [Semiring E] (N : ℕ) (f : List E) :
    psPowTrunc N f 0 = psOne N := rfl

/-- `psPowTrunc N f (k + 1) = polyMulTrunc N f (psPowTrunc N f k)`. -/
theorem psPowTrunc_succ {E : Type*} [Semiring E] (N : ℕ) (f : List E) (k : ℕ) :
    psPowTrunc N f (k + 1) = polyMulTrunc N f (psPowTrunc N f k) := rfl

/-- `psPowTrunc N f k` has exact length `N`. -/
@[simp]
theorem length_psPowTrunc {E : Type*} [Semiring E] (N : ℕ) (f : List E) (k : ℕ) :
    (psPowTrunc N f k).length = N := by
  cases k with
  | zero => exact length_psOne N
  | succ k => exact length_polyMulTrunc N f _

/-- `Q`-th Frobenius power `∑ c_i ^ Q T ^ (Q i) mod T ^ N` (which equals `f ^ Q mod T ^ N` when
`Q` is a power of the prime characteristic of `E`): index `k` gets `(f[k / Q]) ^ Q` if `Q ∣ k` and
`0` otherwise. -/
@[expose]
def psPowQTrunc {E : Type*} [Semiring E] (N Q : ℕ) (f : List E) : List E :=
  (List.range N).map fun k => if k % Q = 0 then (f.getD (k / Q) 0) ^ Q else 0

/-- `psPowQTrunc N Q f` has exact length `N`. -/
theorem length_psPowQTrunc {E : Type*} [Semiring E] (N Q : ℕ) (f : List E) :
    (psPowQTrunc N Q f).length = N := by simp [psPowQTrunc]

/-- Coefficient lookup for `psPowQTrunc N Q f`. -/
theorem getD_psPowQTrunc {E : Type*} [Semiring E] (N Q : ℕ) (f : List E) (k : ℕ) :
    (psPowQTrunc N Q f).getD k 0 =
      if k < N then (if k % Q = 0 then (f.getD (k / Q) 0) ^ Q else 0) else 0 := by
  by_cases hk : k < N
  · simp only [hk, ↓reduceIte]
    rw [getD_of_lt _ 0 (by rw [length_psPowQTrunc]; exact hk)]
    simp [psPowQTrunc]
  · simp only [hk, ↓reduceIte]
    rw [getD_of_ge _ 0 (by rw [length_psPowQTrunc]; omega)]

/-- One step of iterative inversion `h ↦ trunc N (1 - g * h)` for `1 + g` (`g[0] = 0`). -/
@[expose]
def psInvStep {E : Type*} [Ring E] (N : ℕ) (g h : List E) : List E :=
  polySub N (psOne N) (polyMulTrunc N g h)

/-- `psInvStep N g h` has exact length `N`. -/
@[simp]
theorem length_psInvStep {E : Type*} [Ring E] (N : ℕ) (g h : List E) :
    (psInvStep N g h).length = N :=
  length_polySub N _ _

/-- Constructive truncated power series inverse `(1 + g)⁻¹ mod T^N` when `g[0] = 0`:
`N` iterations of `h ↦ 1 - g * h` starting from `1`. -/
@[expose]
def psInvOnePlus {E : Type*} [Ring E] (N : ℕ) (g : List E) : List E :=
  (psInvStep N g)^[N] (psOne N)

/-- `psInvOnePlus N g` has exact length `N`. -/
theorem length_psInvOnePlus {E : Type*} [Ring E] (N : ℕ) (g : List E) :
    (psInvOnePlus N g).length = N := by
  have hstep : ∀ (t : ℕ) (h : List E), h.length = N → ((psInvStep N g)^[t] h).length = N := by
    intro t
    induction t with
    | zero => intro h hh; simpa using hh
    | succ t _ =>
      intro h _
      rw [Function.iterate_succ_apply']
      simp [psInvStep, polySub]
  exact hstep N (psOne N) (length_psOne N)

/-- Exactness of `psInvOnePlus N g`: when `g.getD 0 0 = 0`,
`(1 + g) * psInvOnePlus N g ≡ 1 mod T ^ N`. -/
theorem psInvOnePlus_spec {E : Type*} [CommRing E] (N : ℕ) {g : List E} (hg0 : g.getD 0 0 = 0) :
    ∀ k : ℕ, k < N →
      (polyMulTrunc N (polyAdd N (psOne N) g) (psInvOnePlus N g)).getD k 0 =
        if k = 0 then 1 else 0 := by
  have hinv : ∀ t : ℕ, t ≤ N → ∀ k : ℕ, k < t →
      (polyMulTrunc N (polyAdd N (psOne N) g) ((psInvStep N g)^[t] (psOne N))).getD k 0 =
        if k = 0 then 1 else 0 := by
    intro t
    induction t with
    | zero => intro _ k hk; omega
    | succ t ih =>
      intro htN k hk
      set h := (psInvStep N g)^[t] (psOne N)
      have hsucc : (psInvStep N g)^[t + 1] (psOne N) =
        polySub N (psOne N) (polyMulTrunc N g h) := by
        rw [Function.iterate_succ_apply']; rfl
      rw [hsucc, getD_polyMulTrunc]
      simp only [hk.trans_le htN, ↓reduceIte]
      have h1g : ∀ j : ℕ, j < N → (listToPoly (polyAdd N (psOne N) g)).coeff j =
          (if j = 0 then 1 else 0) + g.getD j 0 := by
        intro j hj
        rw [coeff_listToPoly, getD_of_lt _ 0 (by simp [polyAdd, hj])]
        simp only [polyAdd, List.getElem_map, List.getElem_range]
        congr 1
        rw [getD_of_lt _ 0 (by rw [length_psOne]; exact hj)]
        simp [psOne]
      have hsub : ∀ j : ℕ, j < N →
          (listToPoly (polySub N (psOne N) (polyMulTrunc N g h))).coeff j =
            (if j = 0 then 1 else 0) - ((listToPoly g) * (listToPoly h)).coeff j := by
        intro j hj
        rw [coeff_listToPoly, getD_of_lt _ 0 (by simp [polySub, hj])]
        simp only [polySub, List.getElem_map, List.getElem_range]
        rw [getD_polyMulTrunc]
        simp only [hj, ↓reduceIte]
        congr 1
        rw [getD_of_lt _ 0 (by rw [length_psOne]; exact hj)]
        simp [psOne]
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => (listToPoly (polyAdd N (psOne N) g)).coeff i *
          (listToPoly (polySub N (psOne N) (polyMulTrunc N g h))).coeff j) k]
      have hsum_eq : ∑ i ∈ Finset.range (k + 1),
          (listToPoly (polyAdd N (psOne N) g)).coeff i *
            (listToPoly (polySub N (psOne N) (polyMulTrunc N g h))).coeff (k - i) =
          (if k = 0 then 1 else 0) -
            ∑ i ∈ Finset.range (k + 1),
              g.getD i 0 * ((listToPoly (polyAdd N (psOne N) g) * listToPoly h).coeff (k - i) -
                if k - i = 0 then 1 else 0) := by
        have hstep1 : ∑ i ∈ Finset.range (k + 1),
            (listToPoly (polyAdd N (psOne N) g)).coeff i *
              (listToPoly (polySub N (psOne N) (polyMulTrunc N g h))).coeff (k - i) =
            ∑ i ∈ Finset.range (k + 1),
              ((if i = 0 then (1 : E) else 0) + g.getD i 0) *
                ((if k - i = 0 then 1 else 0) - (listToPoly g * listToPoly h).coeff (k - i)) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [h1g i (by omega), hsub (k - i) (by omega)]
        rw [hstep1]
        have hexp : ∀ i ∈ Finset.range (k + 1),
            ((if i = 0 then (1 : E) else 0) + g.getD i 0) *
              ((if k - i = 0 then 1 else 0) - (listToPoly g * listToPoly h).coeff (k - i)) =
            (if i = 0 then (if k = 0 then 1 else 0) else 0) +
              (if i = 0 then -(listToPoly g * listToPoly h).coeff k else 0) +
              (g.getD i 0 * (if k - i = 0 then 1 else 0) -
                g.getD i 0 * (listToPoly g * listToPoly h).coeff (k - i)) := by
          intro i _
          by_cases h1 : i = 0
          · subst h1
            by_cases h2 : k = 0
            · subst h2; simp only [Nat.sub_zero, ↓reduceIte]; ring
            · simp only [Nat.sub_zero, ↓reduceIte, h2]; ring
          · by_cases h2 : k - i = 0
            · simp only [h1, h2, ↓reduceIte]; ring
            · simp only [h1, h2, ↓reduceIte]; ring
        rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib]
        have h0_mem : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.succ_pos k)
        rw [Finset.sum_ite_eq' _ _ (fun _ => if k = 0 then (1 : E) else 0),
          Finset.sum_ite_eq' _ _ (fun _ => -(listToPoly g * listToPoly h).coeff k)]
        simp only [h0_mem, ↓reduceIte]
        have hgh_k : (listToPoly g * listToPoly h).coeff k =
            ∑ i ∈ Finset.range (k + 1), g.getD i 0 * (listToPoly h).coeff (k - i) := by
          rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => (listToPoly g).coeff i * (listToPoly h).coeff j) k]
          refine Finset.sum_congr rfl fun i _ => by rw [coeff_listToPoly]
        have h1gh : ∀ j : ℕ, j < N →
            (listToPoly (polyAdd N (psOne N) g) * listToPoly h).coeff j =
              (listToPoly h).coeff j + (listToPoly g * listToPoly h).coeff j := by
          intro j hj
          rw [Polynomial.coeff_mul, Polynomial.coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun a b => (listToPoly (polyAdd N (psOne N) g)).coeff a * (listToPoly h).coeff b) j,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun a b => (listToPoly g).coeff a * (listToPoly h).coeff b) j]
          have hadd_sum : ∑ a ∈ Finset.range (j + 1),
              (listToPoly (polyAdd N (psOne N) g)).coeff a * (listToPoly h).coeff (j - a) =
              ∑ a ∈ Finset.range (j + 1),
                ((if a = 0 then 1 else 0) * (listToPoly h).coeff (j - a) +
                  g.getD a 0 * (listToPoly h).coeff (j - a)) := by
            refine Finset.sum_congr rfl fun a ha => ?_
            have haj : a ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
            rw [h1g a (by omega), add_mul]
          rw [hadd_sum, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.sum_eq_single 0]
            · simp
            · intro a _ ha0; simp only [ha0, ↓reduceIte, zero_mul]
            · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos j)) h0
          · refine Finset.sum_congr rfl fun a _ => by simp only [coeff_listToPoly]
        rw [hgh_k]
        have hcomb : ∑ i ∈ Finset.range (k + 1),
            g.getD i 0 * ((listToPoly (polyAdd N (psOne N) g) * listToPoly h).coeff (k - i) -
              if k - i = 0 then 1 else 0) =
            ∑ i ∈ Finset.range (k + 1),
              (g.getD i 0 * (listToPoly h).coeff (k - i) +
                g.getD i 0 * (listToPoly g * listToPoly h).coeff (k - i) -
                g.getD i 0 * (if k - i = 0 then 1 else 0)) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [h1gh (k - i) (by omega)]; ring
        rw [hcomb, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        ring
      rw [hsum_eq]
      have hzero : ∑ i ∈ Finset.range (k + 1),
          g.getD i 0 * ((listToPoly (polyAdd N (psOne N) g) * listToPoly h).coeff (k - i) -
            if k - i = 0 then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        by_cases hi0 : i = 0
        · subst hi0; rw [hg0, zero_mul]
        · have hki_lt : k - i < t := by
            have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi); omega
          have hih := ih (by omega) (k - i) hki_lt
          rw [getD_polyMulTrunc] at hih
          simp only [show k - i < N by omega, ↓reduceIte] at hih
          rw [hih, sub_self, mul_zero]
      rw [hzero, sub_zero]
  exact hinv N le_rfl

/-- One step of the truncated Artin–Schreier solver `f ↦ r - f ^ Q` modulo `T ^ N`. -/
@[expose]
def psASStep {E : Type*} [Ring E] (N Q : ℕ) (r f : List E) : List E :=
  polySub N r (psPowQTrunc N Q f)

/-- `psASStep N Q r f` has exact length `N`. -/
@[simp]
theorem length_psASStep {E : Type*} [Ring E] (N Q : ℕ) (r f : List E) :
    (psASStep N Q r f).length = N :=
  length_polySub N _ _

/-- Constructive Artin–Schreier coefficient recurrence solver (`N` iterations of
`f ↦ r - psPowQTrunc N Q f` starting from `0`, solving `f ^ Q + f ≡ r mod T ^ N` when `1 < Q`,
`r[0] = 0`, and `Q` is a power of the prime characteristic of `E`). -/
@[expose]
def psSolveAS {E : Type*} [Ring E] (N Q : ℕ) (r : List E) : List E :=
  (psASStep N Q r)^[N] (List.replicate N 0)

/-- `psSolveAS N Q r` has exact length `N`. -/
theorem length_psSolveAS {E : Type*} [Ring E] (N Q : ℕ) (r : List E) :
    (psSolveAS N Q r).length = N := by
  have hstep : ∀ (t : ℕ) (f : List E), f.length = N → ((psASStep N Q r)^[t] f).length = N := by
    intro t
    induction t with
    | zero => intro f hf; simpa using hf
    | succ t _ =>
      intro f _
      rw [Function.iterate_succ_apply']
      simp [psASStep, polySub]
  exact hstep N _ (by simp)

/-- Exactness of `psSolveAS N Q r`: when `1 < Q` and `r.getD 0 0 = 0`, the returned list `f`
satisfies `f[0] = 0` and for all `k < N`, `f[k] + (if Q ∣ k then f[k/Q]^Q else 0) = r[k]`. -/
theorem psSolveAS_spec {E : Type*} [CommRing E] {N Q : ℕ} (hQ : 1 < Q) {r : List E}
    (hr0 : r.getD 0 0 = 0) :
    let f := psSolveAS N Q r
    f.getD 0 0 = 0 ∧
    ∀ k : ℕ, k < N →
      f.getD k 0 + (if k % Q = 0 then (f.getD (k / Q) 0) ^ Q else 0) = r.getD k 0 := by
  have hinv : ∀ t : ℕ, t ≤ N →
      let f := (psASStep N Q r)^[t] (List.replicate N 0)
      f.getD 0 0 = 0 ∧
      ∀ k : ℕ, k < t →
        f.getD k 0 + (if k % Q = 0 then (f.getD (k / Q) 0) ^ Q else 0) = r.getD k 0 := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨?_, fun _ hk => by omega⟩
      cases N <;> simp only [Function.iterate_zero, id_eq, List.getD_eq_getElem?_getD,
        List.replicate_zero, List.replicate_succ, List.getElem?_nil, List.getElem?_cons_zero,
        Option.getD_none, Option.getD_some]
    | succ t ih =>
      intro htN
      obtain ⟨h0_prev, hrec_prev⟩ := ih (by omega)
      set f_prev := (psASStep N Q r)^[t] (List.replicate N 0)
      set f := polySub N r (psPowQTrunc N Q f_prev)
      have hf_eq : (psASStep N Q r)^[t + 1] (List.replicate N 0) = f := by
        rw [Function.iterate_succ_apply']; rfl
      rw [hf_eq]
      have hf_get : ∀ k : ℕ, k < N →
          f.getD k 0 = r.getD k 0 - (if k % Q = 0 then (f_prev.getD (k / Q) 0) ^ Q else 0) := by
        intro k hk
        rw [getD_of_lt _ 0 (by simp [f, polySub, hk])]
        simp only [f, polySub, List.getElem_map, List.getElem_range]
        rw [getD_psPowQTrunc]
        simp only [hk, ↓reduceIte]
      have hf0 : f.getD 0 0 = 0 := by
        rw [hf_get 0 (by omega), Nat.zero_mod]
        simp only [↓reduceIte, Nat.zero_div, h0_prev, zero_pow (by omega : Q ≠ 0), hr0, sub_zero]
      have hagree : ∀ k : ℕ, k < t → f.getD k 0 = f_prev.getD k 0 := by
        intro k
        induction k using Nat.strong_induction_on with
        | ind k _ =>
          intro hkt
          have hkN : k < N := by omega
          rw [hf_get k hkN]
          have hpr := hrec_prev k hkt
          linear_combination -hpr
      refine ⟨hf0, fun k hk => ?_⟩
      have hkN : k < N := by omega
      rw [hf_get k hkN]
      by_cases hmod : k % Q = 0
      · simp only [hmod, ↓reduceIte]
        by_cases hk0 : k = 0
        · subst hk0; rw [Nat.zero_div, hf0, h0_prev]; ring
        · have hdiv_lt : k / Q < t := by
            have : k / Q < k := Nat.div_lt_self (Nat.pos_of_ne_zero hk0) hQ
            omega
          rw [hagree (k / Q) hdiv_lt]
          ring
      · simp only [hmod, ↓reduceIte]; ring
  exact hinv N le_rfl

end TruncatedSeriesPrimitives

end PaperLib.PowerSeries
