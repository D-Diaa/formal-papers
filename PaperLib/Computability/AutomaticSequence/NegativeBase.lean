module

public import PaperLib.Computability.AutomaticSequence.Basic
public import PaperLib.NumberTheory.Polynomial.CanonicalNumberSystem.NegativeBase
public import Mathlib.Computability.DFA

import PaperLib.Computability.AutomaticSequence.Decimation
import Mathlib.Computability.NFA
import Mathlib.Data.Fintype.Powerset
import TauCeti.Computability.AutomaticSequence.ReadingDirection
import TauCeti.Data.Nat.Digits

/-!
# Bi-Infinite `(-k)`-Automatic Sequences and Base Conversion

For an integer base `-k` with `k ≥ 2`, every integer `n : ℤ` admits a unique canonical
most-significant-digit-first expansion `PaperLib.Int.negRadixWord k n : List (Fin k)` without
leading zeros (`[]` for `n = 0`), and every word `w : List (Fin k)` evaluates in base `-k` to
`PaperLib.Int.negRadixWordVal k w : ℤ`, invariant under prepending leading zeros.

A bi-infinite sequence `a : ℤ → Δ` is `(-k)`-automatic
(`PaperLib.AutomaticSequence.IsNegBaseAutomatic k a`) if there exists a finite-state deterministic
automaton with output `M : TauCeti.DFAO (Fin k) σ Δ` such that `M.output (M.eval w) = a n` for
every `n : ℤ` and every word `w : List (Fin k)` (with or without leading zeros) evaluating to `n`.

## Main definitions

* `PaperLib.Int.negRadixVal`, `PaperLib.Int.negRadixWordVal`, `PaperLib.Int.negRadixWord`:
  most-significant-digit-first base-`(-k)` evaluation and canonical words.
* `PaperLib.AutomaticSequence.IsNegBaseAutomatic`: bi-infinite `(-k)`-automatic sequences on `ℤ`.
* `PaperLib.AutomaticSequence.negBaseConvStep`, `PaperLib.AutomaticSequence.negBaseConvDFA`,
  `PaperLib.AutomaticSequence.negBaseNegConvDFA`, `PaperLib.AutomaticSequence.NegConvInv`:
  the 5-state (6-state with sink) base-`k` to base-`(-k)` conversion DFAs and state invariant.

## Main results

* `PaperLib.Int.natAbs_negRadixWordVal_lt`, `PaperLib.Int.negRadixWordVal_negRadixWord`,
  `PaperLib.Int.exists_replicate_zero_append_negRadixWord`,
  `PaperLib.Int.negRadixWordVal_eq_iff`,
  `PaperLib.Int.length_negRadixWord_natCast_le`,
  `PaperLib.Int.length_negRadixWord_neg_natCast_le`: magnitude bounds, `↔` uniqueness up to
  leading zeros, and sharp base-`k`-to-base-`(-k)` length bounds.
* `PaperLib.Nat.ofDigits_reverse_lt`, `PaperLib.Nat.ofDigits_reverse_append_singleton`:
  most-significant-digit-first base-`k` magnitude bounds and append evaluation.
* `PaperLib.DFAO.isNegBaseAutomatic`,
  `PaperLib.AutomaticSequence.isNegBaseAutomatic_iff_canonical`,
  `PaperLib.AutomaticSequence.IsNegBaseAutomatic.map`,
  `PaperLib.AutomaticSequence.IsNegBaseAutomatic.prodMk`,
  `PaperLib.AutomaticSequence.IsNegBaseAutomatic.map₂`,
  `PaperLib.AutomaticSequence.isNegBaseAutomatic_const`,
  `PaperLib.AutomaticSequence.IsNegBaseAutomatic.ite`,
  `PaperLib.AutomaticSequence.isNegBaseAutomatic_join`,
  `PaperLib.AutomaticSequence.IsNegBaseAutomatic.finite_range`,
  `PaperLib.AutomaticSequence.isNegBaseAutomatic_iff_finite_range_and_forall_decide_eq`:
  canonical normalization, closure properties, and finite-range fiber characterization.
* `PaperLib.AutomaticSequence.negBaseConvDFA_eval_iff`,
  `PaperLib.AutomaticSequence.mem_accepts_negBaseConvDFA_iff`,
  `PaperLib.AutomaticSequence.mem_accepts_negBaseNegConvDFA_iff`: exact 5-state characterization
  and full equal-length acceptance equivalence of the conversion automata.
* `PaperLib.AutomaticSequence.IsNegBaseAutomatic.split_natCast`,
  `PaperLib.AutomaticSequence.IsNegBaseAutomatic.split_neg_natCast`,
  `PaperLib.IsAutomatic.rsplit_nonneg`, `PaperLib.IsAutomatic.rsplit_nonpos`,
  `PaperLib.AutomaticSequence.isNegBaseAutomatic_piecewise`: general `split`, `rsplit`, and
  two-ray gluing theorems bridging `PaperLib.AutomaticSequence.IsNegBaseAutomatic k` on `ℤ` and
  `TauCeti.IsAutomatic k` on `ℕ`.

## References

* Jean-Paul Allouche and Jeffrey Shallit, *Automatic Sequences: Theory, Applications,
  Generalizations*, Cambridge University Press, 2003, DOI:10.1017/cbo9780511546563.
* Christiane Frougny and Anna Chiara Lai, *Negative bases and automata*, Discrete Mathematics &
  Theoretical Computer Science (2011), DOI:10.46298/dmtcs.538.
* Jeffrey Shallit, *The Logical Approach to Automatic Sequences*, Cambridge University Press,
  2022, DOI:10.1017/9781108775267.
-/

public section

/-! ### 1. Most-Significant-Digit-First Base-`(-k)` Evaluation and Canonical Words -/

section RadixEval

namespace PaperLib.Int

/-- Most-significant-digit-first evaluation of a natural digit list `x : List ℕ` in base `-k`. -/
@[expose] def negRadixVal (k : ℕ) (x : List ℕ) : ℤ :=
  Nat.ofDigits (-(k : ℤ)) x.reverse

theorem negRadixVal_def (k : ℕ) (x : List ℕ) :
    negRadixVal k x = Nat.ofDigits (-(k : ℤ)) x.reverse :=
  rfl

@[simp, grind =]
theorem negRadixVal_nil (k : ℕ) : negRadixVal k [] = 0 :=
  rfl

@[simp]
theorem negRadixVal_append_singleton (k : ℕ) (x : List ℕ) (a : ℕ) :
    negRadixVal k (x ++ [a]) = (-(k : ℤ)) * negRadixVal k x + (a : ℤ) := by
  simp only [negRadixVal_def, List.reverse_append, List.reverse_singleton, List.singleton_append]
  change (a : ℤ) + (-(k : ℤ)) * Nat.ofDigits (-(k : ℤ)) x.reverse = _
  ring

@[simp]
theorem negRadixVal_zero_cons (k : ℕ) (x : List ℕ) :
    negRadixVal k (0 :: x) = negRadixVal k x := by
  induction x using List.reverseRecOn with
  | nil => simp [negRadixVal_def, Nat.ofDigits]
  | append_singleton x a ih =>
    rw [← List.cons_append, negRadixVal_append_singleton, ih, negRadixVal_append_singleton]

@[simp]
theorem negRadixVal_replicate_zero_append (k m : ℕ) (x : List ℕ) :
    negRadixVal k (List.replicate m 0 ++ x) = negRadixVal k x := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.replicate_succ, List.cons_append, negRadixVal_zero_cons, ih]

/-- Most-significant-digit-first evaluation of a digit word `x : List (Fin k)` in base `-k`. -/
@[expose] def negRadixWordVal (k : ℕ) (x : List (Fin k)) : ℤ :=
  Nat.ofDigits (-(k : ℤ)) (x.map Fin.val).reverse

theorem negRadixWordVal_def (k : ℕ) (x : List (Fin k)) :
    negRadixWordVal k x = Nat.ofDigits (-(k : ℤ)) (x.map Fin.val).reverse :=
  rfl

theorem negRadixWordVal_eq_negRadixVal (k : ℕ) (x : List (Fin k)) :
    negRadixWordVal k x = negRadixVal k (x.map Fin.val) :=
  rfl

@[simp, grind =]
theorem negRadixWordVal_nil (k : ℕ) : negRadixWordVal k [] = 0 :=
  rfl

@[simp]
theorem negRadixWordVal_append_singleton (k : ℕ) (x : List (Fin k)) (a : Fin k) :
    negRadixWordVal k (x ++ [a]) = (-(k : ℤ)) * negRadixWordVal k x + (a.val : ℤ) := by
  rw [negRadixWordVal_eq_negRadixVal, List.map_append, List.map_singleton,
    negRadixVal_append_singleton]
  rfl

@[simp]
theorem negRadixWordVal_singleton {k : ℕ} (a : Fin k) :
    negRadixWordVal k [a] = (a.val : ℤ) := by
  simpa using negRadixWordVal_append_singleton k [] a

@[simp]
theorem negRadixWordVal_zero_cons {k : ℕ} [NeZero k] (x : List (Fin k)) :
    negRadixWordVal k (0 :: x) = negRadixWordVal k x := by
  rw [negRadixWordVal_eq_negRadixVal, List.map_cons, Fin.val_zero, negRadixVal_zero_cons]
  rfl

@[simp]
theorem negRadixWordVal_replicate_zero_append {k : ℕ} [NeZero k] (m : ℕ) (x : List (Fin k)) :
    negRadixWordVal k (List.replicate m 0 ++ x) = negRadixWordVal k x := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.replicate_succ, List.cons_append, negRadixWordVal_zero_cons, ih]

/-- Magnitude bound for arbitrary MSD base-`(-k)` words (including leading zeros):
`(PaperLib.Int.negRadixWordVal k x).natAbs < k ^ x.length`. -/
theorem natAbs_negRadixWordVal_lt {k : ℕ} (x : List (Fin k)) :
    (negRadixWordVal k x).natAbs < k ^ x.length := by
  induction x using List.reverseRecOn with
  | nil => simp
  | append_singleton x a ih =>
    rw [negRadixWordVal_append_singleton, List.length_append, List.length_singleton, pow_succ']
    have hle : ((-(k : ℤ)) * negRadixWordVal k x + (a.val : ℤ)).natAbs ≤
        ((-(k : ℤ)) * negRadixWordVal k x).natAbs + ((a.val : ℤ)).natAbs :=
      _root_.Int.natAbs_add_le _ _
    have hmul : ((-(k : ℤ)) * negRadixWordVal k x).natAbs = k * (negRadixWordVal k x).natAbs := by
      rw [_root_.Int.natAbs_mul, _root_.Int.natAbs_neg, _root_.Int.natAbs_natCast]
    have ha : ((a.val : ℤ)).natAbs = a.val := _root_.Int.natAbs_natCast a.val
    have ha_lt : a.val < k := a.isLt
    rw [hmul, ha] at hle
    have hmul_le : k * (negRadixWordVal k x).natAbs + k ≤ k * k ^ x.length := by
      rw [← _root_.Nat.mul_add_one]
      exact _root_.Nat.mul_le_mul_left k ih
    omega

end PaperLib.Int

namespace PaperLib.Nat

/-- Magnitude bound for MSD base-`k` evaluation of `x : List (Fin k)`. -/
theorem ofDigits_reverse_lt {k : ℕ} (x : List (Fin k)) :
    _root_.Nat.ofDigits k (x.map Fin.val).reverse < k ^ x.length := by
  induction x using List.reverseRecOn with
  | nil => simp
  | append_singleton x a ih =>
    rw [List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.length_append, List.length_singleton, pow_succ']
    change a.val + k * _root_.Nat.ofDigits k (x.map Fin.val).reverse < k * k ^ x.length
    have ha_lt : a.val < k := a.isLt
    have hmul_le : k * _root_.Nat.ofDigits k (x.map Fin.val).reverse + k ≤ k * k ^ x.length := by
      rw [← _root_.Nat.mul_add_one]
      exact _root_.Nat.mul_le_mul_left k ih
    omega

theorem ofDigits_reverse_append_singleton {k : ℕ} (x : List (Fin k)) (a : Fin k) :
    _root_.Nat.ofDigits k ((x ++ [a]).map Fin.val).reverse =
      k * _root_.Nat.ofDigits k (x.map Fin.val).reverse + a.val := by
  rw [List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
    List.singleton_append]
  change a.val + k * _root_.Nat.ofDigits k (x.map Fin.val).reverse = _
  omega

end PaperLib.Nat

private lemma nat_ofDigits_reverse_replicate_zero_append {k : ℕ} [NeZero k] (m : ℕ)
    (x : List (Fin k)) :
    Nat.ofDigits k ((List.replicate m 0 ++ x).map Fin.val).reverse =
      Nat.ofDigits k (x.map Fin.val).reverse := by
  simp

namespace PaperLib.Int

/-- Canonical MSD base-`(-k)` word `(n)_{-k} : List (Fin k)` (`[]` for `n = 0`, no leading zeros
for `n ≠ 0`). -/
@[expose] def negRadixWord (k : ℕ) [NeZero k] (n : ℤ) : List (Fin k) :=
  (negRadixDigitsAux k n).reverse.map (Fin.ofNat k)

theorem negRadixWord_def (k : ℕ) [NeZero k] (n : ℤ) :
    negRadixWord k n = (negRadixDigitsAux k n).reverse.map (Fin.ofNat k) :=
  rfl

@[simp, grind =]
theorem negRadixWord_zero (k : ℕ) [NeZero k] : negRadixWord k 0 = [] := by
  simp [negRadixWord_def]

@[simp]
theorem negRadixWord_eq_nil_iff {k : ℕ} [NeZero k] (hk : 1 < k) {n : ℤ} :
    negRadixWord k n = [] ↔ n = 0 := by
  simp [negRadixWord_def, negRadixDigitsAux_eq_nil_iff hk]

private lemma map_val_negRadixWord {k : ℕ} [NeZero k] (hk : 1 < k) (n : ℤ) :
    (negRadixWord k n).map Fin.val = (negRadixDigitsAux k n).reverse := by
  rw [negRadixWord_def, List.map_map]
  have hcongr : List.map (Fin.val ∘ Fin.ofNat k) (negRadixDigitsAux k n).reverse =
      List.map id (negRadixDigitsAux k n).reverse := by
    refine List.map_congr_left fun d hd ↦ ?_
    simp only [Function.comp_apply, Fin.val_ofNat, id_eq]
    rw [_root_.Nat.mod_eq_of_lt]
    rcases eq_or_ne n 0 with rfl | hn
    · simp at hd
    · rw [List.mem_reverse, ← negRadixDigits_of_ne_zero k hn] at hd
      exact lt_of_mem_negRadixDigits hk hd
  simpa using hcongr

/-- Evaluating the canonical word `PaperLib.Int.negRadixWord k n` in base `-k` recovers `n`
(`1 < k`). -/
@[simp, grind =]
theorem negRadixWordVal_negRadixWord {k : ℕ} [NeZero k] (hk : 1 < k) (n : ℤ) :
    negRadixWordVal k (negRadixWord k n) = n := by
  rw [negRadixWordVal_def, map_val_negRadixWord hk, List.reverse_reverse]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [_root_.Nat.ofDigits]
  · rw [← negRadixDigits_of_ne_zero k hn, ofDigits_negRadixDigits hk]

/-- For `1 < k` and `n ≠ 0`, `PaperLib.Int.negRadixWord k n` has no leading zero. -/
theorem headOption_negRadixWord_ne_some_zero {k : ℕ} [NeZero k] (hk : 1 < k) {n : ℤ}
    (hn : n ≠ 0) :
    (negRadixWord k n).head? ≠ some 0 := by
  intro hhead
  have hval := congrArg (Option.map Fin.val) hhead
  rw [← List.head?_map, map_val_negRadixWord hk, List.head?_reverse,
    ← negRadixDigits_of_ne_zero k hn] at hval
  exact getLast?_negRadixDigits_ne_some_zero hk hn (by simpa [Fin.val_zero] using hval)

private lemma eq_zero_of_ofDigits_neg_eq_zero_aux {k : ℕ} (hk : 1 < k) :
    ∀ L : List ℕ, (∀ d ∈ L, d < k) → _root_.Nat.ofDigits (-(k : ℤ)) L = 0 → ∀ d ∈ L, d = 0
  | [], _, _, _, hd => by cases hd
  | d :: t, hbound, hval, x, hx => by
    have hd_lt : d < k := hbound d List.mem_cons_self
    change (d : ℤ) + (-(k : ℤ)) * _root_.Nat.ofDigits (-(k : ℤ)) t = 0 at hval
    have hq0 : _root_.Nat.ofDigits (-(k : ℤ)) t = 0 := by
      by_contra hq
      rcases lt_or_gt_of_ne hq with hneg | hpos
      · have : (-(k : ℤ)) * _root_.Nat.ofDigits (-(k : ℤ)) t ≥ (k : ℤ) := by nlinarith
        omega
      · have : (-(k : ℤ)) * _root_.Nat.ofDigits (-(k : ℤ)) t ≤ -(k : ℤ) := by nlinarith
        omega
    have hd0 : d = 0 := by rw [hq0, mul_zero, add_zero] at hval; omega
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact hd0
    · exact eq_zero_of_ofDigits_neg_eq_zero_aux hk t
        (fun y hy ↦ hbound y (List.mem_cons_of_mem d hy)) hq0 x hxt

private lemma map_getD_range : ∀ L : List ℕ, (List.range L.length).map (fun j ↦ L.getD j 0) = L
  | [] => rfl
  | d :: t => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    simpa [Function.comp_def] using map_getD_range t

private lemma replicate_zero_append_stripLeadingZeros {k : ℕ} [NeZero k] :
    ∀ w : List (Fin k),
      (∀ d ∈ w, d = 0) ∨ ∃ (m : ℕ) (w' : List (Fin k)),
        w = List.replicate m 0 ++ w' ∧ w' ≠ [] ∧ w'.head? ≠ some 0
  | [] => Or.inl fun _ h ↦ by cases h
  | d :: w => by
    rcases eq_or_ne d 0 with rfl | hd
    · rcases replicate_zero_append_stripLeadingZeros w with hall | ⟨m, w', hw, hne, hhead⟩
      · left
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxw
        · rfl
        · exact hall x hxw
      · right
        exact ⟨m + 1, w', by rw [hw, List.replicate_succ, List.cons_append], hne, hhead⟩
    · right
      exact ⟨0, d :: w, by simp, List.cons_ne_nil d w, by simp [hd]⟩

private lemma ofDigits_eq_sum_getD_aux (r : ℤ) (L : List ℕ) :
    _root_.Nat.ofDigits r L = ∑ j ∈ Finset.range L.length, (L.getD j 0 : ℤ) * r ^ j := by
  induction L with
  | nil => simp [_root_.Nat.ofDigits]
  | cons d t ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    change (d : ℤ) + r * _root_.Nat.ofDigits r t = _
    rw [ih, Finset.mul_sum]
    simp only [List.getD_cons_zero, pow_zero, mul_one, List.getD_cons_succ, pow_succ']
    ring_nf

/-- Every word `w : List (Fin k)` evaluating to `n` in base `-k` (`1 < k`) is obtained from
`PaperLib.Int.negRadixWord k n` by prepending finitely many leading zeros. -/
theorem exists_replicate_zero_append_negRadixWord {k : ℕ} [NeZero k] (hk : 1 < k)
    {w : List (Fin k)} {n : ℤ} (hw : negRadixWordVal k w = n) :
    ∃ m : ℕ, w = List.replicate m 0 ++ negRadixWord k n := by
  rcases replicate_zero_append_stripLeadingZeros w with hall | ⟨m, w', hw', hne, hhead⟩
  · have hn0 : n = 0 := by
      rw [← hw]
      clear hw n
      induction w with
      | nil => simp
      | cons d t ih =>
        have hd0 : d = 0 := hall d List.mem_cons_self
        subst hd0
        rw [negRadixWordVal_zero_cons]
        exact ih fun x hx ↦ hall x (List.mem_cons_of_mem 0 hx)
    subst hn0
    refine ⟨w.length, ?_⟩
    rw [negRadixWord_zero, List.append_nil]
    exact List.eq_replicate_iff.mpr ⟨rfl, hall⟩
  · have hn_ne : n ≠ 0 := by
      rintro rfl
      rw [hw', negRadixWordVal_replicate_zero_append, negRadixWordVal_def] at hw
      have hmem : ∀ d ∈ (w'.map Fin.val).reverse, d < k := by
        intro d hd
        rw [List.mem_reverse, List.mem_map] at hd
        rcases hd with ⟨x, _, rfl⟩
        exact x.isLt
      have hzero := eq_zero_of_ofDigits_neg_eq_zero_aux hk (w'.map Fin.val).reverse hmem hw
      obtain ⟨d₀, t₀, rfl⟩ := List.ne_nil_iff_exists_cons.mp hne
      have hd₀_mem : d₀.val ∈ ((d₀ :: t₀).map Fin.val).reverse := by simp
      have hd₀_zero : d₀.val = 0 := hzero d₀.val hd₀_mem
      have hd₀_fin : d₀ = 0 := Fin.ext hd₀_zero
      exact hhead (by simp [hd₀_fin])
    refine ⟨m, ?_⟩
    rw [hw']
    congr 1
    rw [hw', negRadixWordVal_replicate_zero_append, negRadixWordVal_def] at hw
    set L := (w'.map Fin.val).reverse
    have hL_bound : ∀ j < L.length, L.getD j 0 < k := by
      intro j hj
      have hmem : L.getD j 0 ∈ L := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
        exact List.getElem_mem hj
      rw [List.mem_reverse, List.mem_map] at hmem
      rcases hmem with ⟨x, _, hx_eq⟩
      rw [← hx_eq]
      exact x.isLt
    have hL_len : 1 ≤ L.length := by
      rw [List.length_reverse, List.length_map]
      exact List.length_pos_of_ne_nil hne
    have hL_last : L.length = 1 ∨ L.getD (L.length - 1) 0 ≠ 0 := by
      right
      obtain ⟨d₀, t₀, rfl⟩ := List.ne_nil_iff_exists_cons.mp hne
      have hlast_eq : L.getD (L.length - 1) 0 = d₀.val := by
        have hidx : L.length - 1 < L.length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
        simp [L]
      rw [hlast_eq]
      intro hd₀
      have hd₀_fin : d₀ = ⟨0, by omega⟩ := Fin.ext hd₀
      exact hhead (by simp [hd₀_fin])
    have hL_sum : ∑ j ∈ Finset.range L.length, (L.getD j 0 : ℤ) * (-(k : ℤ)) ^ j = n := by
      rw [← ofDigits_eq_sum_getD_aux, hw]
    have hcan := eq_negRadixDigits_of_sum_eq hk hL_len hL_bound hL_last hL_sum
    rw [map_getD_range, negRadixDigits_of_ne_zero k hn_ne] at hcan
    have hmap : w'.map Fin.val = (negRadixWord k n).map Fin.val := by
      rw [map_val_negRadixWord hk, ← hcan, List.reverse_reverse]
    exact (List.map_injective_iff.mpr Fin.val_injective) hmap

/-- Full `↔` characterization of base-`(-k)` words evaluating to `n` (`1 < k`):
`negRadixWordVal k w = n` if and only if `w = List.replicate m 0 ++ negRadixWord k n` for some
`m : ℕ`. -/
theorem negRadixWordVal_eq_iff {k : ℕ} [NeZero k] (hk : 1 < k) {w : List (Fin k)} {n : ℤ} :
    negRadixWordVal k w = n ↔ ∃ m : ℕ, w = List.replicate m 0 ++ negRadixWord k n := by
  refine ⟨exists_replicate_zero_append_negRadixWord hk, ?_⟩
  rintro ⟨m, rfl⟩
  rw [negRadixWordVal_replicate_zero_append, negRadixWordVal_negRadixWord hk]

/-- Length bound from ordinary base `k` to base `-k` for non-negative integers (`1 < k`):
if `n < k ^ L`, then `(PaperLib.Int.negRadixWord k (n : ℤ)).length ≤ L + 2`. -/
theorem length_negRadixWord_natCast_le {k : ℕ} [NeZero k] (hk : 1 < k) {n L : ℕ} (hn : n < k ^ L) :
    (negRadixWord k (n : ℤ)).length ≤ L + 2 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hlen_eq : (negRadixWord k (n : ℤ)).length = negRadixLen k (n : ℤ) := by
      rw [negRadixLen_def, negRadixDigits_of_ne_zero k (by omega),
        negRadixWord_def, List.length_map, List.length_reverse]
    rw [hlen_eq]
    obtain ⟨m, hm⟩ := (odd_negRadixLen_iff hk).mpr (show (0 : ℤ) ≤ (n : ℤ) by omega)
    rcases m with _ | m
    · have hL1 : 1 ≤ L := by
        by_contra hL0
        obtain rfl : L = 0 := by omega
        simp at hn
        omega
      omega
    · have hmin := (two_mul_add_three_le_negRadixLen_iff hk
        (show (0 : ℤ) ≤ (n : ℤ) by omega) m).mp (by omega)
      have hpow_le : (k + 1) * (k ^ (2 * m) + 1) ≤ k * (k ^ (2 * m + 1) + 1) := by
        have hk2 : 2 ≤ k := hk
        have h1 : 1 ≤ k ^ (2 * m) := _root_.Nat.one_le_pow _ _ (by omega)
        have h2 : 2 * k ^ (2 * m) ≤ k * k ^ (2 * m) := _root_.Nat.mul_le_mul_right _ hk2
        have hs1 : k ^ (2 * m + 1) = k * k ^ (2 * m) := by rw [pow_succ']
        nlinarith
      have hdiv_le : k ^ (2 * m) + 1 ≤ k * (k ^ (2 * m + 1) + 1) / (k + 1) :=
        (_root_.Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [_root_.Nat.mul_comm] using hpow_le)
      have hpow_lt_L : k ^ (2 * m) < k ^ L := by omega
      have h2m_lt_L : 2 * m < L := (_root_.Nat.pow_lt_pow_iff_right hk).mp hpow_lt_L
      omega

/-- Length bound from ordinary base `k` to base `-k` for negated integers (`1 < k`):
if `n < k ^ L`, then `(PaperLib.Int.negRadixWord k (-(n : ℤ))).length ≤ L + 2`. -/
theorem length_negRadixWord_neg_natCast_le {k : ℕ} [NeZero k] (hk : 1 < k) {n L : ℕ}
    (hn : n < k ^ L) :
    (negRadixWord k (-(n : ℤ))).length ≤ L + 2 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hlen_eq : (negRadixWord k (-(n : ℤ))).length = negRadixLen k (-(n : ℤ)) := by
      rw [negRadixLen_def, negRadixDigits_of_ne_zero k (by omega),
        negRadixWord_def, List.length_map, List.length_reverse]
    rw [hlen_eq]
    obtain ⟨_ | m, hm⟩ := (even_negRadixLen_iff hk).mpr (show -(n : ℤ) < 0 by omega)
    · have := negRadixLen_pos hk (-(n : ℤ))
      omega
    · rcases m with _ | m
      · have hL1 : 1 ≤ L := by
          by_contra hL0
          obtain rfl : L = 0 := by omega
          simp at hn
          omega
        omega
      · have hmin := (two_mul_le_negRadixLen_iff hk
          (show -(n : ℤ) < 0 by omega) (m + 1)).mp (by omega)
        set P := k ^ (2 * m + 1)
        have hpow_le : (k + 1) * (P + 1) ≤ k ^ (2 * m + 3) + 1 := by
          have hk2 : 2 ≤ k := hk
          have h1 : k ≤ P := by
            simpa [P] using _root_.Nat.pow_le_pow_right (by omega : 0 < k)
              (by omega : 1 ≤ 2 * m + 1)
          have h2 : 2 * P ≤ k * P := _root_.Nat.mul_le_mul_right _ hk2
          have hs2 : k ^ (2 * m + 3) = k * (k * P) := by
            simp only [P, pow_succ']
          nlinarith
        have hdiv_le : P + 1 ≤ (k ^ (2 * m + 3) + 1) / (k + 1) :=
          (_root_.Nat.le_div_iff_mul_le (by omega)).mpr
            (by simpa [_root_.Nat.mul_comm] using hpow_le)
        have hmin' : (k ^ (2 * m + 3) + 1) / (k + 1) ≤ n := by
          rw [show 2 * m + 3 = 2 * (m + 1) + 1 by omega]
          exact_mod_cast (by linarith [hmin] :
            ((((k ^ (2 * (m + 1) + 1) + 1) / (k + 1) : ℕ) : ℤ)) ≤ (n : ℤ))
        have hpow_lt_L : P < k ^ L := by omega
        have h2m1_lt_L : 2 * m + 1 < L := (_root_.Nat.pow_lt_pow_iff_right hk).mp hpow_lt_L
        omega

end PaperLib.Int

end RadixEval

/-! ### 2. Bi-Infinite `(-k)`-Automatic Sequences -/

section NegBaseAutomatic

namespace PaperLib.AutomaticSequence

open TauCeti

/-- A bi-infinite sequence `a : ℤ → Δ` is **`(-k)`-automatic** if there exists a finite-state
deterministic automaton with output `M : TauCeti.DFAO (Fin k) σ Δ` such that
`M.output (M.eval w) = a n` for every `n : ℤ` and every word `w : List (Fin k)` (with or without
leading zeros) evaluating to `n` in base `-k`. -/
@[expose] def IsNegBaseAutomatic (k : ℕ) {Δ : Type*} (a : ℤ → Δ) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (M : TauCeti.DFAO (Fin k) σ Δ),
    ∀ (n : ℤ) (w : List (Fin k)), Int.negRadixWordVal k w = n → M.output (M.eval w) = a n

theorem isNegBaseAutomatic_def (k : ℕ) {Δ : Type*} (a : ℤ → Δ) :
    IsNegBaseAutomatic k a =
      ∃ (σ : Type) (_ : Fintype σ) (M : TauCeti.DFAO (Fin k) σ Δ),
        ∀ (n : ℤ) (w : List (Fin k)), Int.negRadixWordVal k w = n → M.output (M.eval w) = a n :=
  rfl

theorem isNegBaseAutomatic_iff (k : ℕ) {Δ : Type*} (a : ℤ → Δ) :
    IsNegBaseAutomatic k a ↔
      ∃ (σ : Type) (_ : Fintype σ) (M : TauCeti.DFAO (Fin k) σ Δ),
        ∀ (n : ℤ) (w : List (Fin k)), Int.negRadixWordVal k w = n → M.output (M.eval w) = a n :=
  Iff.rfl

end PaperLib.AutomaticSequence

namespace PaperLib.DFAO

/-- Any finite-state DFAO (in any universe) that is leading-zero invariant and agrees with `a` on
canonical base-`(-k)` words witnesses `PaperLib.AutomaticSequence.IsNegBaseAutomatic k a`
(`1 < k`). -/
theorem isNegBaseAutomatic {k : ℕ} [NeZero k] (hk : 1 < k) {σ : Type*} [Finite σ]
    {Δ : Type*} (M : TauCeti.DFAO (Fin k) σ Δ) {a : ℤ → Δ}
    (hlead : ∀ w : List (Fin k), M.output (M.eval (0 :: w)) = M.output (M.eval w))
    (hcan : ∀ n : ℤ, M.output (M.eval (Int.negRadixWord k n)) = a n) :
    AutomaticSequence.IsNegBaseAutomatic k a := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  refine ⟨Fin m, inferInstance, M.reindex e, fun n w hw ↦ ?_⟩
  rw [M.output_eval_reindex e]
  obtain ⟨r, rfl⟩ := Int.exists_replicate_zero_append_negRadixWord hk hw
  induction r with
  | zero => simpa using hcan n
  | succ r ih =>
    rw [List.replicate_succ, List.cons_append, hlead]
    exact ih (by simpa using hw)

end PaperLib.DFAO

namespace PaperLib.AutomaticSequence

open TauCeti

/-- Equivalence between all-word `(-k)`-automaticity and canonical-word computation (`1 < k`):
any finite-state DFAO computing `a n` on `PaperLib.Int.negRadixWord k n` can be augmented with a
fresh start state looping on leading zeros so that it computes `a n` on all base-`(-k)` words. -/
theorem isNegBaseAutomatic_iff_canonical {k : ℕ} [NeZero k] (hk : 1 < k) {Δ : Type*} (a : ℤ → Δ) :
    IsNegBaseAutomatic k a ↔
      ∃ (σ : Type) (_ : Fintype σ) (M : TauCeti.DFAO (Fin k) σ Δ),
        ∀ n : ℤ, M.output (M.eval (Int.negRadixWord k n)) = a n := by
  constructor
  · rintro ⟨σ, _, M, hM⟩
    exact ⟨σ, inferInstance, M, fun n ↦
      hM n (Int.negRadixWord k n) (Int.negRadixWordVal_negRadixWord hk n)⟩
  · rintro ⟨σ, _, M, hcan⟩
    let M' : TauCeti.DFAO (Fin k) (Option σ) Δ :=
      { step := fun s d ↦ match s with
          | none => if d = 0 then none else some (M.step M.start d)
          | some q => some (M.step q d)
        start := none
        output := fun s ↦ match s with
          | none => a 0
          | some q => M.output q }
    have heval_some : ∀ (q : σ) (w : List (Fin k)),
        M'.evalFrom (some q) w = some (M.evalFrom q w) := by
      intro q w
      induction w generalizing q with
      | nil => simp [TauCeti.DFAO.evalFrom_nil]
      | cons d t ih => simp [M', ih]
    have hlead : ∀ w : List (Fin k), M'.eval (0 :: w) = M'.eval w := by
      intro w
      rw [TauCeti.DFAO.eval_cons]
      have hst : M'.step M'.start 0 = M'.start := by simp [M']
      rw [hst, TauCeti.DFAO.eval_eq_evalFrom]
    refine PaperLib.DFAO.isNegBaseAutomatic hk M' (fun w ↦ by rw [hlead]) (fun n ↦ ?_)
    rcases eq_or_ne n 0 with rfl | hn
    · simp [M', TauCeti.DFAO.eval_eq_evalFrom]
    · have hne_nil : Int.negRadixWord k n ≠ [] :=
        (Int.negRadixWord_eq_nil_iff hk).not.mpr hn
      obtain ⟨d, t, hdt⟩ := List.ne_nil_iff_exists_cons.mp hne_nil
      have hd0 : d ≠ 0 := by
        intro h0
        apply Int.headOption_negRadixWord_ne_some_zero hk hn
        rw [hdt, h0, List.head?_cons]
      have hev : M'.eval (Int.negRadixWord k n) = some (M.eval (Int.negRadixWord k n)) := by
        rw [hdt, TauCeti.DFAO.eval_cons, TauCeti.DFAO.eval_cons]
        have hstep' : M'.step M'.start d = some (M.step M.start d) := by simp [M', hd0]
        rw [hstep', heval_some]
      rw [hev]
      exact hcan n

/-- Post-composition preserves `IsNegBaseAutomatic`. -/
theorem IsNegBaseAutomatic.map {k : ℕ} {Δ Δ' : Type*} {a : ℤ → Δ}
    (ha : IsNegBaseAutomatic k a) (f : Δ → Δ') :
    IsNegBaseAutomatic k (fun n ↦ f (a n)) := by
  obtain ⟨σ, _, M, hM⟩ := ha
  refine ⟨σ, inferInstance, M.mapOutput f, fun n w hw ↦ ?_⟩
  simp [hM n w hw]

/-- Pairing two `(-k)`-automatic sequences preserves `IsNegBaseAutomatic`. -/
theorem IsNegBaseAutomatic.prodMk {k : ℕ} {Δ Δ' : Type*} {a : ℤ → Δ} {b : ℤ → Δ'}
    (ha : IsNegBaseAutomatic k a) (hb : IsNegBaseAutomatic k b) :
    IsNegBaseAutomatic k (fun n ↦ (a n, b n)) := by
  obtain ⟨σ, _, M, hM⟩ := ha
  obtain ⟨τ, _, N, hN⟩ := hb
  refine ⟨σ × τ, inferInstance, M.prod N, fun n w hw ↦ ?_⟩
  simp [hM n w hw, hN n w hw]

/-- Pointwise binary combination preserves `IsNegBaseAutomatic`. -/
theorem IsNegBaseAutomatic.map₂ {k : ℕ} {Δ₁ Δ₂ Δ₃ : Type*}
    {a : ℤ → Δ₁} {b : ℤ → Δ₂} (f : Δ₁ → Δ₂ → Δ₃)
    (ha : IsNegBaseAutomatic k a) (hb : IsNegBaseAutomatic k b) :
    IsNegBaseAutomatic k (fun n ↦ f (a n) (b n)) :=
  (ha.prodMk hb).map fun p ↦ f p.1 p.2

/-- Constant bi-infinite sequences are `(-k)`-automatic. -/
theorem isNegBaseAutomatic_const (k : ℕ) {Δ : Type*} (c : Δ) :
    IsNegBaseAutomatic k (fun _ : ℤ ↦ c) :=
  ⟨Unit, inferInstance, ⟨fun _ _ ↦ (), (), fun _ ↦ c⟩, fun _ _ _ ↦ rfl⟩

/-- Conditional branching preserves `IsNegBaseAutomatic`. -/
theorem IsNegBaseAutomatic.ite {k : ℕ} {Δ : Type*} {p : ℤ → Bool} {a b : ℤ → Δ}
    (hp : IsNegBaseAutomatic k p) (ha : IsNegBaseAutomatic k a) (hb : IsNegBaseAutomatic k b) :
    IsNegBaseAutomatic k (fun n ↦ if p n then a n else b n) :=
  hp.map₂ (fun c (xy : Δ × Δ) ↦ if c then xy.1 else xy.2) (ha.prodMk hb)

/-- Walnut's `join` operation on two `(-k)`-automatic sequences: selects the first nonzero value. -/
theorem isNegBaseAutomatic_join {k : ℕ} {Δ : Type*} [Zero Δ] [DecidableEq Δ]
    {a b : ℤ → Δ} (ha : IsNegBaseAutomatic k a) (hb : IsNegBaseAutomatic k b) :
    IsNegBaseAutomatic k (fun n ↦ if a n ≠ 0 then a n else b n) :=
  ha.map₂ (fun x y ↦ if x ≠ 0 then x else y) hb

/-- Every `(-k)`-automatic sequence (for `k ≥ 2`) takes only finitely many values. -/
theorem IsNegBaseAutomatic.finite_range {k : ℕ} (hk : 1 < k) {Δ : Type*} {a : ℤ → Δ}
    (ha : IsNegBaseAutomatic k a) : (Set.range a).Finite := by
  have hk_ne : NeZero k := ⟨by omega⟩
  obtain ⟨σ, _, M, hM⟩ := ha
  refine (Set.finite_range M.output).subset ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨M.eval (Int.negRadixWord k n),
    hM n (Int.negRadixWord k n) (Int.negRadixWordVal_negRadixWord hk n)⟩

/-- Finite-range and Boolean-fiber characterization of `IsNegBaseAutomatic` (`k ≥ 2`). -/
theorem isNegBaseAutomatic_iff_finite_range_and_forall_decide_eq {k : ℕ} (hk : 1 < k)
    {Δ : Type*} [DecidableEq Δ] (a : ℤ → Δ) :
    IsNegBaseAutomatic k a ↔
      (Set.range a).Finite ∧ ∀ d : Δ, IsNegBaseAutomatic k (fun n ↦ decide (a n = d)) := by
  refine ⟨fun ha ↦ ⟨ha.finite_range hk, fun d ↦ ha.map (fun x ↦ decide (x = d))⟩, ?_⟩
  rintro ⟨hfin, hfib⟩
  obtain ⟨s, hs⟩ := hfin.exists_finset_coe
  have hmem : ∀ n : ℤ, a n ∈ s := fun n ↦ by
    have : a n ∈ Set.range a := ⟨n, rfl⟩
    rwa [← hs, Finset.mem_coe] at this
  suffices hgen : ∀ (t : Finset Δ) (g : ℤ → Δ),
      IsNegBaseAutomatic k g →
      IsNegBaseAutomatic k (fun n ↦ if a n ∈ t then a n else g n) by
    have h0 := hgen s (fun _ ↦ a 0) (isNegBaseAutomatic_const k (a 0))
    have heq : (fun n ↦ if a n ∈ s then a n else a 0) = a := by
      ext n
      simp [hmem n]
    rwa [heq] at h0
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro g hg
    simpa using hg
  | insert d t _ ih =>
    intro g hg
    have hg' : IsNegBaseAutomatic k (fun n ↦ if decide (a n = d) then d else g n) :=
      (hfib d).ite (isNegBaseAutomatic_const k d) hg
    have ih' := ih (fun n ↦ if decide (a n = d) then d else g n) hg'
    have heq : (fun n ↦ if a n ∈ t then a n else if decide (a n = d) then d else g n) =
        (fun n ↦ if a n ∈ insert d t then a n else g n) := by
      ext n
      by_cases hnt : a n ∈ t <;> by_cases hnd : a n = d <;> simp [hnt, hnd]
    rwa [heq] at ih'

end PaperLib.AutomaticSequence

end NegBaseAutomatic

/-! ### 3. Base-Conversion Automaton `P_k` and `split` / `rsplit` Bridges -/

section BaseConversion

namespace PaperLib.AutomaticSequence

open TauCeti

/-- Transition function of the 5-state base-`k` to base-`(-k)` conversion DFA `P_k`
(with state `5` as the sink state). -/
@[expose] def negBaseConvStep (k : ℕ) (q : Fin 6) (ab : Fin k × Fin k) : Fin 6 :=
  let a := ab.1.val
  let b := ab.2.val
  match q with
  | ⟨0, _⟩ =>
      if a = 0 ∧ b = 0 then 0
      else if b = a + 1 then 1
      else if a = b ∧ 0 < a then 2
      else 5
  | ⟨1, _⟩ =>
      if a + b + 1 = k then 3
      else if 0 < a ∧ a + b = k then 4
      else 5
  | ⟨2, _⟩ =>
      if a = 0 ∧ b = 0 then 4 else 5
  | ⟨3, _⟩ =>
      if a + 1 = k ∧ b = 0 then 1 else 5
  | ⟨4, _⟩ =>
      if b = a + 1 then 1
      else if a = b then 2
      else 5
  | ⟨5, _⟩ => 5

/-- The 5-state base-`k` to base-`(-k)` conversion DFA `P_k` (augmented with sink state `5`),
accepting equal-length pairs `(x, y)` such that `[x]_k = [y]_{-k}`. -/
@[expose] def negBaseConvDFA (k : ℕ) : DFA (Fin k × Fin k) (Fin 6) where
  step := negBaseConvStep k
  start := 0
  accept := {q | q = 0 ∨ q = 2}

/-- Variant of `P_k` accepting `{q_0, q_4}`, i.e., equal-length pairs `(x, y)` such that
`[x]_k = -[y]_{-k}`. -/
@[expose] def negBaseNegConvDFA (k : ℕ) : DFA (Fin k × Fin k) (Fin 6) where
  step := negBaseConvStep k
  start := 0
  accept := {q | q = 0 ∨ q = 4}

/-- State invariant of `P_k` on pairs `(X : ℕ, Y : ℤ)` (including the sink state `5`). -/
@[expose] def NegConvInv (q : Fin 6) (X : ℕ) (Y : ℤ) : Prop :=
  match q with
  | ⟨0, _⟩ => X = 0 ∧ Y = 0
  | ⟨1, _⟩ => Y > 0 ∧ (X : ℤ) - Y = -1
  | ⟨2, _⟩ => X > 0 ∧ Y > 0 ∧ (X : ℤ) - Y = 0
  | ⟨3, _⟩ => Y < 0 ∧ (X : ℤ) + Y = -1
  | ⟨4, _⟩ => X > 0 ∧ Y < 0 ∧ (X : ℤ) + Y = 0
  | ⟨5, _⟩ => ¬ ((X : ℤ) = Y ∨ (Y > 0 ∧ (X : ℤ) - Y = -1) ∨
      (Y < 0 ∧ (X : ℤ) + Y = -1) ∨ (X > 0 ∧ Y < 0 ∧ (X : ℤ) + Y = 0))

private lemma mul_mem_neg_one_or_zero_of_lt {k : ℤ} (hk : 2 ≤ k) {z r : ℤ}
    (h1 : -2 * k < r) (h2 : r < k) (h : k * z = r) : z = 0 ∨ z = -1 := by
  by_contra hne
  have hcases : z ≤ -2 ∨ 1 ≤ z := by omega
  rcases hcases with hle | hge
  · have : k * z ≤ -2 * k := by nlinarith
    linarith
  · have : k ≤ k * z := by nlinarith
    linarith

private lemma negConvInv_step {k : ℕ} (hk : 1 < k) (q : Fin 6) (X : ℕ) (Y : ℤ)
    (a b : Fin k) (hq : NegConvInv q X Y) :
    NegConvInv (negBaseConvStep k q (a, b)) (k * X + a.val) (-(k : ℤ) * Y + b.val) := by
  have ha : (a.val : ℤ) < (k : ℤ) := _root_.Int.ofNat_lt.mpr a.isLt
  have hb : (b.val : ℤ) < (k : ℤ) := _root_.Int.ofNat_lt.mpr b.isLt
  have _ : (0 : ℤ) ≤ (a.val : ℤ) := _root_.Int.natCast_nonneg _
  have _ : (0 : ℤ) ≤ (b.val : ℤ) := _root_.Int.natCast_nonneg _
  have hk2 : (2 : ℤ) ≤ (k : ℤ) := _root_.Int.ofNat_le.mpr hk
  have hadd : ((k * X + a.val : ℕ) : ℤ) + (-(k : ℤ) * Y + (b.val : ℤ)) =
      (k : ℤ) * ((X : ℤ) - Y) + (a.val : ℤ) + (b.val : ℤ) := by
    push_cast
    ring
  have hsub : ((k * X + a.val : ℕ) : ℤ) - (-(k : ℤ) * Y + (b.val : ℤ)) =
      (k : ℤ) * ((X : ℤ) + Y) + (a.val : ℤ) - (b.val : ℤ) := by
    push_cast
    ring
  fin_cases q
  · dsimp only [negBaseConvStep, NegConvInv] at hq ⊢
    rcases hq with ⟨rfl, rfl⟩
    simp only [mul_zero, zero_add]
    split_ifs with h1 h2 h3
    · refine ⟨by omega, by omega⟩
    · refine ⟨by omega, by omega⟩
    · refine ⟨by omega, by omega, by omega⟩
    · push_cast
      omega
  · dsimp only [negBaseConvStep, NegConvInv] at hq ⊢
    rcases hq with ⟨hY, hXY⟩
    have hYneg : -(k : ℤ) * Y + (b.val : ℤ) < 0 := by nlinarith
    have hmul_sub : (k : ℤ) * (X : ℤ) + (-(k : ℤ) * Y) = -(k : ℤ) := by
      calc (k : ℤ) * (X : ℤ) + (-(k : ℤ) * Y) = (k : ℤ) * ((X : ℤ) - Y) := by ring
        _ = (k : ℤ) * (-1) := by rw [hXY]
        _ = -(k : ℤ) := by ring
    have _ : (k : ℤ) * (X : ℤ) - (-(k : ℤ) * Y) = (k : ℤ) * ((X : ℤ) + Y) := by ring
    split_ifs with h1 h2
    · refine ⟨by linarith, by rw [hadd, hXY]; omega⟩
    · refine ⟨_root_.Nat.add_pos_right _ h2.1, by linarith, by rw [hadd, hXY]; omega⟩
    · push_cast
      have hkX : (k : ℤ) * ((X : ℤ) + Y) ≥ (k : ℤ) := by
        have : (1 : ℤ) ≤ (X : ℤ) + Y := by omega
        nlinarith
      rintro (_ | ⟨_, _⟩ | ⟨_hY', _⟩ | ⟨_hX', _hY'', _⟩)
      · linarith
      · linarith
      · exact h1 (by omega)
      · exact h2 ⟨by omega, by omega⟩
  · dsimp only [negBaseConvStep, NegConvInv] at hq ⊢
    rcases hq with ⟨hX, hY, hXY⟩
    have hXpos : 0 < k * X + a.val := _root_.Nat.add_pos_left (_root_.Nat.mul_pos (by omega) hX) _
    have hYneg : -(k : ℤ) * Y + (b.val : ℤ) < 0 := by
      have : (1 : ℤ) ≤ Y := hY
      nlinarith
    have hmul_sub : (k : ℤ) * (X : ℤ) + (-(k : ℤ) * Y) = 0 := by
      calc (k : ℤ) * (X : ℤ) + (-(k : ℤ) * Y) = (k : ℤ) * ((X : ℤ) - Y) := by ring
        _ = (k : ℤ) * 0 := by rw [hXY]
        _ = 0 := by ring
    have _ : (k : ℤ) * (X : ℤ) - (-(k : ℤ) * Y) = (k : ℤ) * ((X : ℤ) + Y) := by ring
    split_ifs with h1
    · refine ⟨hXpos, by linarith, by rw [hadd, hXY]; omega⟩
    · push_cast
      have hkX : (k : ℤ) * ((X : ℤ) + Y) ≥ 2 * (k : ℤ) := by
        have : (2 : ℤ) ≤ (X : ℤ) + Y := by omega
        nlinarith
      rintro (_ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_hX', _hY', _⟩)
      · linarith
      · linarith
      · linarith
      · exact h1 ⟨by omega, by omega⟩
  · dsimp only [negBaseConvStep, NegConvInv] at hq ⊢
    rcases hq with ⟨hY, hXY⟩
    have hYpos : -(k : ℤ) * Y + (b.val : ℤ) > 0 := by
      have : Y ≤ -1 := by omega
      nlinarith
    have hcomb_sub : (k : ℤ) * (X : ℤ) + (a.val : ℤ) - (-(k : ℤ) * Y + (b.val : ℤ)) =
        -(k : ℤ) + (a.val : ℤ) - (b.val : ℤ) := by
      calc (k : ℤ) * (X : ℤ) + (a.val : ℤ) - (-(k : ℤ) * Y + (b.val : ℤ))
          = (k : ℤ) * ((X : ℤ) + Y) + (a.val : ℤ) - (b.val : ℤ) := by ring
        _ = (k : ℤ) * (-1) + (a.val : ℤ) - (b.val : ℤ) := by rw [hXY]
        _ = -(k : ℤ) + (a.val : ℤ) - (b.val : ℤ) := by ring
    have _ : (k : ℤ) * (X : ℤ) + (a.val : ℤ) + (-(k : ℤ) * Y + (b.val : ℤ)) =
        (k : ℤ) * ((X : ℤ) - Y) + (a.val : ℤ) + (b.val : ℤ) := by ring
    split_ifs with h1
    · refine ⟨by linarith, by rw [hsub, hXY]; omega⟩
    · push_cast
      have _ : (k : ℤ) * ((X : ℤ) - Y) ≥ (k : ℤ) := by
        have : (1 : ℤ) ≤ (X : ℤ) - Y := by omega
        nlinarith
      rintro (_ | ⟨_hY', _⟩ | ⟨_hY'', _⟩ | ⟨_hX', _hY''', _⟩)
      · exact h1 ⟨by omega, by omega⟩
      · omega
      · omega
      · omega
  · dsimp only [negBaseConvStep, NegConvInv] at hq ⊢
    rcases hq with ⟨hX, hY, hXY⟩
    have hXpos : 0 < k * X + a.val := _root_.Nat.add_pos_left (_root_.Nat.mul_pos (by omega) hX) _
    have hYpos : -(k : ℤ) * Y + (b.val : ℤ) > 0 := by
      have : Y ≤ -1 := by omega
      nlinarith
    have hcomb_sub : (k : ℤ) * (X : ℤ) + (a.val : ℤ) - (-(k : ℤ) * Y + (b.val : ℤ)) =
        (a.val : ℤ) - (b.val : ℤ) := by
      calc (k : ℤ) * (X : ℤ) + (a.val : ℤ) - (-(k : ℤ) * Y + (b.val : ℤ))
          = (k : ℤ) * ((X : ℤ) + Y) + (a.val : ℤ) - (b.val : ℤ) := by ring
        _ = (k : ℤ) * 0 + (a.val : ℤ) - (b.val : ℤ) := by rw [hXY]
        _ = (a.val : ℤ) - (b.val : ℤ) := by ring
    have _ : (k : ℤ) * (X : ℤ) + (a.val : ℤ) + (-(k : ℤ) * Y + (b.val : ℤ)) =
        (k : ℤ) * ((X : ℤ) - Y) + (a.val : ℤ) + (b.val : ℤ) := by ring
    split_ifs with h1 h2
    · refine ⟨by linarith, by rw [hsub, hXY]; omega⟩
    · refine ⟨hXpos, by linarith, by rw [hsub, hXY]; omega⟩
    · push_cast
      have _ : (k : ℤ) * ((X : ℤ) - Y) ≥ 2 * (k : ℤ) := by
        have : (2 : ℤ) ≤ (X : ℤ) - Y := by omega
        nlinarith
      rintro (_ | ⟨_hY', _⟩ | ⟨_hY'', _⟩ | ⟨_hX', _hY''', _⟩)
      · exact h2 (by omega)
      · exact h1 (by omega)
      · omega
      · omega
  · dsimp only [negBaseConvStep, NegConvInv] at hq ⊢
    push_cast
    intro hbad
    apply hq
    rcases hbad with heq | ⟨_hY', heq⟩ | ⟨_hY'', heq⟩ | ⟨_hX', _hY''', heq⟩
    · have hzero : (X : ℤ) + Y = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (k : ℤ) * ((X : ℤ) + Y) ≤ -(k : ℤ) := by nlinarith
          linarith
        · have : (k : ℤ) ≤ (k : ℤ) * ((X : ℤ) + Y) := by nlinarith
          linarith
      rcases eq_or_ne X 0 with rfl | hX0
      · left; omega
      · right; right; right; exact ⟨_root_.Nat.pos_of_ne_zero hX0, by omega, hzero⟩
    · have hmul : (k : ℤ) * ((X : ℤ) + Y) = (b.val : ℤ) - (a.val : ℤ) - 1 := by linarith
      rcases mul_mem_neg_one_or_zero_of_lt hk2 (by omega) (by omega) hmul with hsum | hsum
      · rcases eq_or_ne X 0 with rfl | hX0
        · left; omega
        · right; right; right; exact ⟨_root_.Nat.pos_of_ne_zero hX0, by omega, hsum⟩
      · right; right; left; exact ⟨by omega, hsum⟩
    · have hmul : (k : ℤ) * ((X : ℤ) - Y) = -(a.val : ℤ) - (b.val : ℤ) - 1 := by linarith
      rcases mul_mem_neg_one_or_zero_of_lt hk2 (by omega) (by omega) hmul with hsub0 | hsub1
      · have : (k : ℤ) * ((X : ℤ) - Y) = 0 := by rw [hsub0, mul_zero]
        omega
      · right; left; exact ⟨by omega, hsub1⟩
    · have hmul : (k : ℤ) * ((X : ℤ) - Y) = -(a.val : ℤ) - (b.val : ℤ) := by linarith
      rcases mul_mem_neg_one_or_zero_of_lt hk2 (by omega) (by omega) hmul with hsub0 | hsub1
      · left; exact sub_eq_zero.mp hsub0
      · right; left; exact ⟨by omega, hsub1⟩

private lemma negConvInv_disjoint {q₁ q₂ : Fin 6} {X : ℕ} {Y : ℤ}
    (h1 : NegConvInv q₁ X Y) (h2 : NegConvInv q₂ X Y) : q₁ = q₂ := by
  fin_cases q₁ <;> fin_cases q₂ <;> dsimp [NegConvInv] at h1 h2 ⊢ <;> omega

/-- Exact 5-state characterization of `P_k` (`negBaseConvDFA k`) on equal-length words
`x, y : List (Fin k)`. -/
theorem negBaseConvDFA_eval_iff {k : ℕ} (hk : 1 < k) (x y : List (Fin k))
    (hlen : x.length = y.length) (q : Fin 6) :
    (negBaseConvDFA k).eval (List.zip x y) = q ↔
      NegConvInv q (_root_.Nat.ofDigits k (x.map Fin.val).reverse) (Int.negRadixWordVal k y) := by
  have hinv : NegConvInv ((negBaseConvDFA k).eval (List.zip x y))
      (_root_.Nat.ofDigits k (x.map Fin.val).reverse) (Int.negRadixWordVal k y) := by
    induction x using List.reverseRecOn generalizing y with
    | nil =>
      obtain rfl : y = [] := List.length_eq_zero_iff.mp (by simpa using hlen.symm)
      simp [negBaseConvDFA, NegConvInv]
    | append_singleton x a ih =>
      obtain ⟨y', b, rfl⟩ := List.eq_nil_or_concat y |>.resolve_left (by
        intro hy
        rw [hy, List.length_nil, List.length_append, List.length_singleton] at hlen
        omega)
      rw [List.concat_eq_append] at hlen ⊢
      simp only [List.length_append, List.length_singleton] at hlen
      have hlen' : x.length = y'.length := by omega
      have hzip : List.zip (x ++ [a]) (y' ++ [b]) = List.zip x y' ++ [(a, b)] := by
        rw [List.zip_append (by simp [hlen'])]
        rfl
      rw [hzip, DFA.eval_append_singleton, PaperLib.Nat.ofDigits_reverse_append_singleton,
        Int.negRadixWordVal_append_singleton]
      exact negConvInv_step hk _ _ _ a b (ih y' hlen')
  exact ⟨fun h ↦ h ▸ hinv, fun hq ↦ negConvInv_disjoint hinv hq⟩

private lemma natCast_ofDigits_eq (k : ℕ) (L : List ℕ) :
    ((_root_.Nat.ofDigits k L : ℕ) : ℤ) = _root_.Nat.ofDigits (k : ℤ) L := by
  induction L with
  | nil => rfl
  | cons d t ih =>
    change ((d + k * _root_.Nat.ofDigits k t : ℕ) : ℤ) =
      (d : ℤ) + (k : ℤ) * _root_.Nat.ofDigits (k : ℤ) t
    rw [_root_.Nat.cast_add, _root_.Nat.cast_mul, ih]

/-- Full equal-length acceptance characterization of `P_k`: `List.zip x y` is accepted by
`negBaseConvDFA k` if and only if `[x]_k = [y]_{-k}`. -/
theorem mem_accepts_negBaseConvDFA_iff {k : ℕ} (hk : 1 < k) (x y : List (Fin k))
    (hlen : x.length = y.length) :
    List.zip x y ∈ (negBaseConvDFA k).accepts ↔
      _root_.Nat.ofDigits (k : ℤ) (x.map Fin.val).reverse = Int.negRadixWordVal k y := by
  rw [DFA.mem_accepts]
  change ((negBaseConvDFA k).eval (List.zip x y) = 0 ∨
      (negBaseConvDFA k).eval (List.zip x y) = 2) ↔ _
  rw [negBaseConvDFA_eval_iff hk x y hlen 0, negBaseConvDFA_eval_iff hk x y hlen 2]
  simp only [NegConvInv, ← natCast_ofDigits_eq]
  set X : ℕ := _root_.Nat.ofDigits k (x.map Fin.val).reverse
  constructor
  · rintro (⟨hx, hy⟩ | ⟨_, _, hxy⟩)
    · rw [hx, hy]; rfl
    · exact sub_eq_zero.mp hxy
  · intro hxy
    rcases _root_.Nat.eq_zero_or_pos X with hX | hX
    · left; refine ⟨hX, ?_⟩
      rw [hX] at hxy
      exact hxy.symm
    · right; exact ⟨hX, by omega, sub_eq_zero.mpr hxy⟩

/-- Full equal-length acceptance characterization of `negBaseNegConvDFA k`: `List.zip x y` is
accepted if and only if `[x]_k = -[y]_{-k}`. -/
theorem mem_accepts_negBaseNegConvDFA_iff {k : ℕ} (hk : 1 < k) (x y : List (Fin k))
    (hlen : x.length = y.length) :
    List.zip x y ∈ (negBaseNegConvDFA k).accepts ↔
      _root_.Nat.ofDigits (k : ℤ) (x.map Fin.val).reverse = -Int.negRadixWordVal k y := by
  rw [DFA.mem_accepts]
  change ((negBaseConvDFA k).eval (List.zip x y) = 0 ∨
      (negBaseConvDFA k).eval (List.zip x y) = 4) ↔ _
  rw [negBaseConvDFA_eval_iff hk x y hlen 0, negBaseConvDFA_eval_iff hk x y hlen 4]
  simp only [NegConvInv, ← natCast_ofDigits_eq]
  set X : ℕ := _root_.Nat.ofDigits k (x.map Fin.val).reverse
  constructor
  · rintro (⟨hx, hy⟩ | ⟨_, _, hxy⟩)
    · rw [hx, hy]; simp
    · exact eq_neg_of_add_eq_zero_left hxy
  · intro hxy
    rcases _root_.Nat.eq_zero_or_pos X with hX | hX
    · left; refine ⟨hX, ?_⟩
      rw [hX] at hxy
      omega
    · right; exact ⟨hX, by omega, add_eq_zero_iff_eq_neg.mpr hxy⟩

private def dfaProj₁ {α β σ : Type*} (D : DFA (α × β) σ) : NFA α σ where
  step s a := {t | ∃ b : β, D.step s (a, b) = t}
  start := {D.start}
  accept := D.accept

private lemma mem_evalFrom_dfaProj₁_iff {α β σ : Type*} (D : DFA (α × β) σ) (s t : σ)
    (x : List α) :
    t ∈ (dfaProj₁ D).evalFrom {s} x ↔
      ∃ y : List β, y.length = x.length ∧ D.evalFrom s (List.zip x y) = t := by
  induction x generalizing s with
  | nil =>
    simp only [NFA.evalFrom_nil, Set.mem_singleton_iff, List.length_nil]
    refine ⟨fun h ↦ ⟨[], rfl, by simpa using h.symm⟩, fun ⟨y, hy, hev⟩ ↦ ?_⟩
    obtain rfl : y = [] := List.length_eq_zero_iff.mp hy
    simpa using hev.symm
  | cons a x ih =>
    rw [NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists]
    simp only [dfaProj₁, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨s', ⟨b, rfl⟩, ht⟩
      obtain ⟨y, hy, hev⟩ := (ih (D.step s (a, b))).mp ht
      exact ⟨b :: y, by simp [hy], by simpa using hev⟩
    · rintro ⟨y, hy, hev⟩
      rcases y with _ | ⟨b, y⟩
      · simp at hy
      · simp only [List.length_cons, _root_.Nat.add_right_cancel_iff] at hy
        exact ⟨D.step s (a, b), ⟨b, rfl⟩, (ih _).mpr ⟨y, hy, by simpa using hev⟩⟩

private lemma mem_accepts_dfaProj₁_iff {α β σ : Type*} (D : DFA (α × β) σ) (x : List α) :
    x ∈ (dfaProj₁ D).accepts ↔ ∃ y : List β, y.length = x.length ∧ List.zip x y ∈ D.accepts := by
  rw [NFA.mem_accepts]
  change (∃ t ∈ D.accept, t ∈ (dfaProj₁ D).evalFrom {D.start} x) ↔ _
  simp_rw [mem_evalFrom_dfaProj₁_iff, DFA.mem_accepts, DFA.eval]
  exact ⟨fun ⟨_, ht, y, hy, hev⟩ ↦ ⟨y, hy, hev ▸ ht⟩,
    fun ⟨y, hy, hev⟩ ↦ ⟨_, hev, y, hy, rfl⟩⟩

private def dfaProj₂ {α β σ : Type*} (D : DFA (α × β) σ) : NFA β σ where
  step s b := {t | ∃ a : α, D.step s (a, b) = t}
  start := {D.start}
  accept := D.accept

private lemma mem_evalFrom_dfaProj₂_iff {α β σ : Type*} (D : DFA (α × β) σ) (s t : σ)
    (y : List β) :
    t ∈ (dfaProj₂ D).evalFrom {s} y ↔
      ∃ x : List α, x.length = y.length ∧ D.evalFrom s (List.zip x y) = t := by
  induction y generalizing s with
  | nil =>
    simp only [NFA.evalFrom_nil, Set.mem_singleton_iff, List.length_nil]
    refine ⟨fun h ↦ ⟨[], rfl, by simpa using h.symm⟩, fun ⟨x, hx, hev⟩ ↦ ?_⟩
    obtain rfl : x = [] := List.length_eq_zero_iff.mp hx
    simpa using hev.symm
  | cons b y ih =>
    rw [NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists]
    simp only [dfaProj₂, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨s', ⟨a, rfl⟩, ht⟩
      obtain ⟨x, hx, hev⟩ := (ih (D.step s (a, b))).mp ht
      exact ⟨a :: x, by simp [hx], by simpa using hev⟩
    · rintro ⟨x, hx, hev⟩
      rcases x with _ | ⟨a, x⟩
      · simp at hx
      · simp only [List.length_cons, _root_.Nat.add_right_cancel_iff] at hx
        exact ⟨D.step s (a, b), ⟨a, rfl⟩, (ih _).mpr ⟨x, hx, by simpa using hev⟩⟩

private lemma mem_accepts_dfaProj₂_iff {α β σ : Type*} (D : DFA (α × β) σ) (y : List β) :
    y ∈ (dfaProj₂ D).accepts ↔ ∃ x : List α, x.length = y.length ∧ List.zip x y ∈ D.accepts := by
  rw [NFA.mem_accepts]
  change (∃ t ∈ D.accept, t ∈ (dfaProj₂ D).evalFrom {D.start} y) ↔ _
  simp_rw [mem_evalFrom_dfaProj₂_iff, DFA.mem_accepts, DFA.eval]
  exact ⟨fun ⟨_, ht, x, hx, hev⟩ ↦ ⟨x, hx, hev ▸ ht⟩,
    fun ⟨x, hx, hev⟩ ↦ ⟨_, hev, x, hx, rfl⟩⟩

private lemma eval_prod_zip {α β σ τ : Type*} (D₁ : DFA (α × β) σ) (D₂ : DFA β τ)
    (s₁ : σ) (s₂ : τ) (x : List α) (y : List β) (h : x.length = y.length) :
    let D : DFA (α × β) (σ × τ) :=
      { step := fun p uv ↦ (D₁.step p.1 uv, D₂.step p.2 uv.2)
        start := (D₁.start, D₂.start)
        accept := {p | p.1 ∈ D₁.accept ∧ p.2 ∈ D₂.accept} }
    D.evalFrom (s₁, s₂) (List.zip x y) = (D₁.evalFrom s₁ (List.zip x y), D₂.evalFrom s₂ y) := by
  induction x generalizing y s₁ s₂ with
  | nil => obtain rfl : y = [] := List.length_eq_zero_iff.mp h.symm; rfl
  | cons a x ih =>
    rcases y with _ | ⟨b, y⟩
    · simp at h
    · simp only [List.length_cons, _root_.Nat.add_right_cancel_iff] at h
      exact ih (D₁.step s₁ (a, b)) (D₂.step s₂ b) y h

private lemma eval_prod_zip_fst {α β σ τ : Type*} (D₁ : DFA (α × β) σ) (D₂ : DFA α τ)
    (s₁ : σ) (s₂ : τ) (x : List α) (y : List β) (h : x.length = y.length) :
    let D : DFA (α × β) (σ × τ) :=
      { step := fun p uv ↦ (D₁.step p.1 uv, D₂.step p.2 uv.1)
        start := (D₁.start, D₂.start)
        accept := {p | p.1 ∈ D₁.accept ∧ p.2 ∈ D₂.accept} }
    D.evalFrom (s₁, s₂) (List.zip x y) = (D₁.evalFrom s₁ (List.zip x y), D₂.evalFrom s₂ x) := by
  induction x generalizing y s₁ s₂ with
  | nil => obtain rfl : y = [] := List.length_eq_zero_iff.mp h.symm; rfl
  | cons a x ih =>
    rcases y with _ | ⟨b, y⟩
    · simp at h
    · simp only [List.length_cons, _root_.Nat.add_right_cancel_iff] at h
      exact ih (D₁.step s₁ (a, b)) (D₂.step s₂ a) y h

private lemma length_digits_le_of_lt_pow {k : ℕ} (hk : 2 ≤ k) :
    ∀ (L m : ℕ), m < k ^ L → (_root_.Nat.digits k m).length ≤ L
  | 0, m, hm => by
    obtain rfl : m = 0 := by simpa using hm
    simp
  | L + 1, m, hm => by
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · rw [_root_.Nat.digits_def' hk (_root_.Nat.pos_of_ne_zero hm0), List.length_cons]
      exact _root_.Nat.succ_le_succ (length_digits_le_of_lt_pow hk L (m / k)
        (_root_.Nat.div_lt_of_lt_mul (by rwa [← pow_succ'])))

private lemma evalFrom_boolDFAO_eq {α σ : Type*} (D : DFA α σ) [DecidablePred (· ∈ D.accept)] :
    ∀ (s : σ) (w : List α),
      ({ step := D.step, start := D.start, output := fun q ↦ decide (q ∈ D.accept) } :
        TauCeti.DFAO α σ Bool).evalFrom s w = D.evalFrom s w
  | s, [] => by simp [TauCeti.DFAO.evalFrom_nil]
  | s, a :: w => by
    rw [TauCeti.DFAO.evalFrom_cons, DFA.evalFrom_cons]
    exact evalFrom_boolDFAO_eq D (D.step s a) w

private lemma ofDigits_map_finOfNat {k : ℕ} [NeZero k] (hk : 2 ≤ k) (n : ℕ) :
    _root_.Nat.ofDigits k (List.map Fin.val ((_root_.Nat.digits k n).map (Fin.ofNat k))) = n := by
  rw [List.map_map]
  have hcongr : List.map (Fin.val ∘ Fin.ofNat k) (_root_.Nat.digits k n) =
      List.map id (_root_.Nat.digits k n) :=
    List.map_congr_left fun d hd ↦ by
      simp only [Function.comp_apply, Fin.val_ofNat, id_eq]
      exact _root_.Nat.mod_eq_of_lt (_root_.Nat.digits_lt_base hk hd)
  rw [hcongr, List.map_id, _root_.Nat.ofDigits_digits]

private lemma ofDigits_append_zeros (k : ℕ) :
    ∀ L : List ℕ, _root_.Nat.ofDigits k (L ++ [0, 0]) = _root_.Nat.ofDigits k L
  | [] => by simp [_root_.Nat.ofDigits]
  | d :: t => by
    change d + k * _root_.Nat.ofDigits k (t ++ [0, 0]) = d + k * _root_.Nat.ofDigits k t
    rw [ofDigits_append_zeros k t]

private lemma split_indicator_sign {k : ℕ} (hk : 2 ≤ k) [NeZero k] (neg : Bool)
    (C : DFA (Fin k × Fin k) (Fin 6))
    (hC : ∀ x y : List (Fin k), x.length = y.length →
      (List.zip x y ∈ C.accepts ↔
        _root_.Nat.ofDigits (k : ℤ) (x.map Fin.val).reverse =
          if neg then -Int.negRadixWordVal k y else Int.negRadixWordVal k y))
    {p : ℤ → Bool} (hp : IsNegBaseAutomatic k p) :
    TauCeti.IsAutomatic k (fun n : ℕ ↦ p (if neg then -(n : ℤ) else (n : ℤ))) := by
  classical
  obtain ⟨σM, _, M, hM⟩ := hp
  let D_M : DFA (Fin k) σM := M.toDFA {true}
  let D : DFA (Fin k × Fin k) (Fin 6 × σM) :=
    { step := fun st uv ↦ (C.step st.1 uv, D_M.step st.2 uv.2)
      start := (C.start, D_M.start)
      accept := {st | st.1 ∈ C.accept ∧ st.2 ∈ D_M.accept} }
  have hD : ∀ x y : List (Fin k), x.length = y.length →
      (List.zip x y ∈ D.accepts ↔
        List.zip x y ∈ C.accepts ∧ M.output (M.eval y) = true) := by
    intro x y hxy
    rw [DFA.mem_accepts, DFA.eval, eval_prod_zip C D_M C.start D_M.start x y hxy]
    change (C.eval (List.zip x y) ∈ C.accept ∧ D_M.eval y ∈ D_M.accept) ↔ _
    rw [← DFA.mem_accepts, ← DFA.mem_accepts, TauCeti.DFAO.mem_accepts_toDFA, Set.mem_singleton_iff]
  let D_proj : DFA (Fin k) (Set (Fin 6 × σM)) := (dfaProj₁ D).toDFA
  let D_pad : DFA (Fin k) (Set (Fin 6 × σM)) :=
    { step := D_proj.step, start := D_proj.eval [0, 0], accept := D_proj.accept }
  let M_out : TauCeti.DFAO (Fin k) (Set (Fin 6 × σM)) Bool :=
    { step := D_pad.step, start := D_pad.start, output := fun s ↦ decide (s ∈ D_pad.accept) }
  rw [TauCeti.isAutomatic_iff_exists_dfao_reverse]
  refine ⟨Set (Fin 6 × σM), inferInstance, M_out, fun n ↦ ?_⟩
  let x := ((_root_.Nat.digits k n).map (Fin.ofNat k)).reverse
  have hx_val : _root_.Nat.ofDigits k (x.map Fin.val).reverse = n := by
    simp only [x, List.map_reverse, List.reverse_reverse]; exact ofDigits_map_finOfNat hk n
  have h00 : _root_.Nat.ofDigits k (([0, 0] ++ x).map Fin.val).reverse = n := by
    simp only [List.map_append, List.map_cons, List.map_nil, Fin.val_zero, List.reverse_append,
      List.reverse_cons, List.reverse_nil, List.nil_append]
    rw [show [0] ++ [0] = ([0, 0] : List ℕ) from rfl, ofDigits_append_zeros, hx_val]
  let target : ℤ := if neg then -(n : ℤ) else (n : ℤ)
  have hmem_iff : x ∈ D_pad.accepts ↔ p target = true := by
    change D_proj.eval ([0, 0] ++ x) ∈ D_proj.accept ↔ _
    rw [← DFA.mem_accepts, NFA.toDFA_correct, mem_accepts_dfaProj₁_iff]
    constructor
    · rintro ⟨y, hy, hzip⟩
      obtain ⟨hC_acc, hM_true⟩ := (hD ([0, 0] ++ x) y hy.symm).mp hzip
      have hval_eq := (hC ([0, 0] ++ x) y hy.symm).mp hC_acc
      have h00z : _root_.Nat.ofDigits (k : ℤ) (([0, 0] ++ x).map Fin.val).reverse = (n : ℤ) := by
        rw [← natCast_ofDigits_eq, h00]
      rw [h00z] at hval_eq
      have hy_val : Int.negRadixWordVal k y = target := by
        cases neg <;> simp only [target, Bool.false_eq_true, ↓reduceIte] at hval_eq ⊢ <;> omega
      rw [← hM_true, hM _ y hy_val]
    · intro hpn
      have hn_lt : n < k ^ x.length := by
        simpa [hx_val] using PaperLib.Nat.ofDigits_reverse_lt x
      have hy0_len : (Int.negRadixWord k target).length ≤ x.length + 2 := by
        cases neg
        · exact Int.length_negRadixWord_natCast_le (by omega : 1 < k) hn_lt
        · exact Int.length_negRadixWord_neg_natCast_le (by omega : 1 < k) hn_lt
      let y := List.replicate (x.length + 2 - (Int.negRadixWord k target).length) 0 ++
        Int.negRadixWord k target
      have hy_len : y.length = ([0, 0] ++ x).length := by
        simp only [y, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
        omega
      have hy_val : Int.negRadixWordVal k y = target := by
        simp [y, Int.negRadixWordVal_negRadixWord (by omega : 1 < k)]
      have h00z : _root_.Nat.ofDigits (k : ℤ) (([0, 0] ++ x).map Fin.val).reverse = (n : ℤ) := by
        rw [← natCast_ofDigits_eq, h00]
      refine ⟨y, hy_len, (hD ([0, 0] ++ x) y hy_len.symm).mpr ⟨?_, ?_⟩⟩
      · refine (hC ([0, 0] ++ x) y hy_len.symm).mpr ?_
        rw [h00z, hy_val]
        cases neg <;> simp [target]
      · exact (hM target y hy_val).trans hpn
  have hout : M_out.output (M_out.eval x) = decide (x ∈ D_pad.accepts) := by
    change decide (M_out.eval x ∈ D_pad.accept) = _
    rw [TauCeti.DFAO.eval_eq_evalFrom, evalFrom_boolDFAO_eq D_pad D_pad.start x]; rfl
  rw [hout, hmem_iff]; cases p target <;> simp

/-- **Walnut's `split` theorem (positive ray)**: for `2 ≤ k`, if `a : ℤ → Δ` is
`(-k)`-automatic, then its restriction `fun n : ℕ ↦ a (n : ℤ)` to `ℕ` is `k`-automatic. -/
theorem IsNegBaseAutomatic.split_natCast {k : ℕ} (hk : 2 ≤ k) [NeZero k] {Δ : Type*}
    {a : ℤ → Δ} (ha : IsNegBaseAutomatic k a) :
    TauCeti.IsAutomatic k (fun n : ℕ ↦ a (n : ℤ)) := by
  classical
  rw [TauCeti.isAutomatic_iff_finite_range_and_forall_decide_eq]
  refine ⟨(ha.finite_range (by omega)).subset (Set.range_comp_subset_range _root_.Nat.cast a),
    fun d ↦ ?_⟩
  exact split_indicator_sign hk false (negBaseConvDFA k)
    (fun x y hxy ↦ by simpa using mem_accepts_negBaseConvDFA_iff (by omega) x y hxy)
    (ha.map fun x ↦ decide (x = d))

/-- **Walnut's `split` theorem (negative ray)**: for `2 ≤ k`, if `a : ℤ → Δ` is
`(-k)`-automatic, then `fun n : ℕ ↦ a (-(n : ℤ))` is `k`-automatic. -/
theorem IsNegBaseAutomatic.split_neg_natCast {k : ℕ} (hk : 2 ≤ k) [NeZero k] {Δ : Type*}
    {a : ℤ → Δ} (ha : IsNegBaseAutomatic k a) :
    TauCeti.IsAutomatic k (fun n : ℕ ↦ a (-(n : ℤ))) := by
  classical
  rw [TauCeti.isAutomatic_iff_finite_range_and_forall_decide_eq]
  refine ⟨(ha.finite_range (by omega)).subset
    (Set.range_comp_subset_range (fun n : ℕ ↦ -(n : ℤ)) a), fun d ↦ ?_⟩
  exact split_indicator_sign hk true (negBaseNegConvDFA k)
    (fun x y hxy ↦ by simpa using mem_accepts_negBaseNegConvDFA_iff (by omega) x y hxy)
    (ha.map fun x ↦ decide (x = d))

private lemma rsplit_bool_nonneg {k : ℕ} (hk : 2 ≤ k) [NeZero k] {p : ℕ → Bool}
    (hp : TauCeti.IsAutomatic k p) :
    IsNegBaseAutomatic k (fun n : ℤ ↦ if 0 ≤ n then p n.toNat else false) := by
  classical
  obtain ⟨m, hm, hm_le⟩ : ∃ m : ℕ, k = m + 1 ∧ k ≤ m + 1 := ⟨k - 1, by omega, by omega⟩
  subst hm
  obtain ⟨σM, _, M, hM⟩ :=
    (TauCeti.isAutomatic_iff_exists_dfao_output_eval_eq_ofDigits_reverse (d := m) hk hm_le).mp hp
  let D_M : DFA (Fin (m + 1)) σM := M.toDFA {true}
  let D : DFA (Fin (m + 1) × Fin (m + 1)) (Fin 6 × σM) :=
    { step := fun st uv ↦ ((negBaseConvDFA (m + 1)).step st.1 uv, D_M.step st.2 uv.1)
      start := ((negBaseConvDFA (m + 1)).start, D_M.start)
      accept := {st | st.1 ∈ (negBaseConvDFA (m + 1)).accept ∧ st.2 ∈ D_M.accept} }
  have hD : ∀ x y : List (Fin (m + 1)), x.length = y.length →
      (List.zip x y ∈ D.accepts ↔
        List.zip x y ∈ (negBaseConvDFA (m + 1)).accepts ∧
          p (_root_.Nat.ofDigits (m + 1) (x.map Fin.val).reverse) = true) := by
    intro x y hxy
    rw [DFA.mem_accepts, DFA.eval,
      eval_prod_zip_fst (negBaseConvDFA (m + 1)) D_M
        (negBaseConvDFA (m + 1)).start D_M.start x y hxy]
    change ((negBaseConvDFA (m + 1)).eval (List.zip x y) ∈ (negBaseConvDFA (m + 1)).accept ∧
      D_M.eval x ∈ D_M.accept) ↔ _
    rw [← DFA.mem_accepts, ← DFA.mem_accepts, TauCeti.DFAO.mem_accepts_toDFA, Set.mem_singleton_iff,
      hM x]
  let D_proj : DFA (Fin (m + 1)) (Set (Fin 6 × σM)) := (dfaProj₂ D).toDFA
  let M_out : TauCeti.DFAO (Fin (m + 1)) (Set (Fin 6 × σM)) Bool :=
    { step := D_proj.step, start := D_proj.start, output := fun s ↦ decide (s ∈ D_proj.accept) }
  refine ⟨Set (Fin 6 × σM), inferInstance, M_out, fun n y hy ↦ ?_⟩
  have hmem_iff : y ∈ D_proj.accepts ↔ (0 ≤ n ∧ p n.toNat = true) := by
    rw [NFA.toDFA_correct, mem_accepts_dfaProj₂_iff]
    constructor
    · rintro ⟨x, hx, hzip⟩
      obtain ⟨hC_acc, hM_true⟩ := (hD x y hx).mp hzip
      have hval_eq := (mem_accepts_negBaseConvDFA_iff (by omega) x y hx).mp hC_acc
      rw [hy, ← natCast_ofDigits_eq] at hval_eq
      set d : ℕ := _root_.Nat.ofDigits (m + 1) (x.map Fin.val).reverse
      have hnn : (0 : ℤ) ≤ (d : ℤ) := _root_.Int.natCast_nonneg d
      have hn0 : 0 ≤ n := hval_eq ▸ hnn
      have htoNat : n.toNat = d :=
        _root_.Int.ofNat.inj ((_root_.Int.toNat_of_nonneg hn0).trans hval_eq.symm)
      rw [htoNat, hM_true]
      exact ⟨hn0, rfl⟩
    · rintro ⟨hn0, hpn⟩
      have hm_lt : n.toNat < (m + 1) ^ y.length := by
        have hlt := Int.natAbs_negRadixWordVal_lt y; rw [hy] at hlt; omega
      let x₀ := ((_root_.Nat.digits (m + 1) n.toNat).map (Fin.ofNat (m + 1))).reverse
      have hx₀_len : x₀.length ≤ y.length := by
        simpa [x₀] using length_digits_le_of_lt_pow hk y.length n.toNat hm_lt
      let x := List.replicate (y.length - x₀.length) 0 ++ x₀
      have hx_len : x.length = y.length := by
        simp only [x, List.length_append, List.length_replicate]; omega
      have hx_val : _root_.Nat.ofDigits (m + 1) (x.map Fin.val).reverse = n.toNat := by
        simp only [x, nat_ofDigits_reverse_replicate_zero_append, x₀, List.map_reverse,
          List.reverse_reverse]
        exact ofDigits_map_finOfNat hk n.toNat
      have hx_val_z : _root_.Nat.ofDigits ((m + 1 : ℕ) : ℤ) (x.map Fin.val).reverse = n := by
        rw [← natCast_ofDigits_eq, hx_val, _root_.Int.toNat_of_nonneg hn0]
      refine ⟨x, hx_len, (hD x y hx_len).mpr ⟨?_, ?_⟩⟩
      · exact (mem_accepts_negBaseConvDFA_iff (by omega) x y hx_len).mpr (hx_val_z.trans hy.symm)
      · rw [hx_val, hpn]
  have hout : M_out.output (M_out.eval y) = decide (y ∈ D_proj.accepts) := by
    change decide (M_out.eval y ∈ D_proj.accept) = _
    rw [TauCeti.DFAO.eval_eq_evalFrom, evalFrom_boolDFAO_eq D_proj D_proj.start y]; rfl
  rw [hout, hmem_iff]; by_cases hn0 : 0 ≤ n <;> simp [hn0]

private lemma rsplit_bool_nonpos {k : ℕ} (hk : 2 ≤ k) [NeZero k] {p : ℕ → Bool}
    (hp : TauCeti.IsAutomatic k p) :
    IsNegBaseAutomatic k (fun n : ℤ ↦ if n ≤ 0 then p (-n).toNat else false) := by
  classical
  obtain ⟨m, hm, hm_le⟩ : ∃ m : ℕ, k = m + 1 ∧ k ≤ m + 1 := ⟨k - 1, by omega, by omega⟩
  subst hm
  obtain ⟨σM, _, M, hM⟩ :=
    (TauCeti.isAutomatic_iff_exists_dfao_output_eval_eq_ofDigits_reverse (d := m) hk hm_le).mp hp
  let D_M : DFA (Fin (m + 1)) σM := M.toDFA {true}
  let D : DFA (Fin (m + 1) × Fin (m + 1)) (Fin 6 × σM) :=
    { step := fun st uv ↦ ((negBaseNegConvDFA (m + 1)).step st.1 uv, D_M.step st.2 uv.1)
      start := ((negBaseNegConvDFA (m + 1)).start, D_M.start)
      accept := {st | st.1 ∈ (negBaseNegConvDFA (m + 1)).accept ∧ st.2 ∈ D_M.accept} }
  have hD : ∀ x y : List (Fin (m + 1)), x.length = y.length →
      (List.zip x y ∈ D.accepts ↔
        List.zip x y ∈ (negBaseNegConvDFA (m + 1)).accepts ∧
          p (_root_.Nat.ofDigits (m + 1) (x.map Fin.val).reverse) = true) := by
    intro x y hxy
    rw [DFA.mem_accepts, DFA.eval,
      eval_prod_zip_fst (negBaseNegConvDFA (m + 1)) D_M
        (negBaseNegConvDFA (m + 1)).start D_M.start x y hxy]
    change ((negBaseNegConvDFA (m + 1)).eval (List.zip x y) ∈ (negBaseNegConvDFA (m + 1)).accept ∧
      D_M.eval x ∈ D_M.accept) ↔ _
    rw [← DFA.mem_accepts, ← DFA.mem_accepts, TauCeti.DFAO.mem_accepts_toDFA, Set.mem_singleton_iff,
      hM x]
  let D_proj : DFA (Fin (m + 1)) (Set (Fin 6 × σM)) := (dfaProj₂ D).toDFA
  let M_out : TauCeti.DFAO (Fin (m + 1)) (Set (Fin 6 × σM)) Bool :=
    { step := D_proj.step, start := D_proj.start, output := fun s ↦ decide (s ∈ D_proj.accept) }
  refine ⟨Set (Fin 6 × σM), inferInstance, M_out, fun n y hy ↦ ?_⟩
  have hmem_iff : y ∈ D_proj.accepts ↔ (n ≤ 0 ∧ p (-n).toNat = true) := by
    rw [NFA.toDFA_correct, mem_accepts_dfaProj₂_iff]
    constructor
    · rintro ⟨x, hx, hzip⟩
      obtain ⟨hC_acc, hM_true⟩ := (hD x y hx).mp hzip
      have hval_eq := (mem_accepts_negBaseNegConvDFA_iff (by omega) x y hx).mp hC_acc
      rw [hy, ← natCast_ofDigits_eq] at hval_eq
      set d : ℕ := _root_.Nat.ofDigits (m + 1) (x.map Fin.val).reverse
      have hn0 : n ≤ 0 := by linarith [_root_.Int.natCast_nonneg d]
      have htoNat : (-n).toNat = d :=
        _root_.Int.ofNat.inj ((_root_.Int.toNat_of_nonneg (by omega)).trans hval_eq.symm)
      rw [htoNat, hM_true]
      exact ⟨hn0, rfl⟩
    · rintro ⟨hn0, hpn⟩
      have hm_lt : (-n).toNat < (m + 1) ^ y.length := by
        have hlt := Int.natAbs_negRadixWordVal_lt y; rw [hy] at hlt; omega
      let x₀ := ((_root_.Nat.digits (m + 1) (-n).toNat).map (Fin.ofNat (m + 1))).reverse
      have hx₀_len : x₀.length ≤ y.length := by
        simpa [x₀] using length_digits_le_of_lt_pow hk y.length (-n).toNat hm_lt
      let x := List.replicate (y.length - x₀.length) 0 ++ x₀
      have hx_len : x.length = y.length := by
        simp only [x, List.length_append, List.length_replicate]; omega
      have hx_val : _root_.Nat.ofDigits (m + 1) (x.map Fin.val).reverse = (-n).toNat := by
        simp only [x, nat_ofDigits_reverse_replicate_zero_append, x₀, List.map_reverse,
          List.reverse_reverse]
        exact ofDigits_map_finOfNat hk (-n).toNat
      have hx_val_z : _root_.Nat.ofDigits ((m + 1 : ℕ) : ℤ) (x.map Fin.val).reverse = -n := by
        rw [← natCast_ofDigits_eq, hx_val, _root_.Int.toNat_of_nonneg (by omega)]
      refine ⟨x, hx_len, (hD x y hx_len).mpr ⟨?_, ?_⟩⟩
      · exact (mem_accepts_negBaseNegConvDFA_iff (by omega) x y hx_len).mpr
          (hx_val_z.trans (by rw [hy]))
      · rw [hx_val, hpn]
  have hout : M_out.output (M_out.eval y) = decide (y ∈ D_proj.accepts) := by
    change decide (M_out.eval y ∈ D_proj.accept) = _
    rw [TauCeti.DFAO.eval_eq_evalFrom, evalFrom_boolDFAO_eq D_proj D_proj.start y]; rfl
  rw [hout, hmem_iff]; by_cases hn0 : n ≤ 0 <;> simp [hn0]

/-- **Two-ray gluing theorem (`rsplit` + `join`)**: for `2 ≤ k`, if `aPos, aNeg : ℕ → Δ` are both
`k`-automatic, then the two-sided word taking `aPos n.toNat` for `n ≥ 0` and `aNeg (-n - 1).toNat`
for `n < 0` is `(-k)`-automatic. -/
theorem isNegBaseAutomatic_piecewise {k : ℕ} (hk : 2 ≤ k) [NeZero k] {Δ : Type*}
    {aPos aNeg : ℕ → Δ} (hPos : TauCeti.IsAutomatic k aPos) (hNeg : TauCeti.IsAutomatic k aNeg) :
    IsNegBaseAutomatic k (fun n : ℤ ↦ if 0 ≤ n then aPos n.toNat else aNeg (-n - 1).toNat) := by
  classical
  have hcond : IsNegBaseAutomatic k (fun n : ℤ ↦ decide (0 ≤ n)) := by
    have h1 := rsplit_bool_nonneg hk (TauCeti.isAutomatic_const (k := k) true)
    have heq : (fun n : ℤ ↦ if 0 ≤ n then true else false) = fun n : ℤ ↦ decide (0 ≤ n) := by
      ext n; by_cases hn : 0 ≤ n <;> simp [hn]
    rwa [heq] at h1
  have hcondNeg : IsNegBaseAutomatic k (fun n : ℤ ↦ decide (n ≤ 0)) := by
    have h1 := rsplit_bool_nonpos hk (TauCeti.isAutomatic_const (k := k) true)
    have heq : (fun n : ℤ ↦ if n ≤ 0 then true else false) = fun n : ℤ ↦ decide (n ≤ 0) := by
      ext n; by_cases hn : n ≤ 0 <;> simp [hn]
    rwa [heq] at h1
  have hPos' : IsNegBaseAutomatic k (fun n : ℤ ↦ if 0 ≤ n then aPos n.toNat else aPos 0) := by
    rw [isNegBaseAutomatic_iff_finite_range_and_forall_decide_eq (by omega)]
    refine ⟨?_, fun d ↦ ?_⟩
    · refine (hPos.finite_range.union (Set.finite_singleton (aPos 0))).subset ?_
      rintro y ⟨n, rfl⟩
      by_cases hn : 0 ≤ n
      · exact Or.inl ⟨n.toNat, by simp [hn]⟩
      · exact Or.inr (by simp [hn])
    · have hp := rsplit_bool_nonneg hk (hPos.map fun x ↦ decide (x = d))
      have heq : (fun n : ℤ ↦ decide ((if 0 ≤ n then aPos n.toNat else aPos 0) = d)) =
          (fun n : ℤ ↦ if decide (0 ≤ n) then
            (if 0 ≤ n then decide (aPos n.toNat = d) else false)
            else decide (aPos 0 = d)) := by
        ext n; by_cases hn : 0 ≤ n <;> simp [hn]
      rw [heq]
      exact hcond.ite hp (isNegBaseAutomatic_const k (decide (aPos 0 = d)))
  have hNeg' :
      IsNegBaseAutomatic k (fun n : ℤ ↦ if n ≤ 0 then aNeg ((-n).toNat - 1) else aNeg 0) := by
    rw [isNegBaseAutomatic_iff_finite_range_and_forall_decide_eq (by omega)]
    refine ⟨?_, fun d ↦ ?_⟩
    · refine ((hNeg.comp_sub 1).finite_range.union (Set.finite_singleton (aNeg 0))).subset ?_
      rintro y ⟨n, rfl⟩
      by_cases hn : n ≤ 0
      · exact Or.inl ⟨(-n).toNat, by simp [hn]⟩
      · exact Or.inr (by simp [hn])
    · have hn := rsplit_bool_nonpos hk ((hNeg.comp_sub 1).map fun x ↦ decide (x = d))
      have heq :
          (fun n : ℤ ↦ decide ((if n ≤ 0 then aNeg ((-n).toNat - 1) else aNeg 0) = d)) =
          (fun n : ℤ ↦ if decide (n ≤ 0) then
            (if n ≤ 0 then decide (aNeg ((-n).toNat - 1) = d) else false)
            else decide (aNeg 0 = d)) := by
        ext n; by_cases hn' : n ≤ 0 <;> simp [hn']
      rw [heq]
      exact hcondNeg.ite hn (isNegBaseAutomatic_const k (decide (aNeg 0 = d)))
  have heq : (fun n : ℤ ↦ if 0 ≤ n then aPos n.toNat else aNeg (-n - 1).toNat) =
      (fun n : ℤ ↦ if decide (0 ≤ n) then
        (if 0 ≤ n then aPos n.toNat else aPos 0)
      else (if n ≤ 0 then aNeg ((-n).toNat - 1) else aNeg 0)) := by
    ext n
    by_cases hn : 0 ≤ n
    · simp only [decide_eq_true_eq, hn, ↓reduceIte]
    · have hn_le : n ≤ 0 := by omega
      have hsub : (-n).toNat - 1 = (-n - 1).toNat := by omega
      simp only [hn, decide_false, ↓reduceIte, hn_le, hsub, Bool.false_eq_true]
  rw [heq]
  exact hcond.ite hPos' hNeg'

end PaperLib.AutomaticSequence

namespace PaperLib.IsAutomatic

section

open PaperLib.AutomaticSequence

/-- **Walnut's `rsplit` theorem (non-negative ray)**: for `2 ≤ k`, if `a : ℕ → Δ` is
`k`-automatic and `d₀ : Δ`, then `fun n : ℤ ↦ if 0 ≤ n then a n.toNat else d₀` is
`(-k)`-automatic. -/
theorem rsplit_nonneg {k : ℕ} (hk : 2 ≤ k) [NeZero k] {Δ : Type*}
    {a : ℕ → Δ} (ha : TauCeti.IsAutomatic k a) (d₀ : Δ) :
    IsNegBaseAutomatic k (fun n : ℤ ↦ if 0 ≤ n then a n.toNat else d₀) := by
  classical
  have hcond : IsNegBaseAutomatic k (fun n : ℤ ↦ decide (0 ≤ n)) := by
    have h1 := rsplit_bool_nonneg hk (TauCeti.isAutomatic_const (k := k) true)
    have heq : (fun n : ℤ ↦ if 0 ≤ n then true else false) = fun n : ℤ ↦ decide (0 ≤ n) := by
      ext n; by_cases hn : 0 ≤ n <;> simp [hn]
    rwa [heq] at h1
  rw [isNegBaseAutomatic_iff_finite_range_and_forall_decide_eq (by omega)]
  refine ⟨?_, fun d ↦ ?_⟩
  · refine (ha.finite_range.union (Set.finite_singleton d₀)).subset ?_
    rintro y ⟨n, rfl⟩
    by_cases hn : 0 ≤ n
    · exact Or.inl ⟨n.toNat, by simp [hn]⟩
    · exact Or.inr (by simp [hn])
  · have hpos := rsplit_bool_nonneg hk (ha.map fun x ↦ decide (x = d))
    have heq : (fun n : ℤ ↦ decide ((if 0 ≤ n then a n.toNat else d₀) = d)) =
        (fun n : ℤ ↦ if decide (0 ≤ n) then
          (if 0 ≤ n then decide (a n.toNat = d) else false)
          else decide (d₀ = d)) := by
      ext n; by_cases hn : 0 ≤ n <;> simp [hn]
    rw [heq]
    exact hcond.ite hpos (isNegBaseAutomatic_const k (decide (d₀ = d)))

/-- **Walnut's `rsplit` theorem (non-positive ray)**: for `2 ≤ k`, if `a : ℕ → Δ` is
`k`-automatic and `d₀ : Δ`, then `fun n : ℤ ↦ if n ≤ 0 then a (-n).toNat else d₀` is
`(-k)`-automatic. -/
theorem rsplit_nonpos {k : ℕ} (hk : 2 ≤ k) [NeZero k] {Δ : Type*}
    {a : ℕ → Δ} (ha : TauCeti.IsAutomatic k a) (d₀ : Δ) :
    IsNegBaseAutomatic k (fun n : ℤ ↦ if n ≤ 0 then a (-n).toNat else d₀) := by
  classical
  have hcond : IsNegBaseAutomatic k (fun n : ℤ ↦ decide (n ≤ 0)) := by
    have h1 := rsplit_bool_nonpos hk (TauCeti.isAutomatic_const (k := k) true)
    have heq : (fun n : ℤ ↦ if n ≤ 0 then true else false) = fun n : ℤ ↦ decide (n ≤ 0) := by
      ext n; by_cases hn : n ≤ 0 <;> simp [hn]
    rwa [heq] at h1
  rw [isNegBaseAutomatic_iff_finite_range_and_forall_decide_eq (by omega)]
  refine ⟨?_, fun d ↦ ?_⟩
  · refine (ha.finite_range.union (Set.finite_singleton d₀)).subset ?_
    rintro y ⟨n, rfl⟩
    by_cases hn : n ≤ 0
    · exact Or.inl ⟨(-n).toNat, by simp [hn]⟩
    · exact Or.inr (by simp [hn])
  · have hneg := rsplit_bool_nonpos hk (ha.map fun x ↦ decide (x = d))
    have heq : (fun n : ℤ ↦ decide ((if n ≤ 0 then a (-n).toNat else d₀) = d)) =
        (fun n : ℤ ↦ if decide (n ≤ 0) then
          (if n ≤ 0 then decide (a (-n).toNat = d) else false)
          else decide (d₀ = d)) := by
      ext n; by_cases hn : n ≤ 0 <;> simp [hn]
    rw [heq]
    exact hcond.ite hneg (isNegBaseAutomatic_const k (decide (d₀ = d)))
end
end PaperLib.IsAutomatic
end BaseConversion
