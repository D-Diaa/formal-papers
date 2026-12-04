/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Words.GrayCode
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Circular Run-Free Binary Words, Lucas Strings, and Baril–Vajnovszki Gray Codes

Circular run-length avoidance (`PaperLib.List.IsCircularRunFree`), $p$-Lucas binary strings
(`PaperLib.List.IsLucasString`, `PaperLib.List.lucasWords`), the Baril–Vajnovszki Gray code via
filtered binary reflected Gray codes (`PaperLib.List.brgcAvoidZerosLin`,
`PaperLib.List.brgcAvoidZerosSuffix`, `PaperLib.List.brgcAvoidZerosCirc`,
`PaperLib.List.lucasGrayCode`), and the $3$-Lucas transfer-matrix parity obstruction when
$4 \mid n$. Proved under standard Lean axioms.

## Main definitions

* `PaperLib.List.IsCircularRunFree`, `PaperLib.List.IsLucasString`, `PaperLib.List.lucasWords`:
  cyclic run-avoidance predicate, $p$-Lucas strings (`a = true`), and fixed-length word sets.
* `PaperLib.List.brgcAvoidZerosLin`, `PaperLib.List.brgcAvoidZerosSuffix`,
  `PaperLib.List.firstLin`, `PaperLib.List.brgcAvoidZerosCirc`, `PaperLib.List.lucasGrayCode`:
  linearly, suffix-, and circularly zero-run-filtered BRGC lists and canonical head word.
* `PaperLib.List.lucasThreeParityMatrix`: $3 \times 3$ transfer matrix for $3$-Lucas parity sums.

## Main results

* `PaperLib.List.isCircularRunFree_nil`, `PaperLib.List.isCircularRunFree_bitCompl`,
  `PaperLib.List.isCircularRunFree_three_iff`: empty, complement, and length-`3` characterizations.
* `PaperLib.List.brgcAvoidZerosSuffix_head?`, `PaperLib.List.brgcAvoidZerosSuffix_getLast?`,
  `PaperLib.List.brgcAvoidZerosSuffix_isGrayCode`, `PaperLib.List.brgcAvoidZerosLin_isGrayCode`:
  endpoints and Gray-code verification for suffix- and linearly filtered BRGC lists.
* `PaperLib.List.lucasGrayCode_perm_lucasWords`, `PaperLib.List.brgcAvoidZerosCirc_eq_blocks`,
  `PaperLib.List.brgcAvoidZerosCirc_isGrayCode`, `PaperLib.List.lucasGrayCode_isGrayCode`:
  Baril–Vajnovszki theorem (`2 ≤ p`, `p ≤ n`, `n % (p + 1) ≠ 0`).
* `PaperLib.List.lucasThreeParityMatrix_pow_four`,
  `PaperLib.List.sum_lucasWords_three_parity_eq_trace`,
  `PaperLib.List.sum_lucasWords_three_parity_mod_four_eq_zero`,
  `PaperLib.List.abs_sum_neg_one_pow_bitSum_le_one_of_isGrayCode`,
  `PaperLib.List.not_exists_grayCode_lucasWords_three`,
  `PaperLib.List.lucasGrayCode_five_three_isGrayCode`,
  `PaperLib.List.not_exists_grayCode_lucasWords_four_three`: parity obstruction and witnesses.

## References

* J.-L. Baril and V. Vajnovszki, *Minimal change list for Lucas strings and some graph theoretic
  consequences*, Theoret. Comput. Sci. 346 (2005), 189–199, doi:10.1016/j.tcs.2005.08.020.
* J. R. Bitner, G. Ehrlich, and E. M. Reingold, *Efficient generation of the binary reflected gray
  code and its applications*, Commun. ACM 19 (1976), 517–521, doi:10.1145/360336.360343.
* L. Goddyn and P. Gvozdjak, *Binary Gray Codes with Long Bit Runs*, Electron. J. Combin. 10
  (2003), Research Paper 27, doi:10.37236/1720.
* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  doi:10.1017/cbo9780511801655.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, Cambridge University Press, 1997,
  doi:10.1017/cbo9780511805967.
-/

public section

namespace PaperLib.List

open _root_.List

section CircularRunFree

/-- A binary word `ω : List Bool` is circular `p`-run-free for letter `a` if every cyclic window
of length `p` contains at least one entry distinct from `a`. -/
@[expose] def IsCircularRunFree (a : Bool) (p : ℕ) (ω : List Bool) : Prop :=
  ∀ i : Fin ω.length, ∃ k : Fin p, ω[(i.1 + k.1) % ω.length]'(Nat.mod_lt _ i.pos) ≠ a

lemma isCircularRunFree_def (a : Bool) (p : ℕ) (ω : List Bool) :
    IsCircularRunFree a p ω =
      ∀ i : Fin ω.length, ∃ k : Fin p, ω[(i.1 + k.1) % ω.length]'(Nat.mod_lt _ i.pos) ≠ a :=
  rfl

/-- Logical characterization of `PaperLib.List.IsCircularRunFree`. -/
@[grind =] lemma isCircularRunFree_iff {a : Bool} {p : ℕ} {ω : List Bool} :
    IsCircularRunFree a p ω ↔
      ∀ i : Fin ω.length, ∃ k : Fin p, ω[(i.1 + k.1) % ω.length]'(Nat.mod_lt _ i.pos) ≠ a :=
  Iff.rfl

/-- Decidability of `PaperLib.List.IsCircularRunFree`. -/
instance instDecidableIsCircularRunFree (a : Bool) (p : ℕ) (ω : List Bool) :
    Decidable (IsCircularRunFree a p ω) :=
  decidable_of_iff
    (∀ i : Fin ω.length, ∃ k : Fin p, ω[(i.1 + k.1) % ω.length]'(Nat.mod_lt _ i.pos) ≠ a)
    isCircularRunFree_iff.symm

lemma isCircularRunFree_nil (a : Bool) (p : ℕ) : IsCircularRunFree a p [] :=
  fun i ↦ Fin.elim0 i

/-- Bitwise complementation exchanges `a`-run freedom and `(!a)`-run freedom. -/
lemma isCircularRunFree_bitCompl (a : Bool) (p : ℕ) (ω : List Bool) :
    IsCircularRunFree (!a) p (bitCompl ω) ↔ IsCircularRunFree a p ω := by
  simp only [isCircularRunFree_iff]
  have hlen : (bitCompl ω).length = ω.length := length_bitCompl ω
  constructor
  · intro h i
    have hi_len : i.1 < (bitCompl ω).length := hlen.symm ▸ i.2
    obtain ⟨k, hk⟩ := h ⟨i.1, hi_len⟩
    refine ⟨k, fun heq ↦ hk ?_⟩
    have hmod_lt : (i.1 + k.1) % ω.length < ω.length := Nat.mod_lt _ i.pos
    have hidx : (i.1 + k.1) % (bitCompl ω).length = (i.1 + k.1) % ω.length :=
      congrArg ((i.1 + k.1) % ·) hlen
    have hopt : (bitCompl ω)[(i.1 + k.1) % ω.length]'(hlen.symm ▸ hmod_lt) = !a := by
      have ho : (bitCompl ω)[(i.1 + k.1) % ω.length]? = some (!a) := by
        rw [bitCompl_def, getElem?_map, getElem?_eq_getElem hmod_lt, heq]; rfl
      rw [getElem?_eq_getElem (hlen.symm ▸ hmod_lt)] at ho
      exact Option.some.inj ho
    have hopt2 : (bitCompl ω)[(i.1 + k.1) % (bitCompl ω).length]? = some (!a) := by
      rw [hidx, getElem?_eq_getElem (hlen.symm ▸ hmod_lt), hopt]
    rw [getElem?_eq_getElem (Nat.mod_lt _ (Nat.zero_lt_of_lt hi_len))] at hopt2
    exact Option.some.inj hopt2
  · intro h i
    have hi_len : i.1 < ω.length := hlen ▸ i.2
    obtain ⟨k, hk⟩ := h ⟨i.1, hi_len⟩
    refine ⟨k, fun heq ↦ hk ?_⟩
    let idx := (i.1 + k.1) % ω.length
    have hmod_lt : idx < ω.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hi_len)
    have hidx : (i.1 + k.1) % (bitCompl ω).length = idx := congrArg ((i.1 + k.1) % ·) hlen
    have hopt1 : (bitCompl ω)[idx]? = some !(ω[idx]'hmod_lt) := by
      rw [bitCompl_def, getElem?_map, getElem?_eq_getElem hmod_lt]; rfl
    have hopt2 : (bitCompl ω)[idx]? = some (!a) := by
      rw [← hidx, getElem?_eq_getElem (Nat.mod_lt _ i.pos), heq]
    exact Bool.not_inj (Option.some.inj (hopt1.symm.trans hopt2))

/-- Cyclic length-`3` window characterization: for `ω.length = n ≥ 3`, `IsCircularRunFree a 3 ω`
holds iff no three cyclically consecutive entries `(i - 1, i, i + 1) mod n` all equal `a`. -/
theorem isCircularRunFree_three_iff {a : Bool} {n : ℕ} (hn : 3 ≤ n) {ω : List Bool}
    (hω : ω.length = n) :
    IsCircularRunFree a 3 ω ↔
      ∀ i : Fin n, ¬ (ω[(i.1 + n - 1) % n]'(by rw [hω]; exact Nat.mod_lt _ (by omega)) = a ∧
        ω[i.1]'(by rw [hω]; exact i.2) = a ∧
        ω[(i.1 + 1) % n]'(by rw [hω]; exact Nat.mod_lt _ (by omega)) = a) := by
  rw [isCircularRunFree_iff]
  constructor
  · intro h i ⟨h0, h1, h2⟩
    let jval := (i.1 + n - 1) % n
    let j : Fin ω.length := ⟨jval, by rw [hω]; exact Nat.mod_lt _ (by omega)⟩
    obtain ⟨k, hk⟩ := h j
    have hj_val : j.1 = (i.1 + n - 1) % n := rfl
    have hlen_mod : ∀ x : ℕ, x % ω.length = x % n := fun x ↦ by rw [hω]
    have hm0 : (j.1 + 0) % ω.length = (i.1 + n - 1) % n := by
      rw [hlen_mod, hj_val, Nat.add_zero, Nat.mod_mod]
    have hm1 : (j.1 + 1) % ω.length = i.1 := by
      rw [hlen_mod, hj_val, show i.1 + n - 1 = i.1 + (n - 1) by omega, Nat.mod_add_mod,
        show i.1 + (n - 1) + 1 = i.1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    have hm2 : (j.1 + 2) % ω.length = (i.1 + 1) % n := by
      rw [hlen_mod, hj_val, show i.1 + n - 1 = i.1 + (n - 1) by omega, Nat.mod_add_mod,
        show i.1 + (n - 1) + 2 = (i.1 + 1) + n by omega, Nat.add_mod_right]
    fin_cases k
    · exact hk (by simpa only [hm0] using h0)
    · exact hk (by simpa only [hm1] using h1)
    · exact hk (by simpa only [hm2] using h2)
  · intro h j
    let ival := (j.1 + 1) % n
    let i : Fin n := ⟨ival, Nat.mod_lt _ (by omega)⟩
    have hi_val : i.1 = (j.1 + 1) % n := rfl
    have hj_lt_n : j.1 < n := hω ▸ j.2
    have hlen_mod : ∀ x : ℕ, x % ω.length = x % n := fun x ↦ by rw [hω]
    have hi0 : (i.1 + n - 1) % n = j.1 := by
      rw [hi_val, show (j.1 + 1) % n + n - 1 = (j.1 + 1) % n + (n - 1) by omega, Nat.mod_add_mod,
        show j.1 + 1 + (n - 1) = j.1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt_n]
    have hi1 : i.1 = (j.1 + 1) % ω.length := by rw [hi_val, hlen_mod]
    have hi2 : (i.1 + 1) % n = (j.1 + 2) % ω.length := by
      rw [hi_val, hlen_mod, Nat.mod_add_mod, show j.1 + 1 + 1 = j.1 + 2 by omega]
    by_contra hnone; push Not at hnone
    have h0 := hnone 0; have h1 := hnone 1; have h2 := hnone 2
    simp only [Fin.val_zero, Nat.add_zero, Fin.val_one, Fin.val_two,
      Nat.mod_eq_of_lt j.2] at h0 h1 h2
    exact h i ⟨by simpa only [hi0] using h0, by simpa only [hi1] using h1,
      by simpa only [hi2] using h2⟩

/-- A binary word `ω : List Bool` is a `p`-Lucas string if it has no `p` cyclically consecutive
`true` entries. -/
@[expose] def IsLucasString (p : ℕ) (ω : List Bool) : Prop := IsCircularRunFree true p ω

lemma isLucasString_def (p : ℕ) (ω : List Bool) :
    IsLucasString p ω = IsCircularRunFree true p ω := rfl

@[simp, grind =] lemma isLucasString_iff {p : ℕ} {ω : List Bool} :
    IsLucasString p ω ↔ IsCircularRunFree true p ω := Iff.rfl

instance instDecidableIsLucasString (p : ℕ) (ω : List Bool) :
    Decidable (IsLucasString p ω) :=
  inferInstanceAs (Decidable (IsCircularRunFree true p ω))

/-- The finite set of all `p`-Lucas strings of length `n`. -/
@[expose] def lucasWords (n p : ℕ) : Finset (List Bool) :=
  (wordsOfLength Bool n).filter (IsLucasString p)

lemma lucasWords_def (n p : ℕ) :
    lucasWords n p = (wordsOfLength Bool n).filter (IsLucasString p) := rfl

@[simp, grind =] lemma mem_lucasWords {n p : ℕ} {ω : List Bool} :
    ω ∈ lucasWords n p ↔ ω.length = n ∧ IsLucasString p ω := by
  rw [lucasWords_def, Finset.mem_filter, mem_wordsOfLength]

end CircularRunFree

section RunAndSuffixHelpers

private lemma leadingRun_replicate_append_of_ne {a b : Bool} (hba : b ≠ a) (j : ℕ)
    (u : List Bool) : leadingRun a (replicate j a ++ b :: u) = j := by
  induction j with
  | zero => simp [leadingRun_cons_of_ne hba]
  | succ j ih => simp [replicate_succ, ih]

private lemma longestRun_replicate_append_of_ne {a b : Bool} (hba : b ≠ a) (j : ℕ)
    (u : List Bool) : longestRun a (replicate j a ++ b :: u) = max j (longestRun a u) := by
  induction j with
  | zero => simp [longestRun_cons_of_ne hba]
  | succ j ih =>
    rw [replicate_succ, cons_append, longestRun_cons, ← cons_append, ← replicate_succ,
      leadingRun_replicate_append_of_ne hba, ih]; omega

private lemma leadingRun_append_of_ne {a b : Bool} (hba : b ≠ a) (v w : List Bool) :
    leadingRun a (v ++ b :: w) = leadingRun a v := by
  induction v with
  | nil => simp [leadingRun_cons_of_ne hba]
  | cons c v ih =>
    by_cases hca : c = a
    · subst hca; simp [ih]
    · simp [leadingRun_cons_of_ne hca]

private lemma hasMaxRun_replicate_append_cons_iff {j k : ℕ} (hjk : j ≤ k) (u : List Bool) :
    HasMaxRun false k (replicate j false ++ [true] ++ u) ↔ HasMaxRun false k u := by
  rw [hasMaxRun_def, hasMaxRun_def, append_assoc, singleton_append,
    longestRun_replicate_append_of_ne Bool.false_ne_true.symm]; omega

private lemma le_leadingRun_replicate_append (a : Bool) (p : ℕ) (u : List Bool) :
    p ≤ leadingRun a (replicate p a ++ u) := by
  induction p with
  | zero => exact Nat.zero_le _
  | succ p ih => rw [replicate_succ, cons_append, leadingRun_cons_self]; omega

private lemma not_hasMaxRun_replicate_append {p : ℕ} (hp : 1 ≤ p) (u : List Bool) :
    ¬ HasMaxRun false (p - 1) (replicate p false ++ u) := by
  rw [hasMaxRun_def]
  have h1 := le_leadingRun_replicate_append false p u
  have h2 := leadingRun_le_longestRun false (replicate p false ++ u)
  omega

private lemma replicate_false_isSuffix_append_true_iff (r : ℕ) (l u : List Bool) :
    replicate r false <:+ l ++ [true] ++ u ↔ replicate r false <:+ u := by
  constructor
  · rintro ⟨w, hw⟩
    rw [append_assoc, singleton_append] at hw
    have hlen : w.length + r = l.length + 1 + u.length := by
      have := congrArg length hw
      simp only [length_append, length_replicate, length_cons] at this; omega
    by_cases hru : r ≤ u.length
    · have hw_ge : l.length + 1 ≤ w.length := by omega
      have hdrop_w := congrArg (drop (l.length + 1)) hw
      rw [drop_append_of_le_length hw_ge] at hdrop_w
      have hdrop_r : (l ++ true :: u).drop (l.length + 1) = u := by
        rw [show l ++ true :: u = (l ++ [true]) ++ u by simp, drop_left' (by simp)]
      exact ⟨w.drop (l.length + 1), hdrop_w.trans hdrop_r⟩
    · exfalso
      have h1 : (l ++ true :: u)[l.length]'(by simp) = true := by simp
      have h2 : (w ++ replicate r false)[l.length]'(by simp; omega) = false := by
        simp [getElem_append_right (by omega : w.length ≤ l.length)]
      have heq := congrArg (fun x ↦ x[l.length]?) hw
      rw [getElem?_eq_getElem (by simp; omega), getElem?_eq_getElem (by simp), h2, h1] at heq
      cases heq
  · exact fun h ↦ h.trans (by
      rw [append_assoc, singleton_append]
      exact (suffix_cons true u).trans (suffix_append l (true :: u)))

private lemma le_leadingRun_of_forall {a : Bool} {v : List Bool} {p : ℕ}
    (hp : p ≤ v.length) (h : ∀ k, k < p → v[k]? = some a) : p ≤ leadingRun a v := by
  induction v generalizing p with
  | nil => simp only [length_nil] at hp; omega
  | cons b v ih =>
    cases p with
    | zero => exact Nat.zero_le _
    | succ p =>
      have hb : b = a := Option.some.inj (by simpa using h 0 (Nat.zero_lt_succ p))
      subst hb
      rw [leadingRun_cons_self]
      have := ih (p := p) (by simp only [length_cons] at hp; omega) fun k hk ↦ by
        have hk' := h (k + 1) (Nat.succ_lt_succ hk)
        simpa only [getElem?_cons_succ] using hk'
      omega

private lemma le_longestRun_of_forall {a : Bool} {v : List Bool} {i p : ℕ}
    (hip : i + p ≤ v.length) (h : ∀ k, k < p → v[i + k]? = some a) :
    p ≤ longestRun a v := by
  induction v generalizing i with
  | nil => simp only [length_nil] at hip; omega
  | cons b v ih =>
    cases i with
    | zero =>
      rw [longestRun_cons]
      have hlead := le_leadingRun_of_forall (by simpa only [Nat.zero_add] using hip)
        fun k hk ↦ by simpa only [Nat.zero_add] using h k hk
      exact hlead.trans (le_max_left _ _)
    | succ i =>
      rw [longestRun_cons]
      have := ih (i := i) (by simp only [length_cons] at hip; omega) fun k hk ↦ by
        have hk' := h k hk
        simpa only [Nat.succ_add, getElem?_cons_succ] using hk'
      exact this.trans (le_max_right _ _)

private lemma getElem_lt_leadingRun {a : Bool} {v : List Bool} {k : ℕ}
    (hk : k < leadingRun a v) : v[k]'(hk.trans_le (leadingRun_le_length a v)) = a := by
  induction v generalizing k with
  | nil => simp at hk
  | cons b v ih =>
    rw [leadingRun_cons] at hk; split_ifs at hk with hba
    · cases k with | zero => exact hba | succ k => exact ih (Nat.lt_of_succ_lt_succ hk)
    · omega

private lemma exists_window_of_le_longestRun {a : Bool} {v : List Bool} {p : ℕ}
    (hp : 1 ≤ p) (hle : p ≤ longestRun a v) :
    ∃ i : ℕ, i + p ≤ v.length ∧ ∀ k, k < p → v[i + k]? = some a := by
  induction v with
  | nil => simp at hle; omega
  | cons b v ih =>
    rw [longestRun_cons] at hle
    rcases le_max_iff.mp hle with hlead | htail
    · refine ⟨0, by simpa using hlead.trans (leadingRun_le_length a (b :: v)), fun k hk ↦ ?_⟩
      have hlt : k < (b :: v).length := (hk.trans_le hlead).trans_le (leadingRun_le_length a _)
      rw [Nat.zero_add, getElem?_eq_getElem hlt]
      exact congrArg some (getElem_lt_leadingRun (hk.trans_le hlead))
    · obtain ⟨i, hip, hwin⟩ := ih htail
      refine ⟨i + 1, by simp only [length_cons]; omega, fun k hk ↦ ?_⟩
      simpa only [Nat.succ_add, getElem?_cons_succ] using hwin k hk

private lemma hasMaxRun_iff_forall_window (a : Bool) {p : ℕ} (hp : 1 ≤ p) (v : List Bool) :
    HasMaxRun a (p - 1) v ↔
      ∀ i : ℕ, (hip : i + p ≤ v.length) → ∃ k : Fin p, v[i + k.1]'(by omega) ≠ a := by
  rw [hasMaxRun_def]
  constructor
  · intro h i hip; by_contra hnone; push Not at hnone
    have hwin : ∀ k, k < p → v[i + k]? = some a := fun k hk ↦ by
      rw [getElem?_eq_getElem (by omega)]
      exact congrArg some (hnone ⟨k, hk⟩)
    exact absurd (le_longestRun_of_forall hip hwin) (by omega)
  · intro h; by_contra hnot
    obtain ⟨i, hip, hwin⟩ := exists_window_of_le_longestRun (a := a) (v := v) hp (by omega)
    obtain ⟨k, hk⟩ := h i hip
    have hopt := hwin k.1 k.2
    rw [getElem?_eq_getElem (by omega)] at hopt
    exact hk (Option.some.inj hopt)

private lemma not_replicate_isSuffix_of_hasMaxRun {a : Bool} {p : ℕ} (hp : 1 ≤ p)
    {u : List Bool} (hmax : HasMaxRun a (p - 1) u) : ¬ (replicate p a <:+ u) := by
  rintro ⟨l, hl⟩
  have hlen : u.length = l.length + p := by
    have := congrArg length hl.symm
    simp only [length_append, length_replicate] at this; omega
  have hwin : ∀ k, k < p → u[l.length + k]? = some a := fun k hk ↦ by
    have hget := congrArg (fun x ↦ x[l.length + k]?) hl.symm
    rw [getElem?_append_right (by omega), Nat.add_sub_cancel_left] at hget
    simpa only [getElem?_replicate, hk, ↓reduceIte] using hget
  have hge := le_longestRun_of_forall (by omega) hwin
  rw [hasMaxRun_def] at hmax; omega

private lemma isCircularRunFree_replicate_append_true_iff {p j : ℕ} (hp : 2 ≤ p) (hj : j < p)
    {u : List Bool} (hlen : p ≤ j + 1 + u.length) :
    IsCircularRunFree false p (replicate j false ++ [true] ++ u) ↔
      HasMaxRun false (p - 1) u ∧ ¬ (replicate (p - j) false <:+ u) := by
  let ω := replicate j false ++ [true] ++ u
  change IsCircularRunFree false p ω ↔ _
  have hω_len : ω.length = j + 1 + u.length := by
    simp only [ω, length_append, length_replicate, length_cons, length_nil]
  have hω_lt_j : ∀ t (ht : t < j), ω[t]'(by omega) = false := fun t ht ↦ by
    have hopt : ω[t]? = some false := by
      dsimp only [ω]
      rw [append_assoc, singleton_append, getElem?_append_left (by simp; omega),
        getElem?_replicate]
      simp [ht]
    rw [getElem?_eq_getElem (by omega)] at hopt
    exact Option.some.inj hopt
  have hω_j : ω[j]'(by omega) = true := by
    have hopt : ω[j]? = some true := by
      dsimp only [ω]
      rw [append_assoc, singleton_append, getElem?_append_right (by simp),
        length_replicate, Nat.sub_self, getElem?_cons_zero]
    rw [getElem?_eq_getElem (by omega)] at hopt
    exact Option.some.inj hopt
  have hω_u : ∀ t (ht : t < u.length), ω[j + 1 + t]'(by omega) = u[t] := fun t ht ↦ by
    have hopt : ω[j + 1 + t]? = some u[t] := by
      simp only [ω, append_assoc, singleton_append]
      rw [getElem?_append_right (by simp; omega), length_replicate,
        show j + 1 + t - j = t + 1 by omega, getElem?_cons_succ, getElem?_eq_getElem ht]
    rw [getElem?_eq_getElem (by omega)] at hopt
    exact Option.some.inj hopt
  constructor
  · intro hcirc
    refine ⟨(hasMaxRun_iff_forall_window false (by omega) u).mpr fun i hip ↦ ?_, ?_⟩
    · obtain ⟨k, hk⟩ := hcirc ⟨j + 1 + i, by omega⟩
      have hmod : (j + 1 + i + k.1) % ω.length = j + 1 + (i + k.1) := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      refine ⟨k, ?_⟩
      have h1 : ω[j + 1 + (i + k.1)]'(by omega) ≠ false := by
        simpa only [hmod] using hk
      rwa [hω_u (i + k.1) (by omega)] at h1
    · rintro ⟨l, hl⟩
      have hlu : u.length = l.length + (p - j) := by
        have := congrArg length hl.symm
        simp only [length_append, length_replicate] at this; omega
      let i : Fin ω.length := ⟨ω.length - (p - j), by omega⟩
      obtain ⟨k, hk⟩ := hcirc i; apply hk
      by_cases hkp : k.1 < p - j
      · have hmod : (i.1 + k.1) % ω.length = j + 1 + (l.length + k.1) := by
          dsimp only [i]; rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hu_get := congrArg (fun x ↦ x[l.length + k.1]?) hl.symm
        rw [getElem?_eq_getElem (by omega), getElem?_append_right (by omega),
          Nat.add_sub_cancel_left, getElem?_eq_getElem (by simp; omega),
          getElem_replicate] at hu_get
        have hval := hω_u (l.length + k.1) (by omega)
        simpa only [hmod, hval] using Option.some.inj hu_get
      · have hmod : (i.1 + k.1) % ω.length = k.1 - (p - j) := by
          dsimp only [i]
          rw [show ω.length - (p - j) + k.1 = (k.1 - (p - j)) + ω.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        simpa only [hmod] using hω_lt_j (k.1 - (p - j)) (by omega)
  · rintro ⟨hmax, hsuf⟩ i
    by_cases hij : i.1 ≤ j
    · refine ⟨⟨j - i.1, by omega⟩, ?_⟩
      have hmod : (i.1 + (j - i.1)) % ω.length = j := by
        rw [show i.1 + (j - i.1) = j by omega, Nat.mod_eq_of_lt (by omega)]
      simpa only [hmod, hω_j] using Bool.false_ne_true.symm
    · by_cases hip : i.1 + p ≤ ω.length
      · obtain ⟨k, hk⟩ := (hasMaxRun_iff_forall_window false (by omega) u).mp hmax
          (i.1 - (j + 1)) (by omega)
        refine ⟨k, ?_⟩
        have hmod : (i.1 + k.1) % ω.length = j + 1 + (i.1 - (j + 1) + k.1) := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        simpa only [hmod, hω_u (i.1 - (j + 1) + k.1) (by omega)] using hk
      · by_cases hwrap : ω.length + j < i.1 + p
        · refine ⟨⟨ω.length - i.1 + j, by omega⟩, ?_⟩
          have hmod : (i.1 + (ω.length - i.1 + j)) % ω.length = j := by
            rw [show i.1 + (ω.length - i.1 + j) = j + ω.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          simpa only [hmod, hω_j] using Bool.false_ne_true.symm
        · have hpju : p - j ≤ u.length := by omega
          have hex : ∃ t, t < p - j ∧ u[u.length - (p - j) + t]? ≠ some false := by
            by_contra hnone; push Not at hnone
            apply hsuf; refine ⟨u.take (u.length - (p - j)), ?_⟩
            have hdrop : u.drop (u.length - (p - j)) = replicate (p - j) false :=
              ext_getElem (by simp; omega) fun t ht₁ ht₂ ↦ by
                have ht' : t < p - j := by simpa only [length_replicate] using ht₂
                have hopt := hnone t ht'
                rw [getElem?_eq_getElem (by omega)] at hopt
                rw [getElem_drop, getElem_replicate]; exact Option.some.inj hopt
            rw [← hdrop, take_append_drop]
          obtain ⟨t, ht, htu⟩ := hex
          refine ⟨⟨ω.length - (p - j) + t - i.1, by omega⟩, ?_⟩
          have hmod : (i.1 + (ω.length - (p - j) + t - i.1)) % ω.length =
              j + 1 + (u.length - (p - j) + t) := by
            rw [show i.1 + (ω.length - (p - j) + t - i.1) = ω.length - (p - j) + t by omega,
              Nat.mod_eq_of_lt (by omega)]; omega
          have hget_u : ω[j + 1 + (u.length - (p - j) + t)]'(by omega) =
              u[u.length - (p - j) + t]'(by omega) := hω_u _ (by omega)
          have hopt : ω[(i.1 + (ω.length - (p - j) + t - i.1)) % ω.length]? =
              some (u[u.length - (p - j) + t]'(by omega)) := by
            rw [hmod, getElem?_eq_getElem (by omega), hget_u]
          intro hfalse
          apply htu
          rw [getElem?_eq_getElem (Nat.mod_lt _ i.pos), hfalse] at hopt
          rw [getElem?_eq_getElem (by omega), (Option.some.inj hopt).symm]

private lemma not_isCircularRunFree_replicate_append {p : ℕ} (hp : 2 ≤ p) (u : List Bool) :
    ¬ IsCircularRunFree false p (replicate p false ++ u) := by
  intro h
  obtain ⟨k, hk⟩ := h ⟨0, by simp; omega⟩
  have hmod : (0 + k.1) % (replicate p false ++ u).length = k.1 := by
    rw [Nat.zero_add, Nat.mod_eq_of_lt (by simp; omega)]
  apply hk; simp only [hmod]
  simp [getElem_append_left (by simp : k.1 < (replicate p false).length)]

private lemma filter_map_eq {α β : Type*} (l : List α) (f : α → β) (p : β → Bool) :
    (l.map f).filter p = (l.filter (fun x ↦ p (f x))).map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [map_cons, filter_cons]; split_ifs <;> simp [ih]

private lemma filter_flatMap_eq {α β : Type*} (l : List α) (f : α → List β) (p : β → Bool) :
    (l.flatMap f).filter p = l.flatMap (fun x ↦ (f x).filter p) := by
  induction l with | nil => rfl | cons a l ih => simp only [flatMap_cons, filter_append, ih]

private lemma filter_congr_mem {α : Type*} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.filter p = l.filter q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [filter_cons, h a mem_cons_self]
    split_ifs <;> simp [ih fun x hx ↦ h x (mem_cons_of_mem a hx)]

private lemma head?_range_succ (m : ℕ) : (range (m + 1)).head? = some 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [range_succ, head?_append, ih]; rfl

private lemma isChain_reverse_range (k : ℕ) :
    (range k).reverse.IsChain (fun a b ↦ a = b + 1 ∧ a < k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [range_succ, reverse_append, reverse_cons, reverse_nil, nil_append, singleton_append]
    refine IsChain.cons (ih.imp fun _ _ ⟨h1, h2⟩ ↦ ⟨h1, Nat.lt_succ_of_lt h2⟩) ?_
    intro y hy
    cases k with
    | zero => simp at hy
    | succ m =>
      rw [range_succ, reverse_append, reverse_cons, reverse_nil, nil_append, singleton_append,
        head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy; exact ⟨rfl, Nat.lt_succ_self _⟩

private lemma head?_flatMap_cons {α β : Type*} {a : α} {l : List α} {f : α → List β}
    (ha : f a ≠ []) : ((a :: l).flatMap f).head? = (f a).head? := by
  rw [flatMap_cons]
  cases h : f a with
  | nil => exact absurd h ha
  | cons _ _ => simp

private lemma getLast?_flatMap_of_ne_nil {α β : Type*} {l : List α} {f : α → List β}
    (hl : l ≠ []) (hf : ∀ x ∈ l, f x ≠ []) :
    (l.flatMap f).getLast? = (f (l.getLast hl)).getLast? := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l' =>
      rw [flatMap_cons, getLast?_append_of_ne_nil _ ?_, getLast_cons (cons_ne_nil b l')]
      · exact ih (cons_ne_nil b l') fun x hx ↦ hf x (mem_cons_of_mem a hx)
      · intro hnil
        have := head?_flatMap_cons (l := l') (hf b (mem_cons_of_mem a mem_cons_self))
        rw [hnil, head?_nil] at this
        exact hf b (mem_cons_of_mem a mem_cons_self) (head?_eq_none_iff.mp this.symm)

private lemma pairwise_disjoint_append_true_blocks {k : ℕ} (g : ℕ → List (List Bool)) :
    (range k).reverse.Pairwise
      (fun j₁ j₂ ↦ ((g j₁).map (replicate j₁ false ++ [true] ++ ·)).Disjoint
        ((g j₂).map (replicate j₂ false ++ [true] ++ ·))) := by
  refine (nodup_reverse.mpr nodup_range).pairwise_of_forall_ne fun j₁ _ j₂ _ hne w hw₁ hw₂ ↦ ?_
  rcases mem_map.mp hw₁ with ⟨u₁, _, rfl⟩
  rcases mem_map.mp hw₂ with ⟨u₂, _, heq⟩
  have hlead1 := leadingRun_replicate_append_of_ne Bool.false_ne_true.symm j₁ u₁
  have hlead2 := leadingRun_replicate_append_of_ne Bool.false_ne_true.symm j₂ u₂
  simp only [append_assoc, singleton_append] at heq hlead1 hlead2
  rw [← heq, hlead2] at hlead1
  exact hne hlead1.symm

end RunAndSuffixHelpers

section BarilVajnovszki

/-- Words in `brgc n` whose longest run of `false`s has length at most `p - 1`. -/
@[expose] def brgcAvoidZerosLin (n p : ℕ) : List (List Bool) :=
  (brgc n).filter (fun ω ↦ decide (HasMaxRun false (p - 1) ω))

lemma brgcAvoidZerosLin_def (n p : ℕ) :
    brgcAvoidZerosLin n p = (brgc n).filter (fun ω ↦ decide (HasMaxRun false (p - 1) ω)) := rfl

@[simp, grind =] lemma mem_brgcAvoidZerosLin {n p : ℕ} {ω : List Bool} :
    ω ∈ brgcAvoidZerosLin n p ↔ ω.length = n ∧ HasMaxRun false (p - 1) ω := by
  rw [brgcAvoidZerosLin_def, mem_filter, mem_brgc_iff, decide_eq_true_eq]

/-- Suffix-filtered BRGC words: words in `brgcAvoidZerosLin n p` that additionally avoid the suffix
`replicate r false` when `r ≠ 0`. -/
@[expose] def brgcAvoidZerosSuffix (n p r : ℕ) : List (List Bool) :=
  if r = 0 then brgcAvoidZerosLin n p
  else (brgcAvoidZerosLin n p).filter (fun ω ↦ decide (¬ (replicate r false <:+ ω)))

lemma brgcAvoidZerosSuffix_def (n p r : ℕ) :
    brgcAvoidZerosSuffix n p r =
      if r = 0 then brgcAvoidZerosLin n p
      else (brgcAvoidZerosLin n p).filter (fun ω ↦ decide (¬ (replicate r false <:+ ω))) := rfl

@[simp, grind =] lemma brgcAvoidZerosSuffix_zero_right (n p : ℕ) :
    brgcAvoidZerosSuffix n p 0 = brgcAvoidZerosLin n p := rfl

@[simp, grind =] lemma mem_brgcAvoidZerosSuffix {n p r : ℕ} {ω : List Bool} :
    ω ∈ brgcAvoidZerosSuffix n p r ↔
      ω.length = n ∧ HasMaxRun false (p - 1) ω ∧ (r = 0 ∨ ¬ (replicate r false <:+ ω)) := by
  rw [brgcAvoidZerosSuffix_def]; split_ifs with hr
  · subst hr; simp [mem_brgcAvoidZerosLin]
  · simp [mem_brgcAvoidZerosLin, hr, and_assoc]

/-- The first word of `brgcAvoidZerosSuffix n p r` for `p ≥ 2`, `r < p`, and `n ≥ 1`. -/
@[expose] def firstLin (p r n : ℕ) : List Bool :=
  _root_.List.ofFn fun i : Fin n ↦
    if 1 ≤ r ∧ 1 ≤ n % (p + 1) ∧ r ≤ n % (p + 1) ∧ n % (p + 1) ≤ p - 1 ∧ i.1 + 1 = n then
      true
    else decide (p - 1 ≤ i.1 % (p + 1))

lemma firstLin_def (p r n : ℕ) :
    firstLin p r n = _root_.List.ofFn fun i : Fin n ↦
      if 1 ≤ r ∧ 1 ≤ n % (p + 1) ∧ r ≤ n % (p + 1) ∧ n % (p + 1) ≤ p - 1 ∧ i.1 + 1 = n then
        true
      else decide (p - 1 ≤ i.1 % (p + 1)) := rfl

@[simp, grind =] lemma length_firstLin (p r n : ℕ) : (firstLin p r n).length = n := by
  rw [firstLin_def, length_ofFn]

@[simp, grind =] lemma firstLin_zero (p r : ℕ) : firstLin p r 0 = [] := by
  rw [firstLin_def, ofFn_zero]

private lemma getElem_firstLin (p r n i : ℕ) (hi : i < (firstLin p r n).length) :
    (firstLin p r n)[i] =
      if 1 ≤ r ∧ 1 ≤ n % (p + 1) ∧ r ≤ n % (p + 1) ∧ n % (p + 1) ≤ p - 1 ∧ i + 1 = n then
        true
      else decide (p - 1 ≤ i % (p + 1)) := by
  simp [firstLin_def]

private lemma firstLin_of_lt {p r n : ℕ} (hp : 2 ≤ p) (hn : n < p) (hr : r = 0 ∨ n < r) :
    firstLin p r n = replicate n false := by
  refine ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  simp only [length_firstLin] at hi₁
  rw [getElem_firstLin p r n i (by simp [hi₁]), getElem_replicate]
  have hmod_n : n % (p + 1) = n := Nat.mod_eq_of_lt (by omega)
  have hmod_i : i % (p + 1) = i := Nat.mod_eq_of_lt (by omega)
  have hcond : ¬ (1 ≤ r ∧ 1 ≤ n % (p + 1) ∧ r ≤ n % (p + 1) ∧ n % (p + 1) ≤ p - 1 ∧
      i + 1 = n) := by rw [hmod_n]; rcases hr with rfl | hnr <;> omega
  simp only [hcond, ↓reduceIte, hmod_i, decide_eq_false_iff_not]; omega

private lemma firstLin_of_le_lt {p r n : ℕ} (hp : 2 ≤ p) (hr1 : 1 ≤ r) (hrn : r ≤ n)
    (hnp : n < p) : firstLin p r n = replicate (n - 1) false ++ [true] := by
  refine ext_getElem (by simp; omega) fun i hi₁ _ ↦ ?_
  simp only [length_firstLin] at hi₁
  rw [getElem_firstLin p r n i (by simp [hi₁])]
  have hmod_n : n % (p + 1) = n := Nat.mod_eq_of_lt (by omega)
  have hmod_i : i % (p + 1) = i := Nat.mod_eq_of_lt (by omega)
  by_cases hilast : i + 1 = n
  · simp only [hmod_n, hr1, hilast, show 1 ≤ n by omega, hrn, show n ≤ p - 1 by omega, and_self,
      ↓reduceIte]
    simp [getElem_append_right (by simp; omega : (replicate (n - 1) false).length ≤ i)]
  · simp only [hilast, and_false, ↓reduceIte, hmod_i]
    rw [getElem_append_left (by simp; omega), getElem_replicate, decide_eq_false_iff_not]; omega

private lemma firstLin_self {p r : ℕ} (hp : 2 ≤ p) :
    firstLin p r p = replicate (p - 1) false ++ [true] := by
  refine ext_getElem (by simp; omega) fun i hi₁ _ ↦ ?_
  simp only [length_firstLin] at hi₁
  rw [getElem_firstLin p r p i (by simp [hi₁])]
  have hmod_p : p % (p + 1) = p := Nat.mod_eq_of_lt (by omega)
  have hmod_i : i % (p + 1) = i := Nat.mod_eq_of_lt (by omega)
  simp only [show ¬ (1 ≤ r ∧ 1 ≤ p % (p + 1) ∧ r ≤ p % (p + 1) ∧ p % (p + 1) ≤ p - 1 ∧
      i + 1 = p) by rw [hmod_p]; omega, ↓reduceIte, hmod_i]
  by_cases hi : i < p - 1
  · rw [getElem_append_left (by simp; omega), getElem_replicate, decide_eq_false_iff_not]; omega
  · simp [getElem_append_right (by simp; omega : (replicate (p - 1) false).length ≤ i)]
    omega

private lemma firstLin_succ_self {p r : ℕ} (hp : 2 ≤ p) :
    firstLin p r (p + 1) = replicate (p - 1) false ++ [true, true] := by
  refine ext_getElem (by simp; omega) fun i hi₁ _ ↦ ?_
  simp only [length_firstLin] at hi₁
  rw [getElem_firstLin p r (p + 1) i (by simp [hi₁])]
  have hmod_i : i % (p + 1) = i := Nat.mod_eq_of_lt (by omega)
  simp only [Nat.mod_self, show ¬ (1 ≤ 0) by omega, false_and, and_false, ↓reduceIte, hmod_i]
  by_cases hi : i < p - 1
  · rw [getElem_append_left (by simp; omega), getElem_replicate, decide_eq_false_iff_not]; omega
  · simp only [getElem_append_right (by simp; omega : (replicate (p - 1) false).length ≤ i),
      length_replicate]
    rcases show i - (p - 1) = 0 ∨ i - (p - 1) = 1 by omega with h | h <;> simp [h] <;> omega

private lemma firstLin_add_succ_eq {p r m : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m) :
    firstLin p r (p + 1 + m) = replicate (p - 1) false ++ [true, true] ++ firstLin p r m := by
  refine ext_getElem (by simp; omega) fun i hi₁ _ ↦ ?_
  simp only [length_firstLin] at hi₁
  rw [getElem_firstLin p r (p + 1 + m) i (by simp [hi₁])]
  have hmod_n : (p + 1 + m) % (p + 1) = m % (p + 1) := by rw [Nat.add_comm, Nat.add_mod_right]
  by_cases hi : i < p + 1
  · have hmod_i : i % (p + 1) = i := Nat.mod_eq_of_lt hi
    simp only [show ¬ (1 ≤ r ∧ 1 ≤ (p + 1 + m) % (p + 1) ∧ r ≤ (p + 1 + m) % (p + 1) ∧
        (p + 1 + m) % (p + 1) ≤ p - 1 ∧ i + 1 = p + 1 + m) by omega, ↓reduceIte, hmod_i]
    rw [getElem_append_left (by simp; omega)]
    by_cases hi1 : i < p - 1
    · rw [getElem_append_left (by simp; omega), getElem_replicate, decide_eq_false_iff_not]; omega
    · simp only [getElem_append_right (by simp; omega : (replicate (p - 1) false).length ≤ i),
        length_replicate]
      rcases show i - (p - 1) = 0 ∨ i - (p - 1) = 1 by omega with h | h <;> simp [h] <;> omega
  · have _hge : p + 1 ≤ i := Nat.le_of_not_lt hi
    have hmod_i : i % (p + 1) = (i - (p + 1)) % (p + 1) := by
      conv_lhs => rw [show i = (i - (p + 1)) + (p + 1) by omega]
      rw [Nat.add_mod_right]
    rw [getElem_append_right (by simp; omega)]
    have hidx : i - (replicate (p - 1) false ++ [true, true]).length = i - (p + 1) := by
      simp; omega
    simp only [hidx, getElem_firstLin p r m (i - (p + 1)) (by simp; omega), hmod_n, hmod_i,
      show (i + 1 = p + 1 + m) ↔ (i - (p + 1) + 1 = m) by omega]

private lemma firstLin_eq_firstLin_zero {p n : ℕ} (hp : 2 ≤ p) (hn : 2 ≤ n)
    (hmod : n % (p + 1) ≠ 0) : firstLin p (p - 1) (n - 2) = firstLin p 0 (n - 2) := by
  refine ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  simp only [length_firstLin] at hi₁
  rw [getElem_firstLin p (p - 1) (n - 2) i (by simp [hi₁]),
    getElem_firstLin p 0 (n - 2) i (by simp [hi₁])]
  have hne : (n - 2) % (p + 1) ≠ p - 1 := fun heq ↦ hmod <| by
    rw [show n = (n - 2) + 2 by omega, Nat.add_mod, heq, Nat.mod_eq_of_lt (by omega : 2 < p + 1),
      show p - 1 + 2 = p + 1 by omega, Nat.mod_self]
  have hcond1 : ¬ (1 ≤ p - 1 ∧ 1 ≤ (n - 2) % (p + 1) ∧ p - 1 ≤ (n - 2) % (p + 1) ∧
      (n - 2) % (p + 1) ≤ p - 1 ∧ i + 1 = n - 2) := by omega
  simp only [hcond1, show ¬ (1 ≤ 0) by omega, false_and, ↓reduceIte]

private lemma firstLin_step_r {p j n : ℕ} (hp : 2 ≤ p) (hjp : j + 1 < p)
    (hmod : n % (p + 1) ≠ 0) :
    firstLin p (p - j - 1) (n - j - 2) = firstLin p (p - j) (n - j - 2) := by
  refine ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  simp only [length_firstLin] at hi₁
  rw [getElem_firstLin p (p - j - 1) (n - j - 2) i (by simp [hi₁]),
    getElem_firstLin p (p - j) (n - j - 2) i (by simp [hi₁])]
  have hne : (n - j - 2) % (p + 1) ≠ p - j - 1 := fun heq ↦ hmod <| by
    rw [show n = (n - j - 2) + (j + 2) by omega, Nat.add_mod, heq,
      Nat.mod_eq_of_lt (by omega : j + 2 < p + 1),
      show p - j - 1 + (j + 2) = p + 1 by omega, Nat.mod_self]
  have hiff : (1 ≤ p - j - 1 ∧ 1 ≤ (n - j - 2) % (p + 1) ∧ p - j - 1 ≤ (n - j - 2) % (p + 1) ∧
      (n - j - 2) % (p + 1) ≤ p - 1 ∧ i + 1 = n - j - 2) ↔
      (1 ≤ p - j ∧ 1 ≤ (n - j - 2) % (p + 1) ∧ p - j ≤ (n - j - 2) % (p + 1) ∧
      (n - j - 2) % (p + 1) ≤ p - 1 ∧ i + 1 = n - j - 2) := by omega
  simp only [hiff]

/-- At `n = 0`, `brgcAvoidZerosSuffix 0 p r` is `[[]]` for all `p` and `r`. -/
lemma brgcAvoidZerosSuffix_zero (p r : ℕ) : brgcAvoidZerosSuffix 0 p r = [[]] := by
  rw [brgcAvoidZerosSuffix_def, brgcAvoidZerosLin_def, brgc_zero]
  simp only [filter_cons, filter_nil, hasMaxRun_nil, decide_true, ↓reduceIte]
  by_cases hr : r = 0 <;> simp [hr]

private lemma brgcAvoidZerosSuffix_filter_block (n p r j : ℕ) (hp : 2 ≤ p) (hjp : j < p) :
    (if r = 0 then ((brgc (n - j - 1)).reverse.map (replicate j false ++ [true] ++ ·)).filter
        (fun ω ↦ decide (HasMaxRun false (p - 1) ω))
    else (((brgc (n - j - 1)).reverse.map (replicate j false ++ [true] ++ ·)).filter
        (fun ω ↦ decide (HasMaxRun false (p - 1) ω))).filter
        (fun ω ↦ decide (¬ (replicate r false <:+ ω)))) =
      ((brgcAvoidZerosSuffix (n - j - 1) p r).reverse).map (replicate j false ++ [true] ++ ·) := by
  have hlin : ((brgc (n - j - 1)).reverse.map (replicate j false ++ [true] ++ ·)).filter
      (fun ω ↦ decide (HasMaxRun false (p - 1) ω)) =
      ((brgcAvoidZerosLin (n - j - 1) p).reverse).map (replicate j false ++ [true] ++ ·) := by
    rw [filter_map_eq, brgcAvoidZerosLin_def, filter_reverse]; congr 2
    exact filter_congr_mem fun u _ ↦
      decide_eq_decide.mpr (hasMaxRun_replicate_append_cons_iff (show j ≤ p - 1 by omega) u)
  rw [hlin]; split_ifs with hr
  · subst hr; rw [brgcAvoidZerosSuffix_zero_right]
  · rw [filter_map_eq, brgcAvoidZerosSuffix_def]; simp only [hr, ↓reduceIte, filter_reverse]
    congr 2; refine filter_congr_mem fun u _ ↦ ?_
    simp only [decide_eq_decide]; rw [replicate_false_isSuffix_append_true_iff]

private lemma brgcAvoidZerosSuffix_eq_blocks {n p r : ℕ} (hp : 2 ≤ p) (hr : r < p) :
    brgcAvoidZerosSuffix n p r =
      (if p ≤ n then []
       else if r = 0 ∨ n < r then [replicate n false]
       else []) ++
        (range (min p n)).reverse.flatMap
          (fun j ↦ ((brgcAvoidZerosSuffix (n - j - 1) p r).reverse).map
            (replicate j false ++ [true] ++ ·)) := by
  let k := min p n
  have hde := brgc_eq_blocks k n (min_le_right p n)
  have hfilt_lin : brgcAvoidZerosLin n p =
      ((brgc (n - k)).map (replicate k false ++ ·)).filter
        (fun ω ↦ decide (HasMaxRun false (p - 1) ω)) ++
      (range k).reverse.flatMap (fun j ↦
        ((brgc (n - j - 1)).reverse.map (replicate j false ++ [true] ++ ·)).filter
          (fun ω ↦ decide (HasMaxRun false (p - 1) ω))) := by
    rw [brgcAvoidZerosLin_def, hde, filter_append, filter_flatMap_eq]
  have hblock := fun j (hj : j ∈ (range k).reverse) ↦
    brgcAvoidZerosSuffix_filter_block n p r j hp
      ((mem_range.mp (mem_reverse.mp hj)).trans_le (min_le_left p n))
  have hlead :
      (if r = 0 then ((brgc (n - k)).map (replicate k false ++ ·)).filter
        (fun ω ↦ decide (HasMaxRun false (p - 1) ω))
      else (((brgc (n - k)).map (replicate k false ++ ·)).filter
        (fun ω ↦ decide (HasMaxRun false (p - 1) ω))).filter
        (fun ω ↦ decide (¬ (replicate r false <:+ ω)))) =
      (if p ≤ n then [] else if r = 0 ∨ n < r then [replicate n false] else []) := by
    by_cases hpn : p ≤ n
    · have hk_eq : k = p := min_eq_left hpn
      have h0 : ((brgc (n - k)).map (replicate k false ++ ·)).filter
          (fun ω ↦ decide (HasMaxRun false (p - 1) ω)) = [] := by
        rw [filter_map_eq, show (brgc (n - k)).filter
            (fun u ↦ decide (HasMaxRun false (p - 1) (replicate k false ++ u))) = [] from
          filter_eq_nil_iff.mpr fun u _ ↦ by
            simp [hk_eq, not_hasMaxRun_replicate_append (show 1 ≤ p by omega)], map_nil]
      simp [hpn, h0]
    · have hk_eq : k = n := min_eq_right (Nat.le_of_not_le hpn)
      have hbr : (brgc (n - k)).map (replicate k false ++ ·) = [replicate n false] := by
        rw [show n - k = 0 by omega, brgc_zero, map_singleton, append_nil, hk_eq]
      have hmax : HasMaxRun false (p - 1) (replicate n false) := by
        rw [hasMaxRun_def, longestRun_replicate]; omega
      simp only [hpn, ↓reduceIte, hbr, filter_cons, filter_nil, decide_eq_true hmax]
      by_cases hr0 : r = 0
      · simp [hr0]
      · simp only [hr0, ↓reduceIte, false_or]
        by_cases hnr : n < r
        · have hsuf : ¬ (replicate r false <:+ replicate n false) := by
            rintro ⟨l, hl⟩; have := congrArg length hl; simp at this; omega
          simp [hnr, hsuf]
        · have hsuf : replicate r false <:+ replicate n false := ⟨replicate (n - r) false, by
            rw [← replicate_add, show n - r + r = n by omega]⟩
          simp [hnr, hsuf]
  by_cases hr0 : r = 0
  · subst hr0; simp only [brgcAvoidZerosSuffix_zero_right, ↓reduceIte] at hblock hlead ⊢
    rw [hfilt_lin, hlead]; exact congrArg (_ ++ ·) (flatMap_congr fun j hj ↦ hblock j hj)
  · simp only [brgcAvoidZerosSuffix_def, hr0, ↓reduceIte] at hblock hlead ⊢
    rw [hfilt_lin, filter_append, filter_flatMap_eq, hlead]
    exact congrArg (_ ++ ·) (flatMap_congr fun j hj ↦ hblock j hj)

private lemma brgcAvoidZerosSuffix_ind {p : ℕ} (hp : 2 ≤ p) :
    ∀ n : ℕ, 1 ≤ n → ∀ r < p,
      (brgcAvoidZerosSuffix n p r).head? = some (firstLin p r n) ∧
      (brgcAvoidZerosSuffix n p r).getLast? =
        some (if n = 1 then [true] else true :: firstLin p r (n - 1)) ∧
      IsGrayCode (brgcAvoidZerosSuffix n p r) := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn r hr
    let k := min p n
    have hk_pos : 1 ≤ k := Nat.le_min.mpr ⟨by omega, hn⟩
    let F : ℕ → List (List Bool) := fun j ↦
      ((brgcAvoidZerosSuffix (n - j - 1) p r).reverse).map (replicate j false ++ [true] ++ ·)
    have hF_ne : ∀ j ∈ (range k).reverse, F j ≠ [] := fun j hj hnil ↦ by
      rw [mem_reverse, mem_range] at hj
      have hsub := reverse_eq_nil_iff.mp (map_eq_nil_iff.mp hnil)
      rcases Nat.eq_zero_or_pos (n - j - 1) with hz | hpos
      · rw [hz, brgcAvoidZerosSuffix_zero] at hsub; cases hsub
      · have hhead := (ih (n - j - 1) (by omega) hpos r hr).1
        rw [hsub, head?_nil] at hhead; cases hhead
    have hF_gray : ∀ j ∈ (range k).reverse, IsGrayCode (F j) := fun j hj ↦ by
      rw [mem_reverse, mem_range] at hj
      refine IsGrayCode.map_append_left _ (IsGrayCode.reverse ?_)
      rcases Nat.eq_zero_or_pos (n - j - 1) with hz | hpos
      · rw [hz, brgcAvoidZerosSuffix_zero]; exact isGrayCode_singleton []
      · exact (ih (n - j - 1) (by omega) hpos r hr).2.2
    have hF_head : ∀ j < k, (F j).head? =
        some (if n - j - 1 = 0 then replicate j false ++ [true]
              else if n - j - 1 = 1 then replicate j false ++ [true, true]
              else replicate j false ++ [true, true] ++ firstLin p r (n - j - 2)) := by
      intro j _hj; dsimp only [F]; rw [head?_map, head?_reverse]
      rcases Nat.eq_zero_or_pos (n - j - 1) with hz | hpos
      · simp [hz, brgcAvoidZerosSuffix_zero]
      · rw [(ih (n - j - 1) (by omega) hpos r hr).2.1, Option.map_some]
        simp only [hpos.ne', ↓reduceIte]
        split_ifs with h1
        · simp [append_assoc]
        · simp [show n - j - 1 - 1 = n - j - 2 by omega]
    have hF_getLast : ∀ j < k,
        (F j).getLast? = some (replicate j false ++ [true] ++ firstLin p r (n - j - 1)) := by
      intro j _hj; dsimp only [F]; rw [getLast?_map, getLast?_reverse]
      rcases Nat.eq_zero_or_pos (n - j - 1) with hz | hpos
      · rw [hz, brgcAvoidZerosSuffix_zero, firstLin_zero]; simp
      · rw [(ih (n - j - 1) (by omega) hpos r hr).1]; rfl
    have hF_link : (range k).reverse.IsChain
        (fun j₁ j₂ ↦ ∀ x ∈ (F j₁).getLast?, ∀ y ∈ (F j₂).head?, IsHammingStep x y) := by
      refine (isChain_reverse_range k).imp fun j₁ j₂ ⟨hstep, hlt⟩ x hx y hy ↦ ?_
      subst hstep; rw [hF_getLast (j₂ + 1) hlt] at hx; rw [hF_head j₂ (by omega)] at hy
      simp only [Option.mem_def, Option.some.injEq] at hx hy; subst hx
      rw [show n - (j₂ + 1) - 1 = n - j₂ - 2 by omega]
      have hm_ne : n - j₂ - 1 ≠ 0 := by
        have : j₂ + 1 ≤ n := hlt.le.trans (min_le_right p n); omega
      by_cases h1 : n - j₂ - 1 = 1
      · simp only [h1, Nat.one_ne_zero, ↓reduceIte] at hy; subst hy
        rw [show n - j₂ - 2 = 0 by omega, firstLin_zero, append_nil, replicate_succ']
        have hstep1 := (IsHammingStep.cons_diff Bool.false_ne_true [true]).append_left
          (replicate j₂ false)
        simpa only [append_assoc, singleton_append, cons_append, nil_append] using hstep1
      · simp only [hm_ne, h1, ↓reduceIte] at hy; subst hy
        rw [replicate_succ']
        have hstep1 := (IsHammingStep.cons_diff
          Bool.false_ne_true ([true] ++ firstLin p r (n - j₂ - 2))).append_left (replicate j₂ false)
        simpa only [append_assoc, singleton_append, cons_append, nil_append] using hstep1
    let rest := (range k).reverse.flatMap F
    have hrest_gray : IsGrayCode rest :=
      IsGrayCode.flatMap hF_ne hF_gray (pairwise_disjoint_append_true_blocks _) hF_link
    have hk_eq : (range k).reverse = (k - 1) :: (range (k - 1)).reverse := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, range_succ, reverse_append, reverse_cons,
        reverse_nil, nil_append, singleton_append]
    have hrest_head : rest.head? = (F (k - 1)).head? := by
      dsimp only [rest]; rw [hk_eq]
      exact head?_flatMap_cons (hF_ne (k - 1) (by rw [mem_reverse, mem_range]; omega))
    have hrest_ne : rest ≠ [] := by
      dsimp only [rest]; rw [hk_eq, flatMap_cons]
      exact append_ne_nil_of_left_ne_nil (hF_ne (k - 1) (by rw [mem_reverse, mem_range]; omega)) _
    have hgetLast_rest :
        rest.getLast? = some (if n = 1 then [true] else true :: firstLin p r (n - 1)) := by
      have hrev_ne : (range k).reverse ≠ [] := by rw [hk_eq]; exact cons_ne_nil _ _
      have hrev_last : (range k).reverse.getLast hrev_ne = 0 := Option.some.inj <| by
        rw [← getLast?_eq_some_getLast hrev_ne, getLast?_reverse,
          show k = (k - 1) + 1 by omega, head?_range_succ]
      change ((range k).reverse.flatMap F).getLast? = _
      rw [getLast?_flatMap_of_ne_nil hrev_ne hF_ne, hrev_last, hF_getLast 0 hk_pos]
      simp only [replicate_zero, nil_append, singleton_append, Nat.sub_zero]
      split_ifs with hn1 <;> simp [hn1]
    rw [brgcAvoidZerosSuffix_eq_blocks hp hr]
    by_cases hskip : p ≤ n ∨ (1 ≤ r ∧ r ≤ n)
    · have hlead_nil : (if p ≤ n then ([] : List (List Bool))
          else if r = 0 ∨ n < r then [replicate n false] else []) = [] := by
        rcases hskip with hpn | ⟨hr1, hrn⟩
        · simp [hpn]
        · split_ifs with hpn hcond <;> [rfl; (exfalso; rcases hcond with rfl | hnr <;> omega); rfl]
      rw [hlead_nil, nil_append]; refine ⟨?_, hgetLast_rest, hrest_gray⟩
      rw [hrest_head, hF_head (k - 1) (by omega)]; congr 1
      by_cases hpn : p ≤ n
      · rw [show k = p by exact min_eq_left hpn]
        by_cases hnp : n = p
        · have hz : n - (p - 1) - 1 = 0 := by omega
          rw [hz]; simp only [↓reduceIte, hnp, firstLin_self hp]
        · by_cases hnp1 : n = p + 1
          · have h1 : n - (p - 1) - 1 = 1 := by omega
            rw [h1]; simp only [Nat.one_ne_zero, ↓reduceIte, hnp1, firstLin_succ_self hp]
          · simp only [show n - (p - 1) - 1 ≠ 0 by omega, show n - (p - 1) - 1 ≠ 1 by omega,
              ↓reduceIte, show n - (p - 1) - 2 = n - (p + 1) by omega]
            conv_rhs => rw [show n = p + 1 + (n - (p + 1)) by omega,
              firstLin_add_succ_eq hp (by omega)]
      · rcases hskip with h | ⟨hr1, hrn⟩
        · exact absurd h hpn
        · rw [show k = n by exact min_eq_right (Nat.le_of_not_le hpn)]
          have hz : n - (n - 1) - 1 = 0 := by omega
          rw [hz]; simp only [↓reduceIte, firstLin_of_le_lt hp hr1 hrn (Nat.lt_of_not_le hpn)]
    · push Not at hskip
      have hcond : r = 0 ∨ n < r :=
        Nat.eq_zero_or_pos r |>.elim (fun h ↦ Or.inl h) (fun h ↦ Or.inr (hskip.2 h))
      simp only [hskip.1.not_ge, ↓reduceIte, hcond, singleton_append]
      refine ⟨by simp [firstLin_of_lt hp hskip.1 hcond],
        by rw [show replicate n false :: rest = [replicate n false] ++ rest from rfl,
          getLast?_append_of_ne_nil _ hrest_ne]; exact hgetLast_rest, ?_⟩
      rw [show replicate n false :: rest = [replicate n false] ++ rest from rfl]
      refine IsGrayCode.append (isGrayCode_singleton _) hrest_gray ?_ ?_
      · intro w hw₁ hw₂; rw [mem_singleton] at hw₁; subst hw₁
        rcases mem_flatMap.mp hw₂ with ⟨j, hj, hmem⟩; rw [mem_reverse, mem_range] at hj
        rcases mem_map.mp hmem with ⟨u, _, heq⟩
        have hlead := leadingRun_replicate_append_of_ne Bool.false_ne_true.symm j u
        simp only [append_assoc, singleton_append] at heq hlead
        rw [heq, leadingRun_replicate] at hlead; omega
      · intro a ha b hb; rw [getLast?_singleton, Option.mem_def, Option.some.injEq] at ha; subst ha
        rw [hrest_head, hF_head (k - 1) (by omega), show k = n by exact min_eq_right hskip.1.le,
          show n - (n - 1) - 1 = 0 by omega] at hb
        simp only [↓reduceIte, Option.mem_def, Option.some.injEq] at hb; subst hb
        rw [show replicate n false = replicate (n - 1) false ++ [false] by
          rw [← replicate_succ', show n - 1 + 1 = n by omega]]
        exact (IsHammingStep.cons_diff Bool.false_ne_true []).append_left (replicate (n - 1) false)

/-- Head word of `brgcAvoidZerosSuffix n p r` for `p ≥ 2`, `r < p`, and `n ≥ 1`. -/
theorem brgcAvoidZerosSuffix_head? {n p r : ℕ} (hp : 2 ≤ p) (hr : r < p) (hn : 1 ≤ n) :
    (brgcAvoidZerosSuffix n p r).head? = some (firstLin p r n) :=
  (brgcAvoidZerosSuffix_ind hp n hn r hr).1

/-- Last word of `brgcAvoidZerosSuffix n p r` for `p ≥ 2`, `r < p`, and `n ≥ 1`. -/
theorem brgcAvoidZerosSuffix_getLast? {n p r : ℕ} (hp : 2 ≤ p) (hr : r < p) (hn : 1 ≤ n) :
    (brgcAvoidZerosSuffix n p r).getLast? =
      some (if n = 1 then [true] else true :: firstLin p r (n - 1)) :=
  (brgcAvoidZerosSuffix_ind hp n hn r hr).2.1

/-- For all `p ≥ 2`, `r < p`, and `n ≥ 0`, `brgcAvoidZerosSuffix n p r` is a Gray code. -/
theorem brgcAvoidZerosSuffix_isGrayCode {n p r : ℕ} (hp : 2 ≤ p) (hr : r < p) :
    IsGrayCode (brgcAvoidZerosSuffix n p r) := by
  cases n with
  | zero => rw [brgcAvoidZerosSuffix_zero]; exact isGrayCode_singleton []
  | succ m => exact (brgcAvoidZerosSuffix_ind hp (m + 1) (Nat.succ_pos m) r hr).2.2

/-- Head word of `brgcAvoidZerosLin n p` for `p ≥ 2` and `n ≥ 1`. -/
theorem brgcAvoidZerosLin_head? {n p : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) :
    (brgcAvoidZerosLin n p).head? = some (firstLin p 0 n) :=
  brgcAvoidZerosSuffix_head? (r := 0) hp (by omega) hn

/-- Last word of `brgcAvoidZerosLin n p` for `p ≥ 2` and `n ≥ 1`. -/
theorem brgcAvoidZerosLin_getLast? {n p : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) :
    (brgcAvoidZerosLin n p).getLast? =
      some (if n = 1 then [true] else true :: firstLin p 0 (n - 1)) :=
  brgcAvoidZerosSuffix_getLast? (r := 0) hp (by omega) hn

/-- For all `p ≥ 2` and `n ≥ 0`, `brgcAvoidZerosLin n p` is a Gray code. -/
theorem brgcAvoidZerosLin_isGrayCode {n p : ℕ} (hp : 2 ≤ p) :
    IsGrayCode (brgcAvoidZerosLin n p) :=
  brgcAvoidZerosSuffix_isGrayCode (r := 0) hp (by omega)

/-- Words in `brgc n` avoiding circular runs of `p` consecutive `false`s. -/
@[expose] def brgcAvoidZerosCirc (n p : ℕ) : List (List Bool) :=
  (brgc n).filter (fun ω ↦ decide (IsCircularRunFree false p ω))

lemma brgcAvoidZerosCirc_def (n p : ℕ) :
    brgcAvoidZerosCirc n p = (brgc n).filter (fun ω ↦ decide (IsCircularRunFree false p ω)) := rfl

@[simp, grind =] lemma mem_brgcAvoidZerosCirc {n p : ℕ} {ω : List Bool} :
    ω ∈ brgcAvoidZerosCirc n p ↔ ω.length = n ∧ IsCircularRunFree false p ω := by
  rw [brgcAvoidZerosCirc_def, mem_filter, mem_brgc_iff, decide_eq_true_eq]

/-- Baril–Vajnovszki Gray-code candidate for `p`-Lucas strings of length `n`. -/
@[expose] def lucasGrayCode (n p : ℕ) : List (List Bool) := (brgcAvoidZerosCirc n p).map bitCompl

lemma lucasGrayCode_def (n p : ℕ) :
    lucasGrayCode n p = (brgcAvoidZerosCirc n p).map bitCompl := rfl

@[simp, grind =] lemma mem_lucasGrayCode {n p : ℕ} {ω : List Bool} :
    ω ∈ lucasGrayCode n p ↔ ω.length = n ∧ IsLucasString p ω := by
  rw [lucasGrayCode_def, mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩; rw [mem_brgcAvoidZerosCirc] at hu
    refine ⟨by rw [length_bitCompl, hu.1], ?_⟩
    rw [isLucasString_iff]
    simpa only [Bool.not_false] using (isCircularRunFree_bitCompl false p u).mpr hu.2
  · rintro ⟨hlen, hluc⟩
    refine ⟨bitCompl ω, mem_brgcAvoidZerosCirc.mpr ⟨by rw [length_bitCompl, hlen], ?_⟩,
      bitCompl_bitCompl ω⟩
    rw [isLucasString_iff] at hluc
    simpa only [Bool.not_true] using (isCircularRunFree_bitCompl true p ω).mpr hluc

/-- `lucasGrayCode n p` is duplicate-free and a permutation of `(lucasWords n p).toList`. -/
theorem lucasGrayCode_perm_lucasWords (n p : ℕ) :
    (lucasGrayCode n p).Perm (lucasWords n p).toList := by
  have hnd : (lucasGrayCode n p).Nodup := by
    rw [lucasGrayCode_def]; exact ((brgc_nodup n).filter _).map bitCompl_involutive.injective
  rw [perm_ext_iff_of_nodup hnd (Finset.nodup_toList _)]
  intro ω; simp only [mem_lucasGrayCode, Finset.mem_toList, mem_lucasWords]

/-- Block decomposition of `brgcAvoidZerosCirc n p` for `2 ≤ p` and `p ≤ n`. -/
theorem brgcAvoidZerosCirc_eq_blocks {n p : ℕ} (hp : 2 ≤ p) (hn : p ≤ n) :
    brgcAvoidZerosCirc n p =
      (range p).reverse.flatMap fun j ↦
        ((brgcAvoidZerosSuffix (n - j - 1) p (if j = 0 then 0 else p - j)).reverse).map
          (replicate j false ++ [true] ++ ·) := by
  rw [brgcAvoidZerosCirc_def, brgc_eq_blocks p n hn, filter_append, filter_flatMap_eq]
  have hemp : (brgc (n - p)).filter
      (fun u ↦ decide (IsCircularRunFree false p (replicate p false ++ u))) = [] :=
    filter_eq_nil_iff.mpr fun u _ ↦ by
      simp only [decide_eq_true_eq]; exact not_isCircularRunFree_replicate_append hp u
  have hlead : ((brgc (n - p)).map (replicate p false ++ ·)).filter
      (fun ω ↦ decide (IsCircularRunFree false p ω)) = [] := by
    rw [filter_map_eq, hemp, map_nil]
  rw [hlead, nil_append]
  refine flatMap_congr fun j hj ↦ ?_
  rw [mem_reverse, mem_range] at hj; rw [filter_map_eq, filter_reverse]
  by_cases hj0 : j = 0
  · subst hj0; simp only [↓reduceIte, brgcAvoidZerosSuffix_zero_right, brgcAvoidZerosLin_def]
    congr 2; refine filter_congr_mem fun u hu ↦ ?_; rw [mem_brgc_iff] at hu
    have hiff := isCircularRunFree_replicate_append_true_iff hp (by omega) (by rw [hu]; omega)
    simp only [decide_eq_decide, replicate_zero, nil_append, singleton_append,
      Nat.sub_zero] at hiff ⊢
    rw [hiff]; exact and_iff_left_of_imp (not_replicate_isSuffix_of_hasMaxRun (by omega))
  · simp only [hj0, ↓reduceIte, brgcAvoidZerosSuffix_def, show p - j ≠ 0 by omega,
      brgcAvoidZerosLin_def, filter_filter]; congr 2
    refine filter_congr_mem fun u hu ↦ ?_; rw [mem_brgc_iff] at hu
    rw [← Bool.decide_and, decide_eq_decide, and_comm]
    exact isCircularRunFree_replicate_append_true_iff hp hj (by rw [hu]; omega)

/-- For `2 ≤ p`, `p ≤ n`, and `n % (p + 1) ≠ 0`, `brgcAvoidZerosCirc n p` is a Gray code. -/
theorem brgcAvoidZerosCirc_isGrayCode (n p : ℕ) (hp : 2 ≤ p) (hn : p ≤ n)
    (hmod : n % (p + 1) ≠ 0) : IsGrayCode (brgcAvoidZerosCirc n p) := by
  rw [brgcAvoidZerosCirc_eq_blocks hp hn]
  let rFn : ℕ → ℕ := fun j ↦ if j = 0 then 0 else p - j
  let G : ℕ → List (List Bool) := fun j ↦
    ((brgcAvoidZerosSuffix (n - j - 1) p (rFn j)).reverse).map
      (replicate j false ++ [true] ++ ·)
  have hr_lt : ∀ j < p, rFn j < p := fun j _ ↦ by dsimp only [rFn]; split_ifs <;> omega
  have hG_ne : ∀ j ∈ (range p).reverse, G j ≠ [] := fun j hj hnil ↦ by
    rw [mem_reverse, mem_range] at hj
    have hsub := reverse_eq_nil_iff.mp (map_eq_nil_iff.mp hnil)
    rcases Nat.eq_zero_or_pos (n - j - 1) with hz | hpos
    · rw [hz, brgcAvoidZerosSuffix_zero] at hsub; cases hsub
    · have hh := brgcAvoidZerosSuffix_head? hp (hr_lt j hj) hpos
      rw [hsub, head?_nil] at hh; cases hh
  have hG_gray : ∀ j ∈ (range p).reverse, IsGrayCode (G j) := fun j hj ↦
    IsGrayCode.map_append_left _ (IsGrayCode.reverse
      (brgcAvoidZerosSuffix_isGrayCode hp (hr_lt j (mem_range.mp (mem_reverse.mp hj)))))
  have hG_link : (range p).reverse.IsChain
      (fun j₁ j₂ ↦ ∀ x ∈ (G j₁).getLast?, ∀ y ∈ (G j₂).head?, IsHammingStep x y) := by
    refine (isChain_reverse_range p).imp fun j₁ j₂ ⟨hstep, hlt⟩ x hx y hy ↦ ?_; subst hstep
    have hx' : x ∈ (G (j₂ + 1)).getLast? := hx; have hy' : y ∈ (G j₂).head? := hy
    dsimp only [G] at hx' hy'; rw [getLast?_map, getLast?_reverse] at hx'
    rw [head?_map, head?_reverse] at hy'
    have hlast_eq : x = replicate j₂ false ++ false :: true ::
        firstLin p (rFn (j₂ + 1)) (n - j₂ - 2) := by
      rcases Nat.eq_zero_or_pos (n - (j₂ + 1) - 1) with hz | hpos
      · rw [hz, brgcAvoidZerosSuffix_zero] at hx'
        simp only [head?_cons, Option.map_some, Option.mem_def, Option.some.injEq] at hx'
        rw [← hx', show n - j₂ - 2 = 0 by omega, firstLin_zero, append_nil, replicate_succ']
        simp only [append_assoc, cons_append, nil_append]
      · rw [brgcAvoidZerosSuffix_head? hp (hr_lt (j₂ + 1) hlt) hpos] at hx'
        simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hx'
        rw [← hx', show n - (j₂ + 1) - 1 = n - j₂ - 2 by omega, replicate_succ']
        simp only [append_assoc, cons_append, nil_append]
    rw [brgcAvoidZerosSuffix_getLast? hp (hr_lt j₂ (by omega)) (by omega)] at hy'
    simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hy'
    have hfirst_eq : y = replicate j₂ false ++ true :: true ::
        firstLin p (rFn j₂) (n - j₂ - 2) := by
      by_cases hm1 : n - j₂ - 1 = 1
      · simp only [hm1, ↓reduceIte] at hy'
        rw [← hy', show n - j₂ - 2 = 0 by omega, firstLin_zero]
        simp only [append_assoc, cons_append, nil_append]
      · simp only [hm1, ↓reduceIte, show n - j₂ - 1 - 1 = n - j₂ - 2 by omega] at hy'
        rw [← hy']
        simp only [append_assoc, cons_append, nil_append]
    have htail_eq : firstLin p (rFn (j₂ + 1)) (n - j₂ - 2) = firstLin p (rFn j₂) (n - j₂ - 2) := by
      dsimp only [rFn]
      simp only [Nat.succ_ne_zero, ↓reduceIte, show p - (j₂ + 1) = p - j₂ - 1 by omega]
      by_cases hj₂0 : j₂ = 0
      · subst hj₂0; simp only [↓reduceIte, Nat.sub_zero]
        exact firstLin_eq_firstLin_zero hp (by omega) hmod
      · simp only [hj₂0, ↓reduceIte]
        exact firstLin_step_r hp hlt hmod
    rw [hlast_eq, hfirst_eq, htail_eq]
    exact (IsHammingStep.cons_diff Bool.false_ne_true
      (true :: firstLin p (rFn j₂) (n - j₂ - 2))).append_left (replicate j₂ false)
  exact IsGrayCode.flatMap hG_ne hG_gray (pairwise_disjoint_append_true_blocks _) hG_link

/-- Main Baril–Vajnovszki theorem: for all `p ≥ 2`, `n ≥ p` with `n % (p + 1) ≠ 0`,
`lucasGrayCode n p` is a Gray code enumerating all `p`-Lucas strings of length `n`. -/
theorem lucasGrayCode_isGrayCode (n p : ℕ) (hp : 2 ≤ p) (hn : p ≤ n)
    (hmod : n % (p + 1) ≠ 0) : IsGrayCode (lucasGrayCode n p) := by
  rw [lucasGrayCode_def]; exact (brgcAvoidZerosCirc_isGrayCode n p hp hn hmod).map_bitCompl

end BarilVajnovszki

section ThreeLucasParityMatrix

/-- The $3 \times 3$ integer transfer matrix for `3`-Lucas parity sums `∑ (-1) ^ ω.bitSum`,
tracking the length of the trailing `true`-run in `{0, 1, 2}`. -/
@[expose] def lucasThreeParityMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => -1 | 1, 0 => 1 | 1, 2 => -1 | 2, 0 => 1 | _, _ => 0

lemma lucasThreeParityMatrix_def : lucasThreeParityMatrix =
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => -1 | 1, 0 => 1 | 1, 2 => -1 | 2, 0 => 1 | _, _ => 0 := rfl

lemma lucasThreeParityMatrix_apply (i j : Fin 3) : lucasThreeParityMatrix i j =
    match i, j with
      | 0, 0 => 1 | 0, 1 => -1 | 1, 0 => 1 | 1, 2 => -1 | 2, 0 => 1 | _, _ => 0 := rfl

/-- The $3 \times 3$ integer transfer matrix `lucasThreeParityMatrix` has order `4`. -/
theorem lucasThreeParityMatrix_pow_four : lucasThreeParityMatrix ^ 4 = 1 := by
  have h2 : lucasThreeParityMatrix ^ 2 = Matrix.of fun a b : Fin 3 ↦ match a, b with
      | 0, 1 => -1 | 0, 2 => 1 | 1, 1 => -1 | 2, 0 => 1 | 2, 1 => -1 | _, _ => 0 := by
    ext a b; rw [sq, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases a <;> fin_cases b <;> simp [lucasThreeParityMatrix_apply]
  ext i j; rw [show lucasThreeParityMatrix ^ 4 = (lucasThreeParityMatrix ^ 2) ^ 2 by rw [← pow_mul]]
  rw [h2, sq, Matrix.mul_apply, Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;> simp

private def runThree (s : Fin 3) : List Bool → Option (Fin 3)
  | [] => some s
  | false :: ω => runThree 0 ω
  | true :: ω => if h : s.1 + 1 < 3 then runThree ⟨s.1 + 1, h⟩ ω else none

private lemma wordsOfLength_zero_bool : wordsOfLength Bool 0 = {[]} := by
  ext ω; rw [mem_wordsOfLength, Finset.mem_singleton, length_eq_zero_iff]

private lemma matrix_pow_apply_eq_sum_runThree (n : ℕ) (s₀ s₁ : Fin 3) :
    (lucasThreeParityMatrix ^ n) s₀ s₁ =
      ∑ ω ∈ wordsOfLength Bool n, if runThree s₀ ω = some s₁ then (-1 : ℤ) ^ ω.bitSum else 0 := by
  induction n generalizing s₀ with
  | zero =>
    rw [pow_zero, wordsOfLength_zero_bool, Finset.sum_singleton, bitSum_nil, pow_zero]
    change (if s₀ = s₁ then (1 : ℤ) else 0) = if some s₀ = some s₁ then 1 else 0; simp
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_three, wordsOfLength_succ_eq_disjUnion,
      Finset.sum_disjUnion, Finset.sum_map, Finset.sum_map]
    dsimp only [Function.Embedding.coeFn_mk]
    have hfalse : (∑ ω ∈ wordsOfLength Bool n,
        if runThree s₀ (false :: ω) = some s₁ then (-1 : ℤ) ^ (false :: ω).bitSum else 0) =
        (lucasThreeParityMatrix ^ n) 0 s₁ := by
      rw [ih 0]; exact Finset.sum_congr rfl fun ω _ ↦ by simp [runThree]
    rw [hfalse]
    have htrue_of : ∀ (a b : Fin 3), (∀ ω, runThree a (true :: ω) = runThree b ω) →
        (∑ ω ∈ wordsOfLength Bool n,
          if runThree a (true :: ω) = some s₁ then (-1 : ℤ) ^ (true :: ω).bitSum else 0) =
          -((lucasThreeParityMatrix ^ n) b s₁) := fun a b hstep ↦ by
      rw [ih b, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [hstep ω, bitSum_cons_true, pow_succ]; split_ifs <;> ring
    have hs : s₀ = 0 ∨ s₀ = 1 ∨ s₀ = 2 := by fin_cases s₀ <;> simp
    rcases hs with rfl | rfl | rfl
    · rw [htrue_of 0 1 (fun _ ↦ rfl)]; simp [lucasThreeParityMatrix_apply]
    · rw [htrue_of 1 2 (fun _ ↦ rfl)]; simp [lucasThreeParityMatrix_apply]
    · have htrue : (∑ ω ∈ wordsOfLength Bool n,
          if runThree 2 (true :: ω) = some s₁ then (-1 : ℤ) ^ (true :: ω).bitSum else 0) = 0 :=
        Finset.sum_eq_zero fun ω _ ↦ by simp [runThree]
      rw [htrue]; simp [lucasThreeParityMatrix_apply]

private lemma runThree_eq_some_iff (s s' : Fin 3) (ω : List Bool) :
    runThree s ω = some s' ↔
      HasMaxRun true 2 (replicate s.1 true ++ ω) ∧
      s'.1 = leadingRun true (replicate s.1 true ++ ω).reverse := by
  induction ω generalizing s with
  | nil =>
    simp only [runThree, Option.some.injEq, append_nil, reverse_replicate, leadingRun_replicate,
      hasMaxRun_def, longestRun_replicate]
    exact ⟨by rintro rfl; exact ⟨by omega, rfl⟩, fun ⟨_, hval⟩ ↦ Fin.ext hval.symm⟩
  | cons b u ih =>
    cases b with
    | false =>
      rw [runThree, ih 0]
      simp only [Fin.val_zero, replicate_zero, nil_append, hasMaxRun_def,
        longestRun_replicate_append_of_ne Bool.false_ne_true, reverse_append, reverse_cons,
        append_assoc, singleton_append, leadingRun_append_of_ne Bool.false_ne_true]
      exact ⟨fun ⟨_h1, h2⟩ ↦ ⟨by omega, h2⟩, fun ⟨_h1, h2⟩ ↦ ⟨by omega, h2⟩⟩
    | true =>
      by_cases hlt : s.1 + 1 < 3
      · simp only [runThree, hlt, ↓reduceDIte]
        rw [ih ⟨s.1 + 1, hlt⟩, show replicate (⟨s.1 + 1, hlt⟩ : Fin 3).1 true ++ u =
          replicate s.1 true ++ true :: u by simp [replicate_succ', append_assoc]]
      · have hs2 : s.1 = 2 := by omega
        have hfail : ¬ HasMaxRun true 2 (replicate s.1 true ++ true :: u) := by
          rw [hs2]
          change ¬ HasMaxRun true 2 (replicate 3 true ++ u)
          rw [hasMaxRun_def]
          have := le_leadingRun_replicate_append true 3 u
          have := leadingRun_le_longestRun true (replicate 3 true ++ u)
          omega
        simp only [runThree, hlt, ↓reduceDIte, reduceCtorEq, false_iff, not_and]
        exact fun hmax ↦ absurd hmax hfail

private lemma eq_replicate_true_of_false_notMem {ω : List Bool} (h : false ∉ ω) :
    ω = replicate ω.length true :=
  ext_getElem (by simp) fun i hi₁ _ ↦ by
    rw [getElem_replicate]
    cases hb : ω[i] with
    | false => exact absurd (hb ▸ getElem_mem hi₁) h
    | true => rfl

private lemma hasMaxRun_true_two_replicate_append_iff {n : ℕ} (hn : 3 ≤ n) {ω : List Bool}
    (hω : ω.length = n) (hfalse : false ∈ ω) (ht : leadingRun true ω.reverse < 3) :
    HasMaxRun true 2 (replicate (leadingRun true ω.reverse) true ++ ω) ↔ IsLucasString 3 ω := by
  let t := leadingRun true ω.reverse
  have ht_lt_n : t < n := by
    by_contra hge
    have hle := leadingRun_le_length true ω.reverse
    have heq_t : t = n := by simp only [length_reverse, hω] at hle; omega
    obtain ⟨l, r, hlr⟩ := mem_iff_append.mp hfalse
    have _hidx : l.length < n := by
      have := congrArg length hlr; simp only [length_append, length_cons] at this; omega
    have hget := getElem_lt_leadingRun (show n - 1 - l.length < t by omega)
    rw [getElem_reverse] at hget
    have hval1 : ω[l.length]'(by omega) = true := by
      simpa only [hω, show n - 1 - (n - 1 - l.length) = l.length by omega] using hget
    have hval2 : ω[l.length]'(by omega) = false := by simp [hlr, getElem_append_right le_rfl]
    rw [hval1] at hval2; cases hval2
  have hω_tail : ∀ j (hj : j < t), ω[n - t + j]'(hω ▸ by omega) = true := fun j hj ↦ by
    have hget := getElem_lt_leadingRun (show t - 1 - j < t by omega)
    rw [getElem_reverse] at hget
    simpa only [hω, show n - 1 - (t - 1 - j) = n - t + j by omega] using hget
  have hω_stop : ω[n - t - 1]'(hω ▸ by omega) = false := by
    by_contra htrue
    have htr : ω[n - t - 1]'(hω ▸ by omega) = true := Bool.eq_true_of_not_eq_false htrue
    have hwin : ∀ j, j < t + 1 → ω.reverse[j]? = some true := fun j hj ↦ by
      rw [getElem?_eq_getElem (by simp [hω]; omega), getElem_reverse]
      by_cases hjt : j < t
      · exact congrArg some (by
          simpa only [hω, show n - t + (t - 1 - j) = n - 1 - j by omega] using
            hω_tail (t - 1 - j) (by omega))
      · obtain rfl : j = t := by omega
        exact congrArg some (by
          simpa only [hω, show n - 1 - t = n - t - 1 by omega] using htr)
    have hle := le_leadingRun_of_forall (v := ω.reverse) (by simp [hω]; omega) hwin
    change t + 1 ≤ t at hle; omega
  rw [show (2 : ℕ) = 3 - 1 from rfl, hasMaxRun_iff_forall_window true (by omega),
    isLucasString_iff, isCircularRunFree_iff]
  have hrep_len : (replicate t true ++ ω).length = t + n := by
    simp only [length_append, length_replicate, hω]
  have hrep_get : ∀ idx (hidx : idx < t + n),
      (replicate t true ++ ω)[idx]'(hrep_len ▸ hidx) =
        if _ : idx < t then true else ω[idx - t]'(hω ▸ by omega) := fun idx hidx ↦ by
    have hopt : (replicate t true ++ ω)[idx]? =
        some (if _ : idx < t then true else ω[idx - t]'(hω ▸ by omega)) := by
      split_ifs with hlt
      · rw [getElem?_append_left (by simp [hlt]), getElem?_eq_getElem (by simp [hlt]),
          getElem_replicate]
      · rw [getElem?_append_right (by simp; omega), length_replicate,
          getElem?_eq_getElem (hω ▸ by omega)]
    rw [getElem?_eq_getElem (hrep_len ▸ hidx)] at hopt
    exact Option.some.inj hopt
  have hlen_lt : ∀ {x : ℕ}, x < n → x < ω.length := fun hx ↦ hω.symm ▸ hx
  have hω_mod : ∀ (a b : ℕ) (hb : b < n), a % n = b →
      ω[a % ω.length]'(Nat.mod_lt _ (hω ▸ by omega)) = ω[b]'(hω ▸ hb) := fun a b hb hab ↦ by
    have hopt : ω[a % ω.length]? = ω[b]? := by rw [hω, hab]
    rw [getElem?_eq_getElem (Nat.mod_lt _ (hω ▸ by omega)), getElem?_eq_getElem (hω ▸ hb)] at hopt
    exact Option.some.inj hopt
  constructor
  · intro h i
    have hi_lt : i.1 < n := hω ▸ i.2
    have h' : ∀ idx (hidx : idx + 3 ≤ t + n), ∃ k : Fin 3,
        (replicate t true ++ ω)[idx + k.1]'(hrep_len ▸ by omega) ≠ true := fun idx hidx ↦
      h idx (by simpa only [length_append, length_replicate, hω] using hidx)
    by_cases hip : i.1 + 3 ≤ n
    · obtain ⟨k, hk⟩ := h' (t + i.1) (by omega); refine ⟨k, ?_⟩
      have h1 := hrep_get (t + i.1 + k.1) (by omega)
      simp only [show ¬ (t + i.1 + k.1 < t) by omega, ↓reduceDIte] at h1
      have h2 := hω_mod (i.1 + k.1) (i.1 + k.1) (by omega) (Nat.mod_eq_of_lt (by omega))
      have hsub : ω[t + i.1 + k.1 - t]'(hlen_lt (by omega)) =
          ω[i.1 + k.1]'(hlen_lt (by omega)) := by
        have ho : ω[t + i.1 + k.1 - t]? = ω[i.1 + k.1]? :=
          congrArg (ω[·]?) (show t + i.1 + k.1 - t = i.1 + k.1 by omega)
        rw [getElem?_eq_getElem (hlen_lt (by omega)),
          getElem?_eq_getElem (hlen_lt (by omega))] at ho
        exact Option.some.inj ho
      rw [h2, ← hsub, ← h1]; exact hk
    · by_cases hwrap : n - i.1 ≤ t
      · let s := t - (n - i.1)
        obtain ⟨k, hk⟩ := h' s (by dsimp only [s]; omega); refine ⟨k, ?_⟩
        have h1 := hrep_get (s + k.1) (by dsimp only [s]; omega)
        rw [h1] at hk
        split_ifs at hk with hlt
        · exact absurd rfl hk
        · have h2 := hω_mod (i.1 + k.1) (s + k.1 - t) (by dsimp only [s]; omega) (by
            dsimp only [s] at hlt ⊢
            rw [show i.1 + k.1 = (i.1 + k.1 - n) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]; omega)
          rw [h2]; exact hk
      · refine ⟨⟨n - t - 1 - i.1, by omega⟩, ?_⟩
        have h2 := hω_mod (i.1 + (n - t - 1 - i.1)) (n - t - 1) (by omega) (by
          rw [show i.1 + (n - t - 1 - i.1) = n - t - 1 by omega, Nat.mod_eq_of_lt (by omega)])
        rw [h2, hω_stop]; exact Bool.false_ne_true
  · intro h i hip
    have hip' : i + 3 ≤ t + n := by simpa only [length_append, length_replicate, hω] using hip
    by_cases hit : t ≤ i
    · obtain ⟨k, hk⟩ := h ⟨i - t, hlen_lt (by omega)⟩; refine ⟨k, ?_⟩
      have h1 := hrep_get (i + k.1) (by omega)
      simp only [show ¬ (i + k.1 < t) by omega, ↓reduceDIte] at h1
      have h2 := hω_mod (i - t + k.1) (i + k.1 - t) (by omega) (by
        rw [Nat.mod_eq_of_lt (by omega)]; omega)
      have hrep_eq : (replicate (leadingRun true ω.reverse) true ++ ω)[i + k.1]'(by
          simp only [length_append, length_replicate, hω]; omega) =
          (replicate t true ++ ω)[i + k.1]'(hrep_len ▸ by omega) := rfl
      rw [hrep_eq, h1, ← h2]; exact hk
    · obtain ⟨k, hk⟩ := h ⟨n - t + i, hlen_lt (by omega)⟩; refine ⟨k, ?_⟩
      have h1 := hrep_get (i + k.1) (by omega)
      have hrep_eq : (replicate (leadingRun true ω.reverse) true ++ ω)[i + k.1]'(by
          simp only [length_append, length_replicate, hω]; omega) =
          (replicate t true ++ ω)[i + k.1]'(hrep_len ▸ by omega) := rfl
      rw [hrep_eq, h1]
      split_ifs with hik
      · have h2 := hω_mod (n - t + i + k.1) (n - t + (i + k.1)) (by omega)
          (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
        have h3 := hω_tail (i + k.1) hik
        intro htrue
        apply hk; simp only [h2, h3] at htrue ⊢
      · have h2 := hω_mod (n - t + i + k.1) (i + k.1 - t) (by omega) (by
          rw [show n - t + i + k.1 = (i + k.1 - t) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)])
        rw [← h2]; exact hk

private lemma sum_ite_runThree_eq_self {n : ℕ} (hn : 3 ≤ n) {ω : List Bool}
    (hω : ω.length = n) :
    (∑ s : Fin 3, if runThree s ω = some s then (-1 : ℤ) ^ ω.bitSum else 0) =
      if IsLucasString 3 ω then (-1 : ℤ) ^ ω.bitSum else 0 := by
  by_cases hfalse : false ∈ ω
  · have hlead_eq : ∀ s : Fin 3,
        leadingRun true (replicate s.1 true ++ ω).reverse = leadingRun true ω.reverse := fun s ↦ by
      obtain ⟨l, r, hlr⟩ := mem_iff_append.mp (mem_reverse.mpr hfalse)
      rw [reverse_append, hlr, append_assoc, cons_append,
        leadingRun_append_of_ne Bool.false_ne_true,
        ← leadingRun_append_of_ne Bool.false_ne_true l r, ← hlr]
    let t := leadingRun true ω.reverse
    by_cases ht : t < 3
    · let s₀ : Fin 3 := ⟨t, ht⟩
      have huniq : ∀ s : Fin 3, (runThree s ω = some s) ↔ (s = s₀ ∧ IsLucasString 3 ω) := by
        intro s; rw [runThree_eq_some_iff s s ω, hlead_eq s]
        constructor
        · rintro ⟨hmax, hs⟩
          obtain rfl : s = s₀ := Fin.ext hs
          exact ⟨rfl, (hasMaxRun_true_two_replicate_append_iff hn hω hfalse ht).mp hmax⟩
        · rintro ⟨rfl, hluc⟩
          exact ⟨(hasMaxRun_true_two_replicate_append_iff hn hω hfalse ht).mpr hluc, rfl⟩
      rw [Finset.sum_eq_single s₀]
      · simp only [huniq s₀, true_and]
      · intro s _ hne; simp only [huniq s, hne, false_and, ↓reduceIte]
      · intro hnot; exact absurd (Finset.mem_univ s₀) hnot
    · have hnot_luc : ¬ IsLucasString 3 ω := fun h ↦ by
        obtain ⟨k, hk⟩ := h ⟨n - 3, by omega⟩
        have hget := getElem_lt_leadingRun (show 2 - k.1 < t by omega)
        rw [getElem_reverse] at hget
        have hget' : ω[n - 3 + k.1]'(by omega) = true := by
          simpa only [hω, show n - 1 - (2 - k.1) = n - 3 + k.1 by omega] using hget
        have hmod : (n - 3 + k.1) % ω.length = n - 3 + k.1 := by
          rw [hω, Nat.mod_eq_of_lt (by omega)]
        exact hk (by simpa only [hmod] using hget')
      simp only [hnot_luc, ↓reduceIte]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      have hne : runThree s ω ≠ some s := fun heq ↦ by
        rw [runThree_eq_some_iff, hlead_eq s] at heq; have := s.2; omega
      simp [hne]
  · have hrep := eq_replicate_true_of_false_notMem hfalse
    have hnot_luc : ¬ IsLucasString 3 ω := fun h ↦ by
      obtain ⟨k, hk⟩ := h ⟨0, by omega⟩
      have hget := congrArg (fun x ↦ x[k.1]?) hrep
      rw [getElem?_eq_getElem (by omega), getElem?_eq_getElem (by simp; omega),
        getElem_replicate] at hget
      have hmod : (0 + k.1) % ω.length = k.1 := by
        rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      exact hk (by simpa only [hmod] using Option.some.inj hget)
    simp only [hnot_luc, ↓reduceIte]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hne : runThree s ω ≠ some s := fun heq ↦ by
      rw [runThree_eq_some_iff] at heq
      have hfail : ¬ HasMaxRun true 2 (replicate s.1 true ++ ω) := by
        rw [hrep, ← replicate_add, hasMaxRun_def, longestRun_replicate]; omega
      exact hfail heq.1
    simp [hne]

/-- For every `n ≥ 3`, the alternating parity sum of `3`-Lucas strings of length `n` equals the
trace of `lucasThreeParityMatrix ^ n`. -/
theorem sum_lucasWords_three_parity_eq_trace {n : ℕ} (hn : 3 ≤ n) :
    ∑ ω ∈ lucasWords n 3, ((-1 : ℤ) ^ ω.bitSum) = (lucasThreeParityMatrix ^ n).trace := by
  symm; rw [Matrix.trace]
  simp_rw [show ∀ i : Fin 3, (lucasThreeParityMatrix ^ n).diag i =
    (lucasThreeParityMatrix ^ n) i i from fun _ ↦ rfl, matrix_pow_apply_eq_sum_runThree n]
  rw [Finset.sum_comm]
  have hcongr : (∑ ω ∈ wordsOfLength Bool n,
      ∑ s : Fin 3, if runThree s ω = some s then (-1 : ℤ) ^ ω.bitSum else 0) =
      ∑ ω ∈ wordsOfLength Bool n, if IsLucasString 3 ω then (-1 : ℤ) ^ ω.bitSum else 0 :=
    Finset.sum_congr rfl fun ω hω ↦ sum_ite_runThree_eq_self hn (mem_wordsOfLength.mp hω)
  rw [hcongr, lucasWords_def, Finset.sum_filter]

/-- When `n ≥ 3` and `4 ∣ n`, the alternating parity sum of `3`-Lucas strings of length `n` equals
`3`, obstructing any Gray-code listing. -/
theorem sum_lucasWords_three_parity_mod_four_eq_zero {n : ℕ} (hn : 3 ≤ n) (hmod : n % 4 = 0) :
    ∑ ω ∈ lucasWords n 3, ((-1 : ℤ) ^ ω.bitSum) = 3 := by
  rw [sum_lucasWords_three_parity_eq_trace hn, show n = 4 * (n / 4) by omega, pow_mul,
    lucasThreeParityMatrix_pow_four, one_pow]
  simp [Matrix.trace]

/-- Along any binary Gray code `L`, adjacent entries have opposite `bitSum` parity, so the
alternating sum `∑ (-1)^ω.bitSum` has absolute value at most `1`. -/
theorem abs_sum_neg_one_pow_bitSum_le_one_of_isGrayCode {L : List (List Bool)}
    (hL : IsGrayCode L) : |(L.map fun ω ↦ (-1 : ℤ) ^ ω.bitSum).sum| ≤ 1 := by
  suffices h : ∀ M : List (List Bool), M.IsChain IsHammingStep →
      |(M.map fun ω ↦ (-1 : ℤ) ^ ω.bitSum).sum| ≤ 1 from h L hL.isChain
  intro M hM
  induction M using twoStepInduction with
  | nil => simp
  | singleton a =>
    simp only [map_cons, map_nil, sum_cons, sum_nil, add_zero]
    rcases Nat.mod_two_eq_zero_or_one a.bitSum with h | h <;>
      rw [← Nat.div_add_mod a.bitSum 2, pow_add, pow_mul, h] <;> simp
  | cons_cons a b t ih _ =>
    simp only [map_cons, sum_cons]
    rw [← add_assoc, hM.rel.neg_one_pow_bitSum_add, zero_add]
    exact ih hM.of_cons.of_cons

/-- No Gray code enumerating `lucasWords n 3` exists when `n ≥ 3` and `4 ∣ n`. -/
theorem not_exists_grayCode_lucasWords_three {n : ℕ} (hn : 3 ≤ n) (hmod : n % 4 = 0) :
    ¬ ∃ L : List (List Bool), L.Perm (lucasWords n 3).toList ∧ IsGrayCode L := by
  rintro ⟨L, hperm, hgray⟩
  have habs := abs_sum_neg_one_pow_bitSum_le_one_of_isGrayCode hgray
  rw [(hperm.map _).sum_eq, Finset.sum_map_toList,
    sum_lucasWords_three_parity_mod_four_eq_zero hn hmod] at habs
  norm_num at habs

end ThreeLucasParityMatrix

section Witnesses

/-- Positive Baril–Vajnovszki Gray-code witness at `n = 5, p = 3` (`5 % 4 = 1 ≠ 0`). -/
lemma lucasGrayCode_five_three_isGrayCode : IsGrayCode (lucasGrayCode 5 3) :=
  lucasGrayCode_isGrayCode 5 3 (by omega) (by omega) (by decide)

/-- Permutation witness at `n = 5, p = 3`: `lucasGrayCode 5 3` lists every element of
`lucasWords 5 3` exactly once. -/
lemma lucasGrayCode_five_three_perm : (lucasGrayCode 5 3).Perm (lucasWords 5 3).toList :=
  lucasGrayCode_perm_lucasWords 5 3

/-- Cardinality witness: there are `21` binary `3`-Lucas strings of length `5`. -/
lemma card_lucasWords_five_three : (lucasWords 5 3).card = 21 := by decide

/-- Parity obstruction witness at `n = 4, p = 3`: the alternating parity sum equals `3`. -/
lemma sum_lucasWords_four_three_parity : ∑ ω ∈ lucasWords 4 3, ((-1 : ℤ) ^ ω.bitSum) = 3 :=
  sum_lucasWords_three_parity_mod_four_eq_zero (by omega) (by decide)

/-- Impossibility witness at `n = 4, p = 3`: no Gray code lists `lucasWords 4 3`. -/
lemma not_exists_grayCode_lucasWords_four_three :
    ¬ ∃ L : List (List Bool), L.Perm (lucasWords 4 3).toList ∧ IsGrayCode L :=
  not_exists_grayCode_lucasWords_three (by omega) (by decide)

/-- Sharpness witness for `lucasGrayCode_isGrayCode`: `lucasGrayCode 4 3` fails `IsGrayCode`
when `n % (p + 1) = 0`. -/
lemma not_lucasGrayCode_four_three_isGrayCode : ¬ IsGrayCode (lucasGrayCode 4 3) := fun h ↦
  not_exists_grayCode_lucasWords_four_three
    ⟨lucasGrayCode 4 3, lucasGrayCode_perm_lucasWords 4 3, h⟩

end Witnesses

end PaperLib.List
