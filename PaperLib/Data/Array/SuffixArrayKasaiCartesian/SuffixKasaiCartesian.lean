module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.Lex
public import Mathlib.Logic.Equiv.Defs

import PaperLib.Combinatorics.Words.SuffixArray
import TauCeti.Data.List.CommonPrefix
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Nat.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Suffix Arrays, Kasai's Linear-Time LCP, Substring Counting, and Cartesian Tree RMQ

This module formalizes four interconnected algorithmic and combinatorial theorems for finite
arrays `a : Array α` over a linearly ordered alphabet `α : Type u` (`[LinearOrder α]`), under
standard Lean axioms:

1. **Sorted Suffix Array and LCP Array (`suffixArray`, `suffixRank`, `suffixLCP`, `lcpArray`)**:
   Constructs the unique lexicographically sorted suffix permutation `suffixArray a` on
   `Fin a.size`, its inverse `suffixRank a`, the pairwise suffix longest common prefix
   `suffixLCP`, the adjacent sorted LCP array `lcpArray`, and proves the interval-minimum
   identity `suffixLCP a (suffixArray a i) (suffixArray a j) = min_{i < k ≤ j} lcpArray a k`.
2. **Kasai's Algorithm Height Invariant and Linear-Time Bound
   (`kasaiLCP_adjacentLowerBound_linearTime`)**:
   Proves Kasai's height decrement invariant `kasaiHeight a p - 1 ≤ kasaiHeight a (p + 1)`
   together with the telescoping linear-time bounds `∑ p, kasaiStepAdvances a p ≤ 2 * a.size`
   and `kasaiTotalComparisons a ≤ 3 * a.size` (as well as sharp `≤ a.size` and `≤ 2 * a.size`).
3. **Distinct Nonempty Substring Formula (`distinctSubstrings_eq_totalMinusSumLCP`)**:
   Defines `distinctSubstrings a` as the finite set of all nonempty contiguous substrings of `a`
   and proves `(distinctSubstrings a).card = a.size * (a.size + 1) / 2 - ∑ k, lcpArray a k`.
4. **Vuillemin's Cartesian Min-Heap Tree and RMQ = LCA Reduction
   (`cartesianTree_inorderHeap_uniqueBijection`)**:
   Defines `CartesianTree β` with `inorder`, `size`, `mem`, and `lca`, characterizes leftmost-min
   Cartesian min-heaps (`IsCartesianMinHeap`), constructs `buildCartesianTree a` and `rangeMinIdx`,
   and proves `∃! t, IsCartesianMinHeap a t` together with the reduction
   `(buildCartesianTree a).lca i j = some (rangeMinIdx a i j hij)` for all `i ≤ j`.

## Main declarations

- `PaperLib.Data.SuffixCarrylessPost.suffixArray`
- `PaperLib.Data.SuffixCarrylessPost.kasaiLCP_adjacentLowerBound_linearTime`
- `PaperLib.Data.SuffixCarrylessPost.distinctSubstrings_eq_totalMinusSumLCP`
- `PaperLib.Data.SuffixCarrylessPost.cartesianTree_inorderHeap_uniqueBijection`
-/

public section

namespace PaperLib.Data.SuffixCarrylessPost

universe u

section CommonPrefix

variable {α : Type u} [DecidableEq α]

private theorem getElem_eq_of_lt_commonPrefixLength {u v : List α} {k : ℕ}
    (hk : k < u.commonPrefixLength v)
    (hu : k < u.length := lt_of_lt_of_le hk (List.commonPrefixLength_le_length_left u v))
    (hv : k < v.length := lt_of_lt_of_le hk (List.commonPrefixLength_le_length_right u v)) :
    u[k] = v[k] := by
  have h1 : (u.take (u.commonPrefixLength v))[k]? = some u[k] := by
    rw [List.getElem?_take_of_lt hk, List.getElem?_eq_getElem hu]
  have h2 : (v.take (u.commonPrefixLength v))[k]? = some v[k] := by
    rw [List.getElem?_take_of_lt hk, List.getElem?_eq_getElem hv]
  exact Option.some.inj (by rw [← h1, ← h2, List.take_commonPrefixLength_eq u v])

private theorem getElem_ne_of_commonPrefixLength_lt {u v : List α}
    (hu : u.commonPrefixLength v < u.length) (hv : u.commonPrefixLength v < v.length) :
    u[u.commonPrefixLength v] ≠ v[u.commonPrefixLength v] := by
  intro heq; set m := u.commonPrefixLength v
  have htake : u.take (m + 1) = v.take (m + 1) := by
    rw [List.take_add_one, List.take_add_one, List.getElem?_eq_getElem hu,
      List.getElem?_eq_getElem hv]
    simp only [Option.toList_some]
    rw [show u.take m = v.take m from List.take_commonPrefixLength_eq u v, heq]
  have hm1 : m + 1 ≤ u.commonPrefixLength v :=
    List.le_commonPrefixLength_iff.mpr ⟨hu, hv, htake⟩
  omega

end CommonPrefix

section SuffixArray

variable {α : Type u} [LinearOrder α]

private def finToListEquiv (a : Array α) : Fin a.toList.length ≃ Fin a.size where
  toFun i := ⟨i.val, by simp [Array.length_toList]⟩
  invFun i := ⟨i.val, by simp [Array.length_toList]⟩
  left_inv _ := Fin.ext rfl
  right_inv _ := Fin.ext rfl

omit [LinearOrder α] in
private theorem finToListEquiv_val (a : Array α) (i : Fin a.toList.length) :
    (finToListEquiv a i).val = i.val := rfl

omit [LinearOrder α] in
private theorem finToListEquiv_symm_val (a : Array α) (i : Fin a.size) :
    ((finToListEquiv a).symm i).val = i.val := rfl

/-- The canonical sorted suffix array of `a : Array α`, giving a permutation of `Fin a.size`
ordering the nonempty suffixes `a.toList.drop i.val` in strictly increasing lexicographic
order. -/
noncomputable def suffixArray (a : Array α) : Equiv.Perm (Fin a.size) :=
  (finToListEquiv a).symm.trans ((List.sortedSuffixArray a.toList).perm.trans (finToListEquiv a))

/-- The inverse suffix rank permutation assigning to each starting index `p : Fin a.size`
its rank in the sorted suffix array. -/
noncomputable def suffixRank (a : Array α) : Equiv.Perm (Fin a.size) := (suffixArray a).symm

theorem suffixRank_def (a : Array α) : suffixRank a = (suffixArray a).symm := by rw [suffixRank]

@[simp] theorem suffixArray_suffixRank (a : Array α) (p : Fin a.size) :
    suffixArray a (suffixRank a p) = p := (suffixArray a).apply_symm_apply p

@[simp] theorem suffixRank_suffixArray (a : Array α) (r : Fin a.size) :
    suffixRank a (suffixArray a r) = r := (suffixArray a).symm_apply_apply r

/-- The suffix array strictly orders all nonempty suffixes of `a` lexicographically. -/
theorem suffixArray_strictMono (a : Array α) :
    StrictMono (fun r : Fin a.size ↦ a.toList.drop (suffixArray a r).val) := by
  intro r₁ r₂ hr
  have hr' : (finToListEquiv a).symm r₁ < (finToListEquiv a).symm r₂ := hr
  simpa only [suffixArray, Equiv.trans_apply, finToListEquiv_val] using
    (List.sortedSuffixArray a.toList).strictMono hr'

/-- Strict monotonicity of the rank map with respect to lexicographic suffix order. -/
theorem suffixRank_lt_iff (a : Array α) (p q : Fin a.size) :
    suffixRank a p < suffixRank a q ↔ a.toList.drop p.val < a.toList.drop q.val := by
  constructor
  · intro h; simpa using suffixArray_strictMono a h
  · intro h
    rcases lt_trichotomy (suffixRank a p) (suffixRank a q) with hlt | heq | hgt
    · exact hlt
    · have hpq : p = q := by simpa using congrArg (suffixArray a) heq
      subst hpq; exact absurd h (lt_irrefl _)
    · have h' := suffixArray_strictMono a hgt
      simp only [suffixArray_suffixRank] at h'; exact absurd (lt_trans h h') (lt_irrefl _)

/-- Uniqueness of the sorted suffix array: any permutation of `Fin a.size` that strictly
orders the nonempty suffixes of `a` equals `suffixArray a`. -/
theorem suffixArray_unique (a : Array α) (π : Equiv.Perm (Fin a.size))
    (hπ : StrictMono (fun r : Fin a.size ↦ a.toList.drop (π r).val)) :
    π = suffixArray a := by
  apply Equiv.ext; intro r; by_contra hne
  let S : Finset (Fin a.size) := Finset.univ.filter (fun k ↦ π k ≠ suffixArray a k)
  have hS : S.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩⟩
  let m := S.min' hS
  have hm_ne : π m ≠ suffixArray a m := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hm_min : ∀ k < m, π k = suffixArray a k := fun k hk ↦ by
    by_contra hk_ne
    exact not_le_of_gt hk (Finset.min'_le S k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_ne⟩))
  rcases lt_trichotomy (a.toList.drop (π m).val) (a.toList.drop (suffixArray a m).val) with
      hlt | heq | hgt
  · let s := suffixRank a (π m)
    have hs_eq : suffixArray a s = π m := suffixArray_suffixRank a (π m)
    have hs_lt : s < m := (suffixArray_strictMono a).lt_iff_lt.mp (by simpa [hs_eq] using hlt)
    exact absurd (π.injective ((hm_min s hs_lt).trans hs_eq)) (ne_of_lt hs_lt)
  · have hlen := congrArg List.length heq
    rw [List.length_drop, List.length_drop, Array.length_toList] at hlen
    exact hm_ne (Fin.ext (by omega))
  · let s := π.symm (suffixArray a m)
    have hs_eq : π s = suffixArray a m := π.apply_symm_apply (suffixArray a m)
    have hs_lt : s < m := hπ.lt_iff_lt.mp (by simpa [hs_eq] using hgt)
    exact absurd ((suffixArray a).injective ((hm_min s hs_lt).symm.trans hs_eq)) (ne_of_lt hs_lt)

/-- The longest common prefix length of the suffixes starting at positions `p` and `q`. -/
noncomputable def suffixLCP (a : Array α) (p q : Fin a.size) : ℕ :=
  (a.toList.drop p.val).commonPrefixLength (a.toList.drop q.val)

@[simp] theorem suffixLCP_self (a : Array α) (p : Fin a.size) :
    suffixLCP a p p = a.size - p.val := by
  simp [suffixLCP, List.commonPrefixLength_self, Array.length_toList]

/-- Symmetry of `suffixLCP`. -/
theorem suffixLCP_comm (a : Array α) (p q : Fin a.size) :
    suffixLCP a p q = suffixLCP a q p := List.commonPrefixLength_comm _ _

/-- Bound on `suffixLCP` by the left suffix length. -/
theorem suffixLCP_le_left (a : Array α) (p q : Fin a.size) :
    suffixLCP a p q ≤ a.size - p.val := by
  simpa [suffixLCP, Array.length_toList] using
    List.commonPrefixLength_le_length_left (a.toList.drop p.val) (a.toList.drop q.val)

/-- Bound on `suffixLCP` by the right suffix length. -/
theorem suffixLCP_le_right (a : Array α) (p q : Fin a.size) :
    suffixLCP a p q ≤ a.size - q.val := by
  simpa [suffixLCP, Array.length_toList] using
    List.commonPrefixLength_le_length_right (a.toList.drop p.val) (a.toList.drop q.val)

/-- Characterization of `n ≤ suffixLCP a p q`. -/
theorem le_suffixLCP_iff (a : Array α) (p q : Fin a.size) (n : ℕ) :
    n ≤ suffixLCP a p q ↔ n ≤ a.size - p.val ∧ n ≤ a.size - q.val ∧
      (a.toList.drop p.val).take n = (a.toList.drop q.val).take n := by
  simp [suffixLCP, List.le_commonPrefixLength_iff, Array.length_toList]

private theorem suffixLCP_eq_sorted_lcpAt (a : Array α) (r₁ r₂ : Fin a.size) :
    suffixLCP a (suffixArray a r₁) (suffixArray a r₂) =
      (List.sortedSuffixArray a.toList).lcpAt
        ((finToListEquiv a).symm r₁) ((finToListEquiv a).symm r₂) := by
  rw [suffixLCP, (List.sortedSuffixArray a.toList).lcpAt_def]
  rfl

/-- Left LCP monotonicity along sorted suffix ranks. -/
theorem suffixLCP_array_le_left (a : Array α) {r₁ r₂ r₃ : Fin a.size}
    (h₁₂ : r₁ ≤ r₂) (h₂₃ : r₂ ≤ r₃) :
    suffixLCP a (suffixArray a r₁) (suffixArray a r₃) ≤
      suffixLCP a (suffixArray a r₁) (suffixArray a r₂) := by
  rw [suffixLCP_eq_sorted_lcpAt, suffixLCP_eq_sorted_lcpAt]
  exact (List.sortedSuffixArray a.toList).lcpAt_le_left_of_le_of_le h₁₂ h₂₃

/-- Right LCP monotonicity along sorted suffix ranks. -/
theorem suffixLCP_array_le_right (a : Array α) {r₁ r₂ r₃ : Fin a.size}
    (h₁₂ : r₁ ≤ r₂) (h₂₃ : r₂ ≤ r₃) :
    suffixLCP a (suffixArray a r₁) (suffixArray a r₃) ≤
      suffixLCP a (suffixArray a r₂) (suffixArray a r₃) := by
  rw [suffixLCP_eq_sorted_lcpAt, suffixLCP_eq_sorted_lcpAt]
  exact (List.sortedSuffixArray a.toList).lcpAt_le_right_of_le_of_le h₁₂ h₂₃

/-- Triple range-minimum property for sorted suffix ranks `r₁ ≤ r₂ ≤ r₃`. -/
theorem suffixLCP_array_eq_min (a : Array α) {r₁ r₂ r₃ : Fin a.size}
    (h₁₂ : r₁ ≤ r₂) (h₂₃ : r₂ ≤ r₃) :
    suffixLCP a (suffixArray a r₁) (suffixArray a r₃) =
      min (suffixLCP a (suffixArray a r₁) (suffixArray a r₂))
        (suffixLCP a (suffixArray a r₂) (suffixArray a r₃)) := by
  rw [suffixLCP_eq_sorted_lcpAt, suffixLCP_eq_sorted_lcpAt, suffixLCP_eq_sorted_lcpAt]
  exact (List.sortedSuffixArray a.toList).lcpAt_eq_min_of_le_of_le h₁₂ h₂₃

/-- The adjacent LCP array `lcpArray a k`: `0` at `k = 0`, and the common prefix length of the
suffixes at sorted ranks `k - 1` and `k` for `k > 0`. -/
noncomputable def lcpArray (a : Array α) (k : Fin a.size) : ℕ :=
  if h : 0 < k.val then
    suffixLCP a (suffixArray a ⟨k.val - 1, by omega⟩) (suffixArray a k)
  else 0

@[simp] theorem lcpArray_zero (a : Array α) (k : Fin a.size) (hk : k.val = 0) :
    lcpArray a k = 0 := by simp [lcpArray, hk]

/-- Value of `lcpArray` at any positive sorted rank. -/
theorem lcpArray_of_pos (a : Array α) (k : Fin a.size) (hk : 0 < k.val) :
    lcpArray a k = suffixLCP a (suffixArray a ⟨k.val - 1, by omega⟩) (suffixArray a k) := by
  simp [lcpArray, hk]

/-- Every entry `lcpArray a k` is bounded by the length of the suffix at rank `k`. -/
theorem lcpArray_le_suffix_length (a : Array α) (k : Fin a.size) :
    lcpArray a k ≤ a.size - (suffixArray a k).val := by
  by_cases hk : 0 < k.val
  · rw [lcpArray_of_pos a k hk]; exact suffixLCP_le_right a _ _
  · simp [lcpArray, hk]

private theorem suffixLCP_eq_inf'_aux (a : Array α) :
    ∀ (d : ℕ) (i j : Fin a.size) (hij : i < j), j.val - i.val = d + 1 →
      suffixLCP a (suffixArray a i) (suffixArray a j) =
        (Finset.univ.filter (fun k : Fin a.size ↦ i < k ∧ k ≤ j)).inf'
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij, le_rfl⟩⟩ (lcpArray a) := by
  intro d
  induction d with
  | zero =>
    intro i j hij hd
    let S := Finset.univ.filter (fun k : Fin a.size ↦ i < k ∧ k ≤ j)
    have hne : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij, le_rfl⟩⟩
    have hi_lt : i.val < j.val := hij
    have hlcpj : lcpArray a j = suffixLCP a (suffixArray a i) (suffixArray a j) := by
      rw [lcpArray_of_pos a j (by omega), show (⟨j.val - 1, by omega⟩ : Fin a.size) = i from
        Fin.ext (by dsimp only; omega)]
    apply le_antisymm
    · refine Finset.le_inf' hne (lcpArray a) fun k hk ↦ ?_
      obtain ⟨_, hik, hkj⟩ := Finset.mem_filter.mp hk
      have _hik' : i.val < k.val := hik; have _hkj' : k.val ≤ j.val := hkj
      obtain rfl : k = j := Fin.ext (by omega); exact hlcpj.ge
    · rw [← hlcpj]
      exact Finset.inf'_le (lcpArray a) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij, le_rfl⟩)
  | succ d ih =>
    intro i j hij _
    let S := Finset.univ.filter (fun k : Fin a.size ↦ i < k ∧ k ≤ j)
    have hne : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij, le_rfl⟩⟩
    let m : Fin a.size := ⟨j.val - 1, by omega⟩
    have him : i < m := by simp only [Fin.lt_def, m]; omega
    have hmj : m < j := by simp only [Fin.lt_def, m]; omega
    have hlcpj : lcpArray a j = suffixLCP a (suffixArray a m) (suffixArray a j) :=
      lcpArray_of_pos a j (by omega)
    let Sm := Finset.univ.filter (fun k : Fin a.size ↦ i < k ∧ k ≤ m)
    have hnem : Sm.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, him, le_rfl⟩⟩
    have ihm := ih i m him (by simp only [m]; omega)
    have hsub : Sm ⊆ S := fun k hk ↦ by
      obtain ⟨hk₁, hk₂, hk₃⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨hk₁, hk₂, le_trans hk₃ hmj.le⟩
    rw [suffixLCP_array_eq_min a him.le hmj.le]
    apply le_antisymm
    · refine Finset.le_inf' hne (lcpArray a) fun k hk ↦ ?_
      obtain ⟨_, hik, hkj⟩ := Finset.mem_filter.mp hk
      rcases lt_or_eq_of_le hkj with hkj_lt | rfl
      · have hkm : k ≤ m := by simp only [Fin.le_def, m]; exact Nat.le_sub_one_of_lt hkj_lt
        have hle := Finset.inf'_le (lcpArray a)
          (show k ∈ Sm from Finset.mem_filter.mpr ⟨Finset.mem_univ k, hik, hkm⟩)
        rw [← ihm] at hle; exact le_trans (min_le_left _ _) hle
      · rw [← hlcpj]; exact min_le_right _ _
    · apply le_min
      · rw [ihm]
        exact Finset.le_inf' hnem (lcpArray a) fun k hk ↦ Finset.inf'_le (lcpArray a) (hsub hk)
      · rw [← hlcpj]
        exact Finset.inf'_le (lcpArray a) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij, le_rfl⟩)

/-- **Interval-Minimum Identity for Suffix LCP**: For any sorted ranks `i < j`, the longest
common prefix of the suffixes at ranks `i` and `j` equals the minimum of `lcpArray a k` over
all `k` with `i < k ≤ j`. -/
theorem suffixLCP_eq_inf'_lcpArray (a : Array α) {i j : Fin a.size} (hij : i < j) :
    suffixLCP a (suffixArray a i) (suffixArray a j) =
      (Finset.univ.filter (fun k : Fin a.size ↦ i < k ∧ k ≤ j)).inf'
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij, le_rfl⟩⟩ (lcpArray a) := by
  have _hi_lt : i.val < j.val := hij
  exact suffixLCP_eq_inf'_aux a (j.val - i.val - 1) i j hij (by omega)

end SuffixArray

section Kasai

variable {α : Type u} [LinearOrder α]

/-- The Kasai LCP height stored for text starting position `p : Fin a.size`. -/
noncomputable def kasaiHeight (a : Array α) (p : Fin a.size) : ℕ := lcpArray a (suffixRank a p)

/-- Definitional unfolding of `kasaiHeight`. -/
theorem kasaiHeight_def (a : Array α) (p : Fin a.size) :
    kasaiHeight a p = lcpArray a (suffixRank a p) := by rw [kasaiHeight]

/-- The starting LCP lower bound used by Kasai's algorithm at text position `p`. -/
noncomputable def kasaiStartHeight (a : Array α) (p : Fin a.size) : ℕ :=
  if h : 0 < p.val then kasaiHeight a ⟨p.val - 1, by omega⟩ - 1 else 0

/-- Definitional unfolding of `kasaiStartHeight`. -/
theorem kasaiStartHeight_def (a : Array α) (p : Fin a.size) :
    kasaiStartHeight a p =
      if h : 0 < p.val then kasaiHeight a ⟨p.val - 1, by omega⟩ - 1 else 0 := by
  rw [kasaiStartHeight]

/-- Every `kasaiHeight a p` is bounded by `a.size - p.val`. -/
theorem kasaiHeight_le_suffix_length (a : Array α) (p : Fin a.size) :
    kasaiHeight a p ≤ a.size - p.val := by
  simpa [kasaiHeight] using lcpArray_le_suffix_length a (suffixRank a p)

private theorem list_lt_of_cons_lt_cons {x : α} {u v : List α} (h : x :: u < x :: v) : u < v := by
  cases (List.lt_iff_lex_lt (x :: u) (x :: v)).mp h with
  | rel hlt => exact absurd rfl (ne_of_lt hlt)
  | cons h' => exact (List.lt_iff_lex_lt u v).mpr h'

/-- **Kasai's Height Decrement Invariant**: For every position `p` with `p + 1 < a.size`,
`kasaiHeight a p - 1 ≤ kasaiHeight a (p + 1)`. -/
theorem kasaiHeight_succ_lower_bound (a : Array α) (p : Fin a.size) (hp : p.val + 1 < a.size) :
    kasaiHeight a p - 1 ≤ kasaiHeight a ⟨p.val + 1, hp⟩ := by
  by_cases hk : kasaiHeight a p ≤ 1
  · omega
  · have _hk2 : 2 ≤ kasaiHeight a p := by omega
    let r := suffixRank a p
    have hr_pos : 0 < r.val := by
      by_contra hr0
      have hzero : kasaiHeight a p = 0 := by
        simpa [kasaiHeight, r] using lcpArray_zero a r (by omega)
      omega
    let r' : Fin a.size := ⟨r.val - 1, by omega⟩
    let q := suffixArray a r'
    have hlcp_qp : kasaiHeight a p = suffixLCP a q p := by
      rw [kasaiHeight, lcpArray_of_pos a r hr_pos]; simp [r, q, r']
    have hq_len : 2 ≤ a.size - q.val := by have hle := suffixLCP_le_left a q p; omega
    let p₁ : Fin a.size := ⟨p.val + 1, hp⟩
    let q₁ : Fin a.size := ⟨q.val + 1, by omega⟩
    have hq_lt_size : q.val < a.toList.length := by simp [Array.length_toList]
    have hp_lt_size : p.val < a.toList.length := by simp [Array.length_toList]
    have hdrop_q : a.toList.drop q.val = a.toList[q.val] :: a.toList.drop q₁.val :=
      List.drop_eq_getElem_cons hq_lt_size
    have hdrop_p : a.toList.drop p.val = a.toList[p.val] :: a.toList.drop p₁.val :=
      List.drop_eq_getElem_cons hp_lt_size
    have hchar_eq : a.toList[q.val] = a.toList[p.val] := by
      have h1 : 0 < (a.toList.drop q.val).commonPrefixLength (a.toList.drop p.val) := by
        change 0 < suffixLCP a q p; rw [← hlcp_qp]; omega
      simpa [List.getElem_drop] using getElem_eq_of_lt_commonPrefixLength h1
    have hlex_qp : a.toList.drop q.val < a.toList.drop p.val := by
      simpa [q, r] using suffixArray_strictMono a (show r' < r by simp only [Fin.lt_def, r']; omega)
    have hrank_lt : suffixRank a q₁ < suffixRank a p₁ := by
      refine (suffixRank_lt_iff a q₁ p₁).mpr ?_
      rw [hdrop_q, hdrop_p, hchar_eq] at hlex_qp; exact list_lt_of_cons_lt_cons hlex_qp
    let r₁ := suffixRank a p₁
    have hr1_pos : 0 < r₁.val := by have : (suffixRank a q₁).val < r₁.val := hrank_lt; omega
    let r₁' : Fin a.size := ⟨r₁.val - 1, by omega⟩
    have hle_rank : suffixRank a q₁ ≤ r₁' := by
      simp only [Fin.le_def, r₁']; have : (suffixRank a q₁).val < r₁.val := hrank_lt; omega
    have hlcp_step : suffixLCP a q₁ p₁ ≤ kasaiHeight a p₁ := by
      have hleft := suffixLCP_array_le_right a hle_rank (show r₁' ≤ r₁ by simp [Fin.le_def, r₁'])
      simpa [kasaiHeight, r₁, lcpArray_of_pos a r₁ hr1_pos] using hleft
    have hlcp_dec : suffixLCP a q₁ p₁ = suffixLCP a q p - 1 := by
      simp only [suffixLCP, hdrop_q, hdrop_p, hchar_eq, List.commonPrefixLength_cons_cons,
        ↓reduceIte, Nat.add_sub_cancel]
    calc kasaiHeight a p - 1 = suffixLCP a q p - 1 := by rw [hlcp_qp]
      _ = suffixLCP a q₁ p₁ := hlcp_dec.symm
      _ ≤ kasaiHeight a p₁ := hlcp_step

/-- At every position `p`, Kasai's starting lower bound does not exceed `kasaiHeight a p`. -/
theorem kasaiStartHeight_le_kasaiHeight (a : Array α) (p : Fin a.size) :
    kasaiStartHeight a p ≤ kasaiHeight a p := by
  by_cases hp : 0 < p.val
  · simp only [kasaiStartHeight, hp, ↓reduceDIte]
    have hp1 : (⟨p.val - 1, by omega⟩ : Fin a.size).val + 1 < a.size := by simp; omega
    simpa [show (⟨(⟨p.val - 1, by omega⟩ : Fin a.size).val + 1, hp1⟩ : Fin a.size) = p from
      Fin.ext (by simp; omega)] using kasaiHeight_succ_lower_bound a ⟨p.val - 1, by omega⟩ hp1
  · simp [kasaiStartHeight, hp]

/-- Number of matching character extensions performed by Kasai's algorithm at text index `p`. -/
noncomputable def kasaiStepAdvances (a : Array α) (p : Fin a.size) : ℕ :=
  kasaiHeight a p - kasaiStartHeight a p

/-- Definitional unfolding of `kasaiStepAdvances`. -/
theorem kasaiStepAdvances_def (a : Array α) (p : Fin a.size) :
    kasaiStepAdvances a p = kasaiHeight a p - kasaiStartHeight a p := by rw [kasaiStepAdvances]

/-- Total character advances across all positions in Kasai's algorithm. -/
noncomputable def kasaiTotalAdvances (a : Array α) : ℕ :=
  ∑ p : Fin a.size, kasaiStepAdvances a p

/-- Definitional unfolding of `kasaiTotalAdvances`. -/
theorem kasaiTotalAdvances_def (a : Array α) :
    kasaiTotalAdvances a = ∑ p : Fin a.size, kasaiStepAdvances a p := by rw [kasaiTotalAdvances]

/-- Exact character comparisons (matching advances plus at most one mismatch check before
stopping) performed by Kasai's algorithm at text index `p`. -/
noncomputable def kasaiStepComparisons (a : Array α) (p : Fin a.size) : ℕ :=
  if h : 0 < (suffixRank a p).val then
    kasaiStepAdvances a p +
      if p.val + kasaiHeight a p < a.size ∧
          (suffixArray a ⟨(suffixRank a p).val - 1, by omega⟩).val + kasaiHeight a p < a.size
      then 1 else 0
  else 0

/-- Total character comparisons performed by Kasai's algorithm across the array `a`. -/
noncomputable def kasaiTotalComparisons (a : Array α) : ℕ :=
  ∑ p : Fin a.size, kasaiStepComparisons a p

/-- Definitional unfolding of `kasaiTotalComparisons`. -/
theorem kasaiTotalComparisons_def (a : Array α) :
    kasaiTotalComparisons a = ∑ p : Fin a.size, kasaiStepComparisons a p := by
  rw [kasaiTotalComparisons]

/-- Semantic soundness of Kasai's match loop for every position `p` with positive rank. -/
theorem kasai_loop_spec (a : Array α) (p : Fin a.size) (hr : 0 < (suffixRank a p).val) :
    let q := suffixArray a ⟨(suffixRank a p).val - 1, by omega⟩
    (∀ t < kasaiHeight a p,
      ∃ (hp : p.val + t < a.size) (hq : q.val + t < a.size), a[p.val + t] = a[q.val + t]) ∧
    (∀ (hp : p.val + kasaiHeight a p < a.size) (hq : q.val + kasaiHeight a p < a.size),
      a[p.val + kasaiHeight a p] ≠ a[q.val + kasaiHeight a p]) := by
  intro q
  have hdef : kasaiHeight a p = suffixLCP a q p := by
    rw [kasaiHeight, lcpArray_of_pos a (suffixRank a p) hr]; simp [q]
  constructor
  · intro t ht
    rw [hdef, suffixLCP] at ht
    have hlt_q := lt_of_lt_of_le ht (List.commonPrefixLength_le_length_left _ _)
    have hlt_p := lt_of_lt_of_le ht (List.commonPrefixLength_le_length_right _ _)
    refine ⟨by rw [List.length_drop, Array.length_toList] at hlt_p; omega,
      by rw [List.length_drop, Array.length_toList] at hlt_q; omega, ?_⟩
    have hget := getElem_eq_of_lt_commonPrefixLength ht hlt_q hlt_p
    simp only [List.getElem_drop, Array.getElem_toList] at hget; exact hget.symm
  · intro hp_lt hq_lt
    have hlt_q : (a.toList.drop q.val).commonPrefixLength (a.toList.drop p.val) <
        (a.toList.drop q.val).length := by
      change suffixLCP a q p < _; rw [← hdef, List.length_drop, Array.length_toList]; omega
    have hlt_p : (a.toList.drop q.val).commonPrefixLength (a.toList.drop p.val) <
        (a.toList.drop p.val).length := by
      change suffixLCP a q p < _; rw [← hdef, List.length_drop, Array.length_toList]; omega
    have hne := getElem_ne_of_commonPrefixLength_lt hlt_q hlt_p
    change (a.toList.drop q.val)[suffixLCP a q p] ≠ (a.toList.drop p.val)[suffixLCP a q p] at hne
    simp only [← hdef, List.getElem_drop, Array.getElem_toList] at hne
    exact hne.symm

theorem kasaiStepComparisons_le_advances_add_one (a : Array α) (p : Fin a.size) :
    kasaiStepComparisons a p ≤ kasaiStepAdvances a p + 1 := by
  by_cases hr : 0 < (suffixRank a p).val
  · simp only [kasaiStepComparisons, hr, ↓reduceDIte]; split_ifs <;> omega
  · simp [kasaiStepComparisons, hr]

private noncomputable def kasaiAdvAt (a : Array α) (i : ℕ) : ℕ :=
  if hi : i < a.size then kasaiStepAdvances a ⟨i, hi⟩ else 0

private noncomputable def kasaiHeightAt (a : Array α) (i : ℕ) : ℕ :=
  if hi : i < a.size then kasaiHeight a ⟨i, hi⟩ else 0

private theorem kasaiAdv_partial_sum_le (a : Array α) :
    ∀ m : ℕ, 0 < m → m ≤ a.size →
      ∑ i ∈ Finset.range m, kasaiAdvAt a i ≤ kasaiHeightAt a (m - 1) + (m - 1) := by
  intro m
  induction m with
  | zero => intro h0; omega
  | succ m ih =>
    intro _ hm
    cases m with
    | zero =>
      simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_self]
      have h0 : 0 < a.size := by omega
      simp [kasaiAdvAt, kasaiHeightAt, h0, kasaiStepAdvances, kasaiStartHeight]
    | succ m =>
      have ihm := ih (by omega) (by omega)
      rw [Finset.sum_range_succ]
      have hm_lt : m < a.size := by omega
      have hm1_lt : m + 1 < a.size := by omega
      have hdec := kasaiHeight_succ_lower_bound a ⟨m, hm_lt⟩ hm1_lt; dsimp only at hdec
      have hadv : kasaiAdvAt a (m + 1) =
          kasaiHeight a ⟨m + 1, hm1_lt⟩ - (kasaiHeight a ⟨m, hm_lt⟩ - 1) := by
        simp [kasaiAdvAt, hm1_lt, kasaiStepAdvances, kasaiStartHeight]
      have hcur : kasaiHeightAt a m = kasaiHeight a ⟨m, hm_lt⟩ := by simp [kasaiHeightAt, hm_lt]
      have hnext : kasaiHeightAt a (m + 1) = kasaiHeight a ⟨m + 1, hm1_lt⟩ := by
        simp [kasaiHeightAt, hm1_lt]
      simp only [Nat.add_sub_cancel] at ihm ⊢
      rw [hcur] at ihm; rw [hadv, hnext]; omega

/-- Sharp bound on total matching advances in Kasai's algorithm: `≤ a.size`. -/
theorem kasaiTotalAdvances_le_size (a : Array α) : kasaiTotalAdvances a ≤ a.size := by
  rcases Nat.eq_zero_or_pos a.size with h0 | hpos
  · simp [kasaiTotalAdvances, h0]
  · have hbound := kasaiAdv_partial_sum_le a a.size hpos le_rfl
    have hlast : kasaiHeightAt a (a.size - 1) ≤ 1 := by
      have hlt : a.size - 1 < a.size := by omega
      simp only [kasaiHeightAt, hlt, ↓reduceDIte]
      have hlen := kasaiHeight_le_suffix_length a ⟨a.size - 1, hlt⟩; simp only at hlen; omega
    have hsum : kasaiTotalAdvances a = ∑ i ∈ Finset.range a.size, kasaiAdvAt a i := by
      rw [kasaiTotalAdvances, Finset.sum_fin_eq_sum_range]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [kasaiAdvAt, Finset.mem_range.mp hi]
    rw [hsum]; omega

/-- Sharp bound on total character comparisons in Kasai's algorithm: `≤ 2 * a.size`. -/
theorem kasaiTotalComparisons_le_two_mul_size (a : Array α) :
    kasaiTotalComparisons a ≤ 2 * a.size := by
  have h1 : kasaiTotalComparisons a ≤ ∑ p : Fin a.size, (kasaiStepAdvances a p + 1) := by
    rw [kasaiTotalComparisons]
    exact Finset.sum_le_sum fun p _ ↦ kasaiStepComparisons_le_advances_add_one a p
  have h2 : ∑ p : Fin a.size, (kasaiStepAdvances a p + 1) = kasaiTotalAdvances a + a.size := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one, kasaiTotalAdvances]
  have h3 := kasaiTotalAdvances_le_size a; omega

/-- **Kasai's LCP Lower Bound and Linear-Time Complexity**:
(1) Adjacent suffix heights satisfy `kasaiHeight a p - 1 ≤ kasaiHeight a (p + 1)` whenever
`p + 1 < a.size`, and
(2) Total advances are at most `2 * a.size` and total comparisons at most `3 * a.size`. -/
theorem kasaiLCP_adjacentLowerBound_linearTime (a : Array α) :
    (∀ (p : Fin a.size) (hp : p.val + 1 < a.size),
      kasaiHeight a p - 1 ≤ kasaiHeight a ⟨p.val + 1, hp⟩) ∧
    (∑ p : Fin a.size, kasaiStepAdvances a p ≤ 2 * a.size) ∧
    kasaiTotalComparisons a ≤ 3 * a.size := by
  refine ⟨fun p hp ↦ kasaiHeight_succ_lower_bound a p hp, ?_, ?_⟩
  · have h := kasaiTotalAdvances_le_size a; rw [kasaiTotalAdvances] at h; omega
  · have h := kasaiTotalComparisons_le_two_mul_size a; omega

end Kasai

section DistinctSubstrings

variable {α : Type u} [LinearOrder α]

/-- The finite set of all nonempty contiguous substrings `(a.toList.drop i).take ℓ`
with `i < a.size` and `1 ≤ ℓ ≤ a.size - i`. -/
noncomputable def distinctSubstrings (a : Array α) : Finset (List α) :=
  (Finset.univ : Finset (Fin a.size)).biUnion fun i ↦
    (Finset.range (a.size - i.val)).image fun k ↦ (a.toList.drop i.val).take (k + 1)

/-- Membership characterization for `distinctSubstrings a`. -/
theorem mem_distinctSubstrings_iff (a : Array α) (s : List α) :
    s ∈ distinctSubstrings a ↔
      ∃ (i : Fin a.size) (ℓ : ℕ), 1 ≤ ℓ ∧ ℓ ≤ a.size - i.val ∧
        s = (a.toList.drop i.val).take ℓ := by
  simp only [distinctSubstrings, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, k, hk, rfl⟩; exact ⟨i, k + 1, by omega, by omega, rfl⟩
  · rintro ⟨i, ℓ, h1, hle, rfl⟩; exact ⟨i, ℓ - 1, by omega, by simp [show ℓ - 1 + 1 = ℓ by omega]⟩

/-- Every substring in `distinctSubstrings a` is nonempty. -/
theorem nonempty_of_mem_distinctSubstrings {a : Array α} {s : List α}
    (hs : s ∈ distinctSubstrings a) : s ≠ [] := by
  obtain ⟨i, ℓ, h1, hle, rfl⟩ := (mem_distinctSubstrings_iff a s).mp hs
  intro hnil; have hlen := congrArg List.length hnil; simp [Array.length_toList] at hlen; omega

private noncomputable def newSubstringsAt (a : Array α) (r : Fin a.size) : Finset (List α) :=
  (Finset.Ioc (lcpArray a r) (a.size - (suffixArray a r).val)).image fun ℓ ↦
    (a.toList.drop (suffixArray a r).val).take ℓ

private theorem mem_newSubstringsAt_iff (a : Array α) (r : Fin a.size) (s : List α) :
    s ∈ newSubstringsAt a r ↔
      ∃ ℓ : ℕ, lcpArray a r < ℓ ∧ ℓ ≤ a.size - (suffixArray a r).val ∧
        s = (a.toList.drop (suffixArray a r).val).take ℓ := by
  simp only [newSubstringsAt, Finset.mem_image, Finset.mem_Ioc, and_assoc, eq_comm]

private theorem newSubstringsAt_card (a : Array α) (r : Fin a.size) :
    (newSubstringsAt a r).card = (a.size - (suffixArray a r).val) - lcpArray a r := by
  rw [newSubstringsAt, Finset.card_image_of_injOn]
  · simp [Nat.card_Ioc]
  · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq
    have h₁ := (Finset.mem_Ioc.mp hℓ₁).2; have h₂ := (Finset.mem_Ioc.mp hℓ₂).2
    have hlen := congrArg List.length heq
    rw [List.length_take, List.length_take, List.length_drop, Array.length_toList] at hlen; omega

private theorem newSubstringsAt_disjoint_of_lt (a : Array α) {r₁ r₂ : Fin a.size}
    (h12 : r₁ < r₂) : Disjoint (newSubstringsAt a r₁) (newSubstringsAt a r₂) := by
  rw [Finset.disjoint_left]; intro s hs₁ hs₂
  obtain ⟨ℓ₁, _, hlen₁, hs_eq₁⟩ := (mem_newSubstringsAt_iff a r₁ s).mp hs₁
  obtain ⟨ℓ₂, hl₂, hlen₂, hs_eq₂⟩ := (mem_newSubstringsAt_iff a r₂ s).mp hs₂
  have hlen_eq : ℓ₁ = ℓ₂ := by
    have hlen := congrArg List.length (hs_eq₁.symm.trans hs_eq₂)
    rw [List.length_take, List.length_take, List.length_drop, List.length_drop,
      Array.length_toList] at hlen; omega
  subst hlen_eq
  have hr₂_pos : 0 < r₂.val := by have : r₁.val < r₂.val := h12; omega
  let r₂' : Fin a.size := ⟨r₂.val - 1, by omega⟩
  have hr1_le : r₁ ≤ r₂' := by simp only [Fin.le_def, r₂']; have : r₁.val < r₂.val := h12; omega
  have hr2'_le : r₂' ≤ r₂ := by simp only [Fin.le_def, r₂']; omega
  have hlcp_le1 : ℓ₁ ≤ suffixLCP a (suffixArray a r₁) (suffixArray a r₂) :=
    (le_suffixLCP_iff a (suffixArray a r₁) (suffixArray a r₂) ℓ₁).mpr
      ⟨hlen₁, hlen₂, hs_eq₁.symm.trans hs_eq₂⟩
  have hlcp_le2 : suffixLCP a (suffixArray a r₁) (suffixArray a r₂) ≤ lcpArray a r₂ := by
    rw [lcpArray_of_pos a r₂ hr₂_pos]; exact suffixLCP_array_le_right a hr1_le hr2'_le
  omega

private theorem newSubstringsAt_pairwiseDisjoint (a : Array α) :
    (Set.univ : Set (Fin a.size)).PairwiseDisjoint (newSubstringsAt a) := by
  intro r₁ _ r₂ _ hne
  rcases lt_trichotomy r₁ r₂ with h12 | rfl | h21
  · exact newSubstringsAt_disjoint_of_lt a h12
  · exact absurd rfl hne
  · exact (newSubstringsAt_disjoint_of_lt a h21).symm

private theorem biUnion_newSubstringsAt_eq (a : Array α) :
    (Finset.univ : Finset (Fin a.size)).biUnion (newSubstringsAt a) = distinctSubstrings a := by
  ext s; rw [Finset.mem_biUnion, mem_distinctSubstrings_iff]
  constructor
  · rintro ⟨r, -, hs⟩
    obtain ⟨ℓ, _, hlen, rfl⟩ := (mem_newSubstringsAt_iff a r s).mp hs
    exact ⟨suffixArray a r, ℓ, by omega, hlen, rfl⟩
  · rintro ⟨i, ℓ, h1, hlen, rfl⟩
    let R : Finset (Fin a.size) := Finset.univ.filter fun r ↦
      ℓ ≤ a.size - (suffixArray a r).val ∧
      (a.toList.drop (suffixArray a r).val).take ℓ = (a.toList.drop i.val).take ℓ
    have hR : R.Nonempty :=
      ⟨suffixRank a i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hlen]⟩⟩
    let r₀ := R.min' hR
    obtain ⟨_, hr₀_len, hr₀_eq⟩ := Finset.mem_filter.mp (R.min'_mem hR)
    refine ⟨r₀, Finset.mem_univ r₀, (mem_newSubstringsAt_iff a r₀ _).mpr ⟨ℓ, ?_, hr₀_len,
      hr₀_eq.symm⟩⟩
    by_cases hr₀_pos : 0 < r₀.val
    · by_contra hle
      have hle' : ℓ ≤ lcpArray a r₀ := by omega
      rw [lcpArray_of_pos a r₀ hr₀_pos] at hle'
      let r' : Fin a.size := ⟨r₀.val - 1, by omega⟩
      obtain ⟨hr'_len, -, hr'_eq⟩ :=
        (le_suffixLCP_iff a (suffixArray a r') (suffixArray a r₀) ℓ).mp hle'
      have hr₀_le := R.min'_le r'
        (Finset.mem_filter.mpr ⟨Finset.mem_univ r', hr'_len, hr'_eq.trans hr₀_eq⟩)
      have : r₀.val ≤ r₀.val - 1 := hr₀_le; omega
    · rw [lcpArray_zero a r₀ (by omega)]; omega

private theorem two_mul_sum_fin_sub_self (n : ℕ) :
    2 * ∑ i : Fin n, (n - i.val) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have h1 : (n + 1 - (0 : Fin (n + 1)).val) = n + 1 := by simp
    have h2 : ∑ i : Fin n, (n + 1 - i.succ.val) = ∑ i : Fin n, (n - i.val) :=
      Finset.sum_congr rfl fun i _ ↦ by simp [Fin.val_succ]
    rw [h1, h2, Nat.mul_add, ih]; ring

/-- Additive subtraction-free form of the distinct nonempty substring count identity. -/
theorem distinctSubstrings_card_add_sum_lcpArray (a : Array α) :
    (distinctSubstrings a).card + ∑ k : Fin a.size, lcpArray a k =
      a.size * (a.size + 1) / 2 := by
  rw [← biUnion_newSubstringsAt_eq a, Finset.card_biUnion
    (fun x _ y _ hxy ↦ newSubstringsAt_pairwiseDisjoint a (Set.mem_univ x) (Set.mem_univ y) hxy)]
  have h1 : ∑ r : Fin a.size, (newSubstringsAt a r).card + ∑ r : Fin a.size, lcpArray a r =
      ∑ r : Fin a.size, ((newSubstringsAt a r).card + lcpArray a r) :=
    (Finset.sum_add_distrib).symm
  rw [h1]
  have h2 : ∑ r : Fin a.size, ((newSubstringsAt a r).card + lcpArray a r) =
      ∑ r : Fin a.size, (a.size - (suffixArray a r).val) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [newSubstringsAt_card]; have hle := lcpArray_le_suffix_length a r; omega
  rw [h2, Equiv.sum_comp (suffixArray a) (fun p : Fin a.size ↦ a.size - p.val)]
  have hdiv := two_mul_sum_fin_sub_self a.size; omega

/-- The sum of the LCP array is at most `a.size * (a.size + 1) / 2`. -/
theorem sum_lcpArray_le (a : Array α) :
    ∑ k : Fin a.size, lcpArray a k ≤ a.size * (a.size + 1) / 2 := by
  have h := distinctSubstrings_card_add_sum_lcpArray a; omega

/-- **Exact Distinct Nonempty Substring Count**:
The number of distinct nonempty contiguous substrings of `a` equals
`a.size * (a.size + 1) / 2 - ∑ k : Fin a.size, lcpArray a k`. -/
theorem distinctSubstrings_eq_totalMinusSumLCP (a : Array α) :
    (distinctSubstrings a).card =
      a.size * (a.size + 1) / 2 - ∑ k : Fin a.size, lcpArray a k := by
  have h := distinctSubstrings_card_add_sum_lcpArray a; omega

end DistinctSubstrings

section CartesianTree

/-- A binary tree carrying labels of type `β : Type u`, used for Vuillemin's Cartesian tree. -/
inductive CartesianTree (β : Type u) : Type u
  | leaf : CartesianTree β
  | node (val : β) (left right : CartesianTree β) : CartesianTree β
  deriving DecidableEq

namespace CartesianTree

variable {β : Type u}

/-- Inorder traversal list of a `CartesianTree`. -/
@[simp] def inorder : CartesianTree β → List β
  | .leaf => []
  | .node v l r => l.inorder ++ [v] ++ r.inorder

/-- Number of internal nodes in a `CartesianTree`. -/
@[simp] def size : CartesianTree β → ℕ
  | .leaf => 0
  | .node _ l r => l.size + 1 + r.size

/-- Node membership predicate for a `CartesianTree`. -/
@[simp] def mem (x : β) : CartesianTree β → Prop
  | .leaf => False
  | .node v l r => x = v ∨ l.mem x ∨ r.mem x

instance instDecidableMemCartesianTree [DecidableEq β] (x : β) :
    (t : CartesianTree β) → Decidable (t.mem x)
  | .leaf => isFalse (by simp)
  | .node v l r =>
    let _ : Decidable (l.mem x) := instDecidableMemCartesianTree x l
    let _ : Decidable (r.mem x) := instDecidableMemCartesianTree x r
    inferInstanceAs (Decidable (x = v ∨ l.mem x ∨ r.mem x))

/-- Membership in `t` agrees with membership in `t.inorder`. -/
theorem mem_iff_mem_inorder (t : CartesianTree β) (x : β) :
    t.mem x ↔ x ∈ t.inorder := by
  induction t with
  | leaf => simp
  | node v l r ihl ihr => simp [ihl, ihr, or_left_comm]

/-- Tree size equals the length of its inorder traversal. -/
theorem size_eq_inorder_length (t : CartesianTree β) : t.size = t.inorder.length := by
  induction t with | leaf => simp | node v l r ihl ihr => simp [ihl, ihr]; omega

/-- Lowest common ancestor (LCA) of `x` and `y` in `t`, returning `none` if either node is
absent from `t`. -/
@[simp]
def lca [DecidableEq β] (t : CartesianTree β) (x y : β) : Option β :=
  match t with
  | .leaf => none
  | .node v l r =>
    if l.mem x ∧ l.mem y then l.lca x y
    else if r.mem x ∧ r.mem y then r.lca x y
    else if (x = v ∨ l.mem x ∨ r.mem x) ∧ (y = v ∨ l.mem y ∨ r.mem y) then some v
    else none

/-- Symmetry of `CartesianTree.lca`. -/
theorem lca_comm [DecidableEq β] (t : CartesianTree β) (x y : β) :
    t.lca x y = t.lca y x := by
  induction t with
  | leaf => simp
  | node v l r ihl ihr =>
    simp only [lca]
    by_cases hl : l.mem x ∧ l.mem y
    · simp [hl, ihl]
    · have hl' : ¬ (l.mem y ∧ l.mem x) := fun h ↦ hl ⟨h.2, h.1⟩
      by_cases hr : r.mem x ∧ r.mem y
      · simp [hl, hl', hr, ihr]
      · have hr' : ¬ (r.mem y ∧ r.mem x) := fun h ↦ hr ⟨h.2, h.1⟩
        simp only [hl, hl', hr, hr', ↓reduceIte]
        by_cases hxy : (x = v ∨ l.mem x ∨ r.mem x) ∧ (y = v ∨ l.mem y ∨ r.mem y)
        · simp [hxy]
        · have hyx : ¬ ((y = v ∨ l.mem y ∨ r.mem y) ∧ (x = v ∨ l.mem x ∨ r.mem x)) :=
            fun h ↦ hxy ⟨h.2, h.1⟩
          simp [hxy, hyx]

/-- Self-LCA of any member of `t` equals `some x`. -/
@[simp]
theorem lca_self [DecidableEq β] (t : CartesianTree β) (x : β) (hx : t.mem x) :
    t.lca x x = some x := by
  induction t with
  | leaf => simp at hx
  | node v l r ihl ihr =>
    simp only [lca]
    rcases hx with rfl | hx_l | hx_r
    · by_cases hl : l.mem x
      · simp [hl, ihl hl]
      · by_cases hr : r.mem x <;> simp [hl, hr, ihr]
    · simp [hx_l, ihl hx_l]
    · by_cases hl : l.mem x <;> simp [hl, hx_r, ihl, ihr]

end CartesianTree

variable {α : Type u} [LinearOrder α]

/-- Leftmost-minimum heap property on `CartesianTree (Fin a.size)` with respect to `(a[r], r)`. -/
@[simp]
def IsMinHeap (a : Array α) : CartesianTree (Fin a.size) → Prop
  | .leaf => True
  | .node r l rt =>
    (∀ u : Fin a.size, l.mem u → a[r] < a[u] ∨ (a[r] = a[u] ∧ r < u)) ∧
    (∀ v : Fin a.size, rt.mem v → a[r] < a[v] ∨ (a[r] = a[v] ∧ r < v)) ∧
    IsMinHeap a l ∧ IsMinHeap a rt

/-- A `CartesianTree (Fin a.size)` is a valid Cartesian min-heap for `a` if its inorder
traversal is `List.finRange a.size` and it satisfies `IsMinHeap a t`. -/
def IsCartesianMinHeap (a : Array α) (t : CartesianTree (Fin a.size)) : Prop :=
  t.inorder = List.finRange a.size ∧ IsMinHeap a t

/-- Definitional unfolding of `IsCartesianMinHeap`. -/
theorem isCartesianMinHeap_def (a : Array α) (t : CartesianTree (Fin a.size)) :
    IsCartesianMinHeap a t ↔ t.inorder = List.finRange a.size ∧ IsMinHeap a t := by
  rw [IsCartesianMinHeap]

/-- Equivalently, strict `<` on left subtrees and `≤` on right subtrees. -/
@[simp]
def IsLeftmostHeap (a : Array α) : CartesianTree (Fin a.size) → Prop
  | .leaf => True
  | .node r l rt =>
    (∀ u : Fin a.size, l.mem u → a[r] < a[u]) ∧
    (∀ v : Fin a.size, rt.mem v → a[r] ≤ a[v]) ∧
    IsLeftmostHeap a l ∧ IsLeftmostHeap a rt

private theorem isMinHeap_iff_isLeftmostHeap_of_pairwise (a : Array α) :
    ∀ (t : CartesianTree (Fin a.size)),
      t.inorder.Pairwise (· < ·) → (IsMinHeap a t ↔ IsLeftmostHeap a t) := by
  intro t
  induction t with
  | leaf => intro _; simp
  | node r l rt ihl ihr =>
    intro hpair
    rw [CartesianTree.inorder, List.pairwise_append] at hpair
    rcases hpair with ⟨hp1, hprt, hcross⟩
    rw [List.pairwise_append] at hp1
    rcases hp1 with ⟨hpl, -, hlr⟩
    have hl_lt : ∀ u : Fin a.size, l.mem u → u < r := fun u hu ↦
      hlr u ((l.mem_iff_mem_inorder u).mp hu) r (by simp)
    have hr_gt : ∀ v : Fin a.size, rt.mem v → r < v := fun v hv ↦
      hcross r (by simp) v ((rt.mem_iff_mem_inorder v).mp hv)
    simp only [IsMinHeap, IsLeftmostHeap, ihl hpl, ihr hprt]
    constructor
    · rintro ⟨hl, hr, hml, hmr⟩
      refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_, hml, hmr⟩
      · rcases hl u hu with hlt | ⟨_, hru⟩
        · exact hlt
        · exact absurd (lt_trans (hl_lt u hu) hru) (lt_irrefl _)
      · rcases hr v hv with hlt | ⟨heq, _⟩
        · exact le_of_lt hlt
        · exact le_of_eq heq
    · rintro ⟨hl, hr, hml, hmr⟩
      refine ⟨fun u hu ↦ Or.inl (hl u hu), fun v hv ↦ ?_, hml, hmr⟩
      rcases lt_or_eq_of_le (hr v hv) with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, hr_gt v hv⟩

private theorem pairwise_finRange (n : ℕ) : (List.finRange n).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij; simpa [Fin.lt_def, List.getElem_finRange] using hij

/-- Equivalence between `IsCartesianMinHeap` and inorder `List.finRange a.size` with strict `<`
on left subtrees and `≤` on right subtrees. -/
theorem isCartesianMinHeap_iff_inorder_and_isLeftmostHeap (a : Array α)
    (t : CartesianTree (Fin a.size)) :
    IsCartesianMinHeap a t ↔ t.inorder = List.finRange a.size ∧ IsLeftmostHeap a t := by
  constructor
  · rintro ⟨hin, hmin⟩
    exact ⟨hin, (isMinHeap_iff_isLeftmostHeap_of_pairwise a t (hin ▸ pairwise_finRange _)).mp hmin⟩
  · rintro ⟨hin, hleft⟩
    exact ⟨hin,
      (isMinHeap_iff_isLeftmostHeap_of_pairwise a t (hin ▸ pairwise_finRange _)).mpr hleft⟩

private def leftmostMinAux (a : Array α) (lo : ℕ) :
    ∀ (len : ℕ), 0 < len → lo + len ≤ a.size → Fin a.size
  | 1, _, h => ⟨lo, by omega⟩
  | k + 2, _, h =>
    let best := leftmostMinAux a lo (k + 1) (by omega) (by omega)
    let cur : Fin a.size := ⟨lo + k + 1, by omega⟩
    let _ : DecidableLT α := LinearOrder.toDecidableLT
    if a[cur.val]'cur.isLt < a[best.val]'best.isLt then cur else best

private theorem leftmostMinAux_mem (a : Array α) (lo : ℕ) :
    ∀ (len : ℕ) (hlen : 0 < len) (hbound : lo + len ≤ a.size),
      lo ≤ (leftmostMinAux a lo len hlen hbound).val ∧
      (leftmostMinAux a lo len hlen hbound).val < lo + len
  | 1, _, hbound => by simp [leftmostMinAux]
  | k + 2, _, hbound => by
    have ih := leftmostMinAux_mem a lo (k + 1) (by omega) (by omega)
    simp only [leftmostMinAux]; split_ifs <;> [simp; skip] <;> omega

private theorem leftmostMinAux_le (a : Array α) (lo : ℕ) :
    ∀ (len : ℕ) (hlen : 0 < len) (hbound : lo + len ≤ a.size)
      (j : Fin a.size), lo ≤ j.val → j.val < lo + len →
        a[leftmostMinAux a lo len hlen hbound] ≤ a[j]
  | 1, _, hbound, j, hj_lo, hj_hi => by
    simp [leftmostMinAux, show j = ⟨lo, by omega⟩ from Fin.ext (show j.val = lo by omega)]
  | k + 2, _, hbound, j, hj_lo, hj_hi => by
    have ih := leftmostMinAux_le a lo (k + 1) (by omega) (by omega)
    simp only [leftmostMinAux]
    set best := leftmostMinAux a lo (k + 1) (by omega) (by omega)
    set cur : Fin a.size := ⟨lo + k + 1, by omega⟩
    split_ifs with hlt
    · rcases lt_or_eq_of_le (show j.val ≤ lo + k + 1 by omega) with hj_lt | hj_eq
      · exact le_trans (le_of_lt hlt) (ih j hj_lo hj_lt)
      · rw [show j = cur from Fin.ext hj_eq]
    · rcases lt_or_eq_of_le (show j.val ≤ lo + k + 1 by omega) with hj_lt | hj_eq
      · exact ih j hj_lo hj_lt
      · rw [show j = cur from Fin.ext hj_eq]; exact le_of_not_gt hlt

private theorem leftmostMinAux_lt_left (a : Array α) (lo : ℕ) :
    ∀ (len : ℕ) (hlen : 0 < len) (hbound : lo + len ≤ a.size)
      (j : Fin a.size), lo ≤ j.val → j < leftmostMinAux a lo len hlen hbound →
        a[leftmostMinAux a lo len hlen hbound] < a[j]
  | 1, _, hbound, j, hj_lo, hj_lt => by
    simp only [leftmostMinAux, Fin.lt_def] at hj_lt; omega
  | k + 2, _, hbound, j, hj_lo, hj_lt => by
    have hle := leftmostMinAux_le a lo (k + 1) (by omega) (by omega)
    have ih := leftmostMinAux_lt_left a lo (k + 1) (by omega) (by omega)
    simp only [leftmostMinAux] at hj_lt ⊢
    set cur : Fin a.size := ⟨lo + k + 1, by omega⟩
    split_ifs with hlt
    · simp only [hlt, ↓reduceIte] at hj_lt
      have hj_lt' : j.val < lo + (k + 1) := by
        change j.val < cur.val at hj_lt; simp [cur] at hj_lt; omega
      exact lt_of_lt_of_le hlt (hle j hj_lo hj_lt')
    · simp only [hlt, ↓reduceIte] at hj_lt; exact ih j hj_lo hj_lt

/-- The leftmost index minimizing `a` over the closed range `[i, j]`. -/
def rangeMinIdx (a : Array α) (i j : Fin a.size) (hij : i ≤ j) : Fin a.size :=
  leftmostMinAux a i.val (j.val - i.val + 1) (by omega) (by omega)

/-- `rangeMinIdx a i j hij` lies in `[i, j]`. -/
theorem rangeMinIdx_mem_interval (a : Array α) (i j : Fin a.size) (hij : i ≤ j) :
    i ≤ rangeMinIdx a i j hij ∧ rangeMinIdx a i j hij ≤ j := by
  have h := leftmostMinAux_mem a i.val (j.val - i.val + 1) (by omega) (by omega)
  simp only [rangeMinIdx]; constructor <;> simp only [Fin.le_def] <;> omega

@[simp] theorem rangeMinIdx_self (a : Array α) (i : Fin a.size) :
    rangeMinIdx a i i le_rfl = i := by
  have h := rangeMinIdx_mem_interval a i i le_rfl; exact le_antisymm h.2 h.1

/-- `a[rangeMinIdx a i j hij]` is a minimum over `[i, j]`. -/
theorem rangeMinIdx_le (a : Array α) (i j : Fin a.size) (hij : i ≤ j)
    (k : Fin a.size) (hik : i ≤ k) (hkj : k ≤ j) :
    a[rangeMinIdx a i j hij] ≤ a[k] := by
  have hik' : i.val ≤ k.val := hik
  have hkj' : k.val < i.val + (j.val - i.val + 1) := by have : k.val ≤ j.val := hkj; omega
  exact leftmostMinAux_le a i.val (j.val - i.val + 1) (by omega) (by omega) k hik' hkj'

/-- Leftmost tie-breaking property of `rangeMinIdx`. -/
theorem rangeMinIdx_lt_left (a : Array α) (i j : Fin a.size) (hij : i ≤ j)
    (k : Fin a.size) (hik : i ≤ k) (hkr : k < rangeMinIdx a i j hij) :
    a[rangeMinIdx a i j hij] < a[k] :=
  leftmostMinAux_lt_left a i.val (j.val - i.val + 1) (by omega) (by omega) k hik hkr

private theorem rangeMinIdx_eq_of_min (a : Array α) (i j : Fin a.size) (hij : i ≤ j)
    (r : Fin a.size) (hir : i ≤ r) (hrj : r ≤ j)
    (hmin : ∀ k : Fin a.size, i ≤ k → k ≤ j → k ≠ r → a[r] < a[k] ∨ (a[r] = a[k] ∧ r < k)) :
    r = rangeMinIdx a i j hij := by
  by_contra hne; set m := rangeMinIdx a i j hij
  have hm := rangeMinIdx_mem_interval a i j hij
  have hm_le := rangeMinIdx_le a i j hij r hir hrj
  rcases hmin m hm.1 hm.2 (Ne.symm hne) with hlt | ⟨heq, hrm⟩
  · exact absurd hlt (not_lt_of_ge hm_le)
  · exact absurd heq (ne_of_gt (rangeMinIdx_lt_left a i j hij r hir hrm))

private def buildRange (a : Array α) : ℕ → ℕ → ℕ → CartesianTree (Fin a.size)
  | 0, _, _ => .leaf
  | fuel + 1, lo, hi =>
    if h : lo < hi then
      if hhi : hi ≤ a.size then
        let r := leftmostMinAux a lo (hi - lo) (by omega) (by omega)
        .node r (buildRange a fuel lo r.val) (buildRange a fuel (r.val + 1) hi)
      else .leaf
    else .leaf

/-- Constructs the canonical leftmost-min Cartesian tree for `a : Array α`. -/
def buildCartesianTree (a : Array α) : CartesianTree (Fin a.size) :=
  buildRange a a.size 0 a.size

private theorem finRange_slice_split (n lo r hi : ℕ) (hlo : lo ≤ r) (hr : r < hi)
    (hhi : hi ≤ n) :
    ((List.finRange n).drop lo).take (r - lo) ++ [⟨r, lt_of_lt_of_le hr hhi⟩] ++
        ((List.finRange n).drop (r + 1)).take (hi - (r + 1)) =
      ((List.finRange n).drop lo).take (hi - lo) := by
  have hrn : r < n := lt_of_lt_of_le hr hhi
  have hsum : r - lo + (hi - r) = hi - lo := by omega
  have hsum2 : hi - r = 1 + (hi - (r + 1)) := by omega
  have hdrop : ((List.finRange n).drop lo).drop (r - lo) = (List.finRange n).drop r := by
    rw [List.drop_drop]; congr 1; omega
  have hcons : (List.finRange n).drop r = ⟨r, hrn⟩ :: (List.finRange n).drop (r + 1) := by
    simpa [List.getElem_finRange] using
      List.drop_eq_getElem_cons (show r < (List.finRange n).length by simp [hrn])
  rw [← hsum, List.take_add, hdrop, hcons, hsum2, List.take_add]
  simp only [List.take_one, List.head?_cons, Option.toList_some, List.drop_succ_cons,
    List.drop_zero, List.append_assoc]

private theorem inorder_buildRange (a : Array α) :
    ∀ (fuel lo hi : ℕ), hi ≤ a.size → hi - lo ≤ fuel →
      (buildRange a fuel lo hi).inorder = ((List.finRange a.size).drop lo).take (hi - lo)
  | 0, lo, hi, _, hfuel => by simp [buildRange, show hi - lo = 0 by omega]
  | fuel + 1, lo, hi, hhi, hfuel => by
    rw [buildRange]; split_ifs with hlt
    · set r := leftmostMinAux a lo (hi - lo) (by omega) (by omega)
      have hr := leftmostMinAux_mem a lo (hi - lo) (by omega) (by omega)
      rw [CartesianTree.inorder, inorder_buildRange a fuel lo r.val (le_of_lt r.isLt) (by omega),
        inorder_buildRange a fuel (r.val + 1) hi hhi (by omega)]
      have hr_hi : r.val < hi := by omega
      simpa [show (⟨r.val, lt_of_lt_of_le hr_hi hhi⟩ : Fin a.size) = r from Fin.ext rfl] using
        finRange_slice_split a.size lo r.val hi hr.1 hr_hi hhi
    · simp [show hi - lo = 0 by omega]

private theorem mem_finRange_slice_iff (n lo hi : ℕ) (x : Fin n) :
    x ∈ ((List.finRange n).drop lo).take (hi - lo) ↔ lo ≤ x.val ∧ x.val < hi := by
  constructor
  · intro hx; obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hx
    rw [List.length_take, List.length_drop, List.length_finRange] at hk_lt
    simp only [List.getElem_take, List.getElem_drop, List.getElem_finRange] at hk_eq
    have hx_val : lo + k = x.val := congrArg Fin.val hk_eq; omega
  · rintro ⟨hlo, hhi_x⟩
    have hk_lt : x.val - lo < (((List.finRange n).drop lo).take (hi - lo)).length := by
      rw [List.length_take, List.length_drop, List.length_finRange]; omega
    refine List.mem_iff_getElem.mpr ⟨x.val - lo, hk_lt, ?_⟩
    apply Fin.ext
    simp only [List.getElem_take, List.getElem_drop, List.getElem_finRange, Fin.val_cast]; omega

private theorem isMinHeap_buildRange (a : Array α) :
    ∀ (fuel lo hi : ℕ), hi ≤ a.size → hi - lo ≤ fuel → IsMinHeap a (buildRange a fuel lo hi)
  | 0, _, _, _, _ => by simp [buildRange]
  | fuel + 1, lo, hi, hhi, hfuel => by
    rw [buildRange]; split_ifs with hlt
    · set r := leftmostMinAux a lo (hi - lo) (by omega) (by omega)
      have hr := leftmostMinAux_mem a lo (hi - lo) (by omega) (by omega)
      refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_,
        isMinHeap_buildRange a fuel lo r.val (le_of_lt r.isLt) (by omega),
        isMinHeap_buildRange a fuel (r.val + 1) hi hhi (by omega)⟩
      · rw [CartesianTree.mem_iff_mem_inorder,
          inorder_buildRange a fuel lo r.val (le_of_lt r.isLt) (by omega),
          mem_finRange_slice_iff a.size lo r.val u] at hu
        exact Or.inl (leftmostMinAux_lt_left a lo (hi - lo) (by omega) (by omega) u hu.1 hu.2)
      · rw [CartesianTree.mem_iff_mem_inorder,
          inorder_buildRange a fuel (r.val + 1) hi hhi (by omega),
          mem_finRange_slice_iff a.size (r.val + 1) hi v] at hv
        have hle := leftmostMinAux_le a lo (hi - lo) (by omega) (by omega) v (by omega) (by omega)
        rcases lt_or_eq_of_le hle with hlt' | heq'
        · exact Or.inl hlt'
        · exact Or.inr ⟨heq', show r.val < v.val by omega⟩
    · simp

/-- `buildCartesianTree a` satisfies `IsCartesianMinHeap a`. -/
theorem buildCartesianTree_isCartesianMinHeap (a : Array α) :
    IsCartesianMinHeap a (buildCartesianTree a) := by
  refine ⟨?_, isMinHeap_buildRange a a.size 0 a.size (le_refl a.size) (by omega)⟩
  rw [buildCartesianTree, inorder_buildRange a a.size 0 a.size (le_refl a.size) (by omega)]; simp

private theorem append_cons_eq_append_cons_of_not_mem {β : Type u} (x : β) :
    ∀ {xs₁ xs₂ ys₁ ys₂ : List β},
      x ∉ xs₁ → x ∉ xs₂ → xs₁ ++ x :: ys₁ = xs₂ ++ x :: ys₂ → xs₁ = xs₂ ∧ ys₁ = ys₂
  | [], [], _, _, _, _, h => by simpa using h
  | [], _ :: _, _, _, _, h2, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd h.1.symm (fun hmem ↦ h2 (hmem ▸ List.mem_cons_self))
  | _ :: _, [], _, _, h1, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd h.1 (fun hmem ↦ h1 (hmem ▸ List.mem_cons_self))
  | y₁ :: xs₁, y₂ :: xs₂, ys₁, ys₂, h1, h2, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    have hy : y₁ = y₂ := h.1; subst hy
    obtain ⟨hxs, hys⟩ := append_cons_eq_append_cons_of_not_mem x
      (fun hm ↦ h1 (List.mem_cons_of_mem _ hm)) (fun hm ↦ h2 (List.mem_cons_of_mem _ hm)) h.2
    exact ⟨congrArg (y₁ :: ·) hxs, hys⟩

private theorem isMinHeap_not_mem_left_self (a : Array α) (r : Fin a.size)
    (L R : CartesianTree (Fin a.size)) (h : IsMinHeap a (.node r L R)) : r ∉ L.inorder := by
  intro hm; rw [← L.mem_iff_mem_inorder] at hm
  rcases h.1 r hm with hlt | ⟨_, hlt⟩ <;> exact lt_irrefl _ hlt

private theorem isMinHeap_eq_of_inorder_eq (a : Array α) :
    ∀ (t₁ t₂ : CartesianTree (Fin a.size)),
      IsMinHeap a t₁ → IsMinHeap a t₂ → t₁.inorder = t₂.inorder → t₁ = t₂ := by
  intro t₁
  induction t₁ with
  | leaf =>
    intro t₂ _ _ hin
    cases t₂ with | leaf => rfl | node => have hlen := congrArg List.length hin; simp at hlen
  | node r₁ L₁ R₁ ihl ihr =>
    intro t₂ h1 h2 hin
    cases t₂ with
    | leaf => have hlen := congrArg List.length hin; simp at hlen
    | node r₂ L₂ R₂ =>
      have hr₁_eq_r₂ : r₁ = r₂ := by
        by_contra hne
        have hr₂_in : r₂ ∈ (CartesianTree.node r₁ L₁ R₁).inorder := by rw [hin]; simp
        have hr₁_in : r₁ ∈ (CartesianTree.node r₂ L₂ R₂).inorder := by rw [← hin]; simp
        rw [← CartesianTree.mem_iff_mem_inorder] at hr₂_in hr₁_in
        have h12 : a[r₁] < a[r₂] ∨ (a[r₁] = a[r₂] ∧ r₁ < r₂) := by
          rcases hr₂_in with rfl | hm | hm
          · exact absurd rfl hne
          · exact h1.1 r₂ hm
          · exact h1.2.1 r₂ hm
        have h21 : a[r₂] < a[r₁] ∨ (a[r₂] = a[r₁] ∧ r₂ < r₁) := by
          rcases hr₁_in with rfl | hm | hm
          · exact absurd rfl hne
          · exact h2.1 r₁ hm
          · exact h2.2.1 r₁ hm
        rcases h12 with hlt1 | ⟨heq1, hlt1⟩ <;> rcases h21 with hlt2 | ⟨heq2, hlt2⟩
        · exact absurd (lt_trans hlt1 hlt2) (lt_irrefl _)
        · exact absurd (heq2 ▸ hlt1) (lt_irrefl _)
        · exact absurd (heq1 ▸ hlt2) (lt_irrefl _)
        · exact absurd (lt_trans hlt1 hlt2) (lt_irrefl _)
      subst hr₁_eq_r₂
      simp only [CartesianTree.inorder, List.append_assoc, List.cons_append, List.nil_append] at hin
      obtain ⟨hL_in, hR_in⟩ := append_cons_eq_append_cons_of_not_mem r₁
        (isMinHeap_not_mem_left_self a r₁ L₁ R₁ h1)
        (isMinHeap_not_mem_left_self a r₁ L₂ R₂ h2) hin
      rw [ihl L₂ h1.2.2.1 h2.2.2.1 hL_in, ihr R₂ h1.2.2.2 h2.2.2.2 hR_in]

/-- Any tree satisfying `IsCartesianMinHeap a t` equals `buildCartesianTree a`. -/
theorem isCartesianMinHeap_eq_buildCartesianTree (a : Array α)
    {t : CartesianTree (Fin a.size)} (ht : IsCartesianMinHeap a t) :
    t = buildCartesianTree a :=
  isMinHeap_eq_of_inorder_eq a t (buildCartesianTree a) ht.2
    (buildCartesianTree_isCartesianMinHeap a).2
    (ht.1.trans (buildCartesianTree_isCartesianMinHeap a).1.symm)

/-- Uniqueness and existence of the Cartesian min-heap tree for `a`. -/
theorem existsUnique_isCartesianMinHeap (a : Array α) :
    ∃! t : CartesianTree (Fin a.size), IsCartesianMinHeap a t :=
  ⟨buildCartesianTree a, buildCartesianTree_isCartesianMinHeap a,
    fun _ ht ↦ isCartesianMinHeap_eq_buildCartesianTree a ht⟩

private theorem isMinHeap_lca_eq_rangeMinIdx_aux (a : Array α) :
    ∀ (t : CartesianTree (Fin a.size)) (lo hi : ℕ), hi ≤ a.size → IsMinHeap a t →
      t.inorder = ((List.finRange a.size).drop lo).take (hi - lo) →
      ∀ (i j : Fin a.size) (hij : i ≤ j),
        lo ≤ i.val → j.val < hi → t.lca i j = some (rangeMinIdx a i j hij) := by
  intro t
  induction t with
  | leaf =>
    intro lo hi _ _ hin i j hij hlo hj
    have hlen := congrArg List.length hin
    rw [CartesianTree.inorder, List.length_nil, List.length_take, List.length_drop,
      List.length_finRange] at hlen
    have : i.val ≤ j.val := hij; omega
  | node r L R ihl ihr =>
    intro lo hi hhi hmin hin i j hij hlo hj
    have hr_bounds := (mem_finRange_slice_iff a.size lo hi r).mp (by rw [← hin]; simp)
    have hsplit := finRange_slice_split a.size lo r.val hi hr_bounds.1 hr_bounds.2 hhi
    rw [show (⟨r.val, lt_of_lt_of_le hr_bounds.2 hhi⟩ : Fin a.size) = r from Fin.ext rfl] at hsplit
    have hnSlice : r ∉ ((List.finRange a.size).drop lo).take (r.val - lo) := by
      rw [mem_finRange_slice_iff a.size lo r.val r]; omega
    have hcomb : L.inorder ++ r :: R.inorder =
        ((List.finRange a.size).drop lo).take (r.val - lo) ++
          r :: ((List.finRange a.size).drop (r.val + 1)).take (hi - (r.val + 1)) := by
      simpa [CartesianTree.inorder, List.append_assoc] using hin.trans hsplit.symm
    obtain ⟨hL_in, hR_in⟩ := append_cons_eq_append_cons_of_not_mem r
      (isMinHeap_not_mem_left_self a r L R hmin) hnSlice hcomb
    have hL_mem_iff : ∀ u : Fin a.size, L.mem u ↔ lo ≤ u.val ∧ u.val < r.val := fun u ↦ by
      rw [L.mem_iff_mem_inorder, hL_in, mem_finRange_slice_iff a.size lo r.val u]
    have hR_mem_iff : ∀ v : Fin a.size, R.mem v ↔ r.val + 1 ≤ v.val ∧ v.val < hi := fun v ↦ by
      rw [R.mem_iff_mem_inorder, hR_in, mem_finRange_slice_iff a.size (r.val + 1) hi v]
    simp only [CartesianTree.lca]
    by_cases hjr : j < r
    · have hi_L : L.mem i := (hL_mem_iff i).mpr ⟨hlo, lt_of_le_of_lt hij hjr⟩
      have hj_L : L.mem j := (hL_mem_iff j).mpr ⟨le_trans hlo hij, hjr⟩
      simp only [hi_L, hj_L, and_self, ↓reduceIte]
      exact ihl lo r.val (le_of_lt r.isLt) hmin.2.2.1 hL_in i j hij hlo hjr
    · have hrj : r ≤ j := le_of_not_gt hjr
      by_cases hri : r < i
      · have hnotL : ¬ (L.mem i ∧ L.mem j) := fun h ↦ by
          have := (hL_mem_iff i).mp h.1; have : r.val < i.val := hri; omega
        have hi_R : R.mem i := (hR_mem_iff i).mpr ⟨hri, lt_of_le_of_lt hij hj⟩
        have hj_R : R.mem j := (hR_mem_iff j).mpr ⟨lt_of_lt_of_le hri hij, hj⟩
        simp only [hnotL, ↓reduceIte, hi_R, hj_R, and_self]
        exact ihr (r.val + 1) hi hhi hmin.2.2.2 hR_in i j hij hri hj
      · have hir : i ≤ r := le_of_not_gt hri
        have hnotL : ¬ (L.mem i ∧ L.mem j) := fun h ↦ by
          have := (hL_mem_iff j).mp h.2; have : r.val ≤ j.val := hrj; omega
        have hnotR : ¬ (R.mem i ∧ R.mem j) := fun h ↦ by
          have := (hR_mem_iff i).mp h.1; have : i.val ≤ r.val := hir; omega
        have hi_t : i = r ∨ L.mem i ∨ R.mem i := by
          change (CartesianTree.node r L R).mem i
          rw [CartesianTree.mem_iff_mem_inorder, hin, mem_finRange_slice_iff a.size lo hi i]
          exact ⟨hlo, lt_of_le_of_lt hij hj⟩
        have hj_t : j = r ∨ L.mem j ∨ R.mem j := by
          change (CartesianTree.node r L R).mem j
          rw [CartesianTree.mem_iff_mem_inorder, hin, mem_finRange_slice_iff a.size lo hi j]
          exact ⟨le_trans hlo hij, hj⟩
        simp only [hnotL, hnotR, hi_t, hj_t, and_self, ↓reduceIte]
        refine congrArg some (rangeMinIdx_eq_of_min a i j hij r hir hrj fun k hik hkj hkr ↦ ?_)
        rcases lt_trichotomy k r with hkr_lt | rfl | hrk_lt
        · exact hmin.1 k ((hL_mem_iff k).mpr ⟨le_trans hlo hik, hkr_lt⟩)
        · exact absurd rfl hkr
        · exact hmin.2.1 k ((hR_mem_iff k).mpr ⟨hrk_lt, lt_of_le_of_lt hkj hj⟩)

/-- For any Cartesian min-heap `t` of `a`, `t.lca i j = some (rangeMinIdx a i j hij)` for all
`i ≤ j`. -/
theorem isCartesianMinHeap_lca_eq_rangeMinIdx (a : Array α) {t : CartesianTree (Fin a.size)}
    (ht : IsCartesianMinHeap a t) (i j : Fin a.size) (hij : i ≤ j) :
    t.lca i j = some (rangeMinIdx a i j hij) :=
  isMinHeap_lca_eq_rangeMinIdx_aux a t 0 a.size (le_refl a.size) ht.2
    (by rw [ht.1]; simp) i j hij (Nat.zero_le _) j.isLt

/-- **Vuillemin's Cartesian Min-Heap Uniqueness and RMQ = LCA Reduction**:
(1) There exists a unique `CartesianTree (Fin a.size)` satisfying `IsCartesianMinHeap a`, equal
to `buildCartesianTree a`, and
(2) For all `i ≤ j`, `(buildCartesianTree a).lca i j = some (rangeMinIdx a i j hij)` and
`a[rangeMinIdx a i j hij] ≤ a[k]` for every `i ≤ k ≤ j`. -/
theorem cartesianTree_inorderHeap_uniqueBijection (a : Array α) :
    (∃! t : CartesianTree (Fin a.size), IsCartesianMinHeap a t) ∧
      IsCartesianMinHeap a (buildCartesianTree a) ∧
      ∀ (i j : Fin a.size) (hij : i ≤ j),
        (buildCartesianTree a).lca i j = some (rangeMinIdx a i j hij) ∧
          ∀ k : Fin a.size, i ≤ k → k ≤ j → a[rangeMinIdx a i j hij] ≤ a[k] := by
  refine ⟨existsUnique_isCartesianMinHeap a, buildCartesianTree_isCartesianMinHeap a, ?_⟩
  intro i j hij
  exact ⟨isCartesianMinHeap_lca_eq_rangeMinIdx a (buildCartesianTree_isCartesianMinHeap a) i j hij,
    fun k hik hkj ↦ rangeMinIdx_le a i j hij k hik hkj⟩

end CartesianTree

section NonVacuity

/-- Non-vacuity witness on `"banana"` (`#[1, 0, 2, 0, 2, 0]`): exact suffix array permutation,
LCP sum (`6`), distinct nonempty substring count (`15`), and Kasai linear-time bounds. -/
private theorem banana_suffix_witness :
    let a : Array ℕ := #[1, 0, 2, 0, 2, 0]
    (∃ π : Equiv.Perm (Fin 6), suffixArray a = π ∧ π ⟨0, by omega⟩ = ⟨5, by omega⟩ ∧
        π ⟨1, by omega⟩ = ⟨3, by omega⟩) ∧
      (distinctSubstrings a).card = 15 ∧ ∑ k : Fin a.size, lcpArray a k = 6 ∧
      (∀ (p : Fin a.size) (hp : p.val + 1 < a.size),
        kasaiHeight a p - 1 ≤ kasaiHeight a ⟨p.val + 1, hp⟩) ∧
      kasaiTotalComparisons a ≤ 3 * a.size := by
  dsimp only; let a : Array ℕ := #[1, 0, 2, 0, 2, 0]
  let π : Equiv.Perm (Fin 6) :=
    { toFun := ![5, 3, 1, 0, 4, 2], invFun := ![3, 2, 5, 1, 4, 0],
      left_inv := by intro i; fin_cases i <;> decide,
      right_inv := by intro j; fin_cases j <;> decide }
  have hmono : StrictMono (fun r : Fin a.size ↦ a.toList.drop (π r).val) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide
  have hsa : suffixArray a = π := (suffixArray_unique a π hmono).symm
  have hcard : (distinctSubstrings a).card = 15 := by rw [distinctSubstrings]; decide
  have hsum : ∑ k : Fin a.size, lcpArray a k = 6 := by
    have heq := distinctSubstrings_card_add_sum_lcpArray a
    rw [hcard] at heq; change 15 + ∑ k : Fin a.size, lcpArray a k = 6 * (6 + 1) / 2 at heq; omega
  have hkasai := kasaiLCP_adjacentLowerBound_linearTime a
  exact ⟨⟨π, hsa, rfl, rfl⟩, hcard, hsum, hkasai.1, hkasai.2.2⟩

/-- Non-vacuity witness for Vuillemin's Cartesian min-heap tree and RMQ = LCA reduction with
duplicate minimum values `2` at indices `1` and `3`, verifying leftmost tie-breaking. -/
private theorem cartesianTree_rmq_witness :
    IsCartesianMinHeap (#[4, 2, 5, 2, 3] : Array ℕ)
        (buildCartesianTree (#[4, 2, 5, 2, 3] : Array ℕ)) ∧
      (buildCartesianTree (#[4, 2, 5, 2, 3] : Array ℕ)).lca ⟨0, by decide⟩ ⟨4, by decide⟩ =
        some ⟨1, by decide⟩ ∧
      (buildCartesianTree (#[4, 2, 5, 2, 3] : Array ℕ)).lca ⟨2, by decide⟩ ⟨4, by decide⟩ =
        some ⟨3, by decide⟩ ∧
      (buildCartesianTree (#[4, 2, 5, 2, 3] : Array ℕ)).lca ⟨0, by decide⟩ ⟨0, by decide⟩ =
        some ⟨0, by decide⟩ := by
  have hmain := cartesianTree_inorderHeap_uniqueBijection (#[4, 2, 5, 2, 3] : Array ℕ)
  refine ⟨hmain.2.1, ?_, ?_, ?_⟩
  · rw [(hmain.2.2 ⟨0, by decide⟩ ⟨4, by decide⟩ (by decide)).1]; decide
  · rw [(hmain.2.2 ⟨2, by decide⟩ ⟨4, by decide⟩ (by decide)).1]; decide
  · rw [(hmain.2.2 ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide)).1]; decide

end NonVacuity

end PaperLib.Data.SuffixCarrylessPost
