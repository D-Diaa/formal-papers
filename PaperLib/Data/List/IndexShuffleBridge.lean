module

public import PaperLib.Data.List.Shuffle
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Data.Fin.Tuple.Spacing

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Sort
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import TauCeti.Algebra.BigOperators.Fin

/-!
# Bridge Between Index Shuffling, Order Statistics, and Interval Spacings

This module bridges `PaperLib.List.indexShuffleAux` and `PaperLib.List.indexShuffle`
(`PaperLib.Data.List.Shuffle`) with `TauCeti.orderStatistic`
(`TauCeti.Data.Fin.Tuple.OrderStatistic`) and `TauCeti.tupleSpacings` /
`TauCeti.sum_Iic_tupleSpacings` / `TauCeti.sum_tupleSpacings` (`TauCeti.Data.Fin.Tuple.Spacing`),
using only standard Lean axioms.

## Main Declarations

- `PaperLib.Data.List.indexShuffleAuxTuple`, `PaperLib.Data.List.indexShuffleTuple`: tuple-level
  lifts of index shuffles.
- `PaperLib.Data.List.mergeShuffleIndicesAux`, `PaperLib.Data.List.mergeShuffleIndices`:
  canonical sorted-merge index set.
- `PaperLib.Data.List.orderStatisticSpacings`: order-statistic spacings within `[lo, hi]`.
- `PaperLib.Data.List.indexShuffle_sortedLists_orderStatistic`: sorted-list order statistics of
  `(PaperLib.List.indexShuffle I a b).get` equal entries of `a.merge b (· ≤ ·)`.
- `PaperLib.Data.List.indexShuffle_permInvariant_spacingSum`: shuffle-permutation invariance of
  order-statistic spacings and prefix/full telescoping range sums.
-/

public section

namespace PaperLib.Data.List

open Finset

section TupleShuffle

variable {α β : Type*} {m n : ℕ}

/-- Length of `PaperLib.List.indexShuffleAux pos I a b` equals `a.length + b.length`. -/
@[simp]
theorem length_indexShuffleAux_eq (pos : ℕ) (I : Finset ℕ) (a b : List α) :
    (PaperLib.List.indexShuffleAux pos I a b).length = a.length + b.length := by
  simpa [List.length_append] using (PaperLib.List.indexShuffleAux_perm_append pos I a b).length_eq

/-- Tuple-level `pos`-indexed shuffle of `x : Fin m → α` and `y : Fin n → α`. -/
def indexShuffleAuxTuple (pos : ℕ) (I : Finset ℕ) (x : Fin m → α) (y : Fin n → α) :
    Fin (m + n) → α :=
  fun k ↦ (PaperLib.List.indexShuffleAux pos I (List.ofFn x) (List.ofFn y)).get (k.cast (by simp))

/-- Tuple-level `I`-shuffle of `x : Fin m → α` and `y : Fin n → α`. -/
def indexShuffleTuple (I : Finset ℕ) (x : Fin m → α) (y : Fin n → α) : Fin (m + n) → α :=
  fun k ↦ (PaperLib.List.indexShuffle I (List.ofFn x) (List.ofFn y)).get (k.cast (by simp))

/-- Definitional equation unfolding `indexShuffleAuxTuple`. -/
theorem indexShuffleAuxTuple_def (pos : ℕ) (I : Finset ℕ) (x : Fin m → α) (y : Fin n → α) :
    indexShuffleAuxTuple pos I x y = fun k ↦
      (PaperLib.List.indexShuffleAux pos I (List.ofFn x) (List.ofFn y)).get (k.cast (by simp)) := by
  rfl

/-- Applied definitional equation for `indexShuffleAuxTuple`. -/
@[simp]
theorem indexShuffleAuxTuple_apply (pos : ℕ) (I : Finset ℕ) (x : Fin m → α) (y : Fin n → α)
    (k : Fin (m + n)) : indexShuffleAuxTuple pos I x y k =
      (PaperLib.List.indexShuffleAux pos I (List.ofFn x) (List.ofFn y)).get (k.cast (by simp)) := by
  rfl

/-- Definitional equation unfolding `indexShuffleTuple`. -/
theorem indexShuffleTuple_def (I : Finset ℕ) (x : Fin m → α) (y : Fin n → α) :
    indexShuffleTuple I x y = fun k ↦
      (PaperLib.List.indexShuffle I (List.ofFn x) (List.ofFn y)).get (k.cast (by simp)) := by rfl

/-- Applied definitional equation for `indexShuffleTuple`. -/
@[simp]
theorem indexShuffleTuple_apply (I : Finset ℕ) (x : Fin m → α) (y : Fin n → α)
    (k : Fin (m + n)) : indexShuffleTuple I x y k =
      (PaperLib.List.indexShuffle I (List.ofFn x) (List.ofFn y)).get (k.cast (by simp)) := by rfl

/-- `indexShuffleTuple` agrees definitionally with `indexShuffleAuxTuple 1`. -/
theorem indexShuffleTuple_eq_indexShuffleAuxTuple (I : Finset ℕ) (x : Fin m → α)
    (y : Fin n → α) : indexShuffleTuple I x y = indexShuffleAuxTuple 1 I x y := by rfl

/-- Converting `indexShuffleAuxTuple` back to a list recovers `PaperLib.List.indexShuffleAux`. -/
@[simp]
theorem ofFn_indexShuffleAuxTuple (pos : ℕ) (I : Finset ℕ) (x : Fin m → α) (y : Fin n → α) :
    List.ofFn (indexShuffleAuxTuple pos I x y) =
      PaperLib.List.indexShuffleAux pos I (List.ofFn x) (List.ofFn y) := by
  apply List.ext_getElem <;> simp [indexShuffleAuxTuple_apply]

/-- Converting `indexShuffleTuple` back to a list recovers `PaperLib.List.indexShuffle`. -/
@[simp]
theorem ofFn_indexShuffleTuple (I : Finset ℕ) (x : Fin m → α) (y : Fin n → α) :
    List.ofFn (indexShuffleTuple I x y) =
      PaperLib.List.indexShuffle I (List.ofFn x) (List.ofFn y) := by
  rw [indexShuffleTuple_eq_indexShuffleAuxTuple, ofFn_indexShuffleAuxTuple,
    PaperLib.List.indexShuffle_def]

/-- Shuffling an empty left tuple returns the right tuple up to `Fin.cast`. -/
@[simp]
theorem indexShuffleTuple_zero_left (I : Finset ℕ) (y : Fin n → α) :
    indexShuffleTuple I (Fin.elim0 : Fin 0 → α) y = y ∘ Fin.cast (Nat.zero_add n) := by
  apply List.ofFn_injective; apply List.ext_getElem <;> simp [List.ofFn_comp']

/-- Shuffling an empty right tuple returns the left tuple up to `Fin.cast`. -/
@[simp]
theorem indexShuffleTuple_zero_right (I : Finset ℕ) (x : Fin m → α) :
    indexShuffleTuple I x (Fin.elim0 : Fin 0 → α) = x ∘ Fin.cast (Nat.add_zero m) := by
  apply List.ofFn_injective; apply List.ext_getElem <;> simp [List.ofFn_comp']

/-- `List.ofFn (indexShuffleAuxTuple pos I x y)` is a permutation of
`List.ofFn (Fin.append x y)`. -/
theorem indexShuffleAuxTuple_perm_finAppend (pos : ℕ) (I : Finset ℕ) (x : Fin m → α)
    (y : Fin n → α) :
    (List.ofFn (indexShuffleAuxTuple pos I x y)).Perm (List.ofFn (Fin.append x y)) := by
  rw [ofFn_indexShuffleAuxTuple, List.ofFn_fin_append]
  exact PaperLib.List.indexShuffleAux_perm_append pos I (List.ofFn x) (List.ofFn y)

/-- `List.ofFn (indexShuffleTuple I x y)` is a permutation of `List.ofFn (Fin.append x y)`. -/
theorem indexShuffleTuple_perm_finAppend (I : Finset ℕ) (x : Fin m → α) (y : Fin n → α) :
    (List.ofFn (indexShuffleTuple I x y)).Perm (List.ofFn (Fin.append x y)) :=
  indexShuffleAuxTuple_perm_finAppend 1 I x y

private def finEquivCons {a b : ℕ} (e : Fin a ≃ Fin b) : Fin (a + 1) ≃ Fin (b + 1) where
  toFun := Fin.cases 0 (fun i ↦ (e i).succ)
  invFun := Fin.cases 0 (fun j ↦ (e.symm j).succ)
  left_inv i := by induction i using Fin.cases <;> simp
  right_inv j := by induction j using Fin.cases <;> simp

private theorem exists_finEquiv_get_of_perm {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∃ e : Fin l₁.length ≃ Fin l₂.length, ∀ i, l₁.get i = l₂.get (e i) := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | @cons _ _ _ _ ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨finEquivCons e, fun i ↦ ?_⟩
    induction i using Fin.cases with
    | zero => rfl
    | succ i => simpa [finEquivCons] using he i
  | @swap _ _ l =>
    refine ⟨Equiv.swap (0 : Fin (l.length + 2)) 1, fun i ↦ ?_⟩
    induction i using Fin.cases with
    | zero => simp [Equiv.swap_apply_left]
    | succ i =>
      induction i using Fin.cases with
      | zero => simp [Equiv.swap_apply_right]
      | succ j =>
        have h1 : (j.succ.succ : Fin (l.length + 2)) ≠ 1 := fun h ↦ by
          have hv := congrArg Fin.val h; simp at hv
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) h1]; rfl
  | @trans _ _ _ _ _ ih₁ ih₂ =>
    obtain ⟨e₁, he₁⟩ := ih₁; obtain ⟨e₂, he₂⟩ := ih₂
    exact ⟨e₁.trans e₂, fun i ↦ (he₁ i).trans (he₂ (e₁ i))⟩

private theorem exists_perm_of_ofFn_perm {k : ℕ} {u v : Fin k → α}
    (h : (List.ofFn u).Perm (List.ofFn v)) : ∃ σ : Equiv.Perm (Fin k), u = v ∘ σ := by
  obtain ⟨e, he⟩ := exists_finEquiv_get_of_perm h
  let σ : Equiv.Perm (Fin k) :=
    ((finCongr (List.length_ofFn (f := u)).symm).trans e).trans
      (finCongr (List.length_ofFn (f := v)))
  refine ⟨σ, funext fun i ↦ ?_⟩
  have h1 := he (i.cast (List.length_ofFn (f := u)).symm)
  rw [List.get_ofFn, List.get_ofFn] at h1; simpa [σ] using h1

/-- Every `indexShuffleAuxTuple` equals `Fin.append x y` precomposed with a permutation. -/
theorem exists_perm_indexShuffleAuxTuple_finAppend (pos : ℕ) (I : Finset ℕ) (x : Fin m → α)
    (y : Fin n → α) :
    ∃ σ : Equiv.Perm (Fin (m + n)), indexShuffleAuxTuple pos I x y = Fin.append x y ∘ σ :=
  exists_perm_of_ofFn_perm (indexShuffleAuxTuple_perm_finAppend pos I x y)

/-- Every `indexShuffleTuple` equals `Fin.append x y` precomposed with a permutation. -/
theorem exists_perm_indexShuffleTuple_finAppend (I : Finset ℕ) (x : Fin m → α) (y : Fin n → α) :
    ∃ σ : Equiv.Perm (Fin (m + n)), indexShuffleTuple I x y = Fin.append x y ∘ σ :=
  exists_perm_of_ofFn_perm (indexShuffleTuple_perm_finAppend I x y)

/-- Mapping a function commutes with `indexShuffleAuxTuple`. -/
@[simp]
theorem indexShuffleAuxTuple_map (f : α → β) (pos : ℕ) (I : Finset ℕ) (x : Fin m → α)
    (y : Fin n → α) :
    f ∘ indexShuffleAuxTuple pos I x y = indexShuffleAuxTuple pos I (f ∘ x) (f ∘ y) := by
  apply List.ofFn_injective
  rw [← List.map_ofFn, ofFn_indexShuffleAuxTuple, ← PaperLib.List.indexShuffleAux_map,
    List.map_ofFn, List.map_ofFn, ofFn_indexShuffleAuxTuple]

/-- Mapping a function commutes with `indexShuffleTuple`. -/
@[simp]
theorem indexShuffleTuple_map (f : α → β) (I : Finset ℕ) (x : Fin m → α) (y : Fin n → α) :
    f ∘ indexShuffleTuple I x y = indexShuffleTuple I (f ∘ x) (f ∘ y) :=
  indexShuffleAuxTuple_map f 1 I x y

/-- Fixed-length injectivity of `indexShuffleTuple`. -/
theorem indexShuffleTuple_inj {I : Finset ℕ} {x x' : Fin m → α} {y y' : Fin n → α}
    (heq : indexShuffleTuple I x y = indexShuffleTuple I x' y') : x = x' ∧ y = y' := by
  have hlist : PaperLib.List.indexShuffle I (List.ofFn x) (List.ofFn y) =
      PaperLib.List.indexShuffle I (List.ofFn x') (List.ofFn y') := by
    simpa only [ofFn_indexShuffleTuple] using congrArg List.ofFn heq
  have hinj := PaperLib.List.indexShuffle_inj (by simp) (by simp) hlist
  exact ⟨List.ofFn_injective hinj.1, List.ofFn_injective hinj.2⟩

/-- Positional formula for `indexShuffleTuple I x y k` when `k.val + 1 ∈ I`. -/
theorem indexShuffleTuple_getElem_of_mem {I : Finset ℕ} {x : Fin m → α} {y : Fin n → α}
    (hsub : I ⊆ Finset.Icc 1 (m + n)) (hcard : I.card = m)
    {k : Fin (m + n)} (hmem : k.val + 1 ∈ I) :
    ∃ hidx : (Finset.Icc 1 k.val ∩ I).card < m,
      indexShuffleTuple I x y k = x ⟨(Finset.Icc 1 k.val ∩ I).card, hidx⟩ := by
  obtain ⟨hidx, heq⟩ := PaperLib.List.getElem_indexShuffle_of_mem (by simpa using hsub)
    (by simpa using hcard) (by simp : k.val < (List.ofFn x).length + (List.ofFn y).length) hmem
  exact ⟨by simpa using hidx, by simpa [indexShuffleTuple_apply, List.get_eq_getElem] using heq⟩

/-- Positional formula for `indexShuffleTuple I x y k` when `k.val + 1 ∉ I`. -/
theorem indexShuffleTuple_getElem_of_notMem {I : Finset ℕ} {x : Fin m → α} {y : Fin n → α}
    (hsub : I ⊆ Finset.Icc 1 (m + n)) (hcard : I.card = m)
    {k : Fin (m + n)} (hnot : k.val + 1 ∉ I) :
    ∃ hidx : (Finset.Icc 1 k.val \ I).card < n,
      indexShuffleTuple I x y k = y ⟨(Finset.Icc 1 k.val \ I).card, hidx⟩ := by
  obtain ⟨hidx, heq⟩ := PaperLib.List.getElem_indexShuffle_of_notMem (by simpa using hsub)
    (by simpa using hcard) (by simp : k.val < (List.ofFn x).length + (List.ofFn y).length) hnot
  exact ⟨by simpa using hidx, by simpa [indexShuffleTuple_apply, List.get_eq_getElem] using heq⟩

/-- Unified conditional positional formula for `indexShuffleTuple`. -/
theorem indexShuffleTuple_getElem_eq_ite {I : Finset ℕ} {x : Fin m → α} {y : Fin n → α}
    (hsub : I ⊆ Finset.Icc 1 (m + n)) (hcard : I.card = m) (k : Fin (m + n)) :
    indexShuffleTuple I x y k = if hmem : k.val + 1 ∈ I then
      x ⟨(Finset.Icc 1 k.val ∩ I).card,
        (indexShuffleTuple_getElem_of_mem (x := x) (y := y) hsub hcard hmem).1⟩
    else y ⟨(Finset.Icc 1 k.val \ I).card,
      (indexShuffleTuple_getElem_of_notMem (x := x) (y := y) hsub hcard hmem).1⟩ := by
  split_ifs with hmem
  · exact (indexShuffleTuple_getElem_of_mem (x := x) (y := y) hsub hcard hmem).2
  · exact (indexShuffleTuple_getElem_of_notMem (x := x) (y := y) hsub hcard hmem).2

/-- Product-of-entries invariance under `indexShuffleTuple`. -/
@[to_additive /-- Sum-of-entries invariance under `indexShuffleTuple`. -/]
theorem prod_indexShuffleTuple {M : Type*} [CommMonoid M] (I : Finset ℕ) (x : Fin m → M)
    (y : Fin n → M) :
    ∏ k : Fin (m + n), indexShuffleTuple I x y k = (∏ i : Fin m, x i) * ∏ j : Fin n, y j := by
  obtain ⟨σ, hσ⟩ := exists_perm_indexShuffleTuple_finAppend I x y; rw [hσ]
  change (∏ k : Fin (m + n), (Fin.append x y) (σ k)) = _
  rw [Equiv.prod_comp σ (Fin.append x y), Fin.prod_univ_add]; simp

/-- The sum of entries of `indexShuffleTuple I x y` equals that of `Fin.append x y`. -/
theorem sum_indexShuffleTuple_eq_finAppend {M : Type*} [AddCommMonoid M] (I : Finset ℕ)
    (x : Fin m → M) (y : Fin n → M) :
    ∑ k : Fin (m + n), indexShuffleTuple I x y k = ∑ k : Fin (m + n), Fin.append x y k := by
  rw [sum_indexShuffleTuple, Fin.sum_univ_add]; simp

end TupleShuffle

section ListAndTupleOrderStat

variable {α : Type*} [LinearOrder α]

/-- Reindexing along `Fin.cast` preserves order statistics up to the matching `Fin.cast`. -/
theorem orderStatistic_comp_cast {m n : ℕ} (h : m = n) (x : Fin n → α) (k : Fin m) :
    TauCeti.orderStatistic k (x ∘ Fin.cast h) = TauCeti.orderStatistic (k.cast h) x := by
  subst h; rfl

/-- Permutation-equivalent lists have identical order statistics. -/
theorem orderStatistic_listGet_eq_of_perm {l₁ l₂ : List α} (h : l₁.Perm l₂) (k : Fin l₁.length) :
    TauCeti.orderStatistic k l₁.get = TauCeti.orderStatistic (k.cast h.length_eq) l₂.get := by
  obtain ⟨e, he⟩ := exists_finEquiv_get_of_perm h
  let σ : Equiv.Perm (Fin l₁.length) := e.trans (finCongr h.length_eq.symm)
  have hcomp : l₁.get = (l₂.get ∘ Fin.cast h.length_eq) ∘ σ := by
    ext i; have hi := he i; simpa [σ, List.get_eq_getElem] using hi
  rw [hcomp, TauCeti.orderStatistic_comp_perm, orderStatistic_comp_cast]

/-- For a sorted list `l : List α`, the `k`-th order statistic of `l.get` is `l.get k`. -/
theorem orderStatistic_listGet_of_sortedLE {l : List α} (hl : l.SortedLE) (k : Fin l.length) :
    TauCeti.orderStatistic k l.get = l.get k := by
  rw [TauCeti.orderStatistic_def, Tuple.sort_eq_refl_iff_monotone.mpr hl.monotone_get]; rfl

/-- `getElem` form of `orderStatistic_listGet_of_sortedLE`. -/
theorem orderStatistic_listGet_eq_getElem_of_sortedLE {l : List α} (hl : l.SortedLE)
    (k : Fin l.length) : TauCeti.orderStatistic k l.get = l[k.val] := by
  simpa [List.get_eq_getElem] using orderStatistic_listGet_of_sortedLE hl k

/-- The order statistics of `(PaperLib.List.indexShuffleAux pos I a b).get` equal those of
`(a ++ b).get`. -/
theorem indexShuffleAux_orderStatistic_eq_append (pos : ℕ) (I : Finset ℕ) (a b : List α)
    (k : Fin (PaperLib.List.indexShuffleAux pos I a b).length) :
    TauCeti.orderStatistic k (PaperLib.List.indexShuffleAux pos I a b).get = TauCeti.orderStatistic
      (k.cast (PaperLib.List.indexShuffleAux_perm_append pos I a b).length_eq) (a ++ b).get :=
  orderStatistic_listGet_eq_of_perm (PaperLib.List.indexShuffleAux_perm_append pos I a b) k

/-- The order statistics of `(PaperLib.List.indexShuffle I a b).get` equal those of
`(a ++ b).get`. -/
theorem indexShuffle_orderStatistic_eq_append (I : Finset ℕ) (a b : List α)
    (k : Fin (PaperLib.List.indexShuffle I a b).length) :
    TauCeti.orderStatistic k (PaperLib.List.indexShuffle I a b).get = TauCeti.orderStatistic
      (k.cast (PaperLib.List.indexShuffle_perm_append I a b).length_eq) (a ++ b).get :=
  orderStatistic_listGet_eq_of_perm (PaperLib.List.indexShuffle_perm_append I a b) k

/-- Order statistics of `PaperLib.List.indexShuffle I a b` are independent of the shuffle index
set `I`. -/
theorem indexShuffle_orderStatistic_indep_indexSet (I J : Finset ℕ) (a b : List α)
    (k : Fin (PaperLib.List.indexShuffle I a b).length) :
    TauCeti.orderStatistic k (PaperLib.List.indexShuffle I a b).get =
      TauCeti.orderStatistic (k.cast (by simp)) (PaperLib.List.indexShuffle J a b).get :=
  orderStatistic_listGet_eq_of_perm ((PaperLib.List.indexShuffle_perm_append I a b).trans
    (PaperLib.List.indexShuffle_perm_append J a b).symm) k

/-- Order statistics of `PaperLib.List.indexShuffle I a b` are invariant under swapping `a` and
`b`. -/
theorem indexShuffle_orderStatistic_comm (I J : Finset ℕ) (a b : List α)
    (k : Fin (PaperLib.List.indexShuffle I a b).length) :
    TauCeti.orderStatistic k (PaperLib.List.indexShuffle I a b).get =
      TauCeti.orderStatistic (k.cast (by simp [Nat.add_comm]))
        (PaperLib.List.indexShuffle J b a).get :=
  orderStatistic_listGet_eq_of_perm (((PaperLib.List.indexShuffle_perm_append I a b).trans
    List.perm_append_comm).trans (PaperLib.List.indexShuffle_perm_append J b a).symm) k

private theorem sortedLE_merge_of_sortedLE {a b : List α} (ha : a.SortedLE) (hb : b.SortedLE) :
    (a.merge b (· ≤ ·)).SortedLE := by
  rw [List.sortedLE_iff_pairwise]
  have hpw := List.pairwise_merge (le := fun x y : α ↦ decide (x ≤ y))
    (fun x y z h1 h2 ↦ decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
    (fun x y ↦ by rcases le_total x y with h | h <;> simp [h])
    a b (by simpa using ha.pairwise) (by simpa using hb.pairwise)
  simpa using hpw

/-- For sorted lists `a, b : List α` (`List.SortedLE a`, `List.SortedLE b`) and any index set
`I : Finset ℕ`, the order statistics of `(PaperLib.List.indexShuffle I a b).get` equal the
corresponding entries of `a.merge b (· ≤ ·)`. -/
theorem indexShuffle_sortedLists_orderStatistic (I : Finset ℕ) {a b : List α}
    (ha : a.SortedLE) (hb : b.SortedLE) (k : Fin (PaperLib.List.indexShuffle I a b).length) :
    TauCeti.orderStatistic k (PaperLib.List.indexShuffle I a b).get =
      (a.merge b (· ≤ ·)).get (k.cast (by simp [List.length_merge])) := by
  have hperm : (PaperLib.List.indexShuffle I a b).Perm (a.merge b (· ≤ ·)) :=
    (PaperLib.List.indexShuffle_perm_append I a b).trans (List.merge_perm_append _).symm
  rw [orderStatistic_listGet_eq_of_perm hperm k]
  exact orderStatistic_listGet_of_sortedLE (sortedLE_merge_of_sortedLE ha hb) _

/-- The `k`-th order statistic of `indexShuffleTuple I x y` equals that of `Fin.append x y`. -/
theorem orderStatistic_indexShuffleTuple_eq_finAppend {m n : ℕ} (I : Finset ℕ) (x : Fin m → α)
    (y : Fin n → α) (k : Fin (m + n)) :
    TauCeti.orderStatistic k (indexShuffleTuple I x y) =
      TauCeti.orderStatistic k (Fin.append x y) := by
  obtain ⟨σ, hσ⟩ := exists_perm_indexShuffleTuple_finAppend I x y
  rw [hσ, TauCeti.orderStatistic_comp_perm]

/-- Order statistics of `indexShuffleTuple I x y` are independent of the shuffle index set `I`. -/
theorem orderStatistic_indexShuffleTuple_indep {m n : ℕ} (I J : Finset ℕ) (x : Fin m → α)
    (y : Fin n → α) (k : Fin (m + n)) :
    TauCeti.orderStatistic k (indexShuffleTuple I x y) =
      TauCeti.orderStatistic k (indexShuffleTuple J x y) := by
  rw [orderStatistic_indexShuffleTuple_eq_finAppend,
    orderStatistic_indexShuffleTuple_eq_finAppend]

/-- Swapping the component tuples in `indexShuffleTuple` preserves order statistics. -/
theorem orderStatistic_indexShuffleTuple_comm {m n : ℕ} (I J : Finset ℕ) (x : Fin m → α)
    (y : Fin n → α) (k : Fin (m + n)) :
    TauCeti.orderStatistic k (indexShuffleTuple I x y) =
      TauCeti.orderStatistic (k.cast (Nat.add_comm m n)) (indexShuffleTuple J y x) := by
  have hperm1 : (List.ofFn (indexShuffleTuple I x y)).Perm
      (List.ofFn (indexShuffleTuple J y x)) := by
    rw [ofFn_indexShuffleTuple, ofFn_indexShuffleTuple]
    exact ((PaperLib.List.indexShuffle_perm_append I (List.ofFn x) (List.ofFn y)).trans
      List.perm_append_comm).trans
      (PaperLib.List.indexShuffle_perm_append J (List.ofFn y) (List.ofFn x)).symm
  have hcast : List.ofFn (indexShuffleTuple J y x) =
      List.ofFn (indexShuffleTuple J y x ∘ Fin.cast (Nat.add_comm m n)) := by
    apply List.ext_getElem <;> simp [Nat.add_comm]
  rw [hcast] at hperm1
  obtain ⟨σ, hσ⟩ := exists_perm_of_ofFn_perm hperm1
  rw [hσ, TauCeti.orderStatistic_comp_perm, orderStatistic_comp_cast]

/-- Applying a monotone map commutes with taking order statistics of `indexShuffleTuple`. -/
theorem orderStatistic_indexShuffleTuple_comp_of_monotone {β : Type*} [LinearOrder β] {m n : ℕ}
    (f : α → β) (hf : Monotone f) (I : Finset ℕ) (x : Fin m → α) (y : Fin n → α)
    (k : Fin (m + n)) :
    TauCeti.orderStatistic k (indexShuffleTuple I (f ∘ x) (f ∘ y)) =
      f (TauCeti.orderStatistic k (Fin.append x y)) := by
  rw [← indexShuffleTuple_map, TauCeti.orderStatistic_comp_of_monotone f hf,
    orderStatistic_indexShuffleTuple_eq_finAppend]

/-- The least order statistic of `indexShuffleTuple I x y` is the minimum of `Fin.append x y`. -/
theorem orderStatistic_indexShuffleTuple_zero {m n : ℕ} [NeZero (m + n)] (I : Finset ℕ)
    (x : Fin m → α) (y : Fin n → α) :
    TauCeti.orderStatistic 0 (indexShuffleTuple I x y) =
      Finset.univ.inf' Finset.univ_nonempty (Fin.append x y) := by
  rw [orderStatistic_indexShuffleTuple_eq_finAppend, TauCeti.orderStatistic_zero]

/-- The greatest order statistic of `indexShuffleTuple I x y` is the maximum of `Fin.append x y`. -/
theorem orderStatistic_indexShuffleTuple_last {m n : ℕ} [NeZero (m + n)] (I : Finset ℕ)
    (x : Fin m → α) (y : Fin n → α) :
    TauCeti.orderStatistic ⟨m + n - 1, Nat.sub_lt (NeZero.pos (m + n)) Nat.one_pos⟩
        (indexShuffleTuple I x y) =
      Finset.univ.sup' Finset.univ_nonempty (Fin.append x y) := by
  rw [orderStatistic_indexShuffleTuple_eq_finAppend]
  have hmn : m + n - 1 + 1 = m + n := Nat.sub_add_cancel (NeZero.pos (m + n))
  have hk : (⟨m + n - 1, Nat.sub_lt (NeZero.pos (m + n)) Nat.one_pos⟩ : Fin (m + n)) =
      (Fin.last (m + n - 1)).cast hmn := by ext; simp
  rw [hk, ← orderStatistic_comp_cast hmn (Fin.append x y) (Fin.last (m + n - 1)),
    TauCeti.orderStatistic_last]
  refine eq_of_forall_ge_iff fun t ↦ ?_
  simp only [Finset.sup'_le_iff, Finset.mem_univ, forall_true_left, Function.comp_apply]
  exact ⟨fun h i ↦ by simpa using h (i.cast hmn.symm), fun h i ↦ h (i.cast hmn)⟩

/-- Order-statistic invariance for `PaperLib.Set.indexShuffle`: any
`c ∈ PaperLib.Set.indexShuffle I A B` shares all order statistics with `a ++ b` for witnesses
`a ∈ A`, `b ∈ B`. -/
theorem orderStatistic_mem_setIndexShuffle {I : Finset ℕ} {A B : Set (List α)} {c : List α}
    (hc : c ∈ PaperLib.Set.indexShuffle I A B) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ hlen : c.length = (a ++ b).length, ∀ k : Fin c.length,
      TauCeti.orderStatistic k c.get = TauCeti.orderStatistic (k.cast hlen) (a ++ b).get := by
  rcases (PaperLib.Set.mem_indexShuffle_iff).mp hc with ⟨a, ha, b, hb, rfl⟩
  exact ⟨a, ha, b, hb, (PaperLib.List.indexShuffle_perm_append I a b).length_eq,
    fun k ↦ indexShuffle_orderStatistic_eq_append I a b k⟩

/-- Changing the shuffle index set on `PaperLib.Set.indexShuffle` preserves order statistics. -/
theorem orderStatistic_setIndexShuffle_indep {I J : Finset ℕ} {A B : Set (List α)} {c : List α}
    (hc : c ∈ PaperLib.Set.indexShuffle I A B) :
    ∃ d ∈ PaperLib.Set.indexShuffle J A B, ∃ hlen : c.length = d.length, ∀ k : Fin c.length,
      TauCeti.orderStatistic k c.get = TauCeti.orderStatistic (k.cast hlen) d.get := by
  rcases (PaperLib.Set.mem_indexShuffle_iff).mp hc with ⟨a, ha, b, hb, rfl⟩
  exact ⟨PaperLib.List.indexShuffle J a b,
    (PaperLib.Set.mem_indexShuffle_iff).mpr ⟨a, ha, b, hb, rfl⟩,
    by simp, fun k ↦ indexShuffle_orderStatistic_indep_indexSet I J a b k⟩

end ListAndTupleOrderStat

section CanonicalSortedMerge

section SublistAndIndexCongr

variable {α : Type*}

private theorem indexShuffleAux_congr_ge {pos : ℕ} {I J : Finset ℕ}
    (h : ∀ j, pos ≤ j → (j ∈ I ↔ j ∈ J)) :
    ∀ a b : List α,
      PaperLib.List.indexShuffleAux pos I a b = PaperLib.List.indexShuffleAux pos J a b
  | [], _ => by simp
  | _ :: _, [] => by simp
  | x :: xs, y :: ys => by
    rw [PaperLib.List.indexShuffleAux_cons_cons, PaperLib.List.indexShuffleAux_cons_cons]
    simp only [h pos le_rfl]
    have h1 : ∀ j, pos + 1 ≤ j → (j ∈ I ↔ j ∈ J) := fun j hj ↦ h j (by omega)
    split_ifs
    · exact congrArg (x :: ·) (indexShuffleAux_congr_ge h1 xs (y :: ys))
    · exact congrArg (y :: ·) (indexShuffleAux_congr_ge h1 (x :: xs) ys)

private theorem sublist_indexShuffleAux_left (pos : ℕ) (I : Finset ℕ) :
    ∀ a b : List α, List.Sublist a (PaperLib.List.indexShuffleAux pos I a b)
  | [], _ => List.nil_sublist _
  | _ :: _, [] => by simp
  | x :: xs, y :: ys => by
    rw [PaperLib.List.indexShuffleAux_cons_cons]; split_ifs
    · exact List.Sublist.cons_cons x (sublist_indexShuffleAux_left (pos + 1) I xs (y :: ys))
    · exact List.Sublist.cons y (sublist_indexShuffleAux_left (pos + 1) I (x :: xs) ys)

private theorem sublist_indexShuffleAux_right (pos : ℕ) (I : Finset ℕ) :
    ∀ a b : List α, List.Sublist b (PaperLib.List.indexShuffleAux pos I a b)
  | [], b => by simp
  | _ :: _, [] => List.nil_sublist _
  | x :: xs, y :: ys => by
    rw [PaperLib.List.indexShuffleAux_cons_cons]; split_ifs
    · exact List.Sublist.cons x (sublist_indexShuffleAux_right (pos + 1) I xs (y :: ys))
    · exact List.Sublist.cons_cons y (sublist_indexShuffleAux_right (pos + 1) I (x :: xs) ys)

/-- Both `a` and `b` are sublists of `PaperLib.List.indexShuffle I a b`. -/
theorem sublist_indexShuffle (I : Finset ℕ) (a b : List α) :
    List.Sublist a (PaperLib.List.indexShuffle I a b) ∧
      List.Sublist b (PaperLib.List.indexShuffle I a b) :=
  ⟨sublist_indexShuffleAux_left 1 I a b, sublist_indexShuffleAux_right 1 I a b⟩

private theorem card_Icc_inter_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (I : Finset ℕ) :
    (Finset.Icc 1 k₁ ∩ I).card ≤ (Finset.Icc 1 k₂ ∩ I).card :=
  Finset.card_le_card fun j hj ↦ by
    rw [Finset.mem_inter, Finset.mem_Icc] at hj ⊢; exact ⟨⟨hj.1.1, hj.1.2.trans hk⟩, hj.2⟩

private theorem card_Icc_sdiff_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (I : Finset ℕ) :
    (Finset.Icc 1 k₁ \ I).card ≤ (Finset.Icc 1 k₂ \ I).card :=
  Finset.card_le_card fun j hj ↦ by
    rw [Finset.mem_sdiff, Finset.mem_Icc] at hj ⊢; exact ⟨⟨hj.1.1, hj.1.2.trans hk⟩, hj.2⟩

end SublistAndIndexCongr

section MergeConstruction

variable {α : Type*} [LinearOrder α]

/-- Recursive worker constructing the canonical 1-based merge-shuffle index set from `pos`. -/
def mergeShuffleIndicesAux (pos : ℕ) : List α → List α → Finset ℕ
  | [], _ => ∅
  | x :: xs, [] => Finset.Ico pos (pos + (x :: xs).length)
  | x :: xs, y :: ys =>
    if x ≤ y then insert pos (mergeShuffleIndicesAux (pos + 1) xs (y :: ys))
    else mergeShuffleIndicesAux (pos + 1) (x :: xs) ys

/-- Canonical 1-based shuffle index set `I ⊆ Finset.Icc 1 (a.length + b.length)` with
`I.card = a.length` such that `PaperLib.List.indexShuffle I a b = a.merge b (· ≤ ·)`. -/
def mergeShuffleIndices (a b : List α) : Finset ℕ :=
  mergeShuffleIndicesAux 1 a b

/-- Definitional equation unfolding `mergeShuffleIndices`. -/
theorem mergeShuffleIndices_def (a b : List α) :
    mergeShuffleIndices a b = mergeShuffleIndicesAux 1 a b := by rfl

private theorem mem_mergeShuffleIndicesAux_bounds (pos : ℕ) :
    ∀ (a b : List α) (j : ℕ),
      j ∈ mergeShuffleIndicesAux pos a b → pos ≤ j ∧ j < pos + (a.length + b.length)
  | [], _, _, hj => by simp [mergeShuffleIndicesAux] at hj
  | _ :: _, [], j, hj => by
    simp only [mergeShuffleIndicesAux, Finset.mem_Ico] at hj; simpa using hj
  | x :: xs, y :: ys, j, hj => by
    simp only [mergeShuffleIndicesAux] at hj; split_ifs at hj
    · rcases Finset.mem_insert.mp hj with rfl | hj'
      · simp only [List.length_cons]; omega
      · have hb := mem_mergeShuffleIndicesAux_bounds (pos + 1) xs (y :: ys) j hj'
        simp only [List.length_cons] at hb ⊢; omega
    · have hb := mem_mergeShuffleIndicesAux_bounds (pos + 1) (x :: xs) ys j hj
      simp only [List.length_cons] at hb ⊢; omega

private theorem card_mergeShuffleIndicesAux (pos : ℕ) :
    ∀ a b : List α, (mergeShuffleIndicesAux pos a b).card = a.length
  | [], _ => by simp [mergeShuffleIndicesAux]
  | _ :: _, [] => by simp [mergeShuffleIndicesAux]
  | x :: xs, y :: ys => by
    simp only [mergeShuffleIndicesAux]; split_ifs
    · have hnot : pos ∉ mergeShuffleIndicesAux (pos + 1) xs (y :: ys) := fun hmem ↦ by
        have hb := mem_mergeShuffleIndicesAux_bounds (pos + 1) xs (y :: ys) pos hmem; omega
      rw [Finset.card_insert_of_notMem hnot, card_mergeShuffleIndicesAux (pos + 1) xs (y :: ys)]
      simp
    · exact card_mergeShuffleIndicesAux (pos + 1) (x :: xs) ys

private theorem indexShuffleAux_mergeShuffleIndicesAux (pos : ℕ) :
    ∀ a b : List α,
      PaperLib.List.indexShuffleAux pos (mergeShuffleIndicesAux pos a b) a b = a.merge b (· ≤ ·)
  | [], b => by simp [mergeShuffleIndicesAux, List.nil_merge]
  | x :: xs, [] => by simp [mergeShuffleIndicesAux, List.merge_right]
  | x :: xs, y :: ys => by
    rw [PaperLib.List.indexShuffleAux_cons_cons, List.cons_merge_cons]
    by_cases hxy : x ≤ y
    · have hcongr := indexShuffleAux_congr_ge (pos := pos + 1)
        (I := insert pos (mergeShuffleIndicesAux (pos + 1) xs (y :: ys)))
        (J := mergeShuffleIndicesAux (pos + 1) xs (y :: ys))
        (fun j hj ↦ by simp [Finset.mem_insert, show j ≠ pos by omega]) xs (y :: ys)
      simp only [mergeShuffleIndicesAux, hxy, ↓reduceIte, Finset.mem_insert_self,
        decide_eq_true_eq]
      rw [hcongr, indexShuffleAux_mergeShuffleIndicesAux (pos + 1) xs (y :: ys)]
    · have hnot : pos ∉ mergeShuffleIndicesAux (pos + 1) (x :: xs) ys := fun hmem ↦ by
        have hb := mem_mergeShuffleIndicesAux_bounds (pos + 1) (x :: xs) ys pos hmem; omega
      simp only [mergeShuffleIndicesAux, hxy, ↓reduceIte, hnot, decide_eq_true_eq]
      rw [indexShuffleAux_mergeShuffleIndicesAux (pos + 1) (x :: xs) ys]

/-- `mergeShuffleIndices a b` lies inside `Finset.Icc 1 (a.length + b.length)`. -/
theorem mergeShuffleIndices_subset (a b : List α) :
    mergeShuffleIndices a b ⊆ Finset.Icc 1 (a.length + b.length) := fun j hj ↦ by
  have hb := mem_mergeShuffleIndicesAux_bounds 1 a b j hj; rw [Finset.mem_Icc]; omega

/-- `mergeShuffleIndices a b` has cardinality `a.length`. -/
@[simp]
theorem card_mergeShuffleIndices (a b : List α) : (mergeShuffleIndices a b).card = a.length :=
  card_mergeShuffleIndicesAux 1 a b

/-- `PaperLib.List.indexShuffle (mergeShuffleIndices a b) a b` equals `a.merge b (· ≤ ·)`. -/
theorem indexShuffle_mergeShuffleIndices (a b : List α) :
    PaperLib.List.indexShuffle (mergeShuffleIndices a b) a b = a.merge b (· ≤ ·) :=
  indexShuffleAux_mergeShuffleIndicesAux 1 a b

/-- When `a` and `b` are sorted, `PaperLib.List.indexShuffle (mergeShuffleIndices a b) a b` is
sorted. -/
theorem sortedLE_indexShuffle_mergeShuffleIndices {a b : List α} (ha : a.SortedLE)
    (hb : b.SortedLE) : (PaperLib.List.indexShuffle (mergeShuffleIndices a b) a b).SortedLE := by
  rw [indexShuffle_mergeShuffleIndices]; exact sortedLE_merge_of_sortedLE ha hb

/-- Existence of a canonical shuffle index set realizing `a.merge b (· ≤ ·)`. -/
theorem exists_indexShuffle_eq_merge (a b : List α) :
    ∃ I : Finset ℕ, I ⊆ Finset.Icc 1 (a.length + b.length) ∧ I.card = a.length ∧
      PaperLib.List.indexShuffle I a b = a.merge b (· ≤ ·) :=
  ⟨mergeShuffleIndices a b, mergeShuffleIndices_subset a b,
    card_mergeShuffleIndices a b, indexShuffle_mergeShuffleIndices a b⟩

/-- Existence of a canonical sorted-merge shuffle index set when `a` and `b` are sorted. -/
theorem exists_sortedLE_indexShuffle {a b : List α} (ha : a.SortedLE) (hb : b.SortedLE) :
    ∃ I : Finset ℕ, I ⊆ Finset.Icc 1 (a.length + b.length) ∧ I.card = a.length ∧
      (PaperLib.List.indexShuffle I a b).SortedLE :=
  ⟨mergeShuffleIndices a b, mergeShuffleIndices_subset a b,
    card_mergeShuffleIndices a b, sortedLE_indexShuffle_mergeShuffleIndices ha hb⟩

/-- Characterization of when `PaperLib.List.indexShuffle I a b` is sorted: iff `a` and `b` are
sorted and `PaperLib.List.indexShuffle I a b = a.merge b (· ≤ ·)`. -/
theorem sortedLE_indexShuffle_iff (I : Finset ℕ) (a b : List α) :
    (PaperLib.List.indexShuffle I a b).SortedLE ↔
      a.SortedLE ∧ b.SortedLE ∧ PaperLib.List.indexShuffle I a b = a.merge b (· ≤ ·) := by
  constructor
  · intro hs
    have ha := (hs.pairwise.sublist (sublist_indexShuffle I a b).1).sortedLE
    have hb := (hs.pairwise.sublist (sublist_indexShuffle I a b).2).sortedLE
    have hperm : (PaperLib.List.indexShuffle I a b).Perm (a.merge b (· ≤ ·)) :=
      (PaperLib.List.indexShuffle_perm_append I a b).trans (List.merge_perm_append _).symm
    exact ⟨ha, hb, hperm.eq_of_sortedLE hs (sortedLE_merge_of_sortedLE ha hb)⟩
  · rintro ⟨ha, hb, heq⟩; rw [heq]; exact sortedLE_merge_of_sortedLE ha hb

/-- For sorted `a` and `b`, `PaperLib.List.indexShuffle I a b` is sorted iff it equals
`a.merge b (· ≤ ·)`. -/
theorem sortedLE_indexShuffle_iff_eq_merge {I : Finset ℕ} {a b : List α}
    (ha : a.SortedLE) (hb : b.SortedLE) :
    (PaperLib.List.indexShuffle I a b).SortedLE ↔
      PaperLib.List.indexShuffle I a b = a.merge b (· ≤ ·) := by
  rw [sortedLE_indexShuffle_iff]; exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨ha, hb, h⟩⟩

private theorem next_mem_diff_Icc {N k : ℕ} {T : Finset ℕ}
    (hsub : T ⊆ Finset.Icc 1 N) (hnot : k + 1 ∉ T)
    (hcard : (Finset.Icc 1 k ∩ T).card < T.card) :
    ∃ k₂, k < k₂ ∧ k₂ < N ∧ k₂ + 1 ∈ T ∧ Finset.Icc 1 k₂ ∩ T = Finset.Icc 1 k ∩ T := by
  have hne : (T \ Finset.Icc 1 k).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
    have hle := Finset.card_le_card (Finset.subset_inter hne (Subset.refl T)); omega
  let m := (T \ Finset.Icc 1 k).min' hne
  have hm_mem := Finset.min'_mem (T \ Finset.Icc 1 k) hne
  have hmT := (Finset.mem_sdiff.mp hm_mem).1
  have hm_icc := Finset.mem_Icc.mp (hsub hmT)
  have hm_ne : m ≠ k + 1 := fun h ↦ hnot (by change m ∈ T at hmT; rw [← h]; exact hmT)
  have hm_gt : k + 1 < m := by
    have hm_not := (Finset.mem_sdiff.mp hm_mem).2
    simp only [Finset.mem_Icc, not_and, not_le] at hm_not; have := hm_not hm_icc.1; omega
  refine ⟨m - 1, by omega, by omega, by simpa [show m - 1 + 1 = m by omega] using hmT, ?_⟩
  ext j; simp only [Finset.mem_inter, Finset.mem_Icc]
  refine ⟨fun ⟨⟨hj1, hjm⟩, hjT⟩ ↦ ⟨⟨hj1, ?_⟩, hjT⟩,
    fun ⟨⟨hj1, hjk⟩, hjT⟩ ↦ ⟨⟨hj1, by omega⟩, hjT⟩⟩
  by_contra hjk
  have hmj := Finset.min'_le (T \ Finset.Icc 1 k) j
    (Finset.mem_sdiff.mpr ⟨hjT, fun hc ↦ hjk (Finset.mem_Icc.mp hc).2⟩)
  change m ≤ j at hmj; omega

private theorem inter_Icc_sdiff_eq {k N : ℕ} (hk : k ≤ N) (I : Finset ℕ) :
    Finset.Icc 1 k ∩ (Finset.Icc 1 N \ I) = Finset.Icc 1 k \ I := by
  ext j; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_Icc]
  exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, ⟨⟨h.1.1, h.1.2.trans hk⟩, h.2⟩⟩⟩

/-- Positional cross-comparison characterization of when `PaperLib.List.indexShuffle I a b` is
sorted under `I ⊆ Finset.Icc 1 (a.length + b.length)` and `I.card = a.length`. -/
theorem sortedLE_indexShuffle_iff_cross {I : Finset ℕ} {a b : List α}
    (hsub : I ⊆ Finset.Icc 1 (a.length + b.length)) (hcard : I.card = a.length) :
    (PaperLib.List.indexShuffle I a b).SortedLE ↔
      a.SortedLE ∧ b.SortedLE ∧
      (∀ k : ℕ, k < a.length + b.length → k + 1 ∈ I →
        ∀ (hB : (Finset.Icc 1 k \ I).card < b.length)
          (hA : (Finset.Icc 1 k ∩ I).card < a.length),
          a[(Finset.Icc 1 k ∩ I).card]'hA ≤ b[(Finset.Icc 1 k \ I).card]'hB) ∧
      (∀ k : ℕ, k < a.length + b.length → k + 1 ∉ I →
        ∀ (hA : (Finset.Icc 1 k ∩ I).card < a.length)
          (hB : (Finset.Icc 1 k \ I).card < b.length),
          b[(Finset.Icc 1 k \ I).card]'hB ≤ a[(Finset.Icc 1 k ∩ I).card]'hA) := by
  constructor
  · intro hs
    refine ⟨(hs.pairwise.sublist (sublist_indexShuffle I a b).1).sortedLE,
      (hs.pairwise.sublist (sublist_indexShuffle I a b).2).sortedLE, ?_, ?_⟩
    · intro k hk hmem hB _
      let T : Finset ℕ := Finset.Icc 1 (a.length + b.length) \ I
      have hTc : T.card = b.length := by
        have hs1 : T.card + I.card = (Finset.Icc 1 (a.length + b.length)).card := by
          rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_left,
            Finset.sdiff_union_of_subset hsub]
        rw [Nat.card_Icc] at hs1; omega
      obtain ⟨k₂, hkk₂, hk₂, hk₂T, hinter⟩ := next_mem_diff_Icc Finset.sdiff_subset
        (fun h ↦ (Finset.mem_sdiff.mp h).2 hmem) (by rw [inter_Icc_sdiff_eq hk.le, hTc]; exact hB)
      have hsdiff : Finset.Icc 1 k₂ \ I = Finset.Icc 1 k \ I := by
        rw [← inter_Icc_sdiff_eq hk₂.le, ← inter_Icc_sdiff_eq hk.le]; exact hinter
      have hle := hs.getElem_le_getElem_of_le (hi := by simp [hk]) (hj := by simp [hk₂]) hkk₂.le
      rw [(PaperLib.List.getElem_indexShuffle_of_mem hsub hcard hk hmem).2,
        (PaperLib.List.getElem_indexShuffle_of_notMem hsub hcard hk₂
          (Finset.mem_sdiff.mp hk₂T).2).2] at hle
      simpa [hsdiff] using hle
    · intro k hk hnot hA _
      obtain ⟨k₂, hkk₂, hk₂, hk₂_mem, hinter⟩ := next_mem_diff_Icc hsub hnot (by omega)
      have hle := hs.getElem_le_getElem_of_le (hi := by simp [hk]) (hj := by simp [hk₂]) hkk₂.le
      rw [(PaperLib.List.getElem_indexShuffle_of_notMem hsub hcard hk hnot).2,
        (PaperLib.List.getElem_indexShuffle_of_mem hsub hcard hk₂ hk₂_mem).2] at hle
      simpa [hinter] using hle
  · rintro ⟨ha, hb, hAB, hBA⟩
    rw [List.sortedLE_iff_getElem_le_getElem_of_le]
    intro k₁ k₂ hk₁ hk₂ hk₁₂
    have hk₁' : k₁ < a.length + b.length := by simpa using hk₁
    have hk₂' : k₂ < a.length + b.length := by simpa using hk₂
    by_cases h1 : k₁ + 1 ∈ I <;> by_cases h2 : k₂ + 1 ∈ I
    · rw [(PaperLib.List.getElem_indexShuffle_of_mem hsub hcard hk₁' h1).2,
        (PaperLib.List.getElem_indexShuffle_of_mem hsub hcard hk₂' h2).2]
      exact ha.getElem_le_getElem_of_le (card_Icc_inter_mono hk₁₂ I)
    · have hB1 := lt_of_le_of_lt (card_Icc_sdiff_mono hk₁₂ I)
        (PaperLib.List.getElem_indexShuffle_of_notMem hsub hcard hk₂' h2).1
      rw [(PaperLib.List.getElem_indexShuffle_of_mem hsub hcard hk₁' h1).2,
        (PaperLib.List.getElem_indexShuffle_of_notMem hsub hcard hk₂' h2).2]
      exact (hAB k₁ hk₁' h1 hB1
        (PaperLib.List.getElem_indexShuffle_of_mem hsub hcard hk₁' h1).1).trans
        (hb.getElem_le_getElem_of_le (card_Icc_sdiff_mono hk₁₂ I))
    · have hA1 := lt_of_le_of_lt (card_Icc_inter_mono hk₁₂ I)
        (PaperLib.List.getElem_indexShuffle_of_mem hsub hcard hk₂' h2).1
      rw [(PaperLib.List.getElem_indexShuffle_of_notMem hsub hcard hk₁' h1).2,
        (PaperLib.List.getElem_indexShuffle_of_mem hsub hcard hk₂' h2).2]
      exact (hBA k₁ hk₁' h1 hA1
        (PaperLib.List.getElem_indexShuffle_of_notMem hsub hcard hk₁' h1).1).trans
        (ha.getElem_le_getElem_of_le (card_Icc_inter_mono hk₁₂ I))
    · rw [(PaperLib.List.getElem_indexShuffle_of_notMem hsub hcard hk₁' h1).2,
        (PaperLib.List.getElem_indexShuffle_of_notMem hsub hcard hk₂' h2).2]
      exact hb.getElem_le_getElem_of_le (card_Icc_sdiff_mono hk₁₂ I)

end MergeConstruction

section DisjointUniqueness

/-- Injectivity of the shuffle index set for lists with disjoint elements. -/
theorem indexShuffle_indexSet_inj_of_disjoint {α : Type*} {a b : List α} (hdisj : a.Disjoint b)
    {I J : Finset ℕ}
    (hI_sub : I ⊆ Finset.Icc 1 (a.length + b.length)) (hI_card : I.card = a.length)
    (hJ_sub : J ⊆ Finset.Icc 1 (a.length + b.length)) (hJ_card : J.card = a.length)
    (heq : PaperLib.List.indexShuffle I a b = PaperLib.List.indexShuffle J a b) : I = J := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    have hbounds := Finset.mem_Icc.mp (hI_sub hx)
    have hkx : x - 1 < a.length + b.length := by omega
    have hsucc : (x - 1) + 1 = x := by omega
    by_contra hxJ
    obtain ⟨hidxI, heqI⟩ :=
      PaperLib.List.getElem_indexShuffle_of_mem hI_sub hI_card hkx (hsucc ▸ hx)
    obtain ⟨_, heqJ⟩ :=
      PaperLib.List.getElem_indexShuffle_of_notMem hJ_sub hJ_card hkx (hsucc ▸ hxJ)
    have helem : (PaperLib.List.indexShuffle I a b)[x - 1]'(by simp [hkx]) =
        (PaperLib.List.indexShuffle J a b)[x - 1]'(by simp [hkx]) := by congr 1
    rw [heqI, heqJ] at helem
    have hmemA : a[(Finset.Icc 1 (x - 1) ∩ I).card]'hidxI ∈ a := List.getElem_mem _
    rw [helem] at hmemA; exact hdisj hmemA (List.getElem_mem _)
  · rw [hI_card, hJ_card]

variable {α : Type*} [LinearOrder α]

/-- For sorted disjoint `a` and `b`, `mergeShuffleIndices a b` is the unique sorted shuffle set. -/
theorem eq_mergeShuffleIndices_of_sortedLE_of_disjoint {a b : List α}
    (ha : a.SortedLE) (hb : b.SortedLE) (hdisj : a.Disjoint b)
    {I : Finset ℕ} (hsub : I ⊆ Finset.Icc 1 (a.length + b.length)) (hcard : I.card = a.length)
    (hsorted : (PaperLib.List.indexShuffle I a b).SortedLE) : I = mergeShuffleIndices a b := by
  apply indexShuffle_indexSet_inj_of_disjoint hdisj hsub hcard
    (mergeShuffleIndices_subset a b) (card_mergeShuffleIndices a b)
  rw [(sortedLE_indexShuffle_iff_eq_merge ha hb).mp hsorted, indexShuffle_mergeShuffleIndices]

/-- Existence and uniqueness of a sorted-merge shuffle index set for sorted disjoint lists. -/
theorem existsUnique_sortedLE_indexShuffle_of_disjoint {a b : List α}
    (ha : a.SortedLE) (hb : b.SortedLE) (hdisj : a.Disjoint b) :
    ∃! I : Finset ℕ, I ⊆ Finset.Icc 1 (a.length + b.length) ∧ I.card = a.length ∧
      (PaperLib.List.indexShuffle I a b).SortedLE := by
  refine ⟨mergeShuffleIndices a b, ⟨mergeShuffleIndices_subset a b,
    card_mergeShuffleIndices a b, sortedLE_indexShuffle_mergeShuffleIndices ha hb⟩, ?_⟩
  rintro I ⟨hsub, hcard, hsorted⟩
  exact eq_mergeShuffleIndices_of_sortedLE_of_disjoint ha hb hdisj hsub hcard hsorted

/-- Tuple-level sorted-merge shuffle existence for monotone tuples `x` and `y`. -/
theorem exists_monotone_indexShuffleTuple {m n : ℕ} {x : Fin m → α} {y : Fin n → α}
    (hx : Monotone x) (hy : Monotone y) :
    ∃ I : Finset ℕ, I ⊆ Finset.Icc 1 (m + n) ∧ I.card = m ∧
      Monotone (indexShuffleTuple I x y) ∧
      List.ofFn (indexShuffleTuple I x y) = (List.ofFn x).merge (List.ofFn y) (· ≤ ·) := by
  refine ⟨mergeShuffleIndices (List.ofFn x) (List.ofFn y),
    by simpa using mergeShuffleIndices_subset (List.ofFn x) (List.ofFn y),
    by simp [card_mergeShuffleIndices], ?_, ?_⟩
  · rw [← List.sortedLE_ofFn_iff, ofFn_indexShuffleTuple]
    exact sortedLE_indexShuffle_mergeShuffleIndices hx.sortedLE_ofFn hy.sortedLE_ofFn
  · rw [ofFn_indexShuffleTuple, indexShuffle_mergeShuffleIndices]

/-- Tuple-level uniqueness of a sorted-merge shuffle index set under disjoint entries. -/
theorem existsUnique_monotone_indexShuffleTuple_of_disjoint {m n : ℕ}
    {x : Fin m → α} {y : Fin n → α} (hx : Monotone x) (hy : Monotone y)
    (hdisj : ∀ i j, x i ≠ y j) :
    ∃! I : Finset ℕ, I ⊆ Finset.Icc 1 (m + n) ∧ I.card = m ∧
      Monotone (indexShuffleTuple I x y) := by
  have hlistDisj : (List.ofFn x).Disjoint (List.ofFn y) := by
    intro a ha hb; rw [List.mem_ofFn] at ha hb
    rcases ha with ⟨i, rfl⟩; rcases hb with ⟨j, hj⟩; exact hdisj i j hj.symm
  simpa only [List.length_ofFn, ← List.sortedLE_ofFn_iff, ofFn_indexShuffleTuple] using
    existsUnique_sortedLE_indexShuffle_of_disjoint hx.sortedLE_ofFn hy.sortedLE_ofFn hlistDisj

end DisjointUniqueness

end CanonicalSortedMerge

section OrderStatSpacings

noncomputable section

/-- The consecutive spacings of the order statistics of `x : Fin n → R` inside `[lo, hi]`. -/
def orderStatisticSpacings {R : Type*} [AddCommGroup R] [LinearOrder R] {n : ℕ}
    (lo hi : R) (x : Fin n → R) : Fin (n + 1) → R :=
  TauCeti.tupleSpacings lo hi fun k ↦ TauCeti.orderStatistic k x

section SpacingCore

variable {R : Type*} [AddCommGroup R] [LinearOrder R] {n : ℕ}

/-- Definitional equation unfolding `orderStatisticSpacings`. -/
theorem orderStatisticSpacings_def (lo hi : R) (x : Fin n → R) :
    orderStatisticSpacings lo hi x =
      TauCeti.tupleSpacings lo hi fun k ↦ TauCeti.orderStatistic k x := by rfl

/-- Applied definitional equation for `orderStatisticSpacings`. -/
@[simp]
theorem orderStatisticSpacings_apply (lo hi : R) (x : Fin n → R) (i : Fin (n + 1)) :
    orderStatisticSpacings lo hi x i =
      TauCeti.tupleSpacings lo hi (fun k ↦ TauCeti.orderStatistic k x) i := by rfl

/-- Expanded successive-difference formula for `orderStatisticSpacings`. -/
theorem orderStatisticSpacings_apply_sub (lo hi : R) (x : Fin n → R) (i : Fin (n + 1)) :
    orderStatisticSpacings lo hi x i =
      (Fin.cons lo (Fin.snoc (fun k ↦ TauCeti.orderStatistic k x) hi) : Fin (n + 2) → R)
          i.succ -
        (Fin.cons lo (Fin.snoc (fun k ↦ TauCeti.orderStatistic k x) hi) : Fin (n + 2) → R)
          i.castSucc :=
  TauCeti.tupleSpacings_apply lo hi (fun k ↦ TauCeti.orderStatistic k x) i

/-- Permutation invariance of `orderStatisticSpacings`. -/
@[simp]
theorem orderStatisticSpacings_comp_perm (lo hi : R) (x : Fin n → R) (σ : Equiv.Perm (Fin n)) :
    orderStatisticSpacings lo hi (x ∘ σ) = orderStatisticSpacings lo hi x := by
  simp only [orderStatisticSpacings_def]; congr 1; ext k
  exact TauCeti.orderStatistic_comp_perm k x σ

omit [AddCommGroup R] in
private theorem monotone_orderStatistic_eval (x : Fin n → R) :
    Monotone fun k ↦ TauCeti.orderStatistic k x := by
  intro i j hij; dsimp only; rw [TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
  exact Tuple.monotone_sort x hij

/-- Nonnegativity of all order-statistic spacings when `lo ≤ hi` and entries lie in `[lo, hi]`. -/
theorem orderStatisticSpacings_nonneg [IsOrderedAddMonoid R] {lo hi : R} (hle : lo ≤ hi)
    {x : Fin n → R} (hlo : ∀ i, lo ≤ x i) (hhi : ∀ i, x i ≤ hi) (i : Fin (n + 1)) :
    0 ≤ orderStatisticSpacings lo hi x i := by
  cases n with
  | zero => rw [orderStatisticSpacings_apply, TauCeti.tupleSpacings_empty]; exact sub_nonneg.mpr hle
  | succ m =>
    rw [orderStatisticSpacings_apply]
    induction i using Fin.cases with
    | zero => rw [TauCeti.tupleSpacings_zero, sub_nonneg, TauCeti.orderStatistic_def]; exact hlo _
    | succ j =>
      induction j using Fin.lastCases with
      | last =>
        change 0 ≤ TauCeti.tupleSpacings lo hi (fun k ↦ TauCeti.orderStatistic k x)
          (Fin.last (m + 1))
        rw [TauCeti.tupleSpacings_last, sub_nonneg, TauCeti.orderStatistic_def]; exact hhi _
      | cast k =>
        rw [TauCeti.tupleSpacings_castSucc_succ, sub_nonneg]
        exact monotone_orderStatistic_eval x (Fin.castSucc_le_succ k)

/-- Nonnegativity of `orderStatisticSpacings` for a nonempty tuple with entries in `[lo, hi]`. -/
theorem orderStatisticSpacings_nonneg_of_neZero [IsOrderedAddMonoid R] [NeZero n]
    {lo hi : R} {x : Fin n → R} (hlo : ∀ i, lo ≤ x i) (hhi : ∀ i, x i ≤ hi)
    (i : Fin (n + 1)) : 0 ≤ orderStatisticSpacings lo hi x i :=
  orderStatisticSpacings_nonneg ((hlo 0).trans (hhi 0)) hlo hhi i

end SpacingCore

section ShuffleSpacings

variable {R : Type*} [AddCommGroup R] [LinearOrder R] {m n : ℕ}

/-- Consecutive order-statistic spacings of `indexShuffleTuple I x y` equal those of
`Fin.append x y`. -/
theorem tupleSpacings_orderStatistic_indexShuffleTuple_eq (lo hi : R) (I : Finset ℕ)
    (x : Fin m → R) (y : Fin n → R) :
    TauCeti.tupleSpacings lo hi (fun k ↦ TauCeti.orderStatistic k (indexShuffleTuple I x y)) =
      TauCeti.tupleSpacings lo hi (fun k ↦ TauCeti.orderStatistic k (Fin.append x y)) := by
  congr 1; ext k; exact orderStatistic_indexShuffleTuple_eq_finAppend I x y k

/-- Prefix sum of order-statistic spacings of `indexShuffleTuple I x y` over `Finset.Iic r`. -/
theorem sum_Iic_tupleSpacings_orderStatistic_indexShuffleTuple (lo hi : R) (I : Finset ℕ)
    (x : Fin m → R) (y : Fin n → R) (r : Fin (m + n + 1)) :
    ∑ j ∈ Finset.Iic r, TauCeti.tupleSpacings lo hi
        (fun k ↦ TauCeti.orderStatistic k (indexShuffleTuple I x y)) j =
      (Fin.snoc (fun k ↦ TauCeti.orderStatistic k (Fin.append x y)) hi : Fin (m + n + 1) → R) r -
        lo := by
  rw [tupleSpacings_orderStatistic_indexShuffleTuple_eq, TauCeti.sum_Iic_tupleSpacings]

/-- Range sum of order-statistic spacings of `indexShuffleTuple I x y` over `Finset.Ioc r₁ r₂`. -/
theorem sum_Ioc_tupleSpacings_orderStatistic_indexShuffleTuple (lo hi : R) (I : Finset ℕ)
    (x : Fin m → R) (y : Fin n → R) {r₁ r₂ : Fin (m + n + 1)} (hr : r₁ ≤ r₂) :
    ∑ j ∈ Finset.Ioc r₁ r₂, TauCeti.tupleSpacings lo hi
        (fun k ↦ TauCeti.orderStatistic k (indexShuffleTuple I x y)) j =
      (Fin.snoc (fun k ↦ TauCeti.orderStatistic k (Fin.append x y)) hi : Fin (m + n + 1) → R) r₂ -
        (Fin.snoc (fun k ↦ TauCeti.orderStatistic k (Fin.append x y)) hi :
          Fin (m + n + 1) → R) r₁ := by
  have hdisj : _root_.Disjoint (Finset.Iic r₁) (Finset.Ioc r₁ r₂) := Finset.disjoint_left.mpr
    fun j hj1 hj2 ↦ (Finset.mem_Ioc.mp hj2).1.not_ge (Finset.mem_Iic.mp hj1)
  have hsum : ∑ j ∈ Finset.Iic r₁, TauCeti.tupleSpacings lo hi
        (fun k ↦ TauCeti.orderStatistic k (indexShuffleTuple I x y)) j +
      ∑ j ∈ Finset.Ioc r₁ r₂, TauCeti.tupleSpacings lo hi
        (fun k ↦ TauCeti.orderStatistic k (indexShuffleTuple I x y)) j =
      ∑ j ∈ Finset.Iic r₂, TauCeti.tupleSpacings lo hi
        (fun k ↦ TauCeti.orderStatistic k (indexShuffleTuple I x y)) j := by
    rw [← Finset.sum_union hdisj, Finset.Iic_union_Ioc_eq_Iic hr]
  rw [eq_sub_of_add_eq' hsum, sum_Iic_tupleSpacings_orderStatistic_indexShuffleTuple,
    sum_Iic_tupleSpacings_orderStatistic_indexShuffleTuple, sub_sub_sub_cancel_right]

/-- Shuffle-permutation invariance of order-statistic consecutive spacings and prefix/full
telescoping range sums via `TauCeti.sum_Iic_tupleSpacings` and `TauCeti.sum_tupleSpacings`. -/
theorem indexShuffle_permInvariant_spacingSum (lo hi : R) (x : Fin m → R) (y : Fin n → R)
    (I J : Finset ℕ) (r : Fin (m + n + 1)) :
    orderStatisticSpacings lo hi (indexShuffleTuple I x y) =
      orderStatisticSpacings lo hi (indexShuffleTuple J x y) ∧
    ∑ j ∈ Finset.Iic r, orderStatisticSpacings lo hi (indexShuffleTuple I x y) j =
      ∑ j ∈ Finset.Iic r, orderStatisticSpacings lo hi (indexShuffleTuple J x y) j ∧
    ∑ j ∈ Finset.Iic r, orderStatisticSpacings lo hi (indexShuffleTuple I x y) j =
      (Fin.snoc (fun k ↦ TauCeti.orderStatistic k (Fin.append x y)) hi : Fin (m + n + 1) → R) r -
        lo ∧
    ∑ j : Fin (m + n + 1), orderStatisticSpacings lo hi (indexShuffleTuple I x y) j =
      ∑ j : Fin (m + n + 1), orderStatisticSpacings lo hi (indexShuffleTuple J x y) j ∧
    ∑ j : Fin (m + n + 1), orderStatisticSpacings lo hi (indexShuffleTuple I x y) j = hi - lo := by
  have hsp : orderStatisticSpacings lo hi (indexShuffleTuple I x y) =
      orderStatisticSpacings lo hi (indexShuffleTuple J x y) := by
    rw [orderStatisticSpacings_def, orderStatisticSpacings_def,
      tupleSpacings_orderStatistic_indexShuffleTuple_eq,
      tupleSpacings_orderStatistic_indexShuffleTuple_eq]
  have hprefI := sum_Iic_tupleSpacings_orderStatistic_indexShuffleTuple lo hi I x y r
  have hfullI := TauCeti.sum_tupleSpacings lo hi
    (fun k ↦ TauCeti.orderStatistic k (indexShuffleTuple I x y))
  have hfullJ := TauCeti.sum_tupleSpacings lo hi
    (fun k ↦ TauCeti.orderStatistic k (indexShuffleTuple J x y))
  exact ⟨hsp, by rw [hsp], by simpa only [orderStatisticSpacings_apply] using hprefI,
    by simpa only [orderStatisticSpacings_apply] using hfullI.trans hfullJ.symm,
    by simpa only [orderStatisticSpacings_apply] using hfullI⟩

/-- Sorted-merge prefix spacing telescoping for monotone tuples `x` and `y`. -/
theorem sum_Iic_orderStatisticSpacings_eq_sortedMerge (lo hi : R) (I : Finset ℕ)
    {x : Fin m → R} {y : Fin n → R} (hx : Monotone x) (hy : Monotone y)
    (r : Fin (m + n + 1)) :
    ∑ j ∈ Finset.Iic r, orderStatisticSpacings lo hi (indexShuffleTuple I x y) j =
      (Fin.snoc (fun k : Fin (m + n) ↦
          ((List.ofFn x).merge (List.ofFn y) (· ≤ ·)).get
            (k.cast (by simp [List.length_merge])))
        hi : Fin (m + n + 1) → R) r - lo := by
  have hord : (fun k : Fin (m + n) ↦ TauCeti.orderStatistic k (Fin.append x y)) =
      fun k : Fin (m + n) ↦ ((List.ofFn x).merge (List.ofFn y) (· ≤ ·)).get
        (k.cast (by simp [List.length_merge])) := by
    ext k
    have hsorted := indexShuffle_sortedLists_orderStatistic I hx.sortedLE_ofFn hy.sortedLE_ofFn
      (k.cast (by simp))
    have h1 : TauCeti.orderStatistic (k.cast (by simp))
          (PaperLib.List.indexShuffle I (List.ofFn x) (List.ofFn y)).get =
        TauCeti.orderStatistic k (indexShuffleTuple I x y) := by
      rw [← orderStatistic_comp_cast (by simp)]; rfl
    rw [← orderStatistic_indexShuffleTuple_eq_finAppend I x y k, ← h1, hsorted]; rfl
  rw [(indexShuffle_permInvariant_spacingSum lo hi x y I I r).2.2.1, hord]

/-- Sorted-merge prefix spacing telescoping for sorted lists `a` and `b`. -/
theorem sum_Iic_sortedLists_indexShuffle_spacing (lo hi : R) (I : Finset ℕ)
    {a b : List R} (ha : a.SortedLE) (hb : b.SortedLE) (r : Fin (a.length + b.length + 1)) :
    ∑ j ∈ Finset.Iic r, TauCeti.tupleSpacings lo hi (fun k : Fin (a.length + b.length) ↦
        TauCeti.orderStatistic (k.cast (PaperLib.List.length_indexShuffle I a b).symm)
          (PaperLib.List.indexShuffle I a b).get) j =
      (Fin.snoc (fun k : Fin (a.length + b.length) ↦
          (a.merge b (· ≤ ·)).get
            (k.cast (List.length_merge (fun x y : R ↦ decide (x ≤ y)) a b).symm))
        hi : Fin (a.length + b.length + 1) → R) r - lo := by
  rw [TauCeti.sum_Iic_tupleSpacings]; congr 2; ext k
  exact indexShuffle_sortedLists_orderStatistic I ha hb
    (k.cast (PaperLib.List.length_indexShuffle I a b).symm)

end ShuffleSpacings

end

end OrderStatSpacings

section Witnesses

private theorem finFourSpacing_shuffleMerge_witness :
    let x : Fin 2 → ℤ := ![1, 5]; let y : Fin 2 → ℤ := ![2, 8]
    let I₁ : Finset ℕ := {1, 3}; let I₂ : Finset ℕ := {2, 4}
    indexShuffleTuple I₁ x y = ![1, 2, 5, 8] ∧
    indexShuffleTuple I₂ x y = ![2, 1, 8, 5] ∧
    List.ofFn (indexShuffleTuple I₁ x y) = (List.ofFn x).merge (List.ofFn y) (· ≤ ·) ∧
    (fun k ↦ TauCeti.orderStatistic k (indexShuffleTuple I₁ x y)) = ![1, 2, 5, 8] ∧
    (fun k ↦ TauCeti.orderStatistic k (indexShuffleTuple I₂ x y)) = ![1, 2, 5, 8] ∧
    orderStatisticSpacings (0 : ℤ) 10 (indexShuffleTuple I₁ x y) = ![1, 1, 3, 3, 2] ∧
    orderStatisticSpacings (0 : ℤ) 10 (indexShuffleTuple I₂ x y) = ![1, 1, 3, 3, 2] ∧
    (∀ r : Fin 5,
      ∑ j ∈ Finset.Iic r, orderStatisticSpacings (0 : ℤ) 10 (indexShuffleTuple I₂ x y) j =
        (Fin.snoc (![1, 2, 5, 8] : Fin 4 → ℤ) 10 : Fin 5 → ℤ) r - 0) ∧
    (∑ j : Fin 5, orderStatisticSpacings (0 : ℤ) 10 (indexShuffleTuple I₂ x y) j = 10) ∧
    TauCeti.tupleSpacings (0 : ℤ) 10 (indexShuffleTuple I₂ x y) 1 = -1 ∧
    TauCeti.tupleSpacings (0 : ℤ) 10 (indexShuffleTuple I₂ x y) 1 < 0 := by
  intro x y I₁ I₂
  have h1 : indexShuffleTuple I₁ x y = ![1, 2, 5, 8] := by
    apply List.ofFn_injective; rw [ofFn_indexShuffleTuple]
    simp [x, y, I₁, List.ofFn_succ, PaperLib.List.indexShuffle_def]
  have h2 : indexShuffleTuple I₂ x y = ![2, 1, 8, 5] := by
    apply List.ofFn_injective; rw [ofFn_indexShuffleTuple]
    simp [x, y, I₂, List.ofFn_succ, PaperLib.List.indexShuffle_def]
  have hmerge : List.ofFn (indexShuffleTuple I₁ x y) =
      (List.ofFn x).merge (List.ofFn y) (· ≤ ·) := by
    rw [h1]; simp [x, y, List.ofFn_succ, List.nil_merge]
  have hmono : Monotone (![1, 2, 5, 8] : Fin 4 → ℤ) := by rw [Fin.monotone_iff_le_succ]; decide
  have hord1 : (fun k ↦ TauCeti.orderStatistic k (indexShuffleTuple I₁ x y)) = ![1, 2, 5, 8] := by
    ext k; rw [h1, TauCeti.orderStatistic_def, Tuple.sort_eq_refl_iff_monotone.mpr hmono]; rfl
  have hord2 : (fun k ↦ TauCeti.orderStatistic k (indexShuffleTuple I₂ x y)) = ![1, 2, 5, 8] := by
    ext k; rw [orderStatistic_indexShuffleTuple_indep I₂ I₁ x y k]; exact congrFun hord1 k
  have hsp1 : orderStatisticSpacings (0 : ℤ) 10 (indexShuffleTuple I₁ x y) = ![1, 1, 3, 3, 2] := by
    rw [orderStatisticSpacings_def, hord1]
    ext i; fin_cases i <;> simp [TauCeti.tupleSpacings_apply]
  have hsp2 : orderStatisticSpacings (0 : ℤ) 10 (indexShuffleTuple I₂ x y) = ![1, 1, 3, 3, 2] := by
    rw [orderStatisticSpacings_def, hord2]
    ext i; fin_cases i <;> simp [TauCeti.tupleSpacings_apply]
  have hpref : ∀ r : Fin 5,
      ∑ j ∈ Finset.Iic r, orderStatisticSpacings (0 : ℤ) 10 (indexShuffleTuple I₂ x y) j =
        (Fin.snoc (![1, 2, 5, 8] : Fin 4 → ℤ) 10 : Fin 5 → ℤ) r - 0 := fun r ↦ by
    rw [orderStatisticSpacings_def, hord2, TauCeti.sum_Iic_tupleSpacings]
  have htot : ∑ j : Fin 5, orderStatisticSpacings (0 : ℤ) 10 (indexShuffleTuple I₂ x y) j = 10 := by
    rw [orderStatisticSpacings_def, TauCeti.sum_tupleSpacings]; norm_num
  have hneg : TauCeti.tupleSpacings (0 : ℤ) 10 (indexShuffleTuple I₂ x y) 1 = -1 := by
    rw [h2]; let z : Fin 4 → ℤ := ![2, 1, 8, 5]
    change TauCeti.tupleSpacings (0 : ℤ) 10 z ((0 : Fin 3).castSucc.succ) = -1
    rw [TauCeti.tupleSpacings_castSucc_succ]; norm_num [z]
  exact ⟨h1, h2, hmerge, hord1, hord2, hsp1, hsp2, hpref, htot, hneg, by omega⟩

private theorem nonDisjoint_nonUnique_sortedShuffle_witness :
    let a : List ℤ := [1]; let b : List ℤ := [1]
    ({1} : Finset ℕ) ⊆ Finset.Icc 1 (a.length + b.length) ∧ ({1} : Finset ℕ).card = a.length ∧
    (PaperLib.List.indexShuffle ({1} : Finset ℕ) a b).SortedLE ∧
    ({2} : Finset ℕ) ⊆ Finset.Icc 1 (a.length + b.length) ∧ ({2} : Finset ℕ).card = a.length ∧
    (PaperLib.List.indexShuffle ({2} : Finset ℕ) a b).SortedLE ∧ ({1} : Finset ℕ) ≠ {2} := by
  intro a b; refine ⟨by decide, by simp [a], ?_, by decide, by simp [a], ?_, by decide⟩
  · simp [a, b, PaperLib.List.indexShuffle_def, List.sortedLE_iff_isChain]
  · simp [a, b, PaperLib.List.indexShuffle_def, List.sortedLE_iff_isChain]

private theorem emptyShuffle_spacing_witness :
    indexShuffleTuple (∅ : Finset ℕ) (Fin.elim0 : Fin 0 → ℤ) (Fin.elim0 : Fin 0 → ℤ) =
      Fin.elim0 ∧
    orderStatisticSpacings (2 : ℤ) 7
        (indexShuffleTuple (∅ : Finset ℕ) (Fin.elim0 : Fin 0 → ℤ) (Fin.elim0 : Fin 0 → ℤ)) 0 =
      5 := by
  refine ⟨by ext i; exact Fin.elim0 i, ?_⟩
  rw [orderStatisticSpacings_apply_sub]; simp [Fin.snoc]

end Witnesses

end PaperLib.Data.List
