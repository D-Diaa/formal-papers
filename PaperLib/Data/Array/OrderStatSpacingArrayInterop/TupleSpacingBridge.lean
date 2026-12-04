module

public import PaperLib.Data.Fin.MonotoneCount
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Data.Fin.Tuple.Spacing

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Sym.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Order.Fin.Tuple
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Order Statistics, Sorted Arrays, and Tuple Spacings

This module bridges order statistics of finite tuples (`TauCeti.orderStatistic`), monotone and
antitone tuple bijections with symmetric powers (`Tuple.monotoneEquivSym`,
`Tuple.antitoneEquivMonotone`, `Tuple.antitoneEquivSym`), array-backed sorted sequences
(`Array.ofFn`, `List.SortedLE`), and consecutive tuple spacings (`TauCeti.tupleSpacings`)
over linearly ordered additive commutative groups.

## Main Results

- **Order-statistic fixed points and symmetries**: `monotone_orderStatistic`,
  `orderStatistic_eq_self_iff_monotone`, `orderStatistic_orderStatistic`,
  `orderStatistic_eq_iff_exists_perm`, `orderStatistic_eq_iff_list_perm`,
  `orderStatistic_eq_iff_multiset_eq`, `orderStatistic_monotoneEquivSym_fixed_simp`,
  `orderStatistic_antitoneEquivMonotone_rev`, and monotone-map covariance theorems.
- **Array-backed sorted-multiset bijections**: `arrayOfTupleEquiv`,
  `monotoneEquivSortedArray`, `sortedArrayEquivSym`, `card_sortedArray_eq_choose`,
  and `orderStatisticArray` together with permutation invariance, monotone-map functoriality,
  and multiset sorting characterizations.
- **Non-negative tuple spacings and difference-encoding inversions**:
  `tupleSpacings_nonneg_iff`, `tupleSpacings_nonneg_telescope_simp`,
  `add_sum_Iic_tupleSpacings_castSucc`, `sum_Ioc_tupleSpacings_castSucc`,
  `tupleFromSpacings`, `monotoneIntervalEquivNonnegSpacings`,
  `strictMonoIntervalEquivPosSpacings`, `sortedArrayIntervalEquivNonnegSpacings`,
  and `symIntervalEquivNonnegSpacings`.
- **Concrete witnesses**: private non-vacuity and sharpness witnesses on `Fin 3 → ℤ`.

All proofs use only standard Lean axioms.
-/

public section

namespace PaperLib.Data.OrderStatSpacingShuffleInterop

/-! ### Section 1: Order-Statistic Fixed Points and Symmetric-Power Bridges -/

section OrderStatisticBridge

variable {n : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- The tuple of order statistics of any finite tuple is monotone. -/
theorem monotone_orderStatistic (x : Fin n → α) :
    Monotone (fun k ↦ TauCeti.orderStatistic k x) := by
  intro i j hij
  dsimp only
  rw [TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
  exact Tuple.monotone_sort x hij

/-- For a monotone tuple, the `k`-th order statistic equals its `k`-th entry. -/
theorem orderStatistic_eq_apply_of_monotone {x : Fin n → α} (hx : Monotone x) (k : Fin n) :
    TauCeti.orderStatistic k x = x k := by
  have hcomp : (fun i ↦ TauCeti.orderStatistic i x) = x ∘ Tuple.sort x := by
    funext i
    exact TauCeti.orderStatistic_def i x
  have heq : (fun i ↦ TauCeti.orderStatistic i x) = x :=
    Tuple.monotone_eq_of_comp_perm (monotone_orderStatistic x) hx hcomp
  exact congrFun heq k

/-- The order-statistic map fixes a tuple if and only if the tuple is monotone. -/
theorem orderStatistic_eq_self_iff_monotone (x : Fin n → α) :
    (fun k ↦ TauCeti.orderStatistic k x) = x ↔ Monotone x := by
  constructor
  · intro h
    simpa [h] using monotone_orderStatistic x
  · intro hx
    funext k
    exact orderStatistic_eq_apply_of_monotone hx k

/-- Taking order statistics is idempotent. -/
@[simp]
theorem orderStatistic_orderStatistic (k : Fin n) (x : Fin n → α) :
    TauCeti.orderStatistic k (fun i ↦ TauCeti.orderStatistic i x) =
      TauCeti.orderStatistic k x :=
  orderStatistic_eq_apply_of_monotone (monotone_orderStatistic x) k

/-- Two tuples have the same order statistics if and only if one is a coordinate permutation
of the other. -/
theorem orderStatistic_eq_iff_exists_perm {x y : Fin n → α} :
    (fun k ↦ TauCeti.orderStatistic k x) = (fun k ↦ TauCeti.orderStatistic k y) ↔
      ∃ σ : Equiv.Perm (Fin n), x = y ∘ σ := by
  constructor
  · intro h
    refine ⟨(Tuple.sort x).symm.trans (Tuple.sort y), ?_⟩
    funext i
    have hi := congrFun h ((Tuple.sort x).symm i)
    simp only [TauCeti.orderStatistic_def, Equiv.apply_symm_apply] at hi
    exact hi
  · rintro ⟨σ, rfl⟩
    funext k
    exact TauCeti.orderStatistic_comp_perm k y σ

/-- Two tuples have the same order statistics if and only if their `List.ofFn` representations
are permutations of one another. -/
theorem orderStatistic_eq_iff_list_perm {x y : Fin n → α} :
    (fun k ↦ TauCeti.orderStatistic k x) = (fun k ↦ TauCeti.orderStatistic k y) ↔
      List.Perm (List.ofFn x) (List.ofFn y) :=
  orderStatistic_eq_iff_exists_perm.trans
    (Tuple.descendingSort_eq_iff_exists_perm.symm.trans Tuple.descendingSort_eq_iff_list_perm)

/-- Two tuples have the same order statistics if and only if they determine the same multiset
of entries. -/
theorem orderStatistic_eq_iff_multiset_eq {x y : Fin n → α} :
    (fun k ↦ TauCeti.orderStatistic k x) = (fun k ↦ TauCeti.orderStatistic k y) ↔
      Multiset.ofList (List.ofFn x) = Multiset.ofList (List.ofFn y) :=
  orderStatistic_eq_iff_list_perm.trans Multiset.coe_eq_coe.symm

/-- Taking the `k`-th order statistic of the monotone tuple associated to a symmetric power
`s : Sym α n` returns the `k`-th element of the sorted multiset `s.1.sort (· ≤ ·)`. -/
@[simp]
theorem orderStatistic_monotoneEquivSym_fixed_simp (s : Sym α n) (k : Fin n) :
    TauCeti.orderStatistic k ((Tuple.monotoneEquivSym n α).symm s).1 =
      (s.1.sort (· ≤ ·)).get (Fin.cast ((Multiset.length_sort _).trans s.2).symm k) := by
  rw [orderStatistic_eq_apply_of_monotone ((Tuple.monotoneEquivSym n α).symm s).2 k]
  exact Tuple.monotoneEquivSym_symm_apply n α s k

/-- The `k`-th order statistic of the monotone tuple associated to `s : Sym α n` equals its
`k`-th coordinate. -/
theorem orderStatistic_monotoneEquivSym_symm_eq (s : Sym α n) (k : Fin n) :
    TauCeti.orderStatistic k ((Tuple.monotoneEquivSym n α).symm s).1 =
      ((Tuple.monotoneEquivSym n α).symm s).1 k :=
  orderStatistic_eq_apply_of_monotone ((Tuple.monotoneEquivSym n α).symm s).2 k

/-- Functional form of `orderStatistic_monotoneEquivSym_symm_eq`. -/
theorem fun_orderStatistic_monotoneEquivSym_symm (s : Sym α n) :
    (fun k ↦ TauCeti.orderStatistic k ((Tuple.monotoneEquivSym n α).symm s).1) =
      ((Tuple.monotoneEquivSym n α).symm s).1 :=
  funext (orderStatistic_monotoneEquivSym_symm_eq s)

/-- Sending the order-statistic tuple of `x` through `Tuple.monotoneEquivSym` recovers the
symmetric power generated by the entries of `x`. -/
theorem monotoneEquivSym_orderStatistic_eq (x : Fin n → α) :
    Tuple.monotoneEquivSym n α
      ⟨fun k ↦ TauCeti.orderStatistic k x, monotone_orderStatistic x⟩ =
        ⟨Multiset.ofList (List.ofFn x), by simp⟩ := by
  apply Sym.ext
  rw [Tuple.coe_monotoneEquivSym]
  have hperm :
      (fun k ↦ TauCeti.orderStatistic k (fun i ↦ TauCeti.orderStatistic i x)) =
        (fun k ↦ TauCeti.orderStatistic k x) := by
    funext k
    exact orderStatistic_orderStatistic k x
  exact orderStatistic_eq_iff_multiset_eq.mp hperm

/-- Every order statistic of `x` agrees with the corresponding entry of the monotone tuple
associated to the multiset of `x`. -/
theorem orderStatistic_eq_monotoneEquivSym_symm (x : Fin n → α) (k : Fin n) :
    TauCeti.orderStatistic k x =
      ((Tuple.monotoneEquivSym n α).symm
        ⟨Multiset.ofList (List.ofFn x), by simp⟩).1 k := by
  have h := congrArg (fun s ↦ ((Tuple.monotoneEquivSym n α).symm s).1 k)
    (monotoneEquivSym_orderStatistic_eq x)
  simpa using h

/-- The `k`-th order statistic of `Tuple.antitoneEquivMonotone n α f` equals `f.1 k.rev`. -/
theorem orderStatistic_antitoneEquivMonotone_rev
    (f : { f : Fin n → α // Antitone f }) (k : Fin n) :
    TauCeti.orderStatistic k (Tuple.antitoneEquivMonotone n α f).1 = f.1 k.rev := by
  rw [orderStatistic_eq_apply_of_monotone (Tuple.antitoneEquivMonotone n α f).2 k]
  exact Tuple.antitoneEquivMonotone_apply n α f k

/-- The `k`-th order statistic of an antitone tuple equals its `k.rev`-th coordinate. -/
theorem orderStatistic_antitone_eq_rev {f : Fin n → α} (hf : Antitone f) (k : Fin n) :
    TauCeti.orderStatistic k f = f k.rev := by
  have hrev : f ∘ Fin.revPerm = (Tuple.antitoneEquivMonotone n α ⟨f, hf⟩).1 := by
    funext i
    exact (Tuple.antitoneEquivMonotone_apply n α ⟨f, hf⟩ i).symm
  calc
    TauCeti.orderStatistic k f
      = TauCeti.orderStatistic k (f ∘ Fin.revPerm) :=
          (TauCeti.orderStatistic_comp_perm k f Fin.revPerm).symm
    _ = TauCeti.orderStatistic k (Tuple.antitoneEquivMonotone n α ⟨f, hf⟩).1 := by
          rw [hrev]
    _ = f k.rev := orderStatistic_antitoneEquivMonotone_rev ⟨f, hf⟩ k

/-- Reversing an antitone tuple via `Tuple.antitoneEquivMonotone` preserves all order
statistics. -/
theorem orderStatistic_antitoneEquivMonotone_eq
    (f : { f : Fin n → α // Antitone f }) (k : Fin n) :
    TauCeti.orderStatistic k (Tuple.antitoneEquivMonotone n α f).1 =
      TauCeti.orderStatistic k f.1 := by
  have hrev : (Tuple.antitoneEquivMonotone n α f).1 = f.1 ∘ Fin.revPerm := by
    funext i
    exact Tuple.antitoneEquivMonotone_apply n α f i
  rw [hrev]
  exact TauCeti.orderStatistic_comp_perm k f.1 Fin.revPerm

/-- Taking order statistics of the antitone reversal of a monotone tuple recovers the original
monotone tuple. -/
theorem orderStatistic_antitoneEquivMonotone_symm
    (f : { f : Fin n → α // Monotone f }) (k : Fin n) :
    TauCeti.orderStatistic k ((Tuple.antitoneEquivMonotone n α).symm f).1 = f.1 k := by
  rw [orderStatistic_antitone_eq_rev ((Tuple.antitoneEquivMonotone n α).symm f).2 k]
  rw [Tuple.antitoneEquivMonotone_symm_apply, Fin.rev_rev]

/-- Taking the `k`-th order statistic of the antitone tuple associated to a symmetric power
`s : Sym α n` returns the `k`-th element of `s.1.sort (· ≤ ·)`. -/
theorem orderStatistic_antitoneEquivSym_symm (s : Sym α n) (k : Fin n) :
    TauCeti.orderStatistic k ((Tuple.antitoneEquivSym n α).symm s).1 =
      (s.1.sort (· ≤ ·)).get (Fin.cast ((Multiset.length_sort _).trans s.2).symm k) := by
  rw [orderStatistic_antitone_eq_rev ((Tuple.antitoneEquivSym n α).symm s).2 k]
  rw [Tuple.antitoneEquivSym_symm_apply, Fin.rev_rev]

/-- Monotone-map covariance of order statistics on the monotone tuple associated to a
symmetric power. -/
theorem orderStatistic_comp_of_monotone_monotoneEquivSym
    (g : α → β) (hg : Monotone g) (s : Sym α n) (k : Fin n) :
    TauCeti.orderStatistic k (g ∘ ((Tuple.monotoneEquivSym n α).symm s).1) =
      g ((s.1.sort (· ≤ ·)).get (Fin.cast ((Multiset.length_sort _).trans s.2).symm k)) := by
  rw [TauCeti.orderStatistic_comp_of_monotone g hg k,
    orderStatistic_monotoneEquivSym_fixed_simp]

/-- Monotone-map covariance of order statistics on the reversal of an antitone tuple. -/
theorem orderStatistic_comp_of_monotone_antitoneEquivMonotone
    (g : α → β) (hg : Monotone g) (f : { f : Fin n → α // Antitone f }) (k : Fin n) :
    TauCeti.orderStatistic k (g ∘ (Tuple.antitoneEquivMonotone n α f).1) =
      g (f.1 k.rev) := by
  rw [TauCeti.orderStatistic_comp_of_monotone g hg k,
    orderStatistic_antitoneEquivMonotone_rev]

end OrderStatisticBridge

/-! ### Section 2: Array-Backed Sorted-Multiset Bijections -/

section SortedArrayBijections

variable {n : ℕ} {α β : Type*}

private lemma array_ext_ofFn {a : Array α} (ha : a.size = n) :
    Array.ofFn (fun i : Fin n ↦ a[i.1]'(ha.symm ▸ i.2)) = a := by
  apply Array.ext
  · simp [ha]
  · intro i hi₁ hi₂
    simp [Array.getElem_ofFn]

/-- Canonical bijection between `Fin n`-indexed tuples and size-`n` arrays. -/
def arrayOfTupleEquiv (n : ℕ) (α : Type*) :
    (Fin n → α) ≃ { a : Array α // a.size = n } where
  toFun f := ⟨Array.ofFn f, Array.size_ofFn⟩
  invFun a := fun i ↦ a.1[i.1]'(a.2.symm ▸ i.2)
  left_inv f := by
    funext i
    simp [Array.getElem_ofFn]
  right_inv a := by
    apply Subtype.ext
    exact array_ext_ofFn a.2

/-- Underlying array value of `arrayOfTupleEquiv`. -/
theorem val_arrayOfTupleEquiv (f : Fin n → α) :
    (arrayOfTupleEquiv n α f).1 = Array.ofFn f := by
  rfl

/-- Entry lookup on the array image of a tuple under `arrayOfTupleEquiv`. -/
@[simp]
theorem getElem_arrayOfTupleEquiv (f : Fin n → α) (i : ℕ)
    (hi : i < (arrayOfTupleEquiv n α f).1.size) :
    (arrayOfTupleEquiv n α f).1[i]'hi = f ⟨i, (arrayOfTupleEquiv n α f).2 ▸ hi⟩ := by
  change (Array.ofFn f)[i]'_ = _
  exact Array.getElem_ofFn _

/-- Converting the array image under `arrayOfTupleEquiv` to a list yields `List.ofFn`. -/
@[simp]
theorem toList_arrayOfTupleEquiv (f : Fin n → α) :
    (arrayOfTupleEquiv n α f).1.toList = List.ofFn f := by
  change (Array.ofFn f).toList = List.ofFn f
  exact Array.toList_ofFn

/-- Inverse evaluation formula for `arrayOfTupleEquiv`. -/
@[simp]
theorem arrayOfTupleEquiv_symm_apply (a : { a : Array α // a.size = n }) (i : Fin n) :
    (arrayOfTupleEquiv n α).symm a i = a.1[i.1]'(a.2.symm ▸ i.2) := by
  rfl

private lemma monotone_of_sortedLE_array [LinearOrder α] {a : Array α} (ha : a.size = n)
    (hsort : List.SortedLE a.toList) :
    Monotone (fun i : Fin n ↦ a[i.1]'(ha.symm ▸ i.2)) := by
  intro i j hij
  have hget := List.sortedLE_iff_getElem_le_getElem_of_le.mp hsort
  have hi : i.1 < a.toList.length := by simp [ha]
  have hj : j.1 < a.toList.length := by simp [ha]
  simpa using hget (hi := hi) (hj := hj) hij

/-- Canonical bijection between monotone `Fin n`-tuples and sorted size-`n` arrays. -/
def monotoneEquivSortedArray (n : ℕ) (α : Type*) [LinearOrder α] :
    { f : Fin n → α // Monotone f } ≃
      { a : Array α // a.size = n ∧ List.SortedLE a.toList } where
  toFun f :=
    ⟨Array.ofFn f.1, Array.size_ofFn, by
      rw [Array.toList_ofFn]
      exact List.sortedLE_ofFn_iff.mpr f.2⟩
  invFun a := ⟨fun i ↦ a.1[i.1]'(a.2.1.symm ▸ i.2), monotone_of_sortedLE_array a.2.1 a.2.2⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    simp [Array.getElem_ofFn]
  right_inv a := by
    apply Subtype.ext
    exact array_ext_ofFn a.2.1

/-- Canonical bijection between sorted size-`n` arrays and `n`-element symmetric powers
`Sym α n`. -/
def sortedArrayEquivSym (n : ℕ) (α : Type*) [LinearOrder α] :
    { a : Array α // a.size = n ∧ List.SortedLE a.toList } ≃ Sym α n :=
  (monotoneEquivSortedArray n α).symm.trans (Tuple.monotoneEquivSym n α)

/-- Definitional characterization of `sortedArrayEquivSym`. -/
theorem sortedArrayEquivSym_def (n : ℕ) (α : Type*) [LinearOrder α] :
    sortedArrayEquivSym n α =
      (monotoneEquivSortedArray n α).symm.trans (Tuple.monotoneEquivSym n α) := by
  rfl

variable [LinearOrder α] [LinearOrder β]

/-- Underlying array value of `monotoneEquivSortedArray`. -/
theorem val_monotoneEquivSortedArray (f : { f : Fin n → α // Monotone f }) :
    (monotoneEquivSortedArray n α f).1 = Array.ofFn f.1 := by
  rfl

/-- Entry lookup on the sorted array corresponding to a monotone tuple. -/
@[simp]
theorem getElem_monotoneEquivSortedArray (f : { f : Fin n → α // Monotone f }) (i : ℕ)
    (hi : i < (monotoneEquivSortedArray n α f).1.size) :
    (monotoneEquivSortedArray n α f).1[i]'hi =
      f.1 ⟨i, (monotoneEquivSortedArray n α f).2.1 ▸ hi⟩ := by
  change (Array.ofFn f.1)[i]'_ = _
  exact Array.getElem_ofFn _

/-- Converting the sorted array of a monotone tuple to a list yields `List.ofFn`. -/
@[simp]
theorem toList_monotoneEquivSortedArray (f : { f : Fin n → α // Monotone f }) :
    (monotoneEquivSortedArray n α f).1.toList = List.ofFn f.1 := by
  change (Array.ofFn f.1).toList = List.ofFn f.1
  exact Array.toList_ofFn

/-- Inverse evaluation formula for `monotoneEquivSortedArray`. -/
@[simp]
theorem monotoneEquivSortedArray_symm_apply
    (a : { a : Array α // a.size = n ∧ List.SortedLE a.toList }) (i : Fin n) :
    ((monotoneEquivSortedArray n α).symm a).1 i = a.1[i.1]'(a.2.1.symm ▸ i.2) := by
  rfl

/-- The underlying multiset of `sortedArrayEquivSym n α a` is `Multiset.ofList a.1.toList`. -/
theorem coe_sortedArrayEquivSym
    (a : { a : Array α // a.size = n ∧ List.SortedLE a.toList }) :
    (sortedArrayEquivSym n α a : Multiset α) = Multiset.ofList a.1.toList := by
  rw [sortedArrayEquivSym_def, Equiv.trans_apply, Tuple.coe_monotoneEquivSym]
  congr 1
  have htoList : List.ofFn ((monotoneEquivSortedArray n α).symm a).1 =
      (monotoneEquivSortedArray n α ((monotoneEquivSortedArray n α).symm a)).1.toList := by
    rw [toList_monotoneEquivSortedArray]
  rw [htoList, Equiv.apply_symm_apply]

/-- The list underlying the sorted array associated to `s : Sym α n` is `s.1.sort (· ≤ ·)`. -/
theorem toList_sortedArrayEquivSym_symm (s : Sym α n) :
    ((sortedArrayEquivSym n α).symm s).1.toList = s.1.sort (· ≤ ·) := by
  rw [sortedArrayEquivSym_def, Equiv.symm_trans_apply, Equiv.symm_symm,
    toList_monotoneEquivSortedArray, Tuple.ofFn_monotoneEquivSym_symm]

/-- Entry lookup on the sorted array associated to `s : Sym α n`. -/
theorem getElem_sortedArrayEquivSym_symm (s : Sym α n) (i : ℕ)
    (hi : i < ((sortedArrayEquivSym n α).symm s).1.size) :
    ((sortedArrayEquivSym n α).symm s).1[i]'hi =
      (s.1.sort (· ≤ ·)).get
        (Fin.cast ((Multiset.length_sort _).trans s.2).symm
          ⟨i, ((sortedArrayEquivSym n α).symm s).2.1 ▸ hi⟩) := by
  have hi' : i < (monotoneEquivSortedArray n α ((Tuple.monotoneEquivSym n α).symm s)).1.size :=
    hi
  calc
    ((sortedArrayEquivSym n α).symm s).1[i]'hi
      = (monotoneEquivSortedArray n α ((Tuple.monotoneEquivSym n α).symm s)).1[i]'hi' := rfl
    _ = ((Tuple.monotoneEquivSym n α).symm s).1
          ⟨i, ((sortedArrayEquivSym n α).symm s).2.1 ▸ hi⟩ := by
          exact getElem_monotoneEquivSortedArray _ i hi'
    _ = (s.1.sort (· ≤ ·)).get
          (Fin.cast ((Multiset.length_sort _).trans s.2).symm
            ⟨i, ((sortedArrayEquivSym n α).symm s).2.1 ▸ hi⟩) :=
          Tuple.monotoneEquivSym_symm_apply n α s _

/-- The number of sorted size-`n` arrays over a finite linear order `α` is
`(|α| + n - 1).choose n`. -/
theorem card_sortedArray_eq_choose [Fintype α]
    [Fintype { a : Array α // a.size = n ∧ List.SortedLE a.toList }] :
    Fintype.card { a : Array α // a.size = n ∧ List.SortedLE a.toList } =
      (Fintype.card α + n - 1).choose n := by
  rw [Fintype.card_congr (monotoneEquivSortedArray n α).symm, Tuple.card_monotone_eq_choose]

/-- Array of order statistics of a finite tuple `x : Fin n → α`. -/
def orderStatisticArray (x : Fin n → α) : Array α :=
  Array.ofFn (fun k ↦ TauCeti.orderStatistic k x)

/-- Definitional characterization of `orderStatisticArray`. -/
theorem orderStatisticArray_def (x : Fin n → α) :
    orderStatisticArray x = Array.ofFn (fun k ↦ TauCeti.orderStatistic k x) := by
  rfl

/-- The size of `orderStatisticArray x` is `n`. -/
@[simp, grind =]
theorem size_orderStatisticArray (x : Fin n → α) :
    (orderStatisticArray x).size = n := by
  rw [orderStatisticArray_def, Array.size_ofFn]

/-- Entry lookup on `orderStatisticArray x` returns the corresponding order statistic. -/
@[simp]
theorem getElem_orderStatisticArray (x : Fin n → α) (i : ℕ)
    (hi : i < (orderStatisticArray x).size) :
    (orderStatisticArray x)[i]'hi =
      TauCeti.orderStatistic ⟨i, (size_orderStatisticArray x) ▸ hi⟩ x := by
  change (Array.ofFn (fun k ↦ TauCeti.orderStatistic k x))[i]'_ = _
  exact Array.getElem_ofFn _

/-- The list underlying `orderStatisticArray x` is sorted in non-decreasing order. -/
theorem sortedLE_toList_orderStatisticArray (x : Fin n → α) :
    List.SortedLE (orderStatisticArray x).toList := by
  rw [orderStatisticArray_def, Array.toList_ofFn]
  exact List.sortedLE_ofFn_iff.mpr (monotone_orderStatistic x)

/-- Permuting the coordinates of `x` leaves `orderStatisticArray x` invariant. -/
@[simp, grind =]
theorem orderStatisticArray_comp_perm (x : Fin n → α) (σ : Equiv.Perm (Fin n)) :
    orderStatisticArray (x ∘ σ) = orderStatisticArray x := by
  apply Array.ext
  · simp
  · intro i hi₁ hi₂
    simp only [getElem_orderStatisticArray]
    exact TauCeti.orderStatistic_comp_perm _ x σ

/-- Applying a monotone map commutes with forming `orderStatisticArray`. -/
theorem orderStatisticArray_comp_of_monotone (f : α → β) (hf : Monotone f) (x : Fin n → α) :
    orderStatisticArray (f ∘ x) = (orderStatisticArray x).map f := by
  apply Array.ext
  · simp
  · intro i hi₁ hi₂
    simp only [getElem_orderStatisticArray, Array.getElem_map]
    exact TauCeti.orderStatistic_comp_of_monotone f hf _ x

/-- The list of `orderStatisticArray x` is a permutation of `List.ofFn x`. -/
theorem toList_orderStatisticArray_perm (x : Fin n → α) :
    List.Perm (orderStatisticArray x).toList (List.ofFn x) := by
  rw [orderStatisticArray_def, Array.toList_ofFn]
  have h :
      (fun k ↦ TauCeti.orderStatistic k (fun i ↦ TauCeti.orderStatistic i x)) =
        (fun k ↦ TauCeti.orderStatistic k x) := by
    funext k
    exact orderStatistic_orderStatistic k x
  exact orderStatistic_eq_iff_list_perm.mp h

/-- The list of `orderStatisticArray x` equals the sorted list of the multiset of `x`. -/
theorem toList_orderStatisticArray_eq_sort (x : Fin n → α) :
    (orderStatisticArray x).toList = (Multiset.ofList (List.ofFn x)).sort (· ≤ ·) := by
  rw [orderStatisticArray_def, Array.toList_ofFn]
  have hfun : (fun k ↦ TauCeti.orderStatistic k x) =
      ((Tuple.monotoneEquivSym n α).symm ⟨Multiset.ofList (List.ofFn x), by simp⟩).1 := by
    funext k
    exact orderStatistic_eq_monotoneEquivSym_symm x k
  rw [hfun]
  exact Tuple.ofFn_monotoneEquivSym_symm n α ⟨Multiset.ofList (List.ofFn x), by simp⟩

/-- Two tuples have the same `orderStatisticArray` if and only if they differ by a coordinate
permutation. -/
theorem orderStatisticArray_eq_iff_exists_perm {x y : Fin n → α} :
    orderStatisticArray x = orderStatisticArray y ↔ ∃ σ : Equiv.Perm (Fin n), x = y ∘ σ := by
  rw [← orderStatistic_eq_iff_exists_perm]
  constructor
  · intro h
    funext k
    have hk₁ : k.1 < (orderStatisticArray x).size := by simp
    have hk₂ : k.1 < (orderStatisticArray y).size := by simp
    have he := congrArg (fun a ↦ a[k.1]?) h
    simp only [Array.getElem?_eq_getElem hk₁, Array.getElem?_eq_getElem hk₂,
      Option.some.injEq, getElem_orderStatisticArray] at he
    exact he
  · intro h
    apply Array.ext
    · simp
    · intro i hi₁ hi₂
      simp only [getElem_orderStatisticArray]
      exact congrFun h ⟨i, (size_orderStatisticArray x) ▸ hi₁⟩

/-- Two tuples have the same `orderStatisticArray` if and only if they determine the same
multiset of entries. -/
theorem orderStatisticArray_eq_iff_multiset_eq {x y : Fin n → α} :
    orderStatisticArray x = orderStatisticArray y ↔
      Multiset.ofList (List.ofFn x) = Multiset.ofList (List.ofFn y) :=
  orderStatisticArray_eq_iff_exists_perm.trans
    (orderStatistic_eq_iff_exists_perm.symm.trans orderStatistic_eq_iff_multiset_eq)

/-- Forming `orderStatisticArray` on the monotone tuple of `s : Sym α n` yields the sorted
array `(sortedArrayEquivSym n α).symm s`. -/
theorem orderStatisticArray_monotoneEquivSym_symm (s : Sym α n) :
    orderStatisticArray ((Tuple.monotoneEquivSym n α).symm s).1 =
      ((sortedArrayEquivSym n α).symm s).1 := by
  apply Array.ext
  · simp [((sortedArrayEquivSym n α).symm s).2.1]
  · intro i hi₁ hi₂
    rw [getElem_orderStatisticArray, orderStatistic_monotoneEquivSym_fixed_simp,
      getElem_sortedArrayEquivSym_symm]

end SortedArrayBijections

/-! ### Section 3: Non-Negative Tuple Spacings, Telescoping, and Difference-Encoding Inversions -/

section TupleSpacingBridge

variable {n : ℕ} {R : Type*}

private lemma sum_Iic_castSucc_succ [AddCommMonoid R] (d : Fin (n + 2) → R) (i : Fin n) :
    ∑ j ∈ Finset.Iic i.succ.castSucc, d j =
      (∑ j ∈ Finset.Iic i.castSucc.castSucc, d j) + d i.castSucc.succ := by
  have hset : Finset.Iic i.succ.castSucc =
      insert i.castSucc.succ (Finset.Iic i.castSucc.castSucc) := by
    ext j
    simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.val_castSucc, Fin.val_succ,
      Fin.ext_iff]
    omega
  have hnotmem : i.castSucc.succ ∉ Finset.Iic i.castSucc.castSucc := by
    simp only [Finset.mem_Iic, Fin.le_def, Fin.val_castSucc, Fin.val_succ]
    omega
  rw [hset, Finset.sum_insert hnotmem, add_comm]

private lemma sum_univ_eq_sum_Iic_last_add [AddCommMonoid R] (d : Fin (n + 2) → R) :
    ∑ j : Fin (n + 2), d j =
      (∑ j ∈ Finset.Iic (Fin.last n).castSucc, d j) + d (Fin.last (n + 1)) := by
  have hset : (Finset.univ : Finset (Fin (n + 2))) =
      insert (Fin.last (n + 1)) (Finset.Iic (Fin.last n).castSucc) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_Iic, Fin.le_def,
      Fin.val_castSucc, Fin.val_last, Fin.ext_iff, true_iff]
    omega
  have hnotmem : Fin.last (n + 1) ∉ Finset.Iic (Fin.last n).castSucc := by
    simp only [Finset.mem_Iic, Fin.le_def, Fin.val_castSucc, Fin.val_last]
    omega
  rw [hset, Finset.sum_insert hnotmem, add_comm]

/-- All consecutive tuple spacings of `x` in `[a, b]` are non-negative if and only if `x` is
monotone, lies in `[a, b]`, and `a ≤ b`. -/
theorem tupleSpacings_nonneg_iff [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    (a b : R) (x : Fin n → R) :
    (∀ i, 0 ≤ TauCeti.tupleSpacings a b x i) ↔
      Monotone x ∧ (∀ i, a ≤ x i) ∧ (∀ i, x i ≤ b) ∧ a ≤ b := by
  cases n with
  | zero =>
    simp only [TauCeti.tupleSpacings_empty, sub_nonneg, forall_const]
    exact ⟨fun hab ↦ ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, hab⟩,
      fun h ↦ h.2.2.2⟩
  | succ m =>
    constructor
    · intro h
      have h0 : a ≤ x 0 := by
        have := h 0
        rwa [TauCeti.tupleSpacings_zero, sub_nonneg] at this
      have hlast : x (Fin.last m) ≤ b := by
        have := h (Fin.last (m + 1))
        rwa [TauCeti.tupleSpacings_last, sub_nonneg] at this
      have hmono : Monotone x := by
        refine Fin.monotone_iff_le_succ.mpr fun j ↦ ?_
        have := h j.castSucc.succ
        rwa [TauCeti.tupleSpacings_castSucc_succ, sub_nonneg] at this
      refine ⟨hmono, fun i ↦ h0.trans (hmono (Fin.zero_le i)),
        fun i ↦ (hmono (Fin.le_last i)).trans hlast,
        h0.trans ((hmono (Fin.zero_le (Fin.last m))).trans hlast)⟩
    · rintro ⟨hmono, ha, hb, _⟩ i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · rw [TauCeti.tupleSpacings_zero, sub_nonneg]
        exact ha 0
      · refine Fin.lastCases ?_ (fun k ↦ ?_) j
        · rw [show (Fin.last m).succ = Fin.last (m + 1) from rfl,
            TauCeti.tupleSpacings_last, sub_nonneg]
          exact hb (Fin.last m)
        · rw [TauCeti.tupleSpacings_castSucc_succ, sub_nonneg]
          exact hmono (Fin.castSucc_le_succ k)

/-- The consecutive tuple spacings of the order-statistic tuple of any tuple taking values in
`[a, b]` (with `a ≤ b`) are non-negative. -/
theorem tupleSpacings_orderStatistic_nonneg [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    {a b : R} {x : Fin n → R} (ha : ∀ i, a ≤ x i) (hb : ∀ i, x i ≤ b) (hab : a ≤ b)
    (i : Fin (n + 1)) :
    0 ≤ TauCeti.tupleSpacings a b (fun k ↦ TauCeti.orderStatistic k x) i := by
  refine (tupleSpacings_nonneg_iff a b (fun k ↦ TauCeti.orderStatistic k x)).mpr ?_ i
  refine ⟨monotone_orderStatistic x, ?_, ?_, hab⟩
  · intro k
    rw [TauCeti.orderStatistic_def]
    exact ha (Tuple.sort x k)
  · intro k
    rw [TauCeti.orderStatistic_def]
    exact hb (Tuple.sort x k)

/-- Permuting `x` does not change the tuple spacings of its order-statistic tuple. -/
theorem tupleSpacings_orderStatistic_comp_perm [AddCommGroup R] [LinearOrder R]
    (a b : R) (x : Fin n → R) (σ : Equiv.Perm (Fin n)) :
    TauCeti.tupleSpacings a b (fun k ↦ TauCeti.orderStatistic k (x ∘ σ)) =
      TauCeti.tupleSpacings a b (fun k ↦ TauCeti.orderStatistic k x) := by
  have hfun : (fun k ↦ TauCeti.orderStatistic k (x ∘ σ)) =
      (fun k ↦ TauCeti.orderStatistic k x) := by
    funext k
    exact TauCeti.orderStatistic_comp_perm k x σ
  rw [hfun]

/-- For a monotone tuple in `[a, b]` with `a ≤ b`, the sum of absolute consecutive spacings
telescopes to `b - a`. -/
@[simp]
theorem tupleSpacings_nonneg_telescope_simp [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    {a b : R} {x : Fin n → R}
    (hmono : Monotone x) (ha : ∀ i, a ≤ x i) (hb : ∀ i, x i ≤ b) (hab : a ≤ b) :
    ∑ i, |TauCeti.tupleSpacings a b x i| = b - a := by
  have hnn := (tupleSpacings_nonneg_iff a b x).mpr ⟨hmono, ha, hb, hab⟩
  calc
    ∑ i, |TauCeti.tupleSpacings a b x i|
      = ∑ i, TauCeti.tupleSpacings a b x i := by
          refine Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hnn i)
    _ = b - a := TauCeti.sum_tupleSpacings a b x

/-- Adding `a` to the prefix sum of tuple spacings up to `i.castSucc` unconditionally recovers
`x i`. -/
theorem add_sum_Iic_tupleSpacings_castSucc [AddCommGroup R]
    (a b : R) (x : Fin n → R) (i : Fin n) :
    a + ∑ j ∈ Finset.Iic i.castSucc, TauCeti.tupleSpacings a b x j = x i := by
  rw [TauCeti.sum_Iic_tupleSpacings, Fin.snoc_castSucc, add_sub_cancel]

/-- The half-open interval sum of tuple spacings between `i.castSucc` and `j.castSucc` equals
`x j - x i` whenever `i ≤ j`. -/
theorem sum_Ioc_tupleSpacings_castSucc [AddCommGroup R]
    (a b : R) (x : Fin n → R) {i j : Fin n} (hij : i ≤ j) :
    ∑ k ∈ Finset.Ioc i.castSucc j.castSucc, TauCeti.tupleSpacings a b x k = x j - x i := by
  have hle : i.castSucc ≤ j.castSucc := Fin.castSucc_le_castSucc_iff.mpr hij
  have hdisj : Disjoint (Finset.Iic i.castSucc) (Finset.Ioc i.castSucc j.castSucc) := by
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    simp only [Finset.mem_Iic, Finset.mem_Ioc] at hk₁ hk₂
    exact (not_lt_of_ge hk₁) hk₂.1
  have hunion :
      Finset.Iic i.castSucc ∪ Finset.Ioc i.castSucc j.castSucc = Finset.Iic j.castSucc := by
    ext k
    simp only [Finset.mem_union, Finset.mem_Iic, Finset.mem_Ioc]
    constructor
    · rintro (hk | ⟨_, hk⟩)
      · exact hk.trans hle
      · exact hk
    · intro hk
      by_cases hki : k ≤ i.castSucc
      · exact Or.inl hki
      · exact Or.inr ⟨lt_of_not_ge hki, hk⟩
  have hsum :
      (∑ k ∈ Finset.Iic i.castSucc, TauCeti.tupleSpacings a b x k) +
        (∑ k ∈ Finset.Ioc i.castSucc j.castSucc, TauCeti.tupleSpacings a b x k) =
      ∑ k ∈ Finset.Iic j.castSucc, TauCeti.tupleSpacings a b x k := by
    rw [← Finset.sum_union hdisj, hunion]
  rw [TauCeti.sum_Iic_tupleSpacings, TauCeti.sum_Iic_tupleSpacings,
    Fin.snoc_castSucc, Fin.snoc_castSucc] at hsum
  have hsub := eq_sub_of_add_eq' hsum
  simpa [sub_sub_sub_cancel_right] using hsub

/-- Reconstruct a `Fin n`-tuple from a starting point `a` and a spacing tuple
`d : Fin (n + 1) → R` by taking prefix sums. -/
def tupleFromSpacings [AddCommMonoid R] (a : R) (d : Fin (n + 1) → R) (i : Fin n) : R :=
  a + ∑ j ∈ Finset.Iic i.castSucc, d j

/-- Definitional characterization of `tupleFromSpacings`. -/
theorem tupleFromSpacings_def [AddCommMonoid R] (a : R) (d : Fin (n + 1) → R) :
    tupleFromSpacings a d = fun i ↦ a + ∑ j ∈ Finset.Iic i.castSucc, d j := by
  rfl

/-- Evaluation formula for `tupleFromSpacings`. -/
@[simp, grind =]
theorem tupleFromSpacings_apply [AddCommMonoid R] (a : R) (d : Fin (n + 1) → R) (i : Fin n) :
    tupleFromSpacings a d i = a + ∑ j ∈ Finset.Iic i.castSucc, d j := by
  rfl

/-- Non-negative spacings produce a monotone reconstructed tuple. -/
theorem monotone_tupleFromSpacings [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    {a : R} {d : Fin (n + 1) → R} (hd : ∀ i, 0 ≤ d i) :
    Monotone (tupleFromSpacings a d) := by
  intro i j hij
  simp only [tupleFromSpacings_apply]
  refine add_le_add_right ?_ a
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Iic_subset_Iic.mpr (Fin.castSucc_le_castSucc_iff.mpr hij))
    (fun k _ _ ↦ hd k)

/-- Strictly positive spacings produce a strictly monotone reconstructed tuple. -/
theorem strictMono_tupleFromSpacings
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    {a : R} {d : Fin (n + 1) → R} (hd : ∀ i, 0 < d i) :
    StrictMono (tupleFromSpacings a d) := by
  intro i j hij
  simp only [tupleFromSpacings_apply]
  refine add_lt_add_right ?_ a
  have hsub : Finset.Iic i.castSucc ⊂ Finset.Iic j.castSucc := by
    rw [Finset.ssubset_iff_of_subset
      (Finset.Iic_subset_Iic.mpr (Fin.castSucc_le_castSucc_iff.mpr hij.le))]
    refine ⟨j.castSucc, Finset.mem_Iic.mpr le_rfl, ?_⟩
    simp only [Finset.mem_Iic, not_le]
    exact Fin.castSucc_lt_castSucc_iff.mpr hij
  exact Finset.sum_lt_sum_of_subset hsub.subset (Finset.mem_Iic.mpr le_rfl)
    (by simp [hij])
    (hd j.castSucc) (fun k _ _ ↦ (hd k).le)

/-- Non-negative spacings yield entries bounded below by `a`. -/
theorem le_tupleFromSpacings [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    {a : R} {d : Fin (n + 1) → R} (hd : ∀ i, 0 ≤ d i) (i : Fin n) :
    a ≤ tupleFromSpacings a d i := by
  simp only [tupleFromSpacings_apply]
  have h0 : (0 : R) ≤ ∑ j ∈ Finset.Iic i.castSucc, d j := Finset.sum_nonneg fun j _ ↦ hd j
  simpa using add_le_add_right h0 a

/-- Strictly positive spacings yield entries strictly greater than `a`. -/
theorem lt_tupleFromSpacings
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    {a : R} {d : Fin (n + 1) → R} (hd : ∀ i, 0 < d i) (i : Fin n) :
    a < tupleFromSpacings a d i := by
  simp only [tupleFromSpacings_apply]
  have hpos : (0 : R) < ∑ j ∈ Finset.Iic i.castSucc, d j :=
    Finset.sum_pos (fun j _ ↦ hd j) ⟨i.castSucc, Finset.mem_Iic.mpr le_rfl⟩
  simpa using add_lt_add_right hpos a

/-- Non-negative spacings summing to `b - a` yield entries bounded above by `b`. -/
theorem tupleFromSpacings_le [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    {a b : R} {d : Fin (n + 1) → R} (hd : ∀ i, 0 ≤ d i) (hsum : ∑ j, d j = b - a) (i : Fin n) :
    tupleFromSpacings a d i ≤ b := by
  simp only [tupleFromSpacings_apply]
  have hle : ∑ j ∈ Finset.Iic i.castSucc, d j ≤ ∑ j, d j :=
    Finset.sum_le_univ_sum_of_nonneg hd
  calc
    a + ∑ j ∈ Finset.Iic i.castSucc, d j
      ≤ a + ∑ j, d j := add_le_add_right hle a
    _ = a + (b - a) := by rw [hsum]
    _ = b := add_sub_cancel a b

/-- Strictly positive spacings summing to `b - a` yield entries strictly less than `b`. -/
theorem tupleFromSpacings_lt [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    {a b : R} {d : Fin (n + 1) → R} (hd : ∀ i, 0 < d i) (hsum : ∑ j, d j = b - a) (i : Fin n) :
    tupleFromSpacings a d i < b := by
  simp only [tupleFromSpacings_apply]
  have hlt : ∑ j ∈ Finset.Iic i.castSucc, d j < ∑ j, d j := by
    refine Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (Finset.mem_univ (Fin.last n)) ?_
      (hd (Fin.last n)) (fun k _ _ ↦ (hd k).le)
    simp only [Finset.mem_Iic, not_le, Fin.lt_def, Fin.val_castSucc, Fin.val_last]
    exact i.2
  calc
    a + ∑ j ∈ Finset.Iic i.castSucc, d j
      < a + ∑ j, d j := add_lt_add_right hlt a
    _ = a + (b - a) := by rw [hsum]
    _ = b := add_sub_cancel a b

/-- Left inversion: reconstructing from the consecutive spacings of `x` recovers `x`. -/
@[simp, grind =]
theorem tupleFromSpacings_tupleSpacings [AddCommGroup R] (a b : R) (x : Fin n → R) :
    tupleFromSpacings a (TauCeti.tupleSpacings a b x) = x := by
  funext i
  exact add_sum_Iic_tupleSpacings_castSucc a b x i

/-- Right inversion: taking consecutive spacings of `tupleFromSpacings a d` recovers `d`
whenever `∑ i, d i = b - a`. -/
theorem tupleSpacings_tupleFromSpacings [AddCommGroup R] {a b : R} {d : Fin (n + 1) → R}
    (hsum : ∑ i, d i = b - a) :
    TauCeti.tupleSpacings a b (tupleFromSpacings a d) = d := by
  cases n with
  | zero =>
    funext i
    rw [TauCeti.tupleSpacings_empty]
    have hi : i = 0 := Fin.ext (by omega)
    rw [hi, ← hsum, Fin.sum_univ_one]
  | succ m =>
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [TauCeti.tupleSpacings_zero, tupleFromSpacings_apply, add_sub_cancel_left]
      have h0 : (Finset.Iic (0 : Fin (m + 1)).castSucc) = {0} := by
        ext k
        simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.val_castSucc,
          Fin.val_zero, Fin.ext_iff]
        omega
      rw [h0, Finset.sum_singleton]
    · refine Fin.lastCases ?_ (fun k ↦ ?_) j
      · rw [show (Fin.last m).succ = Fin.last (m + 1) from rfl,
          TauCeti.tupleSpacings_last, tupleFromSpacings_apply]
        have htot := sum_univ_eq_sum_Iic_last_add d
        rw [hsum] at htot
        calc
          b - (a + ∑ r ∈ Finset.Iic (Fin.last m).castSucc, d r)
            = (b - a) - ∑ r ∈ Finset.Iic (Fin.last m).castSucc, d r := by rw [sub_add_eq_sub_sub]
          _ = ((∑ r ∈ Finset.Iic (Fin.last m).castSucc, d r) + d (Fin.last (m + 1))) -
                ∑ r ∈ Finset.Iic (Fin.last m).castSucc, d r := by rw [htot]
          _ = d (Fin.last (m + 1)) := add_sub_cancel_left _ _
      · rw [TauCeti.tupleSpacings_castSucc_succ, tupleFromSpacings_apply,
          tupleFromSpacings_apply, add_sub_add_left_eq_sub, sum_Iic_castSucc_succ,
          add_sub_cancel_left]

/-- Difference-encoding bijection between monotone tuples in `[a, b]` and non-negative
`(n + 1)`-tuples of spacings summing to `b - a`. -/
def monotoneIntervalEquivNonnegSpacings [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    (a b : R) (hab : a ≤ b) (n : ℕ) :
    { x : Fin n → R // Monotone x ∧ (∀ i, a ≤ x i) ∧ (∀ i, x i ≤ b) } ≃
      { d : Fin (n + 1) → R // (∀ i, 0 ≤ d i) ∧ ∑ i, d i = b - a } where
  toFun x :=
    ⟨TauCeti.tupleSpacings a b x.1,
      (tupleSpacings_nonneg_iff a b x.1).mpr ⟨x.2.1, x.2.2.1, x.2.2.2, hab⟩,
      TauCeti.sum_tupleSpacings a b x.1⟩
  invFun d :=
    ⟨tupleFromSpacings a d.1,
      monotone_tupleFromSpacings d.2.1,
      le_tupleFromSpacings d.2.1,
      tupleFromSpacings_le d.2.1 d.2.2⟩
  left_inv x := Subtype.ext (tupleFromSpacings_tupleSpacings a b x.1)
  right_inv d := Subtype.ext (tupleSpacings_tupleFromSpacings d.2.2)

/-- Forward evaluation of `monotoneIntervalEquivNonnegSpacings`. -/
@[simp]
theorem monotoneIntervalEquivNonnegSpacings_apply
    [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    (a b : R) (hab : a ≤ b) (n : ℕ)
    (x : { x : Fin n → R // Monotone x ∧ (∀ i, a ≤ x i) ∧ (∀ i, x i ≤ b) }) :
    (monotoneIntervalEquivNonnegSpacings a b hab n x).1 = TauCeti.tupleSpacings a b x.1 := by
  rfl

/-- Inverse evaluation of `monotoneIntervalEquivNonnegSpacings`. -/
@[simp]
theorem monotoneIntervalEquivNonnegSpacings_symm_apply
    [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    (a b : R) (hab : a ≤ b) (n : ℕ)
    (d : { d : Fin (n + 1) → R // (∀ i, 0 ≤ d i) ∧ ∑ i, d i = b - a }) :
    ((monotoneIntervalEquivNonnegSpacings a b hab n).symm d).1 = tupleFromSpacings a d.1 := by
  rfl

/-- Strict difference-encoding bijection between strictly monotone tuples in `(a, b)` and
strictly positive `(n + 1)`-tuples of spacings summing to `b - a`. -/
def strictMonoIntervalEquivPosSpacings [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    (a b : R) (hab : a < b) (n : ℕ) :
    { x : Fin n → R // StrictMono x ∧ (∀ i, a < x i) ∧ (∀ i, x i < b) } ≃
      { d : Fin (n + 1) → R // (∀ i, 0 < d i) ∧ ∑ i, d i = b - a } where
  toFun x :=
    ⟨TauCeti.tupleSpacings a b x.1,
      (TauCeti.tupleSpacings_pos_iff a b x.1).mpr ⟨x.2.1, x.2.2.1, x.2.2.2, hab⟩,
      TauCeti.sum_tupleSpacings a b x.1⟩
  invFun d :=
    ⟨tupleFromSpacings a d.1,
      strictMono_tupleFromSpacings d.2.1,
      lt_tupleFromSpacings d.2.1,
      tupleFromSpacings_lt d.2.1 d.2.2⟩
  left_inv x := Subtype.ext (tupleFromSpacings_tupleSpacings a b x.1)
  right_inv d := Subtype.ext (tupleSpacings_tupleFromSpacings d.2.2)

/-- Forward evaluation of `strictMonoIntervalEquivPosSpacings`. -/
@[simp]
theorem strictMonoIntervalEquivPosSpacings_apply
    [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    (a b : R) (hab : a < b) (n : ℕ)
    (x : { x : Fin n → R // StrictMono x ∧ (∀ i, a < x i) ∧ (∀ i, x i < b) }) :
    (strictMonoIntervalEquivPosSpacings a b hab n x).1 = TauCeti.tupleSpacings a b x.1 := by
  rfl

/-- Inverse evaluation of `strictMonoIntervalEquivPosSpacings`. -/
@[simp]
theorem strictMonoIntervalEquivPosSpacings_symm_apply
    [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    (a b : R) (hab : a < b) (n : ℕ)
    (d : { d : Fin (n + 1) → R // (∀ i, 0 < d i) ∧ ∑ i, d i = b - a }) :
    ((strictMonoIntervalEquivPosSpacings a b hab n).symm d).1 = tupleFromSpacings a d.1 := by
  rfl

private def sortedArrayIntervalEquivMonotoneInterval
    [LinearOrder R] (a b : R) (n : ℕ) :
    { arr : Array R //
        arr.size = n ∧ List.SortedLE arr.toList ∧ ∀ r ∈ arr.toList, a ≤ r ∧ r ≤ b } ≃
      { x : Fin n → R // Monotone x ∧ (∀ i, a ≤ x i) ∧ (∀ i, x i ≤ b) } where
  toFun arr :=
    ⟨((monotoneEquivSortedArray n R).symm ⟨arr.1, arr.2.1, arr.2.2.1⟩).1,
      ((monotoneEquivSortedArray n R).symm ⟨arr.1, arr.2.1, arr.2.2.1⟩).2,
      fun i ↦ (arr.2.2.2 _ (by
        rw [monotoneEquivSortedArray_symm_apply]
        exact Array.getElem_mem_toList (arr.2.1.symm ▸ i.2))).1,
      fun i ↦ (arr.2.2.2 _ (by
        rw [monotoneEquivSortedArray_symm_apply]
        exact Array.getElem_mem_toList (arr.2.1.symm ▸ i.2))).2⟩
  invFun x :=
    ⟨(monotoneEquivSortedArray n R ⟨x.1, x.2.1⟩).1,
      (monotoneEquivSortedArray n R ⟨x.1, x.2.1⟩).2.1,
      (monotoneEquivSortedArray n R ⟨x.1, x.2.1⟩).2.2,
      fun r hr ↦ by
        rw [toList_monotoneEquivSortedArray, List.mem_ofFn] at hr
        rcases hr with ⟨i, rfl⟩
        exact ⟨x.2.2.1 i, x.2.2.2 i⟩⟩
  left_inv arr := by
    apply Subtype.ext
    dsimp only
    have h := (monotoneEquivSortedArray n R).apply_symm_apply ⟨arr.1, arr.2.1, arr.2.2.1⟩
    exact congrArg Subtype.val h
  right_inv x := by
    apply Subtype.ext
    dsimp only
    have h := (monotoneEquivSortedArray n R).symm_apply_apply ⟨x.1, x.2.1⟩
    exact congrArg Subtype.val h

/-- Bijection between sorted size-`n` arrays with entries in `[a, b]` and non-negative
`(n + 1)`-tuples of spacings summing to `b - a`. -/
def sortedArrayIntervalEquivNonnegSpacings
    [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    (a b : R) (hab : a ≤ b) (n : ℕ) :
    { arr : Array R //
        arr.size = n ∧ List.SortedLE arr.toList ∧ ∀ r ∈ arr.toList, a ≤ r ∧ r ≤ b } ≃
      { d : Fin (n + 1) → R // (∀ i, 0 ≤ d i) ∧ ∑ i, d i = b - a } :=
  (sortedArrayIntervalEquivMonotoneInterval a b n).trans
    (monotoneIntervalEquivNonnegSpacings a b hab n)

/-- Forward evaluation of `sortedArrayIntervalEquivNonnegSpacings`. -/
@[simp]
theorem sortedArrayIntervalEquivNonnegSpacings_apply
    [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    (a b : R) (hab : a ≤ b) (n : ℕ)
    (arr : { arr : Array R //
        arr.size = n ∧ List.SortedLE arr.toList ∧ ∀ r ∈ arr.toList, a ≤ r ∧ r ≤ b }) :
    (sortedArrayIntervalEquivNonnegSpacings a b hab n arr).1 =
      TauCeti.tupleSpacings a b
        ((monotoneEquivSortedArray n R).symm ⟨arr.1, arr.2.1, arr.2.2.1⟩).1 := by
  rfl

/-- Inverse evaluation of `sortedArrayIntervalEquivNonnegSpacings`. -/
@[simp]
theorem sortedArrayIntervalEquivNonnegSpacings_symm_apply
    [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    (a b : R) (hab : a ≤ b) (n : ℕ)
    (d : { d : Fin (n + 1) → R // (∀ i, 0 ≤ d i) ∧ ∑ i, d i = b - a }) :
    ((sortedArrayIntervalEquivNonnegSpacings a b hab n).symm d).1 =
      Array.ofFn (tupleFromSpacings a d.1) := by
  rfl

private def symIntervalEquivMonotoneInterval
    [LinearOrder R] (a b : R) (n : ℕ) :
    { s : Sym R n // ∀ r ∈ s, a ≤ r ∧ r ≤ b } ≃
      { x : Fin n → R // Monotone x ∧ (∀ i, a ≤ x i) ∧ (∀ i, x i ≤ b) } where
  toFun s :=
    ⟨((Tuple.monotoneEquivSym n R).symm s.1).1,
      ((Tuple.monotoneEquivSym n R).symm s.1).2,
      fun i ↦ (s.2 _ (by
        have hmem : ((Tuple.monotoneEquivSym n R).symm s.1).1 i ∈
            (s.1.1.sort (· ≤ ·)) := by
          rw [Tuple.monotoneEquivSym_symm_apply]
          exact List.get_mem _ _
        exact (Multiset.mem_sort (· ≤ ·)).mp hmem)).1,
      fun i ↦ (s.2 _ (by
        have hmem : ((Tuple.monotoneEquivSym n R).symm s.1).1 i ∈
            (s.1.1.sort (· ≤ ·)) := by
          rw [Tuple.monotoneEquivSym_symm_apply]
          exact List.get_mem _ _
        exact (Multiset.mem_sort (· ≤ ·)).mp hmem)).2⟩
  invFun x :=
    ⟨Tuple.monotoneEquivSym n R ⟨x.1, x.2.1⟩,
      fun r hr ↦ by
        have hmem : r ∈ (Tuple.monotoneEquivSym n R ⟨x.1, x.2.1⟩ : Multiset R) := hr
        rw [Tuple.coe_monotoneEquivSym, Multiset.mem_coe, List.mem_ofFn] at hmem
        rcases hmem with ⟨i, rfl⟩
        exact ⟨x.2.2.1 i, x.2.2.2 i⟩⟩
  left_inv s := by
    apply Subtype.ext
    exact (Tuple.monotoneEquivSym n R).apply_symm_apply s.1
  right_inv x := by
    apply Subtype.ext
    dsimp only
    have h := (Tuple.monotoneEquivSym n R).symm_apply_apply ⟨x.1, x.2.1⟩
    exact congrArg Subtype.val h

/-- Bijection between `n`-element multisets in `[a, b]` (`Sym R n`) and non-negative
`(n + 1)`-tuples of spacings summing to `b - a`. -/
def symIntervalEquivNonnegSpacings
    [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    (a b : R) (hab : a ≤ b) (n : ℕ) :
    { s : Sym R n // ∀ r ∈ s, a ≤ r ∧ r ≤ b } ≃
      { d : Fin (n + 1) → R // (∀ i, 0 ≤ d i) ∧ ∑ i, d i = b - a } :=
  (symIntervalEquivMonotoneInterval a b n).trans
    (monotoneIntervalEquivNonnegSpacings a b hab n)

/-- Forward evaluation of `symIntervalEquivNonnegSpacings`. -/
@[simp]
theorem symIntervalEquivNonnegSpacings_apply
    [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    (a b : R) (hab : a ≤ b) (n : ℕ)
    (s : { s : Sym R n // ∀ r ∈ s, a ≤ r ∧ r ≤ b }) :
    (symIntervalEquivNonnegSpacings a b hab n s).1 =
      TauCeti.tupleSpacings a b ((Tuple.monotoneEquivSym n R).symm s.1).1 := by
  rfl

/-- Inverse evaluation of `symIntervalEquivNonnegSpacings`. -/
@[simp]
theorem symIntervalEquivNonnegSpacings_symm_apply
    [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    (a b : R) (hab : a ≤ b) (n : ℕ)
    (d : { d : Fin (n + 1) → R // (∀ i, 0 ≤ d i) ∧ ∑ i, d i = b - a }) :
    ((symIntervalEquivNonnegSpacings a b hab n).symm d).1 =
      Tuple.monotoneEquivSym n R ⟨tupleFromSpacings a d.1, monotone_tupleFromSpacings d.2.1⟩ := by
  rfl

end TupleSpacingBridge

/-! ### Section 4: Concrete Non-Vacuity and Sharpness Witnesses on `Fin 3 → ℤ` -/

section ConcreteWitnesses

/-- Non-vacuity witness on `Fin 3 → ℤ`: exhibits a monotone tuple `![1, 3, 7]` in `[0, 10]`
together with its sorted array image, order-statistic array agreement with a permuted tuple
`![7, 1, 3]`, telescoping absolute spacing sum equal to `10`, and exact left/right spacing
inversion. -/
private theorem finThreeMonotoneArraySpacing_witness :
    let x : Fin 3 → ℤ := ![1, 3, 7]
    let y : Fin 3 → ℤ := ![7, 1, 3]
    Monotone x ∧
      (∀ i, (0 : ℤ) ≤ x i) ∧
      (∀ i, x i ≤ 10) ∧
      (arrayOfTupleEquiv 3 ℤ x).1.toList = [1, 3, 7] ∧
      orderStatisticArray y = orderStatisticArray x ∧
      (orderStatisticArray x).toList = [1, 3, 7] ∧
      ∑ i, |TauCeti.tupleSpacings (0 : ℤ) 10 x i| = 10 - 0 ∧
      tupleFromSpacings (0 : ℤ) (TauCeti.tupleSpacings (0 : ℤ) 10 x) = x ∧
      TauCeti.tupleSpacings (0 : ℤ) 10 (tupleFromSpacings (0 : ℤ) (![1, 2, 4, 3] : Fin 4 → ℤ)) =
        ![1, 2, 4, 3] := by
  intro x y
  have hx_mono : Monotone x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [x]
  have hx_lo : ∀ i, (0 : ℤ) ≤ x i := by
    intro i
    fin_cases i <;> simp [x]
  have hx_hi : ∀ i, x i ≤ 10 := by
    intro i
    fin_cases i <;> simp [x]
  have hperm : ∃ σ : Equiv.Perm (Fin 3), y = x ∘ σ := by
    refine ⟨Equiv.swap (0 : Fin 3) 2 * Equiv.swap (1 : Fin 3) 2, ?_⟩
    funext i
    fin_cases i <;> decide
  have harr_x : (orderStatisticArray x).toList = [1, 3, 7] := by
    rw [orderStatisticArray_def, Array.toList_ofFn]
    have hfun : (fun k ↦ TauCeti.orderStatistic k x) = x :=
      (orderStatistic_eq_self_iff_monotone x).mpr hx_mono
    rw [hfun]
    decide
  have hsum_d : ∑ i : Fin 4, (![1, 2, 4, 3] : Fin 4 → ℤ) i = 10 - 0 := by
    decide
  refine ⟨hx_mono, hx_lo, hx_hi, ?_, ?_, harr_x, ?_, ?_, ?_⟩
  · rw [toList_arrayOfTupleEquiv]
    decide
  · exact orderStatisticArray_eq_iff_exists_perm.mpr hperm
  · exact tupleSpacings_nonneg_telescope_simp hx_mono hx_lo hx_hi (by norm_num)
  · exact tupleFromSpacings_tupleSpacings (0 : ℤ) 10 x
  · exact tupleSpacings_tupleFromSpacings hsum_d

/-- Sharpness witness on `Fin 3 → ℤ`: the non-monotone tuple `![1, 7, 3]` in `[0, 10]`
violates monotonicity, has a strictly negative consecutive spacing at index `2 : Fin 4`,
and has sum of absolute spacings strictly greater than `10 - 0`. -/
private theorem finThreeNonMonotone_negSpacing_witness :
    let z : Fin 3 → ℤ := ![1, 7, 3]
    ¬ Monotone z ∧
      (∀ i, (0 : ℤ) ≤ z i) ∧
      (∀ i, z i ≤ 10) ∧
      TauCeti.tupleSpacings (0 : ℤ) 10 z 2 < 0 ∧
      (0 : ℤ) + 10 - 0 < ∑ i, |TauCeti.tupleSpacings (0 : ℤ) 10 z i| := by
  intro z
  have hnotmono : ¬ Monotone z := by
    intro hm
    have h12 : z 1 ≤ z 2 := hm (by decide : (1 : Fin 3) ≤ 2)
    norm_num [z] at h12
  have hz_lo : ∀ i, (0 : ℤ) ≤ z i := by
    intro i
    fin_cases i <;> simp [z]
  have hz_hi : ∀ i, z i ≤ 10 := by
    intro i
    fin_cases i <;> simp [z]
  have hsp0 : TauCeti.tupleSpacings (0 : ℤ) 10 z 0 = 1 := by
    rw [TauCeti.tupleSpacings_zero]
    norm_num [z]
  have hsp1 : TauCeti.tupleSpacings (0 : ℤ) 10 z 1 = 6 := by
    have h := TauCeti.tupleSpacings_castSucc_succ (0 : ℤ) 10 z (0 : Fin 2)
    simpa [z] using h
  have hsp2 : TauCeti.tupleSpacings (0 : ℤ) 10 z 2 = -4 := by
    have h := TauCeti.tupleSpacings_castSucc_succ (0 : ℤ) 10 z (1 : Fin 2)
    simpa [z] using h
  have hsp3 : TauCeti.tupleSpacings (0 : ℤ) 10 z 3 = 7 := by
    have h := TauCeti.tupleSpacings_last (0 : ℤ) 10 z
    simpa [z] using h
  refine ⟨hnotmono, hz_lo, hz_hi, ?_, ?_⟩
  · norm_num [hsp2]
  · rw [Fin.sum_univ_four, hsp0, hsp1, hsp2, hsp3]
    norm_num

end ConcreteWitnesses

end PaperLib.Data.OrderStatSpacingShuffleInterop
