module

public import PaperLib.Combinatorics.Words.FreeWordAction
public import Mathlib.Combinatorics.Enumerative.Composition

import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Data.List.Permutation

/-!
# V-Shaped Words and Dynkin Elements in Free Associative Algebras

This module develops V-shaped words over linear orders, left-nested commutator Dynkin elements
$V^S$ in the free associative algebra `MonoidAlgebra R (FreeMonoid (Fin n))`, their signed
expansion over V-shaped words, and products of block Dynkin elements attached to integer
compositions under standard Lean axioms:

1. **V-shaped words and valley indices**:
   - the V-shape predicate `DescentAlgebra.IsVShape` on `List α` over a linear order `α`,
     equipped with a computable `Decidable` instance `DescentAlgebra.instDecidableIsVShape`;
   - the computable valley index `DescentAlgebra.valleyIdx`, uniqueness of the valley minimum,
     extremal position properties of the global maximum, and preservation under appending or
     prepending a strict upper bound (`DescentAlgebra.IsVShape.append_gt`,
     `DescentAlgebra.IsVShape.cons_gt`), together with the strictly increasing case
     `DescentAlgebra.isVShape_of_strictMono`.
2. **Dynkin elements and the V-shape expansion**:
   - the computable finite set `DescentAlgebra.vShapeWords` of V-shaped anagrams of a subset
     `S : Finset (Fin n)`;
   - left-nested commutator folds `DescentAlgebra.dynkinList` and subset Dynkin elements
     `DescentAlgebra.dynkinElem`;
   - the signed V-shape expansion `DescentAlgebra.dynkinElem_eq_sum_vShapeWords`, explicit
     coefficient formula `DescentAlgebra.coeff_dynkinElem`, unit coefficient on the sorted word
     `DescentAlgebra.coeff_dynkinElem_ofList_sort`, and homogeneous degree-`S.card` support.
3. **Products of block Dynkin elements**:
   - composition-indexed products `DescentAlgebra.dynkinProd` of block Dynkin elements and their
     homogeneous degree-`n` support `DescentAlgebra.length_eq_of_mem_support_dynkinProd`.

## Main declarations

- `DescentAlgebra.IsVShape`, `DescentAlgebra.instDecidableIsVShape`, `DescentAlgebra.valleyIdx`,
  `DescentAlgebra.isVShape_of_strictMono`.
- `DescentAlgebra.vShapeWords`, `DescentAlgebra.ofList_sort_mem_vShapeWords`,
  `DescentAlgebra.valleyIdx_sort`.
- `DescentAlgebra.dynkinList`, `DescentAlgebra.dynkinElem`,
  `DescentAlgebra.dynkinElem_eq_sum_vShapeWords`, `DescentAlgebra.coeff_dynkinElem`,
  `DescentAlgebra.coeff_dynkinElem_ofList_sort`,
  `DescentAlgebra.length_eq_of_mem_support_dynkinElem`.
- `DescentAlgebra.dynkinProd`, `DescentAlgebra.length_eq_of_mem_support_dynkinProd`,
  `DescentAlgebra.dynkinProd_mem_homogeneousWordSubmodule`.
-/

public section

namespace DescentAlgebra

open Finset

/-! ### V-shaped lists and valley indices -/

section VShape

/-- A finite list `l : List α` over a linear order has **V-shape** if there is a valley index
`m : Fin l.length` such that `l` strictly decreases up to `m` and strictly increases from `m`
onward. -/
def IsVShape {α : Type*} [LinearOrder α] (l : List α) : Prop :=
  ∃ m : Fin l.length,
    (∀ i j : Fin l.length, i < j → j ≤ m → l.get j < l.get i) ∧
    (∀ i j : Fin l.length, m ≤ i → i < j → l.get i < l.get j)

/-- Unfolding characterization of `IsVShape`. -/
theorem isVShape_def {α : Type*} [LinearOrder α] (l : List α) :
    IsVShape l ↔ ∃ m : Fin l.length,
      (∀ i j : Fin l.length, i < j → j ≤ m → l.get j < l.get i) ∧
      (∀ i j : Fin l.length, m ≤ i → i < j → l.get i < l.get j) := by rfl

/-- Computable decidability of `IsVShape l` over any linear order. -/
instance instDecidableIsVShape {α : Type*} [LinearOrder α] (l : List α) :
    Decidable (IsVShape l) :=
  decidable_of_iff
    (∃ m : Fin l.length,
      (∀ i j : Fin l.length, i < j → j ≤ m → l.get j < l.get i) ∧
      (∀ i j : Fin l.length, m ≤ i → i < j → l.get i < l.get j))
    (isVShape_def l).symm

/-- The empty list does not have V-shape. -/
@[simp]
theorem not_isVShape_nil {α : Type*} [LinearOrder α] : ¬ IsVShape ([] : List α) := by
  rw [isVShape_def]
  rintro ⟨m, _⟩
  exact Fin.elim0 m

/-- Every singleton list `[a]` has V-shape. -/
theorem isVShape_singleton {α : Type*} [LinearOrder α] (a : α) : IsVShape [a] := by
  rw [isVShape_def]
  exact ⟨⟨0, Nat.zero_lt_one⟩,
    fun i j hij _ ↦ absurd (Fin.lt_def.mp hij) (by
      have hi := i.isLt; have hj := j.isLt
      simp only [List.length_singleton] at hi hj; omega),
    fun i j _ hij ↦ absurd (Fin.lt_def.mp hij) (by
      have hi := i.isLt; have hj := j.isLt
      simp only [List.length_singleton] at hi hj; omega)⟩

/-- Computable valley index of a list `l : List α`: the first index achieving the global minimum
of `l`. For any V-shaped list `l`, this equals the unique valley index `m : Fin l.length`. -/
def valleyIdx {α : Type*} [LinearOrder α] (l : List α) : ℕ :=
  l.findIdx (fun a ↦ decide (∀ b ∈ l, a ≤ b))

/-- Explicit definition of `valleyIdx`. -/
theorem valleyIdx_def {α : Type*} [LinearOrder α] (l : List α) :
    valleyIdx l = l.findIdx (fun a ↦ decide (∀ b ∈ l, a ≤ b)) := by rfl

namespace IsVShape

/-- In a V-shaped list with valley index `m`, `l.get m` is a global minimum of `l`. -/
theorem min_at_valley {α : Type*} [LinearOrder α] {l : List α} {m : Fin l.length}
    (hdec : ∀ i j : Fin l.length, i < j → j ≤ m → l.get j < l.get i)
    (hinc : ∀ i j : Fin l.length, m ≤ i → i < j → l.get i < l.get j)
    (i : Fin l.length) : l.get m ≤ l.get i := by
  rcases lt_trichotomy i m with him | rfl | hmi
  · exact (hdec i m him le_rfl).le
  · exact le_rfl
  · exact (hinc m i le_rfl hmi).le

/-- Uniqueness of the valley index `m` witnessing V-shape of `l`. -/
theorem unique_valley {α : Type*} [LinearOrder α] {l : List α} {m₁ m₂ : Fin l.length}
    (hdec₁ : ∀ i j : Fin l.length, i < j → j ≤ m₁ → l.get j < l.get i)
    (hinc₁ : ∀ i j : Fin l.length, m₁ ≤ i → i < j → l.get i < l.get j)
    (hdec₂ : ∀ i j : Fin l.length, i < j → j ≤ m₂ → l.get j < l.get i)
    (hinc₂ : ∀ i j : Fin l.length, m₂ ≤ i → i < j → l.get i < l.get j) :
    m₁ = m₂ := by
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hlt
  · exact absurd (hdec₂ m₁ m₂ hlt le_rfl) (not_lt_of_ge (hinc₁ m₁ m₂ le_rfl hlt).le)
  · rfl
  · exact absurd (hdec₁ m₂ m₁ hlt le_rfl) (not_lt_of_ge (hinc₂ m₂ m₁ le_rfl hlt).le)

/-- For any V-shaped list `l`, `valleyIdx l < l.length`. -/
theorem valleyIdx_lt {α : Type*} [LinearOrder α] {l : List α} (h : IsVShape l) :
    valleyIdx l < l.length := by
  obtain ⟨m, hdec, hinc⟩ := (isVShape_def l).mp h
  rw [valleyIdx_def, List.findIdx_lt_length]
  refine ⟨l.get m, List.get_mem l m, decide_eq_true fun b hb ↦ ?_⟩
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hb
  exact min_at_valley hdec hinc i

/-- For any valley witness `m` of `l`, `valleyIdx l = m.val`. -/
theorem get_valleyIdx_eq {α : Type*} [LinearOrder α] {l : List α} {m : Fin l.length}
    (hdec : ∀ i j : Fin l.length, i < j → j ≤ m → l.get j < l.get i)
    (hinc : ∀ i j : Fin l.length, m ≤ i → i < j → l.get i < l.get j) :
    valleyIdx l = m := by
  have hlt : valleyIdx l < l.length := valleyIdx_lt ((isVShape_def l).mpr ⟨m, hdec, hinc⟩)
  have hpred : (∀ b ∈ l, l[valleyIdx l] ≤ b) := by
    have hfg := List.findIdx_getElem (xs := l) (p := fun a ↦ decide (∀ b ∈ l, a ≤ b)) (w := hlt)
    exact decide_eq_true_eq.mp hfg
  by_contra hne
  have hm_lt : l.get m < l[valleyIdx l] := by
    rcases lt_or_gt_of_ne (fun heq : (⟨valleyIdx l, hlt⟩ : Fin l.length) = m ↦
        hne (congrArg Fin.val heq)) with h1 | h2
    · exact hdec ⟨valleyIdx l, hlt⟩ m h1 le_rfl
    · exact hinc m ⟨valleyIdx l, hlt⟩ le_rfl h2
  exact not_lt_of_ge (hpred (l.get m) (List.get_mem l m)) hm_lt

/-- If a V-shaped list achieves its minimum at index `0`, it is strictly increasing everywhere. -/
theorem strictMono_of_head_le {α : Type*} [LinearOrder α] {l : List α} (h : IsVShape l)
    (hl : 0 < l.length) (hhead : ∀ j : Fin l.length, l.get ⟨0, hl⟩ ≤ l.get j) :
    ∀ i j : Fin l.length, i < j → l.get i < l.get j := by
  obtain ⟨m, hdec, hinc⟩ := (isVShape_def l).mp h
  have hm0 : m = ⟨0, hl⟩ := by
    by_contra hne
    have hpos : (⟨0, hl⟩ : Fin l.length) < m :=
      Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0))
    exact not_lt_of_ge (hhead m) (hdec ⟨0, hl⟩ m hpos le_rfl)
  subst hm0
  intro i j hij
  exact hinc i j (Fin.le_def.mpr (Nat.zero_le _)) hij

/-- Any global maximum of a V-shaped list occurs either at the first position or at the last
position. -/
theorem max_at_head_or_last {α : Type*} [LinearOrder α] {l : List α} (h : IsVShape l)
    {M : α} (hM : ∀ x ∈ l, x ≤ M) {i : Fin l.length} (hi : l.get i = M) :
    i.val = 0 ∨ i.val + 1 = l.length := by
  obtain ⟨m, hdec, hinc⟩ := (isVShape_def l).mp h
  by_contra hnot
  push Not at hnot
  have hi0 : 0 < i.val := Nat.pos_of_ne_zero hnot.1
  have hi_last : i.val + 1 < l.length := Nat.lt_of_le_of_ne i.isLt hnot.2
  let i_prev : Fin l.length := ⟨i.val - 1, by omega⟩
  let i_next : Fin l.length := ⟨i.val + 1, hi_last⟩
  have hlt1 : i_prev < i := Fin.lt_def.mpr (by simp [i_prev]; omega)
  have hlt2 : i < i_next := Fin.lt_def.mpr (by simp [i_next])
  rcases le_or_gt i m with him | hmi
  · exact not_lt_of_ge (hi ▸ hM (l.get i_prev) (List.get_mem l i_prev)) (hdec i_prev i hlt1 him)
  · exact not_lt_of_ge (hi ▸ hM (l.get i_next) (List.get_mem l i_next))
      (hinc i i_next hmi.le hlt2)

/-- Appending an element `x` strictly greater than all entries of a V-shaped list `u` preserves
V-shape and preserves `valleyIdx`. -/
theorem append_gt {α : Type*} [LinearOrder α] {u : List α} (hu : IsVShape u)
    {x : α} (hx : ∀ y ∈ u, y < x) :
    IsVShape (u ++ [x]) ∧ valleyIdx (u ++ [x]) = valleyIdx u := by
  obtain ⟨m, hdec, hinc⟩ := (isVShape_def u).mp hu
  have hlen : (u ++ [x]).length = u.length + 1 := by simp
  let m' : Fin (u ++ [x]).length := ⟨m.val, by omega⟩
  have hget_lt : ∀ (k : Fin (u ++ [x]).length) (hk : k.val < u.length),
      (u ++ [x]).get k = u.get ⟨k.val, hk⟩ := fun k hk ↦ by simp [List.getElem_append_left hk]
  have hget_last : ∀ (k : Fin (u ++ [x]).length) (hk : k.val = u.length),
      (u ++ [x]).get k = x := fun k hk ↦ by simp [hk]
  have hdec' : ∀ i j : Fin (u ++ [x]).length, i < j → j ≤ m' →
      (u ++ [x]).get j < (u ++ [x]).get i := fun i j hij hjm ↦ by
    have hj_lt : j.val < u.length := by have : j.val ≤ m.val := hjm; omega
    have hi_lt : i.val < u.length := lt_trans hij hj_lt
    rw [hget_lt i hi_lt, hget_lt j hj_lt]
    exact hdec ⟨i.val, hi_lt⟩ ⟨j.val, hj_lt⟩ hij hjm
  have hinc' : ∀ i j : Fin (u ++ [x]).length, m' ≤ i → i < j →
      (u ++ [x]).get i < (u ++ [x]).get j := fun i j hmi hij ↦ by
    have hj_lt1 : j.val < u.length + 1 := by simpa [hlen] using j.isLt
    have hi_lt : i.val < u.length := by have : i.val < j.val := hij; omega
    rw [hget_lt i hi_lt]
    by_cases hj_lt : j.val < u.length
    · rw [hget_lt j hj_lt]; exact hinc ⟨i.val, hi_lt⟩ ⟨j.val, hj_lt⟩ hmi hij
    · rw [hget_last j (by omega)]; exact hx _ (List.get_mem u ⟨i.val, hi_lt⟩)
  exact ⟨(isVShape_def _).mpr ⟨m', hdec', hinc'⟩,
    by rw [get_valleyIdx_eq hdec hinc, get_valleyIdx_eq hdec' hinc']⟩

/-- Prepending an element `x` strictly greater than all entries of a V-shaped list `u` preserves
V-shape and increments `valleyIdx` by `1`. -/
theorem cons_gt {α : Type*} [LinearOrder α] {u : List α} (hu : IsVShape u)
    {x : α} (hx : ∀ y ∈ u, y < x) :
    IsVShape (x :: u) ∧ valleyIdx (x :: u) = valleyIdx u + 1 := by
  obtain ⟨m, hdec, hinc⟩ := (isVShape_def u).mp hu
  let m' : Fin (x :: u).length := ⟨m.val + 1, by simp⟩
  have hget_pos : ∀ (k : Fin (x :: u).length) (hk : 0 < k.val),
      (x :: u).get k = u.get ⟨k.val - 1, by
        have := k.isLt; simp only [List.length_cons] at *; omega⟩ := fun k hk ↦ by
    obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have hlt : k.val - 1 < u.length := by have : k.val < u.length + 1 := k.isLt; omega
    change (x :: u)[k.val]'k.isLt = u[k.val - 1]'hlt; simp [hp]
  have hdec' : ∀ i j : Fin (x :: u).length, i < j → j ≤ m' →
      (x :: u).get j < (x :: u).get i := fun i j hij hjm ↦ by
    have hjpos : 0 < j.val := lt_of_le_of_lt (Nat.zero_le _) hij
    have hj_lt : j.val - 1 < u.length := by have : j.val < u.length + 1 := j.isLt; omega
    rw [hget_pos j hjpos]
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · have hi_eq : (x :: u).get i = x := by change (x :: u)[i.val]'i.isLt = x; simp [hi0]
      rw [hi_eq]; exact hx _ (List.get_mem u ⟨j.val - 1, hj_lt⟩)
    · have hi_lt : i.val - 1 < u.length := by have : i.val < u.length + 1 := i.isLt; omega
      rw [hget_pos i hipos]
      exact hdec ⟨i.val - 1, hi_lt⟩ ⟨j.val - 1, hj_lt⟩
        (Fin.lt_def.mpr (by have : i.val < j.val := hij; dsimp; omega))
        (Fin.le_def.mpr (by have : j.val ≤ m.val + 1 := hjm; dsimp; omega))
  have hinc' : ∀ i j : Fin (x :: u).length, m' ≤ i → i < j →
      (x :: u).get i < (x :: u).get j := fun i j hmi hij ↦ by
    have hi_pos : 0 < i.val := by have : m.val + 1 ≤ i.val := hmi; omega
    have hj_pos : 0 < j.val := by have : i.val < j.val := hij; omega
    have hi_lt : i.val - 1 < u.length := by have : i.val < u.length + 1 := i.isLt; omega
    have hj_lt : j.val - 1 < u.length := by have : j.val < u.length + 1 := j.isLt; omega
    rw [hget_pos i hi_pos, hget_pos j hj_pos]
    exact hinc ⟨i.val - 1, hi_lt⟩ ⟨j.val - 1, hj_lt⟩
      (Fin.le_def.mpr (by have : m.val + 1 ≤ i.val := hmi; dsimp; omega))
      (Fin.lt_def.mpr (by have : i.val < j.val := hij; dsimp; omega))
  exact ⟨(isVShape_def _).mpr ⟨m', hdec', hinc'⟩,
    by rw [get_valleyIdx_eq hdec hinc, get_valleyIdx_eq hdec' hinc']⟩

/-- Dropping the last element of a V-shaped list `u ++ [x]` with `u` nonempty preserves
V-shape. -/
theorem of_concat_gt {α : Type*} [LinearOrder α] {u : List α} {x : α}
    (h : IsVShape (u ++ [x])) (hu : u ≠ []) : IsVShape u := by
  obtain ⟨m, hdec, hinc⟩ := (isVShape_def _).mp h
  have hu_pos : 0 < u.length := List.length_pos_of_ne_nil hu
  have hlen : (u ++ [x]).length = u.length + 1 := by simp
  let m₀ : Fin u.length :=
    if hm : m.val < u.length then ⟨m.val, hm⟩ else ⟨u.length - 1, Nat.sub_lt hu_pos zero_lt_one⟩
  rw [isVShape_def]
  refine ⟨m₀, fun i j hij hjm ↦ ?_, fun i j hmi hij ↦ ?_⟩
  · let i' : Fin (u ++ [x]).length := ⟨i.val, by omega⟩
    let j' : Fin (u ++ [x]).length := ⟨j.val, by omega⟩
    have hj'm : j' ≤ m := by
      change j.val ≤ m.val; dsimp [m₀] at hjm; split_ifs at hjm with hm
      · exact hjm
      · have := j.isLt; omega
    simpa [i', j', List.getElem_append_left i.isLt, List.getElem_append_left j.isLt] using
      hdec i' j' hij hj'm
  · let i' : Fin (u ++ [x]).length := ⟨i.val, by omega⟩
    let j' : Fin (u ++ [x]).length := ⟨j.val, by omega⟩
    have hmi' : m ≤ i' := by
      change m.val ≤ i.val; dsimp [m₀] at hmi; split_ifs at hmi with hm
      · exact hmi
      · have : m.val < u.length + 1 := by simpa [hlen] using m.isLt
        have : i.val < u.length := i.isLt; have : u.length - 1 ≤ i.val := hmi; omega
    simpa [i', j', List.getElem_append_left i.isLt, List.getElem_append_left j.isLt] using
      hinc i' j' hmi' hij

/-- Dropping the head of a V-shaped list `x :: u` with `u` nonempty preserves V-shape. -/
theorem of_cons_gt {α : Type*} [LinearOrder α] {u : List α} {x : α}
    (h : IsVShape (x :: u)) (hu : u ≠ []) : IsVShape u := by
  obtain ⟨m, hdec, hinc⟩ := (isVShape_def _).mp h
  have hu_pos : 0 < u.length := List.length_pos_of_ne_nil hu
  rw [isVShape_def]
  rcases Nat.eq_zero_or_pos m.val with hm0 | hmpos
  · refine ⟨⟨0, hu_pos⟩, fun i j hij hj0 ↦ absurd (Fin.lt_def.mp hij) (by
        have : j.val ≤ 0 := hj0; omega), fun i j _ hij ↦ ?_⟩
    simpa using hinc i.succ j.succ (Fin.le_def.mpr (by simp [hm0])) (Fin.succ_lt_succ_iff.mpr hij)
  · have hm_lt : m.val - 1 < u.length := by have : m.val < u.length + 1 := m.isLt; omega
    refine ⟨⟨m.val - 1, hm_lt⟩, fun i j hij hjm ↦ ?_, fun i j hmi hij ↦ ?_⟩
    · have hjm' : j.succ ≤ m := Fin.le_def.mpr (by have : j.val ≤ m.val - 1 := hjm; simp; omega)
      simpa using hdec i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij) hjm'
    · have hmi' : m ≤ i.succ := Fin.le_def.mpr (by have : m.val - 1 ≤ i.val := hmi; simp; omega)
      simpa using hinc i.succ j.succ hmi' (Fin.succ_lt_succ_iff.mpr hij)

end IsVShape

/-- Every nonempty strictly increasing list `l` has V-shape with valley index `0`. -/
theorem isVShape_of_strictMono {α : Type*} [LinearOrder α] {l : List α} (hne : l ≠ [])
    (hmono : l.Pairwise (· < ·)) : IsVShape l ∧ valleyIdx l = 0 := by
  have hl : 0 < l.length := List.length_pos_of_ne_nil hne
  let m : Fin l.length := ⟨0, hl⟩
  have hdec : ∀ i j : Fin l.length, i < j → j ≤ m → l.get j < l.get i := fun i j hij hjm ↦ by
    have : j.val ≤ 0 := hjm; have : i.val < j.val := hij; omega
  have hinc : ∀ i j : Fin l.length, m ≤ i → i < j → l.get i < l.get j := fun i j _ hij ↦
    List.pairwise_iff_get.mp hmono i j hij
  exact ⟨(isVShape_def l).mpr ⟨m, hdec, hinc⟩, IsVShape.get_valleyIdx_eq hdec hinc⟩

end VShape

/-! ### V-shaped word finsets and Dynkin elements -/

section DynkinElements

/-- The computable finite set of V-shaped words on a subset `S : Finset (Fin n)`, consisting of
all words `w : FreeMonoid (Fin n)` whose underlying list is a permutation of `S.sort (· ≤ ·)` and
has V-shape. -/
def vShapeWords {n : ℕ} (S : Finset (Fin n)) : Finset (FreeMonoid (Fin n)) :=
  ((S.sort (· ≤ ·)).permutations.map FreeMonoid.ofList).toFinset.filter
    fun w ↦ IsVShape w.toList

/-- Explicit formula for `vShapeWords`. -/
theorem vShapeWords_def {n : ℕ} (S : Finset (Fin n)) :
    vShapeWords S =
      ((S.sort (· ≤ ·)).permutations.map FreeMonoid.ofList).toFinset.filter
        fun w ↦ IsVShape w.toList := by rfl

/-- Membership characterization for `vShapeWords S`. -/
@[simp, grind =]
theorem mem_vShapeWords_iff {n : ℕ} {S : Finset (Fin n)} {w : FreeMonoid (Fin n)} :
    w ∈ vShapeWords S ↔ w.toList.Perm (S.sort (· ≤ ·)) ∧ IsVShape w.toList := by
  rw [vShapeWords_def]
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_permutations]
  constructor
  · rintro ⟨⟨l, hl, rfl⟩, hv⟩
    exact ⟨hl, hv⟩
  · rintro ⟨hperm, hv⟩
    exact ⟨⟨w.toList, hperm, rfl⟩, hv⟩

/-- The set of V-shaped words on the empty subset is empty. -/
@[simp]
theorem vShapeWords_empty {n : ℕ} : vShapeWords (∅ : Finset (Fin n)) = ∅ := by
  ext w
  simp only [mem_vShapeWords_iff, Finset.sort_empty, List.perm_nil, Finset.notMem_empty,
    iff_false, not_and]
  rintro hnil
  rw [hnil]
  exact not_isVShape_nil

/-- For any nonempty `S : Finset (Fin n)`, its sorted word belongs to `vShapeWords S`. -/
theorem ofList_sort_mem_vShapeWords {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty) :
    FreeMonoid.ofList (S.sort (· ≤ ·)) ∈ vShapeWords S := by
  have hne : S.sort (· ≤ ·) ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    simp only [Finset.length_sort, List.length_nil] at hlen
    exact hS.ne_empty (Finset.card_eq_zero.mp hlen)
  rw [mem_vShapeWords_iff, FreeMonoid.toList_ofList]
  exact ⟨List.Perm.refl _, (isVShape_of_strictMono hne S.sortedLT_sort.pairwise).1⟩

/-- For any nonempty `S : Finset (Fin n)`, the sorted list `S.sort (· ≤ ·)` has valley index
`0`. -/
theorem valleyIdx_sort {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty) :
    valleyIdx (S.sort (· ≤ ·)) = 0 := by
  have hne : S.sort (· ≤ ·) ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    simp only [Finset.length_sort, List.length_nil] at hlen
    exact hS.ne_empty (Finset.card_eq_zero.mp hlen)
  exact (isVShape_of_strictMono hne S.sortedLT_sort.pairwise).2

/-- Left-nested commutator fold `[[⋯[x₀, x₁], ⋯], x_{k-1}]` of a list of letters in
`MonoidAlgebra R (FreeMonoid (Fin n))`, returning `0` on the empty list. -/
noncomputable def dynkinList (R : Type*) [Ring R] {n : ℕ} :
    List (Fin n) → MonoidAlgebra R (FreeMonoid (Fin n))
  | [] => 0
  | a :: l => l.foldl (fun acc b ↦ acc * wordGen R b - wordGen R b * acc) (wordGen R a)

/-- `dynkinList` of the empty list is `0`. -/
@[simp]
theorem dynkinList_nil (R : Type*) [Ring R] {n : ℕ} :
    dynkinList R ([] : List (Fin n)) = 0 := by rfl

/-- `dynkinList` of a singleton list `[a]` is `wordGen R a`. -/
@[simp]
theorem dynkinList_singleton (R : Type*) [Ring R] {n : ℕ} (a : Fin n) :
    dynkinList R [a] = wordGen R a := by rfl

/-- Appending a letter `b` to a nonempty list `l` takes the commutator of `dynkinList R l` with
`wordGen R b`. -/
theorem dynkinList_append_singleton (R : Type*) [Ring R] {n : ℕ} {l : List (Fin n)}
    (hl : l ≠ []) (b : Fin n) :
    dynkinList R (l ++ [b]) =
      dynkinList R l * wordGen R b - wordGen R b * dynkinList R l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a t =>
    simp only [dynkinList, List.cons_append, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The Dynkin element $V^S$ associated to `S : Finset (Fin n)`, defined as the left-nested
commutator of `wordGen R` along the increasing enumeration `S.sort (· ≤ ·)`. -/
noncomputable def dynkinElem (R : Type*) [Ring R] {n : ℕ} (S : Finset (Fin n)) :
    MonoidAlgebra R (FreeMonoid (Fin n)) :=
  dynkinList R (S.sort (· ≤ ·))

/-- Explicit definition of `dynkinElem` via `dynkinList` on `S.sort (· ≤ ·)`. -/
theorem dynkinElem_def (R : Type*) [Ring R] {n : ℕ} (S : Finset (Fin n)) :
    dynkinElem R S = dynkinList R (S.sort (· ≤ ·)) := by rfl

/-- The Dynkin element of the empty set is `0`. -/
@[simp]
theorem dynkinElem_empty (R : Type*) [Ring R] {n : ℕ} :
    dynkinElem R (∅ : Finset (Fin n)) = 0 := by
  simp [dynkinElem_def]

/-- The Dynkin element of a singleton `{a}` is `wordGen R a`. -/
@[simp]
theorem dynkinElem_singleton (R : Type*) [Ring R] {n : ℕ} (a : Fin n) :
    dynkinElem R ({a} : Finset (Fin n)) = wordGen R a := by
  simp [dynkinElem_def]

private lemma sort_eq_append_max' {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty) :
    S.sort (· ≤ ·) = (S.erase (S.max' hS)).sort (· ≤ ·) ++ [S.max' hS] := by
  let m := S.max' hS
  let S' := S.erase m
  have hperm : ((S'.sort (· ≤ ·)) ++ [m]).Perm (S.sort (· ≤ ·)) := by
    rw [List.perm_iff_count]
    intro a
    rw [List.count_append, List.count_singleton]
    have hnod1 : (S'.sort (· ≤ ·)).Nodup := S'.sort_nodup (· ≤ ·)
    have hnod2 : (S.sort (· ≤ ·)).Nodup := S.sort_nodup (· ≤ ·)
    rw [hnod1.count, hnod2.count]
    simp only [Finset.mem_sort, S']
    by_cases ha : a = m
    · subst ha
      have hmem : m ∈ S := Finset.max'_mem S hS
      simp [hmem]
    · simp [Finset.mem_erase, ha, ne_comm]
  have hpair : ((S'.sort (· ≤ ·)) ++ [m]).Pairwise (· ≤ ·) := by
    rw [List.pairwise_append]
    refine ⟨S'.pairwise_sort (· ≤ ·), List.pairwise_singleton _ m, fun a ha b hb ↦ ?_⟩
    rw [List.mem_singleton] at hb
    subst hb
    rw [Finset.mem_sort] at ha
    exact Finset.le_max' S a (Finset.mem_of_mem_erase ha)
  exact (hperm.eq_of_pairwise' hpair (S.pairwise_sort (· ≤ ·))).symm

/-- Recursive commutator peel-off of the maximum element of `S` when `1 < S.card`. -/
theorem dynkinElem_eq_commutator_erase_max' (R : Type*) [Ring R] {n : ℕ}
    {S : Finset (Fin n)} (hcard : 1 < S.card) :
    have hS : S.Nonempty := Finset.card_pos.mp (by omega)
    dynkinElem R S =
      dynkinElem R (S.erase (S.max' hS)) * wordGen R (S.max' hS) -
        wordGen R (S.max' hS) * dynkinElem R (S.erase (S.max' hS)) := by
  intro hS
  have hS' : (S.erase (S.max' hS)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.max'_mem S hS)]
    omega
  have hne : (S.erase (S.max' hS)).sort (· ≤ ·) ≠ [] := by
    intro hnil
    have hcard0 := congrArg List.length hnil
    simp only [Finset.length_sort, List.length_nil] at hcard0
    exact hS'.ne_empty (Finset.card_eq_zero.mp hcard0)
  rw [dynkinElem_def, sort_eq_append_max' hS, dynkinList_append_singleton R hne, dynkinElem_def]

private lemma vShapeWords_erase_max_partition {n : ℕ} {S : Finset (Fin n)} (hk1 : 1 < S.card) :
    let hS : S.Nonempty := Finset.card_pos.mp (by omega)
    let m := S.max' hS
    let S' := S.erase m
    let fR : FreeMonoid (Fin n) ↪ FreeMonoid (Fin n) :=
      ⟨(· * FreeMonoid.of m), fun _ _ h ↦ mul_right_cancel h⟩
    let fL : FreeMonoid (Fin n) ↪ FreeMonoid (Fin n) :=
      ⟨(FreeMonoid.of m * ·), fun _ _ h ↦ mul_left_cancel h⟩
    Disjoint ((vShapeWords S').map fR) ((vShapeWords S').map fL) ∧
      (vShapeWords S').map fR ∪ (vShapeWords S').map fL = vShapeWords S := by
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  let m := S.max' hS
  let S' := S.erase m
  have hm_mem : m ∈ S := Finset.max'_mem S hS
  have hcard' : S'.card = S.card - 1 := Finset.card_erase_of_mem hm_mem
  have hS' : S'.Nonempty := Finset.card_pos.mp (by omega)
  have hlt_S' : ∀ u ∈ vShapeWords S', ∀ y ∈ u.toList, y < m := fun u hu y hy ↦
    S.lt_max'_of_mem_erase_max' hS
      ((Finset.mem_sort (· ≤ ·)).mp ((mem_vShapeWords_iff.mp hu).1.mem_iff.mp hy))
  let fR : FreeMonoid (Fin n) ↪ FreeMonoid (Fin n) :=
    ⟨(· * FreeMonoid.of m), fun _ _ h ↦ mul_right_cancel h⟩
  let fL : FreeMonoid (Fin n) ↪ FreeMonoid (Fin n) :=
    ⟨(FreeMonoid.of m * ·), fun _ _ h ↦ mul_left_cancel h⟩
  refine ⟨Finset.disjoint_left.mpr fun w hwR hwL ↦ ?_, ?_⟩
  · obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_map.mp hwR
    obtain ⟨u₂, _, h_eq⟩ := Finset.mem_map.mp hwL
    have hu₁_ne : u₁.toList ≠ [] := fun hnil ↦ by
      have hlen0 := (mem_vShapeWords_iff.mp hu₁).1.length_eq
      rw [hnil, List.length_nil, Finset.length_sort] at hlen0
      exact hS'.ne_empty (Finset.card_eq_zero.mp hlen0.symm)
    obtain ⟨h0, tl, htl⟩ := List.exists_cons_of_ne_nil hu₁_ne
    have h_list : (FreeMonoid.of m * u₂).toList = (u₁ * FreeMonoid.of m).toList :=
      congrArg FreeMonoid.toList h_eq
    have hm_head : h0 = m := by
      have := congrArg List.head? h_list
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, htl, List.cons_append,
        List.head?_cons, Option.some.injEq] at this
      exact this.symm
    exact (hlt_S' u₁ hu₁ m (htl ▸ hm_head ▸ List.mem_cons_self)).ne rfl
  · have hsort_perm : (S'.sort (· ≤ ·) ++ [m]).Perm (S.sort (· ≤ ·)) := by
      rw [sort_eq_append_max' hS]
    ext w
    rw [Finset.mem_union]
    refine ⟨?_, fun hw ↦ ?_⟩
    · rintro (hwR | hwL)
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hwR
        have hu' := mem_vShapeWords_iff.mp hu
        rw [mem_vShapeWords_iff]
        refine ⟨?_, (IsVShape.append_gt hu'.2 (hlt_S' u hu)).1⟩
        change (u * FreeMonoid.of m).toList.Perm (S.sort (· ≤ ·))
        rw [FreeMonoid.toList_mul, FreeMonoid.toList_of]
        exact (hu'.1.append_right [m]).trans hsort_perm
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hwL
        have hu' := mem_vShapeWords_iff.mp hu
        rw [mem_vShapeWords_iff]
        refine ⟨?_, (IsVShape.cons_gt hu'.2 (hlt_S' u hu)).1⟩
        change (FreeMonoid.of m * u).toList.Perm (S.sort (· ≤ ·))
        rw [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append]
        exact (List.perm_append_singleton m u.toList).symm.trans
          ((hu'.1.append_right [m]).trans hsort_perm)
    · rcases mem_vShapeWords_iff.mp hw with ⟨hperm, hv⟩
      have hm_in : m ∈ w.toList := hperm.mem_iff.mpr ((Finset.mem_sort (· ≤ ·)).mpr hm_mem)
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm_in
      have hM : ∀ x ∈ w.toList, x ≤ m := fun x hx ↦
        Finset.le_max' S x ((Finset.mem_sort (· ≤ ·)).mp (hperm.mem_iff.mp hx))
      have hlen_w : w.toList.length = S.card := by simpa using hperm.length_eq
      have hne : w.toList ≠ [] := fun hnil ↦ by rw [hnil] at hlen_w; simp at hlen_w; omega
      rcases IsVShape.max_at_head_or_last hv hM hi with hi0 | hilast
      · right
        obtain ⟨hd, tl, hcons⟩ := List.exists_cons_of_ne_nil hne
        have hhd : hd = m := by
          change w.toList[i.val]'i.isLt = m at hi
          have hi' : w.toList[0]'(by omega) = m := by simpa [hi0] using hi
          simpa [hcons] using hi'
        subst hhd
        have htl_ne : tl ≠ [] := fun hnil ↦ by
          rw [hcons, hnil, List.length_singleton] at hlen_w; omega
        refine Finset.mem_map.mpr ⟨FreeMonoid.ofList tl, ?_, FreeMonoid.toListEquiv.injective ?_⟩
        · rw [mem_vShapeWords_iff, FreeMonoid.toList_ofList]
          have hp1 : (tl ++ [m]).Perm (S'.sort (· ≤ ·) ++ [m]) :=
            (List.perm_append_singleton m tl).trans (hcons ▸ hperm.trans hsort_perm.symm)
          exact ⟨(List.perm_append_right_iff [m]).mp hp1, IsVShape.of_cons_gt (hcons ▸ hv) htl_ne⟩
        · change (FreeMonoid.of m * FreeMonoid.ofList tl).toList = w.toList
          simp [FreeMonoid.toList_mul, FreeMonoid.toList_of, hcons]
      · left
        let u_list := w.toList.dropLast
        have hu_ne : u_list ≠ [] := fun hnil ↦ by
          have hlen_u : u_list.length = w.toList.length - 1 := List.length_dropLast
          rw [hnil, List.length_nil] at hlen_u; omega
        have hw_eq : w.toList = u_list ++ [m] := by
          have hlast : w.toList.getLast hne = m := by
            rw [List.getLast_eq_getElem]; have := i.isLt
            have hidx : w.toList.length - 1 = i.val := by omega
            change w.toList[i.val]'i.isLt = m at hi; simpa [hidx] using hi
          exact hlast ▸ (List.dropLast_append_getLast hne).symm
        refine Finset.mem_map.mpr
          ⟨FreeMonoid.ofList u_list, ?_, FreeMonoid.toListEquiv.injective ?_⟩
        · rw [mem_vShapeWords_iff, FreeMonoid.toList_ofList]
          have hp1 : (u_list ++ [m]).Perm (S'.sort (· ≤ ·) ++ [m]) :=
            hw_eq ▸ hperm.trans hsort_perm.symm
          exact ⟨(List.perm_append_right_iff [m]).mp hp1,
            IsVShape.of_concat_gt (hw_eq ▸ hv) hu_ne⟩
        · change (FreeMonoid.ofList u_list * FreeMonoid.of m).toList = w.toList
          simp [FreeMonoid.toList_mul, FreeMonoid.toList_of, hw_eq]

/-- **V-shape expansion of Dynkin elements**: for any nonempty subset `S : Finset (Fin n)`,
`dynkinElem R S` expands as the signed sum of all V-shaped anagrams `w ∈ vShapeWords S` weighted
by `(-1) ^ valleyIdx w.toList`. -/
theorem dynkinElem_eq_sum_vShapeWords (R : Type*) [Ring R] {n : ℕ}
    {S : Finset (Fin n)} (hS : S.Nonempty) :
    dynkinElem R S =
      ∑ w ∈ vShapeWords S, ((-1 : R) ^ valleyIdx w.toList) • MonoidAlgebra.single w 1 := by
  have hcard : 0 < S.card := Finset.card_pos.mpr hS
  induction hlen : S.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    rcases Nat.eq_or_lt_of_le hcard with hk1 | hk_gt
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hk1.symm
      have hv_eq : vShapeWords ({a} : Finset (Fin n)) = {FreeMonoid.of a} := by
        ext w; rw [mem_vShapeWords_iff, Finset.mem_singleton, Finset.sort_singleton]
        exact ⟨fun ⟨hp, _⟩ ↦ FreeMonoid.toListEquiv.injective hp.symm.singleton_eq.symm,
          fun h ↦ h ▸ ⟨List.Perm.refl [a], isVShape_singleton a⟩⟩
      have hval : valleyIdx [a] = 0 := by rw [valleyIdx_def, List.findIdx_cons]; simp
      rw [dynkinElem_singleton, wordGen_def, hv_eq, Finset.sum_singleton, FreeMonoid.toList_of,
        hval, pow_zero, one_smul]
    · have hk1' : 1 < S.card := by omega
      let m := S.max' hS
      let S' := S.erase m
      have hcard' : S'.card = S.card - 1 := Finset.card_erase_of_mem (Finset.max'_mem S hS)
      have hS' : S'.Nonempty := Finset.card_pos.mp (by omega)
      have h_ih := ih S'.card (by omega) hS' (Finset.card_pos.mpr hS') rfl
      rw [dynkinElem_eq_commutator_erase_max' R hk1', h_ih, wordGen_def]
      change (∑ u ∈ vShapeWords S',
          ((-1 : R) ^ valleyIdx u.toList) • MonoidAlgebra.single u (1 : R)) *
            MonoidAlgebra.single (FreeMonoid.of m) (1 : R) -
          MonoidAlgebra.single (FreeMonoid.of m) (1 : R) *
            (∑ u ∈ vShapeWords S',
              ((-1 : R) ^ valleyIdx u.toList) • MonoidAlgebra.single u (1 : R)) = _
      rw [Finset.sum_mul, Finset.mul_sum]
      have hlt_S' : ∀ u ∈ vShapeWords S', ∀ y ∈ u.toList, y < m := fun u hu y hy ↦
        S.lt_max'_of_mem_erase_max' hS
          ((Finset.mem_sort (· ≤ ·)).mp ((mem_vShapeWords_iff.mp hu).1.mem_iff.mp hy))
      have hmul_right : ∀ u ∈ vShapeWords S',
          (((-1 : R) ^ valleyIdx u.toList) • MonoidAlgebra.single u (1 : R)) *
            MonoidAlgebra.single (FreeMonoid.of m) (1 : R) =
            ((-1 : R) ^ valleyIdx (u * FreeMonoid.of m).toList) •
              MonoidAlgebra.single (u * FreeMonoid.of m) (1 : R) := fun u hu ↦ by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one, MonoidAlgebra.single_mul_single,
          mul_one, FreeMonoid.toList_mul, FreeMonoid.toList_of,
          (IsVShape.append_gt (mem_vShapeWords_iff.mp hu).2 (hlt_S' u hu)).2,
          MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      have hmul_left : ∀ u ∈ vShapeWords S',
          MonoidAlgebra.single (FreeMonoid.of m) (1 : R) *
            (((-1 : R) ^ valleyIdx u.toList) • MonoidAlgebra.single u (1 : R)) =
            - (((-1 : R) ^ valleyIdx (FreeMonoid.of m * u).toList) •
              MonoidAlgebra.single (FreeMonoid.of m * u) (1 : R)) := fun u hu ↦ by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one, MonoidAlgebra.single_mul_single,
          one_mul, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
          (IsVShape.cons_gt (mem_vShapeWords_iff.mp hu).2 (hlt_S' u hu)).2, pow_succ, mul_neg_one,
          MonoidAlgebra.smul_single, smul_eq_mul, mul_one, MonoidAlgebra.single_neg, neg_neg]
      rw [Finset.sum_congr rfl hmul_right, Finset.sum_congr rfl hmul_left,
        Finset.sum_neg_distrib, sub_neg_eq_add]
      obtain ⟨hdisj, hunion⟩ := vShapeWords_erase_max_partition hk1'
      rw [← hunion, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
      rfl

/-- Explicit coefficient of any word `w` in `dynkinElem R S`. -/
theorem coeff_dynkinElem (R : Type*) [Ring R] {n : ℕ} (S : Finset (Fin n))
    (w : FreeMonoid (Fin n)) :
    (dynkinElem R S).coeff w =
      if w ∈ vShapeWords S then (-1 : R) ^ valleyIdx w.toList else 0 := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [dynkinElem_empty, MonoidAlgebra.coeff_zero, Finsupp.zero_apply, vShapeWords_empty]
    simp
  · rw [dynkinElem_eq_sum_vShapeWords R hS, MonoidAlgebra.coeff_sum]
    change (∑ x ∈ vShapeWords S,
      ((-1 : R) ^ valleyIdx x.toList • MonoidAlgebra.single x (1 : R)).coeff) w = _
    rw [Finset.sum_apply']
    simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, MonoidAlgebra.coeff_single,
      smul_eq_mul]
    by_cases hw : w ∈ vShapeWords S
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hw h), Finset.sum_eq_single w]
      · simp
      · intro u _ hne
        simp [hne]
      · intro hnot
        exact absurd hw hnot
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hw), Finset.sum_eq_zero]
      intro u hu
      have hne : u ≠ w := fun heq ↦ hw (heq ▸ hu)
      simp [hne]

/-- For any nonempty `S : Finset (Fin n)`, the coefficient of the increasing word
`FreeMonoid.ofList (S.sort (· ≤ ·))` in `dynkinElem R S` is `1`. -/
@[simp]
theorem coeff_dynkinElem_ofList_sort (R : Type*) [Ring R] {n : ℕ} {S : Finset (Fin n)}
    (hS : S.Nonempty) :
    (dynkinElem R S).coeff (FreeMonoid.ofList (S.sort (· ≤ ·))) = 1 := by
  rw [coeff_dynkinElem, ite_eq_left_iff.mpr (fun h ↦ absurd (ofList_sort_mem_vShapeWords hS) h),
    FreeMonoid.toList_ofList, valleyIdx_sort hS, pow_zero]

/-- Every word in the support of `dynkinElem R S` has length `S.card`. -/
theorem length_eq_of_mem_support_dynkinElem {R : Type*} [Ring R] {n : ℕ}
    {S : Finset (Fin n)} {w : FreeMonoid (Fin n)} (hw : w ∈ (dynkinElem R S).coeff.support) :
    w.toList.length = S.card := by
  rw [Finsupp.mem_support_iff, coeff_dynkinElem] at hw
  split_ifs at hw with hmem
  · simpa using (mem_vShapeWords_iff.mp hmem).1.length_eq
  · exact absurd rfl hw

/-- Every Dynkin element `dynkinElem R S` belongs to the homogeneous submodule of degree
`S.card`. -/
theorem dynkinElem_mem_homogeneousWordSubmodule (R : Type*) [Ring R] {n : ℕ}
    (S : Finset (Fin n)) :
    dynkinElem R S ∈ homogeneousWordSubmodule R (Fin n) S.card := by
  rw [mem_homogeneousWordSubmodule_iff]
  exact fun _ hw ↦ length_eq_of_mem_support_dynkinElem hw

/-- Product of block Dynkin elements $\mathbf{V}_\alpha = \prod_{i = 0}^{\ell(\alpha) - 1}
V^{\mathrm{Block}(\alpha)_i}$ associated to a composition `α : Composition n`. -/
noncomputable def dynkinProd (R : Type*) [Ring R] {n : ℕ} (α : Composition n) :
    MonoidAlgebra R (FreeMonoid (Fin n)) :=
  ((List.finRange α.length).map fun i ↦ dynkinElem R (Finset.univ.image (α.embedding i))).prod

/-- Explicit definition of `dynkinProd`. -/
theorem dynkinProd_def (R : Type*) [Ring R] {n : ℕ} (α : Composition n) :
    dynkinProd R α =
      ((List.finRange α.length).map fun i ↦
        dynkinElem R (Finset.univ.image (α.embedding i))).prod := by rfl

private lemma length_eq_of_mem_support_list_prod {R : Type*} [Ring R] {n : ℕ}
    {ι : Type*} (ls : List ι) (f : ι → MonoidAlgebra R (FreeMonoid (Fin n))) (d : ι → ℕ)
    (hf : ∀ i ∈ ls, ∀ w ∈ (f i).coeff.support, w.toList.length = d i) :
    ∀ w ∈ (ls.map f).prod.coeff.support, w.toList.length = (ls.map d).sum := by
  classical
  induction ls with
  | nil =>
    intro w hw
    simp only [List.map_nil, List.prod_nil] at hw
    have hw1 := MonoidAlgebra.support_coeff_one_subset hw
    rw [Finset.mem_one] at hw1
    simp [hw1]
  | cons i ls ih =>
    intro w hw
    simp only [List.map_cons, List.prod_cons, List.sum_cons] at hw ⊢
    have hsub := MonoidAlgebra.support_coeff_mul_subset _ _ hw
    rw [Finset.mem_mul] at hsub
    obtain ⟨u, hu, v, hv, rfl⟩ := hsub
    rw [FreeMonoid.toList_mul, List.length_append,
      hf i List.mem_cons_self u hu,
      ih (fun j hj ↦ hf j (List.mem_cons_of_mem i hj)) v hv]

/-- Every word in the support of `dynkinProd R α` has length `n`. -/
theorem length_eq_of_mem_support_dynkinProd {R : Type*} [Ring R] {n : ℕ} {α : Composition n}
    {w : FreeMonoid (Fin n)} (hw : w ∈ (dynkinProd R α).coeff.support) :
    w.toList.length = n := by
  rw [dynkinProd_def] at hw
  have hlen := length_eq_of_mem_support_list_prod (List.finRange α.length)
    (fun i ↦ dynkinElem R (Finset.univ.image (α.embedding i))) α.blocksFun
    (fun i _ u hu ↦ by
      have hu' := length_eq_of_mem_support_dynkinElem hu
      rwa [Finset.card_image_of_injective _ (α.embedding i).injective, Finset.card_univ,
        Fintype.card_fin] at hu') w hw
  simpa [← List.ofFn_eq_map, List.sum_ofFn, α.sum_blocksFun] using hlen

/-- Every composition Dynkin product `dynkinProd R α` is homogeneous of degree `n`. -/
theorem dynkinProd_mem_homogeneousWordSubmodule (R : Type*) [Ring R] {n : ℕ}
    (α : Composition n) :
    dynkinProd R α ∈ homogeneousWordSubmodule R (Fin n) n := by
  rw [mem_homogeneousWordSubmodule_iff]
  exact fun _ hw ↦ length_eq_of_mem_support_dynkinProd hw

end DynkinElements

end DescentAlgebra
