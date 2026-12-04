module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Image

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Ring

/-!
# Finite and Generalized Arithmetic Progressions

This module develops finite one-dimensional arithmetic progressions and multi-dimensional
generalized arithmetic progressions in `ℕ`, together with their formal Cartesian-sum evaluation
lists, underlying finite sets, properness characterization, singleton-component shift
decomposition, and geometric prefix-product complexity bounds, following Tao and Vu,
*Additive Combinatorics* (Chapter 3), proved under standard Lean axioms.

## Main definitions

* `PaperLib.Nat.ArithProg`: finite one-dimensional arithmetic progression
  `{ start + j * step | 0 ≤ j ≤ bound }` in `ℕ`, with ordered term list `toList` and underlying
  finite set `toFinset`.
* `PaperLib.Nat.GeneralizedAP`: multi-dimensional generalized arithmetic progression given as a
  formal Minkowski sum of one-dimensional `ArithProg` components, with `dim`, `prodSize`,
  `listSum`, `toList`, `toFinset`, `IsProper`, `singletonShift`, and `nontrivialComponents`.

## Main results

* `PaperLib.Nat.ArithProg.card_toFinset_le`, `PaperLib.Nat.ArithProg.card_toFinset_of_step_pos`:
  cardinality upper bound and exact injectivity cardinality `bound + 1` when `0 < step`.
* `PaperLib.Nat.GeneralizedAP.card_toFinset_le_prodSize`,
  `PaperLib.Nat.GeneralizedAP.isProper_iff_nodup_toList`,
  `PaperLib.Nat.GeneralizedAP.isProper_singleton`: formal product-size cardinality bound and
  duplicate-freeness characterization of properness.
* `PaperLib.Nat.GeneralizedAP.mem_toFinset_iff_singletonShift_add`,
  `PaperLib.Nat.GeneralizedAP.toFinset_eq_image_singletonShift_add`: translation decomposition into
  `singletonShift` (`bound = 0`) plus `nontrivialComponents` (`1 ≤ bound`).
* `PaperLib.Nat.GeneralizedAP.sum_prefix_prodSize_le_two_mul`,
  `PaperLib.Nat.GeneralizedAP.sum_prefix_nontrivialComponents_prodSize_le_two_mul`: geometric
  prefix-product bound `∑_{k < m} ∏_{j ≤ k} (B_j + 1) ≤ 2 * prodSize`.

## References

* Terence Tao and Van H. Vu, *Additive Combinatorics*, Cambridge Studies in Advanced Mathematics,
  vol. 105, Cambridge University Press, 2006, ISBN 978-0-521-85386-6, Chapter 3.
-/

public section

open scoped BigOperators

namespace PaperLib.Nat

/-! ### Finite One-Dimensional Arithmetic Progressions (`ArithProg`) -/

/-- A finite one-dimensional arithmetic progression `{ start + j * step | 0 ≤ j ≤ bound }` in
`ℕ`. -/
@[ext]
structure ArithProg where
  /-- Initial term of the progression. -/
  start : ℕ
  /-- Common difference of the progression. -/
  step : ℕ
  /-- Inclusive upper index bound, giving `bound + 1` formal terms. -/
  bound : ℕ
  deriving DecidableEq, Repr

/-- Canonical inhabited instance for `ArithProg` given by `⟨0, 0, 0⟩`. -/
instance instInhabitedArithProg : Inhabited ArithProg := ⟨⟨0, 0, 0⟩⟩

namespace ArithProg

/-- Ordered list `[start, start + step, ..., start + bound * step]` of formal terms. -/
def toList (p : ArithProg) : List ℕ :=
  (List.range (p.bound + 1)).map fun j ↦ p.start + j * p.step

/-- Range-map expansion of `ArithProg.toList`. -/
theorem toList_eq_map_range (p : ArithProg) :
    p.toList = (List.range (p.bound + 1)).map fun j ↦ p.start + j * p.step := by rfl

@[simp, grind =] theorem length_toList (p : ArithProg) : p.toList.length = p.bound + 1 := by
  simp [toList]

/-- Pointwise indexing into `ArithProg.toList`. -/
@[simp] theorem getElem_toList (p : ArithProg) (j : ℕ) (hj : j < p.toList.length) :
    p.toList[j] = p.start + j * p.step := by
  simp [toList]

/-- Membership characterization for `ArithProg.toList`. -/
theorem mem_toList {p : ArithProg} {x : ℕ} :
    x ∈ p.toList ↔ ∃ j ≤ p.bound, p.start + j * p.step = x := by
  simp only [toList, List.mem_map, List.mem_range, _root_.Nat.lt_succ_iff]

/-- Finite set of values `{ start + j * step | 0 ≤ j ≤ bound }` of an arithmetic progression. -/
def toFinset (p : ArithProg) : Finset ℕ :=
  (Finset.range (p.bound + 1)).image fun j ↦ p.start + j * p.step

/-- Membership characterization for `ArithProg.toFinset`. -/
theorem mem_toFinset {p : ArithProg} {x : ℕ} :
    x ∈ p.toFinset ↔ ∃ j ≤ p.bound, p.start + j * p.step = x := by
  simp only [toFinset, Finset.mem_image, Finset.mem_range, _root_.Nat.lt_succ_iff]

@[simp] theorem toFinset_toList (p : ArithProg) : p.toList.toFinset = p.toFinset := by
  ext x; simp [mem_toList, mem_toFinset]

/-- The initial term `p.start` belongs to `p.toFinset`. -/
theorem start_mem_toFinset (p : ArithProg) : p.start ∈ p.toFinset :=
  mem_toFinset.mpr ⟨0, _root_.Nat.zero_le _, by simp⟩

/-- The final term `p.start + p.bound * p.step` belongs to `p.toFinset`. -/
theorem end_mem_toFinset (p : ArithProg) : p.start + p.bound * p.step ∈ p.toFinset :=
  mem_toFinset.mpr ⟨p.bound, le_refl _, rfl⟩

/-- A bound-zero progression evaluates to the singleton `{p.start}`. -/
theorem toFinset_of_bound_eq_zero {p : ArithProg} (h : p.bound = 0) :
    p.toFinset = {p.start} := by
  ext x; simp [mem_toFinset, h, eq_comm]

/-- The cardinality of `p.toFinset` is at most `p.bound + 1`. -/
theorem card_toFinset_le (p : ArithProg) : p.toFinset.card ≤ p.bound + 1 := by
  rw [toFinset]
  exact Finset.card_image_le.trans (by simp)

/-- When `0 < p.step`, the progression map is injective and `p.toFinset` has cardinality
`p.bound + 1`. -/
theorem card_toFinset_of_step_pos {p : ArithProg} (h : 0 < p.step) :
    p.toFinset.card = p.bound + 1 := by
  rw [toFinset, Finset.card_image_of_injective, Finset.card_range]
  intro i j hij
  exact _root_.Nat.eq_of_mul_eq_mul_right h (_root_.Nat.add_left_cancel hij)

end ArithProg

/-! ### Generalized Arithmetic Progressions (`GeneralizedAP`) and Component Decomposition -/

/-- A multi-dimensional generalized arithmetic progression given as a formal Minkowski sum of
one-dimensional `ArithProg` components. -/
@[ext]
structure GeneralizedAP where
  /-- Component one-dimensional arithmetic progressions. -/
  components : List ArithProg
  deriving DecidableEq, Repr

/-- Canonical inhabited instance for `GeneralizedAP` given by the empty component list. -/
instance instInhabitedGeneralizedAP : Inhabited GeneralizedAP := ⟨⟨[]⟩⟩

namespace GeneralizedAP

/-- Dimension (number of component progressions) of a generalized arithmetic progression. -/
def dim (g : GeneralizedAP) : ℕ := g.components.length

/-- Component-length characterization of `GeneralizedAP.dim`. -/
theorem dim_eq_length (g : GeneralizedAP) : g.dim = g.components.length := by rfl

@[simp, grind =] theorem dim_mk (cs : List ArithProg) :
    (GeneralizedAP.mk cs).dim = cs.length := by rfl

/-- Formal product size `∏ (p.bound + 1)` across all component progressions. -/
def prodSize (g : GeneralizedAP) : ℕ := (g.components.map fun p ↦ p.bound + 1).prod

/-- Product-of-bounds characterization of `GeneralizedAP.prodSize`. -/
theorem prodSize_eq_prod (g : GeneralizedAP) :
    g.prodSize = (g.components.map fun p ↦ p.bound + 1).prod := by rfl

@[simp, grind =] theorem prodSize_nil : (GeneralizedAP.mk []).prodSize = 1 := by rfl

@[simp, grind =] theorem prodSize_cons (p : ArithProg) (cs : List ArithProg) :
    (GeneralizedAP.mk (p :: cs)).prodSize = (p.bound + 1) * (GeneralizedAP.mk cs).prodSize := by
  simp [prodSize]

@[simp, grind =] theorem prodSize_append (cs₁ cs₂ : List ArithProg) :
    (GeneralizedAP.mk (cs₁ ++ cs₂)).prodSize =
      (GeneralizedAP.mk cs₁).prodSize * (GeneralizedAP.mk cs₂).prodSize := by
  simp [prodSize]

/-- The formal product size of any generalized arithmetic progression is strictly positive. -/
theorem prodSize_pos (g : GeneralizedAP) : 0 < g.prodSize := by
  rcases g with ⟨cs⟩
  induction cs with
  | nil => simp
  | cons p cs ih => rw [prodSize_cons]; exact _root_.Nat.mul_pos (_root_.Nat.succ_pos _) ih

/-- Ordered Cartesian-sum list of a list of one-dimensional arithmetic progressions. -/
def listSum : List ArithProg → List ℕ
  | [] => [0]
  | p :: cs => p.toList.flatMap fun x ↦ (listSum cs).map (x + ·)

@[simp] theorem listSum_nil : listSum [] = [0] := by rfl

@[simp] theorem listSum_cons (p : ArithProg) (cs : List ArithProg) :
    listSum (p :: cs) = p.toList.flatMap fun x ↦ (listSum cs).map (x + ·) := by rfl

/-- Ordered list of all formal tuple sums of `g`. -/
def toList (g : GeneralizedAP) : List ℕ := listSum g.components

/-- Characterization of `GeneralizedAP.toList` via `GeneralizedAP.listSum`. -/
theorem toList_eq_listSum (g : GeneralizedAP) : g.toList = listSum g.components := by rfl

@[simp, grind =] theorem length_toList (g : GeneralizedAP) : g.toList.length = g.prodSize := by
  rcases g with ⟨cs⟩
  induction cs with
  | nil => rfl
  | cons p cs ih =>
    have hih : (listSum cs).length = (GeneralizedAP.mk cs).prodSize := ih
    simp [toList, List.length_flatMap, List.map_const', hih]

/-- Underlying finite set of natural numbers represented by a generalized arithmetic
progression. -/
def toFinset (g : GeneralizedAP) : Finset ℕ := g.toList.toFinset

/-- Characterization of `GeneralizedAP.toFinset` as `g.toList.toFinset`. -/
theorem toFinset_eq_toList_toFinset (g : GeneralizedAP) : g.toFinset = g.toList.toFinset := by rfl

@[simp, grind =] theorem toFinset_nil : (GeneralizedAP.mk []).toFinset = {0} := by rfl

/-- Minkowski-sum membership characterization for `(GeneralizedAP.mk (p :: cs)).toFinset`. -/
theorem mem_toFinset_cons {p : ArithProg} {cs : List ArithProg} {x : ℕ} :
    x ∈ (GeneralizedAP.mk (p :: cs)).toFinset ↔
      ∃ u ∈ p.toFinset, ∃ v ∈ (GeneralizedAP.mk cs).toFinset, u + v = x := by
  simp only [toFinset, toList, listSum_cons, List.mem_toFinset, List.mem_flatMap, List.mem_map]
  exact ⟨fun ⟨u, hu, v, hv, h⟩ ↦ ⟨u, p.mem_toFinset.mpr (p.mem_toList.mp hu), v, hv, h⟩,
    fun ⟨u, hu, v, hv, h⟩ ↦ ⟨u, p.mem_toList.mpr (p.mem_toFinset.mp hu), v, hv, h⟩⟩

@[simp, grind =] theorem toFinset_singleton (p : ArithProg) :
    (GeneralizedAP.mk [p]).toFinset = p.toFinset := by
  ext x; simp [mem_toFinset_cons]

/-- The cardinality of `g.toFinset` never exceeds the formal product size `g.prodSize`. -/
theorem card_toFinset_le_prodSize (g : GeneralizedAP) : g.toFinset.card ≤ g.prodSize :=
  (List.toFinset_card_le g.toList).trans_eq g.length_toList

/-- The sum of component initial terms belongs to `g.toFinset`. -/
theorem sum_start_mem_toFinset (g : GeneralizedAP) :
    (g.components.map ArithProg.start).sum ∈ g.toFinset := by
  rcases g with ⟨cs⟩
  induction cs with
  | nil => simp
  | cons p cs ih =>
    rw [List.map_cons, List.sum_cons, mem_toFinset_cons]
    exact ⟨p.start, p.start_mem_toFinset, (cs.map ArithProg.start).sum, ih, rfl⟩

/-- Every generalized arithmetic progression represents a nonempty finite set. -/
theorem toFinset_nonempty (g : GeneralizedAP) : g.toFinset.Nonempty :=
  ⟨(g.components.map ArithProg.start).sum, g.sum_start_mem_toFinset⟩

/-- If every element of `g.toFinset` is bounded above by `M`, then every component initial term
`p.start` is also bounded above by `M`. -/
theorem start_le_of_forall_le {g : GeneralizedAP} {M : ℕ} (hM : ∀ x ∈ g.toFinset, x ≤ M)
    {p : ArithProg} (hp : p ∈ g.components) : p.start ≤ M :=
  (List.le_sum_of_mem (List.mem_map_of_mem hp)).trans (hM _ g.sum_start_mem_toFinset)

/-- A generalized arithmetic progression is proper if all `g.prodSize` formal index tuples yield
distinct sums, i.e., `g.toFinset.card = g.prodSize`. -/
def IsProper (g : GeneralizedAP) : Prop := g.toFinset.card = g.prodSize

/-- Cardinality characterization of `GeneralizedAP.IsProper`. -/
theorem isProper_iff {g : GeneralizedAP} :
    g.IsProper ↔ g.toFinset.card = g.prodSize := by rfl

/-- Properness is equivalent to duplicate-freeness of the formal sum list `g.toList`. -/
theorem isProper_iff_nodup_toList {g : GeneralizedAP} : g.IsProper ↔ g.toList.Nodup := by
  rw [isProper_iff, toFinset_eq_toList_toFinset, ← length_toList]
  exact Multiset.toFinset_card_eq_card_iff_nodup (m := (g.toList : Multiset ℕ))

/-- A one-component generalized arithmetic progression with positive step is proper. -/
theorem isProper_singleton {p : ArithProg} (hp : 0 < p.step) :
    (GeneralizedAP.mk [p]).IsProper := by
  simp [isProper_iff, p.card_toFinset_of_step_pos hp]

/-- Total additive shift contributed by singleton (`bound = 0`) components of `g`. -/
def singletonShift (g : GeneralizedAP) : ℕ :=
  ((g.components.filter fun p ↦ p.bound = 0).map ArithProg.start).sum

/-- Filtered-sum characterization of `GeneralizedAP.singletonShift`. -/
theorem singletonShift_eq_sum_filter (g : GeneralizedAP) :
    g.singletonShift = ((g.components.filter fun p ↦ p.bound = 0).map ArithProg.start).sum := by rfl

/-- Sublist of nontrivial (`0 < bound`) component progressions of `g`. -/
def nontrivialComponents (g : GeneralizedAP) : List ArithProg :=
  g.components.filter fun p ↦ 0 < p.bound

/-- Filtered-list characterization of `GeneralizedAP.nontrivialComponents`. -/
theorem nontrivialComponents_eq_filter (g : GeneralizedAP) :
    g.nontrivialComponents = g.components.filter fun p ↦ 0 < p.bound := by rfl

/-- Every component in `g.nontrivialComponents` has upper index bound at least `1` (hence at least
`2` formal terms). -/
theorem one_le_bound_of_mem_nontrivialComponents {g : GeneralizedAP} {p : ArithProg}
    (hp : p ∈ g.nontrivialComponents) : 1 ≤ p.bound := by
  rw [nontrivialComponents, List.mem_filter, decide_eq_true_eq] at hp
  exact hp.2

/-- Filtering out bound-zero components preserves `prodSize`. -/
theorem prodSize_nontrivialComponents (g : GeneralizedAP) :
    (GeneralizedAP.mk g.nontrivialComponents).prodSize = g.prodSize := by
  rcases g with ⟨cs⟩
  induction cs with
  | nil => rfl
  | cons p cs ih =>
    have hih : (GeneralizedAP.mk (cs.filter fun q ↦ 0 < q.bound)).prodSize =
        (GeneralizedAP.mk cs).prodSize := ih
    rcases _root_.Nat.eq_zero_or_pos p.bound with hb | hb <;>
      simp [nontrivialComponents, hb, hih]

/-- Membership in `g.toFinset` factors uniquely into the scalar shift `g.singletonShift` plus an
element of `(GeneralizedAP.mk g.nontrivialComponents).toFinset`. -/
theorem mem_toFinset_iff_singletonShift_add {g : GeneralizedAP} {x : ℕ} :
    x ∈ g.toFinset ↔
      ∃ y ∈ (GeneralizedAP.mk g.nontrivialComponents).toFinset, g.singletonShift + y = x := by
  rcases g with ⟨cs⟩
  induction cs generalizing x with
  | nil => simp [singletonShift, nontrivialComponents, eq_comm]
  | cons p cs ih =>
    let g' : GeneralizedAP := ⟨cs⟩
    have hih : ∀ z, z ∈ g'.toFinset ↔
        ∃ y ∈ (GeneralizedAP.mk g'.nontrivialComponents).toFinset, g'.singletonShift + y = z := @ih
    rcases _root_.Nat.eq_zero_or_pos p.bound with hb | hb
    · have hp0 : ¬ 0 < p.bound := by omega
      have hsh : (GeneralizedAP.mk (p :: cs)).singletonShift = p.start + g'.singletonShift := by
        simp [singletonShift, g', hb]
      have hnt : (GeneralizedAP.mk (p :: cs)).nontrivialComponents = g'.nontrivialComponents := by
        simp [nontrivialComponents, g', hp0]
      rw [mem_toFinset_cons, p.toFinset_of_bound_eq_zero hb, hsh, hnt]
      refine ⟨?_, fun ⟨y, hy, hx⟩ ↦ ⟨p.start, Finset.mem_singleton_self _,
        g'.singletonShift + y, (hih _).mpr ⟨y, hy, rfl⟩, by omega⟩⟩
      rintro ⟨u, hu, v, hv, rfl⟩
      rw [Finset.mem_singleton] at hu
      obtain ⟨y, hy, rfl⟩ := (hih v).mp hv
      exact ⟨y, hy, by omega⟩
    · have hp0 : p.bound ≠ 0 := by omega
      have hsh : (GeneralizedAP.mk (p :: cs)).singletonShift = g'.singletonShift := by
        simp [singletonShift, g', hp0]
      have hnt : (GeneralizedAP.mk (p :: cs)).nontrivialComponents =
          p :: g'.nontrivialComponents := by simp [nontrivialComponents, g', hb]
      rw [mem_toFinset_cons, hsh, hnt]
      refine ⟨?_, ?_⟩
      · rintro ⟨u, hu, v, hv, rfl⟩
        obtain ⟨y', hy', rfl⟩ := (hih v).mp hv
        exact ⟨u + y', mem_toFinset_cons.mpr ⟨u, hu, y', hy', rfl⟩, by omega⟩
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨u, hu, y', hy', rfl⟩ := mem_toFinset_cons.mp hy
        exact ⟨u, hu, g'.singletonShift + y', (hih _).mpr ⟨y', hy', rfl⟩, by omega⟩

/-- Set-level translation decomposition `g.toFinset` as the shift of its nontrivial-component
generalized arithmetic progression by `g.singletonShift`. -/
theorem toFinset_eq_image_singletonShift_add (g : GeneralizedAP) :
    g.toFinset =
      (GeneralizedAP.mk g.nontrivialComponents).toFinset.image (g.singletonShift + ·) := by
  ext x
  rw [Finset.mem_image, mem_toFinset_iff_singletonShift_add]

/-- Geometric prefix-product bound: if every component in `cs` has `1 ≤ p.bound`, then the sum of
prefix formal product sizes along `cs` is at most `2 * (GeneralizedAP.mk cs).prodSize`. -/
theorem sum_prefix_prodSize_le_two_mul {cs : List ArithProg} (hcs : ∀ p ∈ cs, 1 ≤ p.bound) :
    ∑ k ∈ Finset.range cs.length, (GeneralizedAP.mk (cs.take (k + 1))).prodSize ≤
      2 * (GeneralizedAP.mk cs).prodSize := by
  induction cs using List.reverseRecOn with
  | nil => simp
  | append_singleton init last ih =>
    have hinit : ∀ p ∈ init, 1 ≤ p.bound := fun p hp ↦ hcs p (List.mem_append_left _ hp)
    have hlast : 1 ≤ last.bound := hcs last (List.mem_append_right _ (List.mem_singleton_self _))
    rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
    have hsum_eq :
        (∑ k ∈ Finset.range init.length,
          (GeneralizedAP.mk ((init ++ [last]).take (k + 1))).prodSize) =
        ∑ k ∈ Finset.range init.length, (GeneralizedAP.mk (init.take (k + 1))).prodSize := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [List.take_append_of_le_length (_root_.Nat.succ_le_of_lt (Finset.mem_range.mp hk))]
    have htop : (init ++ [last]).take (init.length + 1) = init ++ [last] := by
      simp [List.length_append]
    have hprod_last :
        2 * (GeneralizedAP.mk init).prodSize ≤ (GeneralizedAP.mk (init ++ [last])).prodSize := by
      rw [prodSize_append, prodSize_cons, prodSize_nil, mul_one, mul_comm 2]
      exact _root_.Nat.mul_le_mul_left _ (by omega)
    rw [hsum_eq, htop]
    have hstep := (ih hinit).trans hprod_last
    omega

/-- Specialization of `sum_prefix_prodSize_le_two_mul` to `g.nontrivialComponents`. -/
theorem sum_prefix_nontrivialComponents_prodSize_le_two_mul (g : GeneralizedAP) :
    ∑ k ∈ Finset.range g.nontrivialComponents.length,
      (GeneralizedAP.mk (g.nontrivialComponents.take (k + 1))).prodSize ≤ 2 * g.prodSize :=
  (sum_prefix_prodSize_le_two_mul fun _ hp ↦ one_le_bound_of_mem_nontrivialComponents hp).trans_eq
    (by rw [prodSize_nontrivialComponents])

end GeneralizedAP

end PaperLib.Nat
