/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Multiset.Sort

import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Univariate Root Interlacing, Common Interlacings, and Sum Root Bounds

This module develops the foundational univariate real-root interlacing theory for split real
polynomials, proved entirely under standard Lean axioms:

1. **Sorted real roots and largest real root** (`PaperLib.Polynomial.sortedRoot`,
   `PaperLib.Polynomial.maxRoot`): monotone enumeration of real roots with multiplicity for split
   polynomials over `ℝ`, linear product factorization
   `C f.leadingCoeff * ∏ j, (X - C (sortedRoot f j)) = f`, cumulative root-count Galois connection,
   and `IsGreatest` characterization of `PaperLib.Polynomial.maxRoot`.
2. **Pairwise and common root interlacing** (`PaperLib.Polynomial.Interlaces`,
   `PaperLib.Polynomial.HaveCommonInterlacing`): equivalence between root-zone interval separation,
   existence of a degree-`(n - 1)` monic interlacing polynomial, and pairwise root inequalities
   `β_{a, j} ≤ β_{b, j + 1}`.
3. **Largest-root comparison for sums**
   (`PaperLib.Polynomial.HaveCommonInterlacing.exists_maxRoot_le_sum`,
   `PaperLib.Polynomial.HaveCommonInterlacing.exists_forall_isRoot_le_sum`): every nonempty finite
   family with a common interlacing contains a member whose largest root is at most the largest
   root of the sum, together with a sharpness witness showing splitting can fail without a common
   interlacing.

## Main definitions

* `PaperLib.Polynomial.sortedRoot`: `j`-th smallest real root of `f : ℝ[X]` (with multiplicity).
* `PaperLib.Polynomial.maxRoot`: largest real root of `f : ℝ[X]` (defaulting to `0` if none).
* `PaperLib.Polynomial.Interlaces`: pairwise root interlacing of degree-`(n - 1)` and degree-`n`
  real-rooted polynomials with positive leading coefficients.
* `PaperLib.Polynomial.HaveCommonInterlacing`: existence of shared root-zone bounds separating all
  roots of a degree-`n` family of real-rooted polynomials with positive leading coefficients.

## Main results

* `PaperLib.Polynomial.le_card_filter_roots_le_iff`,
  `PaperLib.Polynomial.sortedRoot_prod_X_sub_C`,
  `PaperLib.Polynomial.maxRoot_eq_sortedRoot_last`.
* `PaperLib.Polynomial.haveCommonInterlacing_iff_exists_monic_interlaces`,
  `PaperLib.Polynomial.haveCommonInterlacing_iff_pairwise_sortedRoot_le`.
* `PaperLib.Polynomial.HaveCommonInterlacing.exists_forall_isRoot_le_sum`,
  `PaperLib.Polynomial.HaveCommonInterlacing.exists_maxRoot_le_sum`.
* `PaperLib.Polynomial.not_splits_quadratic_sum_without_interlacing`.

## References

* S. Fisk, *Polynomials, roots, and interlacing*, `doi:10.48550/arxiv.math/0612833`.
* A. Marcus, D. Spielman, and N. Srivastava, *Interlacing families II: Mixed characteristic
  polynomials and the Kadison-Singer problem*, Annals of Mathematics 182 (2015), 327--350,
  `doi:10.4007/annals.2015.182.1.8`.
* H. Fell, *On the zeros of convex combinations of polynomials*, Pacific Journal of Mathematics
  89 (1980), 43--50, `doi:10.2140/pjm.1980.89.43`.
* M. Chudnovsky and P. Seymour, *The roots of the independence polynomial of a clawfree graph*,
  Journal of Combinatorial Theory, Series B 97 (2006), 350--357,
  `doi:10.1016/j.jctb.2006.06.001`.
* Q. I. Rahman and G. Schmeisser, *Analytic Theory of Polynomials*, Oxford University Press, 2002,
  `doi:10.1093/oso/9780198534938.001.0001`.
* M. Marden, *Geometry of Polynomials*, American Mathematical Society, 1949,
  `doi:10.1090/surv/003`.
-/

public section

open scoped Finset
open _root_.Polynomial

namespace PaperLib.Polynomial

/-! ### 1. Sorted Real Roots and Largest Real Root -/

section SortedRoots

/-- The `j`-th smallest real root (counted with multiplicity) of `f : ℝ[X]`, indexed by `Fin n`
when `f` splits of degree `n`. -/
@[expose] noncomputable def sortedRoot (f : ℝ[X]) {n : ℕ} (j : Fin n) : ℝ :=
  if hj : j.1 < (f.roots.sort (· ≤ ·)).length then (f.roots.sort (· ≤ ·))[j.1] else 0

/-- Definitional unfolding of `PaperLib.Polynomial.sortedRoot`. -/
lemma sortedRoot_def (f : ℝ[X]) {n : ℕ} (j : Fin n) :
    sortedRoot f j =
      if hj : j.1 < (f.roots.sort (· ≤ ·)).length then (f.roots.sort (· ≤ ·))[j.1] else 0 := rfl

/-- The zero polynomial has `sortedRoot 0 j = 0` for every index `j`. -/
@[simp] lemma sortedRoot_zero {n : ℕ} (j : Fin n) : sortedRoot 0 j = 0 := by
  simp [sortedRoot_def]

/-- Any constant polynomial has `sortedRoot (C c) j = 0` for every index `j`. -/
@[simp] lemma sortedRoot_C (c : ℝ) {n : ℕ} (j : Fin n) : sortedRoot (C c) j = 0 := by
  simp [sortedRoot_def]

/-- The largest real root of `f : ℝ[X]` when `f` has at least one real root (defaulting to `0`
only when `f.roots = ∅`). -/
@[expose] noncomputable def maxRoot (f : ℝ[X]) : ℝ :=
  if h : f.roots.toFinset.Nonempty then f.roots.toFinset.max' h else 0

/-- Definitional unfolding of `PaperLib.Polynomial.maxRoot`. -/
lemma maxRoot_def (f : ℝ[X]) :
    maxRoot f = if h : f.roots.toFinset.Nonempty then f.roots.toFinset.max' h else 0 := rfl

/-- The zero polynomial has `maxRoot 0 = 0`. -/
@[simp] lemma maxRoot_zero : maxRoot 0 = 0 := by
  simp [maxRoot_def]

/-- Any constant polynomial has `maxRoot (C c) = 0`. -/
@[simp] lemma maxRoot_C (c : ℝ) : maxRoot (C c) = 0 := by
  simp [maxRoot_def]

/-- The monic linear polynomial `X - C r` has largest real root `r`. -/
@[simp] lemma maxRoot_X_sub_C (r : ℝ) : maxRoot (X - C r) = r := by
  simp [maxRoot_def]

/-- If `f.degree = (n : WithBot ℕ)`, then `f.natDegree = n` and `f ≠ 0`. -/
lemma natDegree_eq_of_degree_eq_natCast {R : Type*} [Semiring R] {f : R[X]} {n : ℕ}
    (hdeg : f.degree = (n : WithBot ℕ)) : f.natDegree = n ∧ f ≠ 0 :=
  ⟨_root_.Polynomial.natDegree_eq_of_degree_eq_some hdeg, fun h0 ↦ by simp [h0] at hdeg⟩

private lemma length_sort_roots {f : ℝ[X]} {n : ℕ} (hs : f.Splits)
    (hdeg : f.degree = (n : WithBot ℕ)) : (f.roots.sort (· ≤ ·)).length = n := by
  rw [Multiset.length_sort, _root_.Polynomial.splits_iff_card_roots.mp hs,
    (natDegree_eq_of_degree_eq_natCast hdeg).1]

/-- For a splitting degree-`n` polynomial, `sortedRoot f j` is the `j`-th sorted root. -/
lemma sortedRoot_eq_getElem {f : ℝ[X]} {n : ℕ} (hs : f.Splits)
    (hdeg : f.degree = (n : WithBot ℕ)) (j : Fin n) :
    sortedRoot f j =
      (f.roots.sort (· ≤ ·))[j.1]'(by rw [length_sort_roots hs hdeg]; exact j.2) := by
  have hj : j.1 < (f.roots.sort (· ≤ ·)).length := by rw [length_sort_roots hs hdeg]; exact j.2
  simp only [sortedRoot_def, hj, ↓reduceDIte]

/-- `sortedRoot f` is nondecreasing on `Fin n` whenever `f` splits of degree `n`. -/
theorem sortedRoot_monotone {f : ℝ[X]} {n : ℕ} (hs : f.Splits)
    (hdeg : f.degree = (n : WithBot ℕ)) : Monotone (sortedRoot f (n := n)) := by
  intro i j hij
  rw [sortedRoot_eq_getElem hs hdeg i, sortedRoot_eq_getElem hs hdeg j]
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp (Multiset.pairwise_sort f.roots (· ≤ ·)) i.1 j.1
      (by rw [length_sort_roots hs hdeg]; exact i.2)
      (by rw [length_sort_roots hs hdeg]; exact j.2) hlt

private lemma univ_val_eq_finRange (n : ℕ) :
    (Finset.univ : Finset (Fin n)).val = Multiset.ofList (List.finRange n) := by
  have hfset : (Finset.univ : Finset (Fin n)) =
      ⟨Multiset.ofList (List.finRange n), List.nodup_finRange n⟩ := by
    ext x
    exact ⟨fun _ ↦ Finset.mem_mk.mpr (Multiset.mem_coe.mpr (List.mem_finRange x)),
      fun _ ↦ Finset.mem_univ x⟩
  exact congrArg Finset.val hfset

/-- The multiset of values of `sortedRoot f` equals `f.roots` when `f` splits of degree `n`. -/
theorem multiset_map_sortedRoot_eq_roots {f : ℝ[X]} {n : ℕ} (hs : f.Splits)
    (hdeg : f.degree = (n : WithBot ℕ)) :
    Multiset.map (sortedRoot f (n := n)) Finset.univ.val = f.roots := by
  have hlen := length_sort_roots hs hdeg
  have hlist : List.ofFn (sortedRoot f (n := n)) = f.roots.sort (· ≤ ·) :=
    List.ext_getElem (by simp [hlen]) fun i hi₁ _ ↦ by
      simp [sortedRoot_eq_getElem hs hdeg ⟨i, by simpa using hi₁⟩]
  rw [univ_val_eq_finRange n, Multiset.map_coe, ← List.ofFn_eq_map, hlist, Multiset.sort_eq]

/-- Every entry of `sortedRoot f` is a real root of `f`. -/
theorem isRoot_sortedRoot {f : ℝ[X]} {n : ℕ} (hs : f.Splits)
    (hdeg : f.degree = (n : WithBot ℕ)) (j : Fin n) :
    f.IsRoot (sortedRoot f (n := n) j) := by
  have hmem : sortedRoot f (n := n) j ∈ f.roots := by
    rw [← multiset_map_sortedRoot_eq_roots hs hdeg]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ j)
  exact (_root_.Polynomial.mem_roots (natDegree_eq_of_degree_eq_natCast hdeg).2).mp hmem

/-- Linear product factorization of a split real polynomial `f` of degree `n` over
`sortedRoot f`. -/
theorem eq_leadingCoeff_mul_prod_sortedRoot {f : ℝ[X]} {n : ℕ} (hs : f.Splits)
    (hdeg : f.degree = (n : WithBot ℕ)) :
    f = C f.leadingCoeff * ∏ j : Fin n, (X - C (sortedRoot f (n := n) j)) := by
  have hcard : f.roots.card = f.natDegree := _root_.Polynomial.splits_iff_card_roots.mp hs
  conv_lhs => rw [← _root_.Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard,
    ← multiset_map_sortedRoot_eq_roots hs hdeg, Multiset.map_map]
  rfl

/-- Pointwise evaluation of a splitting polynomial as a product over its sorted roots. -/
lemma eval_eq_leadingCoeff_mul_prod_sortedRoot {f : ℝ[X]} {n : ℕ} (hs : f.Splits)
    (hdeg : f.degree = (n : WithBot ℕ)) (x : ℝ) :
    f.eval x = f.leadingCoeff * ∏ j : Fin n, (x - sortedRoot f (n := n) j) := by
  conv_lhs => rw [eq_leadingCoeff_mul_prod_sortedRoot hs hdeg]
  simp [_root_.Polynomial.eval_prod]

/-- Galois connection between `sortedRoot f` and `(f.roots.filter (· ≤ x)).card`. -/
theorem le_card_filter_roots_le_iff {f : ℝ[X]} {n : ℕ} (hs : f.Splits)
    (hdeg : f.degree = (n : WithBot ℕ)) (k : Fin n) (x : ℝ) :
    k.1 + 1 ≤ (f.roots.filter (· ≤ x)).card ↔ sortedRoot f (n := n) k ≤ x := by
  rw [← multiset_map_sortedRoot_eq_roots hs hdeg, Multiset.filter_map]
  simp only [Function.comp_def, Multiset.card_map]
  have hcard_eq : (Multiset.filter (fun j : Fin n ↦ sortedRoot f (n := n) j ≤ x)
      Finset.univ.val).card =
      (Finset.univ.filter fun j : Fin n ↦ sortedRoot f (n := n) j ≤ x).card := rfl
  rw [hcard_eq]
  refine ⟨fun hcard ↦ ?_, fun hle ↦ ?_⟩
  · by_contra hgt
    push Not at hgt
    have hsub : (Finset.univ.filter fun j : Fin n ↦ sortedRoot f (n := n) j ≤ x) ⊆
        Finset.univ.filter (fun j : Fin n ↦ j.1 < k.1) := fun j hj ↦ by
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hge
      have hmono := sortedRoot_monotone hs hdeg (Fin.le_def.mpr (not_lt.mp hge))
      linarith [hj.2]
    have hlt_card : (Finset.univ.filter (fun j : Fin n ↦ j.1 < k.1)).card = k.1 := by
      have hbij : (Finset.univ.filter (fun j : Fin n ↦ j.1 < k.1)).card =
          (Finset.univ : Finset (Fin k.1)).card :=
        Finset.card_bij (fun j hj ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin k.1))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg (fun z : Fin _ ↦ z.1) h))
          (fun i _ ↦ ⟨⟨i.1, lt_trans i.2 k.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
      simpa using hbij
    have := Finset.card_le_card hsub
    omega
  · have hsub : Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ k.1) ⊆
        Finset.univ.filter (fun j : Fin n ↦ sortedRoot f (n := n) j ≤ x) := fun j hj ↦ by
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_univ _, le_trans (sortedRoot_monotone hs hdeg (Fin.le_def.mpr hj.2)) hle⟩
    have hle_card : (Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ k.1)).card = k.1 + 1 := by
      have hbij : (Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ k.1)).card =
          (Finset.univ : Finset (Fin (k.1 + 1))).card :=
        Finset.card_bij
          (fun j hj ↦ (⟨j.1, Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2⟩ : Fin (k.1 + 1)))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg (fun z : Fin _ ↦ z.1) h))
          (fun i _ ↦ ⟨⟨i.1, lt_of_lt_of_le i.2 k.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp i.2⟩, rfl⟩)
      simpa using hbij
    have := Finset.card_le_card hsub
    omega

private lemma roots_prod_fin {n : ℕ} (α : Fin n → ℝ) :
    (∏ i : Fin n, (X - C (α i))).roots = Multiset.map α Finset.univ.val := by
  have hgen : ∀ s : Finset (Fin n),
      (∏ i ∈ s, (X - C (α i))).roots = Multiset.map α s.val ∧
        (∏ i ∈ s, (X - C (α i))).Monic := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hm_ins : (∏ i ∈ insert a s, (X - C (α i))).Monic :=
        monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C _
      refine ⟨?_, hm_ins⟩
      have hm_mul : (X - C (α a)) * ∏ x ∈ s, (X - C (α x)) ≠ 0 :=
        mul_ne_zero (_root_.Polynomial.X_sub_C_ne_zero (α a)) ih.2.ne_zero
      rw [Finset.prod_insert ha, _root_.Polynomial.roots_mul hm_mul,
        _root_.Polynomial.roots_X_sub_C, ih.1, Finset.insert_val_of_notMem ha, Multiset.map_cons,
        Multiset.singleton_add]
  exact (hgen Finset.univ).1

/-- Given any monotone tuple `α : Fin n → ℝ`, the monic product `∏ i, (X - C (α i))` has sorted
roots equal to `α`. -/
theorem sortedRoot_prod_X_sub_C {n : ℕ} {α : Fin n → ℝ} (hα : Monotone α) :
    (∏ i : Fin n, (X - C (α i))).Splits ∧
    (∏ i : Fin n, (X - C (α i))).Monic ∧
    (∏ i : Fin n, (X - C (α i))).degree = (n : WithBot ℕ) ∧
    sortedRoot (∏ i : Fin n, (X - C (α i))) (n := n) = α := by
  set g : ℝ[X] := ∏ i : Fin n, (X - C (α i))
  have hmon : g.Monic := monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (α i)
  have hdeg : g.degree = (n : WithBot ℕ) := by
    rw [degree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (α i)]
    simp
  have hroots : g.roots = Multiset.map α Finset.univ.val := roots_prod_fin α
  have hsplits : g.Splits := by
    rw [_root_.Polynomial.splits_iff_card_roots, hroots, Multiset.card_map, Finset.card_val,
      Finset.card_univ, Fintype.card_fin, (natDegree_eq_of_degree_eq_natCast hdeg).1]
  refine ⟨hsplits, hmon, hdeg, ?_⟩
  have hperm : List.Perm (List.ofFn (sortedRoot g (n := n))) (List.ofFn α) := by
    rw [← Multiset.coe_eq_coe]
    have h1 := multiset_map_sortedRoot_eq_roots hsplits hdeg
    rw [hroots, univ_val_eq_finRange n, Multiset.map_coe, Multiset.map_coe, ← List.ofFn_eq_map,
      ← List.ofFn_eq_map] at h1
    exact h1
  have hpair₁ : List.Pairwise (· ≤ ·) (List.ofFn (sortedRoot g (n := n))) :=
    List.pairwise_ofFn.mpr fun i j hij ↦ sortedRoot_monotone hsplits hdeg hij.le
  have hpair₂ : List.Pairwise (· ≤ ·) (List.ofFn α) :=
    List.pairwise_ofFn.mpr fun i j hij ↦ hα hij.le
  exact List.ofFn_injective (hperm.eq_of_pairwise
    (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₁ h₂) hpair₁ hpair₂)

/-- Whenever `f ≠ 0` has at least one real root, `maxRoot f` is the greatest real root of `f`. -/
theorem isGreatest_maxRoot_of_exists_isRoot {f : ℝ[X]} (hf0 : f ≠ 0) (hex : ∃ r : ℝ, f.IsRoot r) :
    IsGreatest {r : ℝ | f.IsRoot r} (maxRoot f) := by
  rcases hex with ⟨r₀, hr₀⟩
  have hne : f.roots.toFinset.Nonempty :=
    ⟨r₀, Multiset.mem_toFinset.mpr ((_root_.Polynomial.mem_roots hf0).mpr hr₀)⟩
  simp only [maxRoot_def, hne, ↓reduceDIte]
  refine ⟨(_root_.Polynomial.mem_roots hf0).mp (Multiset.mem_toFinset.mp (Finset.max'_mem _ hne)),
    fun r hr ↦
      Finset.le_max' _ _ (Multiset.mem_toFinset.mpr ((_root_.Polynomial.mem_roots hf0).mpr hr))⟩

/-- For a split real polynomial `f` of positive degree `n ≥ 1`, `maxRoot f` equals the last sorted
root `sortedRoot f ⟨n - 1, _⟩` and is the greatest real root of `f`. -/
theorem maxRoot_eq_sortedRoot_last {f : ℝ[X]} {n : ℕ} (hn : 1 ≤ n) (hs : f.Splits)
    (hdeg : f.degree = (n : WithBot ℕ)) :
    maxRoot f = sortedRoot f (n := n) ⟨n - 1, by omega⟩ ∧
      IsGreatest {r : ℝ | f.IsRoot r} (maxRoot f) := by
  have hf0 := (natDegree_eq_of_degree_eq_natCast hdeg).2
  let last : Fin n := ⟨n - 1, by omega⟩
  have hgr := isGreatest_maxRoot_of_exists_isRoot hf0
    ⟨sortedRoot f last, isRoot_sortedRoot hs hdeg last⟩
  refine ⟨le_antisymm ?_ (hgr.2 (isRoot_sortedRoot hs hdeg last)), hgr⟩
  have hmem : maxRoot f ∈ Multiset.map (sortedRoot f (n := n)) Finset.univ.val := by
    rw [multiset_map_sortedRoot_eq_roots hs hdeg]
    exact (_root_.Polynomial.mem_roots hf0).mpr hgr.1
  rcases Multiset.mem_map.mp hmem with ⟨j, _, hj_eq⟩
  rw [← hj_eq]
  exact sortedRoot_monotone hs hdeg (Fin.le_def.mpr (Nat.le_sub_one_of_lt j.2))

end SortedRoots

/-! ### 2. Pairwise Interlacing and Common Interlacings -/

section InterlacingDefs

/-- A polynomial `g ∈ ℝ[X]` **interlaces** `f ∈ ℝ[X]` if for some `n ≥ 1`, `f` and `g` split over
`ℝ` with positive leading coefficients of degrees `n` and `n - 1`, and their sorted roots satisfy
`β₁ ≤ α₁ ≤ β₂ ≤ ⋯ ≤ α_{n-1} ≤ β_n`. -/
@[expose] def Interlaces (g f : ℝ[X]) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ f.Splits ∧ g.Splits ∧ 0 < f.leadingCoeff ∧ 0 < g.leadingCoeff ∧
    f.degree = (n : WithBot ℕ) ∧ g.degree = ((n - 1 : ℕ) : WithBot ℕ) ∧
    ∀ j : Fin (n - 1),
      sortedRoot f (n := n) ⟨j.1, by omega⟩ ≤ sortedRoot g (n := n - 1) j ∧
      sortedRoot g (n := n - 1) j ≤ sortedRoot f (n := n) ⟨j.1 + 1, by omega⟩

/-- Definitional characterization of `PaperLib.Polynomial.Interlaces`. -/
lemma interlaces_def (g f : ℝ[X]) :
    Interlaces g f ↔
      ∃ n : ℕ, 1 ≤ n ∧ f.Splits ∧ g.Splits ∧ 0 < f.leadingCoeff ∧ 0 < g.leadingCoeff ∧
        f.degree = (n : WithBot ℕ) ∧ g.degree = ((n - 1 : ℕ) : WithBot ℕ) ∧
        ∀ j : Fin (n - 1),
          sortedRoot f (n := n) ⟨j.1, by omega⟩ ≤ sortedRoot g (n := n - 1) j ∧
          sortedRoot g (n := n - 1) j ≤ sortedRoot f (n := n) ⟨j.1 + 1, by omega⟩ := Iff.rfl

/-- Grind characterization of `PaperLib.Polynomial.Interlaces`. -/
@[grind =]
lemma interlaces_iff (g f : ℝ[X]) :
    Interlaces g f ↔
      ∃ n : ℕ, 1 ≤ n ∧ f.Splits ∧ g.Splits ∧ 0 < f.leadingCoeff ∧ 0 < g.leadingCoeff ∧
        f.degree = (n : WithBot ℕ) ∧ g.degree = ((n - 1 : ℕ) : WithBot ℕ) ∧
        ∀ j : Fin (n - 1),
          sortedRoot f (n := n) ⟨j.1, by omega⟩ ≤ sortedRoot g (n := n - 1) j ∧
          sortedRoot g (n := n - 1) j ≤ sortedRoot f (n := n) ⟨j.1 + 1, by omega⟩ := Iff.rfl

/-- A family `f : ι → ℝ[X]` of degree-`n` polynomials **has a common interlacing** if every `f i`
splits over `ℝ` with degree `n` and positive leading coefficient, and there exist root-zone bounds
`α₀ ≤ α₁ ≤ ⋯ ≤ α_n` such that `α_j ≤ β_{i, j} ≤ α_{j+1}` for all `i` and `j`. -/
@[expose] def HaveCommonInterlacing {ι : Type*} (n : ℕ) (f : ι → ℝ[X]) : Prop :=
  (∀ i, (f i).Splits ∧ 0 < (f i).leadingCoeff ∧ (f i).degree = (n : WithBot ℕ)) ∧
  ∃ α : Fin (n + 1) → ℝ, Monotone α ∧
    ∀ (i : ι) (j : Fin n),
      α j.castSucc ≤ sortedRoot (f i) (n := n) j ∧
      sortedRoot (f i) (n := n) j ≤ α j.succ

/-- Definitional characterization of `PaperLib.Polynomial.HaveCommonInterlacing`. -/
lemma haveCommonInterlacing_def {ι : Type*} (n : ℕ) (f : ι → ℝ[X]) :
    HaveCommonInterlacing n f ↔
      (∀ i, (f i).Splits ∧ 0 < (f i).leadingCoeff ∧ (f i).degree = (n : WithBot ℕ)) ∧
      ∃ α : Fin (n + 1) → ℝ, Monotone α ∧
        ∀ (i : ι) (j : Fin n),
          α j.castSucc ≤ sortedRoot (f i) (n := n) j ∧
          sortedRoot (f i) (n := n) j ≤ α j.succ := Iff.rfl

/-- Grind characterization of `PaperLib.Polynomial.HaveCommonInterlacing`. -/
@[grind =]
lemma haveCommonInterlacing_iff {ι : Type*} (n : ℕ) (f : ι → ℝ[X]) :
    HaveCommonInterlacing n f ↔
      (∀ i, (f i).Splits ∧ 0 < (f i).leadingCoeff ∧ (f i).degree = (n : WithBot ℕ)) ∧
      ∃ α : Fin (n + 1) → ℝ, Monotone α ∧
        ∀ (i : ι) (j : Fin n),
          α j.castSucc ≤ sortedRoot (f i) (n := n) j ∧
          sortedRoot (f i) (n := n) j ≤ α j.succ := Iff.rfl

/-- Equivalence between `HaveCommonInterlacing` and pairwise sorted-root separation
`β_{a, j} ≤ β_{b, j + 1}` on any finite index type `ι`. -/
theorem haveCommonInterlacing_iff_pairwise_sortedRoot_le {ι : Type*} [Finite ι]
    (n : ℕ) (f : ι → ℝ[X]) :
    HaveCommonInterlacing n f ↔
      (∀ i, (f i).Splits ∧ 0 < (f i).leadingCoeff ∧ (f i).degree = (n : WithBot ℕ)) ∧
      ∀ (a b : ι) (j : ℕ) (hj : j + 1 < n),
        sortedRoot (f a) (n := n) ⟨j, by omega⟩ ≤ sortedRoot (f b) (n := n) ⟨j + 1, hj⟩ := by
  cases nonempty_fintype ι
  refine ⟨fun ⟨hreg, α, _, hα⟩ ↦ ⟨hreg, fun a b j hj ↦ ?_⟩, fun ⟨hreg, hpair⟩ ↦ ⟨hreg, ?_⟩⟩
  · have h1 := (hα a ⟨j, by omega⟩).2
    have h2 := (hα b ⟨j + 1, hj⟩).1
    simpa [Fin.succ, Fin.castSucc] using le_trans h1 h2
  · by_cases hne : (Finset.univ : Finset ι).Nonempty
    · by_cases hn : n = 0
      · subst hn; exact ⟨fun _ ↦ 0, monotone_const, fun _ j ↦ Fin.elim0 j⟩
      · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
        let α : Fin (n + 1) → ℝ := fun k ↦
          if hk0 : k.1 = 0 then
            Finset.univ.inf' hne fun i ↦ sortedRoot (f i) (n := n) ⟨0, hn_pos⟩
          else
            Finset.univ.sup' hne fun i ↦ sortedRoot (f i) (n := n) ⟨k.1 - 1, by omega⟩
        have hbounds : ∀ (i : ι) (j : Fin n),
            α j.castSucc ≤ sortedRoot (f i) (n := n) j ∧
            sortedRoot (f i) (n := n) j ≤ α j.succ := fun i j ↦ by
          constructor
          · by_cases hj0 : j.1 = 0
            · have hjeq : j = ⟨0, hn_pos⟩ := Fin.ext hj0
              have hα0 : α j.castSucc =
                  Finset.univ.inf' hne fun b ↦ sortedRoot (f b) (n := n) ⟨0, hn_pos⟩ := by
                simp only [α, Fin.val_castSucc, hj0, ↓reduceDIte]
              rw [hα0, hjeq]
              exact Finset.inf'_le _ (Finset.mem_univ i)
            · have hαj : α j.castSucc =
                  Finset.univ.sup' hne fun b ↦ sortedRoot (f b) (n := n) ⟨j.1 - 1, by omega⟩ := by
                simp only [α, Fin.val_castSucc, hj0, ↓reduceDIte]
              rw [hαj, Finset.sup'_le_iff]
              intro a _
              have hlt : (j.1 - 1) + 1 < n := by omega
              have hj_idx : (⟨(j.1 - 1) + 1, hlt⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
              rw [← hj_idx]
              exact hpair a i (j.1 - 1) hlt
          · have hαs : α j.succ = Finset.univ.sup' hne fun b ↦ sortedRoot (f b) (n := n) j := by
              simp [α]
            rw [hαs]
            exact Finset.le_sup' (fun b ↦ sortedRoot (f b) (n := n) j) (Finset.mem_univ i)
        obtain ⟨i₀, _⟩ := hne
        exact ⟨α, Fin.monotone_iff_le_succ.mpr fun k ↦
          le_trans (hbounds i₀ k).1 (hbounds i₀ k).2, hbounds⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hempty : IsEmpty ι := ⟨fun i ↦ by have := Finset.mem_univ i; simp [hne] at this⟩
      exact ⟨fun _ ↦ 0, monotone_const, fun i ↦ isEmptyElim i⟩

/-- For `1 ≤ n` on a finite index set `ι`, `HaveCommonInterlacing n f` holds if and only if every
`f i` splits of degree `n` with positive leading coefficient and there exists a monic polynomial `g`
that interlaces every `f i`. -/
theorem haveCommonInterlacing_iff_exists_monic_interlaces {ι : Type*} [Finite ι]
    {n : ℕ} (hn : 1 ≤ n) (f : ι → ℝ[X]) :
    HaveCommonInterlacing n f ↔
      (∀ i, (f i).Splits ∧ 0 < (f i).leadingCoeff ∧ (f i).degree = (n : WithBot ℕ)) ∧
      ∃ g : ℝ[X], g.Monic ∧ g.degree = ((n - 1 : ℕ) : WithBot ℕ) ∧ g.Splits ∧
        ∀ i, Interlaces g (f i) := by
  refine ⟨fun ⟨hreg, α, hα_mono, hα⟩ ↦ ⟨hreg, ?_⟩, fun ⟨hreg, g, _, _, _, hg⟩ ↦ ?_⟩
  · let γ : Fin (n - 1) → ℝ := fun j ↦ α ⟨j.1 + 1, by omega⟩
    have hγ_mono : Monotone γ := fun j₁ j₂ hj ↦ hα_mono (Fin.le_def.mpr (by simp [hj]))
    obtain ⟨hs_g, hmon_g, hdeg_g, hsr_g⟩ := sortedRoot_prod_X_sub_C hγ_mono
    refine ⟨∏ j : Fin (n - 1), (X - C (γ j)), hmon_g, hdeg_g, hs_g, fun i ↦ ?_⟩
    refine ⟨n, hn, (hreg i).1, hs_g, (hreg i).2.1, ?_, (hreg i).2.2, hdeg_g, fun j ↦ ?_⟩
    · rw [hmon_g.leadingCoeff]; exact zero_lt_one
    · rw [hsr_g]
      exact ⟨(hα i ⟨j.1, by omega⟩).2, (hα i ⟨j.1 + 1, by omega⟩).1⟩
  · rw [haveCommonInterlacing_iff_pairwise_sortedRoot_le]
    refine ⟨hreg, fun a b j hj ↦ ?_⟩
    rcases hg a with ⟨na, _, _, _, _, _, hda, _, hja⟩
    rcases hg b with ⟨nb, _, _, _, _, _, hdb, _, hjb⟩
    have hna : na = n := WithBot.coe_injective (hda.symm.trans (hreg a).2.2)
    have hnb : nb = n := WithBot.coe_injective (hdb.symm.trans (hreg b).2.2)
    subst hna; subst hnb
    exact le_trans (hja ⟨j, by omega⟩).1 (hjb ⟨j, by omega⟩).2

end InterlacingDefs

/-! ### 3. Sum Degree, Leading Coefficient, and Largest-Root Comparison -/

section SumMaxRoot

/-- Degree and positive leading coefficient of a nontrivial nonnegative linear combination. -/
lemma degree_and_leadingCoeff_sum_pos {ι : Type*} [Fintype ι] {n : ℕ} {f : ι → ℝ[X]}
    {w : ι → ℝ} (hdeg : ∀ i, (f i).degree = (n : WithBot ℕ))
    (hlc : ∀ i, 0 < (f i).leadingCoeff) (hw : ∀ i, 0 ≤ w i) (hw_pos : ∃ i, 0 < w i) :
    (∑ i : ι, C (w i) * f i).degree = (n : WithBot ℕ) ∧
      (∑ i : ι, C (w i) * f i).leadingCoeff = ∑ i : ι, w i * (f i).leadingCoeff ∧
      0 < (∑ i : ι, C (w i) * f i).leadingCoeff := by
  have hfn : ∀ i, (f i).natDegree = n := fun i ↦ (natDegree_eq_of_degree_eq_natCast (hdeg i)).1
  have hcoeff_n : (∑ i : ι, C (w i) * f i).coeff n = ∑ i : ι, w i * (f i).leadingCoeff := by
    rw [_root_.Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [_root_.Polynomial.coeff_C_mul, ← hfn i, _root_.Polynomial.coeff_natDegree]
  have hpos : 0 < ∑ i : ι, w i * (f i).leadingCoeff := by
    rcases hw_pos with ⟨i₀, hi₀⟩
    exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hw i) (hlc i).le)
      ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀ (hlc i₀)⟩
  have hgt : ∀ m > n, (∑ i : ι, C (w i) * f i).coeff m = 0 := fun m hm ↦ by
    rw [_root_.Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [_root_.Polynomial.coeff_C_mul, _root_.Polynomial.coeff_eq_zero_of_degree_lt
      (by rw [hdeg i]; exact WithBot.coe_lt_coe.mpr hm), mul_zero]
  have hdeg_le : (∑ i : ι, C (w i) * f i).degree ≤ (n : WithBot ℕ) := by
    rw [_root_.Polynomial.degree_le_iff_coeff_zero]
    intro m hm
    exact hgt m (WithBot.coe_lt_coe.mp hm)
  have hdeg_eq : (∑ i : ι, C (w i) * f i).degree = (n : WithBot ℕ) :=
    le_antisymm hdeg_le
      (_root_.Polynomial.le_degree_of_ne_zero (by rw [hcoeff_n]; exact hpos.ne'))
  have hnd : (∑ i : ι, C (w i) * f i).natDegree = n :=
    (natDegree_eq_of_degree_eq_natCast hdeg_eq).1
  refine ⟨hdeg_eq, ?_, ?_⟩
  · rw [← _root_.Polynomial.coeff_natDegree, hnd, hcoeff_n]
  · rw [← _root_.Polynomial.coeff_natDegree, hnd, hcoeff_n]; exact hpos

private lemma exists_large_eval_pos {p : ℝ[X]} {n : ℕ} (hdeg : p.degree = (n : WithBot ℕ))
    (hlc : 0 < p.leadingCoeff) (B : ℝ) : ∃ x : ℝ, B < x ∧ 0 < p.eval x := by
  have hnd := (natDegree_eq_of_degree_eq_natCast hdeg).1
  by_cases hn : n = 0
  · subst hn
    have hpC : p = C (p.coeff 0) := _root_.Polynomial.eq_C_of_degree_eq_zero hdeg
    have hlc0 : p.leadingCoeff = p.coeff 0 := by rw [← _root_.Polynomial.coeff_natDegree, hnd]
    exact ⟨B + 1, by linarith, by rw [hpC, eval_C, ← hlc0]; exact hlc⟩
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    let S_abs : ℝ := ∑ k ∈ Finset.range n, |p.coeff k|
    let x : ℝ := max (B + 1) (max 2 (S_abs / p.leadingCoeff + 1))
    have hx_gtB : B < x := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hx_ge2 : 2 ≤ x := le_trans (le_max_left _ _) (le_max_right _ _)
    have hx_pos : 0 < x := by linarith
    have hx_gt_ratio : S_abs / p.leadingCoeff < x :=
      lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) (le_max_right _ _))
    refine ⟨x, hx_gtB, ?_⟩
    rw [_root_.Polynomial.eval_eq_sum_range, hnd, Finset.sum_range_succ]
    have htail_le : -(S_abs * x ^ (n - 1)) ≤ ∑ k ∈ Finset.range n, p.coeff k * x ^ k := by
      have habs : |∑ k ∈ Finset.range n, p.coeff k * x ^ k| ≤ S_abs * x ^ (n - 1) := by
        calc |∑ k ∈ Finset.range n, p.coeff k * x ^ k|
            ≤ ∑ k ∈ Finset.range n, |p.coeff k * x ^ k| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.range n, |p.coeff k| * x ^ (n - 1) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              rw [abs_mul, abs_pow, abs_of_pos hx_pos]
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ (by linarith) (by have := Finset.mem_range.mp hk; omega))
                (abs_nonneg _)
          _ = S_abs * x ^ (n - 1) := (Finset.sum_mul _ _ _).symm
      linarith [(abs_le.mp habs).1]
    have hcoeff_top : p.coeff n = p.leadingCoeff := by rw [← hnd, _root_.Polynomial.coeff_natDegree]
    have hlead : p.coeff n * x ^ n = (p.leadingCoeff * x) * x ^ (n - 1) := by
      rw [hcoeff_top]
      conv_lhs => rw [show n = 1 + (n - 1) by omega, pow_add, pow_one, ← mul_assoc]
    have hmul_gt : S_abs < p.leadingCoeff * x := by
      have := (div_lt_iff₀ hlc).mp hx_gt_ratio
      linarith
    have hpow_pos : 0 < x ^ (n - 1) := pow_pos hx_pos _
    nlinarith

/-- **Largest-root comparison for sums with a common interlacing** (junk-free root form, valid for
all degrees `n : ℕ`): if a nonempty finite family `f : ι → ℝ[X]` has a common interlacing, then
some `i : ι` has every real root bounded above by a real root of `∑ j, f j`. -/
theorem HaveCommonInterlacing.exists_forall_isRoot_le_sum {ι : Type*} [Fintype ι] [Nonempty ι]
    {n : ℕ} {f : ι → ℝ[X]} (hf : HaveCommonInterlacing n f) :
    ∃ i : ι, ∀ r : ℝ, (f i).IsRoot r → ∃ r₀ : ℝ, (∑ j : ι, f j).IsRoot r₀ ∧ r ≤ r₀ := by
  by_cases hn0 : n = 0
  · subst hn0
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine ⟨i₀, fun r hr ↦ ?_⟩
    have hfC := _root_.Polynomial.eq_C_of_degree_eq_zero (hf.1 i₀).2.2
    have hnd0 := (natDegree_eq_of_degree_eq_natCast (hf.1 i₀).2.2).1
    have hlc0 : (f i₀).leadingCoeff = (f i₀).coeff 0 := by
      rw [← _root_.Polynomial.coeff_natDegree, hnd0]
    have hlc := (hf.1 i₀).2.1
    rw [_root_.Polynomial.IsRoot.def, hfC, eval_C] at hr
    linarith
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hsum_eq : (∑ j : ι, f j) = ∑ j : ι, C 1 * f j := by simp
    obtain ⟨i_any⟩ := ‹Nonempty ι›
    obtain ⟨hdeg_sum, _, hlc_sum⟩ := degree_and_leadingCoeff_sum_pos
      (fun i ↦ (hf.1 i).2.2) (fun i ↦ (hf.1 i).2.1) (fun _ ↦ zero_le_one) ⟨i_any, zero_lt_one⟩
    rw [← hsum_eq] at hdeg_sum hlc_sum
    have hsum_ne : (∑ j : ι, f j) ≠ 0 := (natDegree_eq_of_degree_eq_natCast hdeg_sum).2
    by_cases hn1_eq : n = 1
    · subst hn1_eq
      let idx0 : Fin 1 := ⟨0, Nat.zero_lt_one⟩
      have hroot_formula : ∀ i,
          f i = C (f i).leadingCoeff * (X - C (sortedRoot (f i) idx0)) := fun i ↦ by
        simpa [idx0] using eq_leadingCoeff_mul_prod_sortedRoot (hf.1 i).1 (hf.1 i).2.2
      obtain ⟨i_min, _, hi_min⟩ := Finset.exists_min_image Finset.univ
        (fun i ↦ sortedRoot (f i) idx0) ⟨i_any, Finset.mem_univ i_any⟩
      let β_min := sortedRoot (f i_min) idx0
      have heval_le : (∑ j : ι, f j).eval β_min ≤ 0 := by
        rw [← _root_.Polynomial.coe_evalRingHom, map_sum]
        refine Finset.sum_nonpos fun j _ ↦ ?_
        rw [_root_.Polynomial.coe_evalRingHom, hroot_formula j, eval_mul, eval_C, eval_sub,
          eval_X, eval_C]
        exact mul_nonpos_of_nonneg_of_nonpos (hf.1 j).2.1.le
          (sub_nonpos.mpr (hi_min j (Finset.mem_univ j)))
      obtain ⟨x_hi, hx_lt, hx_pos⟩ := exists_large_eval_pos hdeg_sum hlc_sum β_min
      obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := intermediate_value_Icc hx_lt.le
        (∑ j : ι, f j).continuous.continuousOn ⟨heval_le, hx_pos.le⟩
      refine ⟨i_min, fun r hr ↦ ⟨r₀, hr₀_eq, ?_⟩⟩
      have hr_eq : r = β_min := by
        rw [_root_.Polynomial.IsRoot.def, hroot_formula i_min, eval_mul, eval_C, eval_sub, eval_X,
          eval_C, mul_eq_zero] at hr
        rcases hr with hlc0 | hsub
        · linarith [(hf.1 i_min).2.1]
        · dsimp [β_min]; linarith
      linarith [hr₀_mem.1]
    · have hn2 : 2 ≤ n := by omega
      obtain ⟨_, g, _, hdeg_g, hs_g, hg_int⟩ :=
        (haveCommonInterlacing_iff_exists_monic_interlaces hn1 f).mp hf
      let α_last : ℝ := sortedRoot g (n := n - 1) ⟨n - 2, by omega⟩
      have hfi_le : ∀ i : ι, (f i).eval α_last ≤ 0 := fun i ↦ by
        rcases hg_int i with ⟨ni, _, _, _, _, _, hdi, _, hji⟩
        have hni : ni = n := WithBot.coe_injective (hdi.symm.trans (hf.1 i).2.2)
        subst hni
        rw [eval_eq_leadingCoeff_mul_prod_sortedRoot (hf.1 i).1 (hf.1 i).2.2]
        have hsplit_prod : (∏ j : Fin ni, (α_last - sortedRoot (f i) (n := ni) j)) =
            (∏ j : Fin (ni - 1), (α_last - sortedRoot (f i) (n := ni) ⟨j.1, by omega⟩)) *
              (α_last - sortedRoot (f i) (n := ni) ⟨ni - 1, by omega⟩) := by
          have hcast := Fin.prod_univ_castSucc (n := ni - 1)
            (fun j : Fin (ni - 1 + 1) ↦
              α_last - sortedRoot (f i) (n := ni) (Fin.cast (by omega) j))
          have hlhs : (∏ j : Fin ni, (α_last - sortedRoot (f i) (n := ni) j)) =
              ∏ j : Fin (ni - 1 + 1),
                (α_last - sortedRoot (f i) (n := ni) (Fin.cast (by omega) j)) :=
            Fintype.prod_equiv (finCongr (by omega)) _ _ fun _ ↦ rfl
          rw [hlhs, hcast]
          rfl
        rw [hsplit_prod]
        have hpref_nonneg : 0 ≤ ∏ j : Fin (ni - 1),
            (α_last - sortedRoot (f i) (n := ni) ⟨j.1, by omega⟩) := by
          refine Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr ?_
          exact le_trans (hji j).1
            (sortedRoot_monotone hs_g hdeg_g (Fin.le_def.mpr (by dsimp; omega)))
        have hlast_nonpos : α_last - sortedRoot (f i) (n := ni) ⟨ni - 1, by omega⟩ ≤ 0 := by
          refine sub_nonpos.mpr ?_
          have hidx_eq : (⟨ni - 2 + 1, by omega⟩ : Fin ni) = ⟨ni - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hstep := (hji ⟨ni - 2, by omega⟩).2
          rwa [hidx_eq] at hstep
        exact mul_nonpos_of_nonneg_of_nonpos (hf.1 i).2.1.le
          (mul_nonpos_of_nonneg_of_nonpos hpref_nonneg hlast_nonpos)
      have hsum_alpha : (∑ j : ι, f j).eval α_last ≤ 0 := by
        rw [← _root_.Polynomial.coe_evalRingHom, map_sum]
        exact Finset.sum_nonpos fun i _ ↦ hfi_le i
      obtain ⟨x_hi, hx_lt, hx_pos⟩ := exists_large_eval_pos hdeg_sum hlc_sum α_last
      obtain ⟨r_ex, hr_mem, hr_root⟩ := intermediate_value_Icc hx_lt.le
        (∑ j : ι, f j).continuous.continuousOn ⟨hsum_alpha, hx_pos.le⟩
      have hgr_sum := isGreatest_maxRoot_of_exists_isRoot hsum_ne ⟨r_ex, hr_root⟩
      let β_star := maxRoot (∑ j : ι, f j)
      have hα_le_β : α_last ≤ β_star := le_trans hr_mem.1 (hgr_sum.2 hr_root)
      obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ
        (fun i ↦ maxRoot (f i)) ⟨i_any, Finset.mem_univ i_any⟩
      have hmin_le : maxRoot (f i₀) ≤ β_star := by
        refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
        have hsum_pos_at : 0 < (∑ j : ι, f j).eval (β_star + ε) := by
          by_contra hle
          push Not at hle
          obtain ⟨y_hi, hy_lt, hy_pos⟩ := exists_large_eval_pos hdeg_sum hlc_sum (β_star + ε)
          obtain ⟨r_big, hr_big_mem, hr_big_root⟩ := intermediate_value_Icc hy_lt.le
            (∑ j : ι, f j).continuous.continuousOn ⟨hle, hy_pos.le⟩
          have := hgr_sum.2 hr_big_root
          linarith [hr_big_mem.1]
        rw [← _root_.Polynomial.coe_evalRingHom, map_sum] at hsum_pos_at
        obtain ⟨i₁, _, hi₁_pos⟩ : ∃ i₁ ∈ Finset.univ, 0 < (f i₁).eval (β_star + ε) := by
          by_contra hall
          push Not at hall
          have := Finset.sum_nonpos fun j hj ↦
            show (_root_.Polynomial.evalRingHom (β_star + ε)) (f j) ≤ 0 from hall j hj
          linarith
        rcases hg_int i₁ with ⟨ni₁, _, _, _, _, _, hdi₁, _, hji₁⟩
        have hni₁ : ni₁ = n := WithBot.coe_injective (hdi₁.symm.trans (hf.1 i₁).2.2)
        subst hni₁
        rw [eval_eq_leadingCoeff_mul_prod_sortedRoot (hf.1 i₁).1 (hf.1 i₁).2.2] at hi₁_pos
        have hsplit_prod : (∏ j : Fin ni₁, (β_star + ε - sortedRoot (f i₁) (n := ni₁) j)) =
            (∏ j : Fin (ni₁ - 1),
              (β_star + ε - sortedRoot (f i₁) (n := ni₁) ⟨j.1, by omega⟩)) *
              (β_star + ε - sortedRoot (f i₁) (n := ni₁) ⟨ni₁ - 1, by omega⟩) := by
          have hcast := Fin.prod_univ_castSucc (n := ni₁ - 1)
            (fun j : Fin (ni₁ - 1 + 1) ↦
              β_star + ε - sortedRoot (f i₁) (n := ni₁) (Fin.cast (by omega) j))
          have hlhs : (∏ j : Fin ni₁, (β_star + ε - sortedRoot (f i₁) (n := ni₁) j)) =
              ∏ j : Fin (ni₁ - 1 + 1),
                (β_star + ε - sortedRoot (f i₁) (n := ni₁) (Fin.cast (by omega) j)) :=
            Fintype.prod_equiv (finCongr (by omega)) _ _ fun _ ↦ rfl
          rw [hlhs, hcast]
          rfl
        rw [hsplit_prod] at hi₁_pos
        have hpref_pos : 0 < ∏ j : Fin (ni₁ - 1),
            (β_star + ε - sortedRoot (f i₁) (n := ni₁) ⟨j.1, by omega⟩) := by
          refine Finset.prod_pos fun j _ ↦ sub_pos.mpr ?_
          have h1 := (hji₁ j).1
          have h2 : sortedRoot g (n := ni₁ - 1) j ≤ α_last :=
            sortedRoot_monotone hs_g hdeg_g (Fin.le_def.mpr (by dsimp; omega))
          linarith
        have hlast_pos : 0 < β_star + ε - sortedRoot (f i₁) (n := ni₁) ⟨ni₁ - 1, by omega⟩ := by
          by_contra hnp
          push Not at hnp
          have := mul_nonpos_of_nonneg_of_nonpos (hf.1 i₁).2.1.le
            (mul_nonpos_of_nonneg_of_nonpos hpref_pos.le hnp)
          linarith
        have hmax_i₁ := (maxRoot_eq_sortedRoot_last hn1 (hf.1 i₁).1 (hf.1 i₁).2.2).1
        linarith [hi₀_min i₁ (Finset.mem_univ i₁)]
      refine ⟨i₀, fun r hr ↦ ⟨β_star, hgr_sum.1, ?_⟩⟩
      have hgr_i₀ := (maxRoot_eq_sortedRoot_last hn1 (hf.1 i₀).1 (hf.1 i₀).2.2).2
      exact le_trans (hgr_i₀.2 hr) hmin_le

/-- **Largest-root comparison for sums with a common interlacing** (`maxRoot` form for `1 ≤ n`):
if `f : ι → ℝ[X]` is a nonempty finite family of degree `n ≥ 1` with a common interlacing, then
`∑ j, f j` has greatest real root `maxRoot (∑ j, f j)` and some `i : ι` satisfies
`maxRoot (f i) ≤ maxRoot (∑ j, f j)`. -/
theorem HaveCommonInterlacing.exists_maxRoot_le_sum {ι : Type*} [Fintype ι] [Nonempty ι]
    {n : ℕ} (hn : 1 ≤ n) {f : ι → ℝ[X]} (hf : HaveCommonInterlacing n f) :
    IsGreatest {r : ℝ | (∑ j : ι, f j).IsRoot r} (maxRoot (∑ j : ι, f j)) ∧
      ∃ i : ι, maxRoot (f i) ≤ maxRoot (∑ j : ι, f j) := by
  obtain ⟨i₀, hi₀⟩ := hf.exists_forall_isRoot_le_sum
  have hgr_i₀ := (maxRoot_eq_sortedRoot_last hn (hf.1 i₀).1 (hf.1 i₀).2.2).2
  obtain ⟨r₀, hr₀_root, hr₀_le⟩ := hi₀ (maxRoot (f i₀)) hgr_i₀.1
  have hsum_eq : (∑ j : ι, f j) = ∑ j : ι, C 1 * f j := by simp
  obtain ⟨i_any⟩ := ‹Nonempty ι›
  obtain ⟨hdeg_sum, _, _⟩ := degree_and_leadingCoeff_sum_pos
    (fun i ↦ (hf.1 i).2.2) (fun i ↦ (hf.1 i).2.1) (fun _ ↦ zero_le_one) ⟨i_any, zero_lt_one⟩
  rw [← hsum_eq] at hdeg_sum
  have hgr_sum := isGreatest_maxRoot_of_exists_isRoot
    (natDegree_eq_of_degree_eq_natCast hdeg_sum).2 ⟨r₀, hr₀_root⟩
  exact ⟨hgr_sum, i₀, le_trans hr₀_le (hgr_sum.2 hr₀_root)⟩

end SumMaxRoot

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness: `(X - 1)(X - 3)` and `(X - 2)(X - 4)` have a common
interlacing of degree `2`. -/
private theorem haveCommonInterlacing_quadratic_witness :
    HaveCommonInterlacing 2 ![(X - C 1) * (X - C 3), (X - C 2) * (X - C 4)] := by
  let p₀ : ℝ[X] := (X - C 1) * (X - C 3)
  let p₁ : ℝ[X] := (X - C 2) * (X - C 4)
  have h0 := sortedRoot_prod_X_sub_C (α := ![(1 : ℝ), 3]) (Fin.monotone_iff_le_succ.mpr fun i ↦ by
    fin_cases i; norm_num)
  have h1 := sortedRoot_prod_X_sub_C (α := ![(2 : ℝ), 4]) (Fin.monotone_iff_le_succ.mpr fun i ↦ by
    fin_cases i; norm_num)
  have hp0 : (∏ i : Fin 2, (X - C (![(1 : ℝ), 3] i))) = p₀ := by
    rw [Fin.prod_univ_two]; rfl
  have hp1 : (∏ i : Fin 2, (X - C (![(2 : ℝ), 4] i))) = p₁ := by
    rw [Fin.prod_univ_two]; rfl
  rw [hp0] at h0; rw [hp1] at h1
  rw [haveCommonInterlacing_iff_pairwise_sortedRoot_le]
  refine ⟨fun i ↦ ?_, fun a b j hj ↦ ?_⟩
  · fin_cases i
    · change p₀.Splits ∧ 0 < p₀.leadingCoeff ∧ p₀.degree = (2 : WithBot ℕ)
      exact ⟨h0.1, by rw [h0.2.1.leadingCoeff]; exact zero_lt_one, h0.2.2.1⟩
    · change p₁.Splits ∧ 0 < p₁.leadingCoeff ∧ p₁.degree = (2 : WithBot ℕ)
      exact ⟨h1.1, by rw [h1.2.1.leadingCoeff]; exact zero_lt_one, h1.2.2.1⟩
  · have hj0 : j = 0 := by omega
    subst hj0
    fin_cases a <;> fin_cases b
    · change sortedRoot p₀ (n := 2) 0 ≤ sortedRoot p₀ (n := 2) 1
      rw [h0.2.2.2]; norm_num
    · change sortedRoot p₀ (n := 2) 0 ≤ sortedRoot p₁ (n := 2) 1
      rw [h0.2.2.2, h1.2.2.2]; norm_num
    · change sortedRoot p₁ (n := 2) 0 ≤ sortedRoot p₀ (n := 2) 1
      rw [h1.2.2.2, h0.2.2.2]; norm_num
    · change sortedRoot p₁ (n := 2) 0 ≤ sortedRoot p₁ (n := 2) 1
      rw [h1.2.2.2]; norm_num

/-- Sharpness witness: `(X + 1)(X + 2)` and `(X - 1)(X - 2)` lack a common interlacing and their
sum `2 X² + 4` fails to split over `ℝ`. -/
theorem not_splits_quadratic_sum_without_interlacing :
    ¬ (((X + C (1 : ℝ)) * (X + C 2)) + ((X - C 1) * (X - C 2))).Splits := by
  set q : ℝ[X] := ((X + C (1 : ℝ)) * (X + C 2)) + ((X - C 1) * (X - C 2))
  have hq_eval : ∀ r : ℝ, q.eval r = 2 * r ^ 2 + 4 := fun r ↦ by
    simp only [q, eval_add, eval_sub, eval_mul, eval_X, eval_C]
    ring
  have hq_ne : q ≠ 0 := fun h0 ↦ by
    have := hq_eval 0
    rw [h0, eval_zero] at this
    norm_num at this
  have hdeg_q : q.degree = (2 : WithBot ℕ) := by
    have hsum_q : q = ∑ i : Fin 2, C 1 *
        ![(X + C (1 : ℝ)) * (X + C 2), (X - C 1) * (X - C 2)] i := by
      simp [q, Fin.sum_univ_two]
    have h0 := sortedRoot_prod_X_sub_C (α := ![(-2 : ℝ), -1])
      (Fin.monotone_iff_le_succ.mpr fun i ↦ by fin_cases i; norm_num)
    have h1 := sortedRoot_prod_X_sub_C (α := ![(1 : ℝ), 2])
      (Fin.monotone_iff_le_succ.mpr fun i ↦ by fin_cases i; norm_num)
    have hp0 : (∏ i : Fin 2, (X - C (![(-2 : ℝ), -1] i))) = (X + C 1) * (X + C 2) := by
      rw [Fin.prod_univ_two]; simp [sub_neg_eq_add, mul_comm]
    have hp1 : (∏ i : Fin 2, (X - C (![(1 : ℝ), 2] i))) = (X - C 1) * (X - C 2) := by
      rw [Fin.prod_univ_two]; rfl
    rw [hp0] at h0; rw [hp1] at h1
    obtain ⟨hd, _, _⟩ := degree_and_leadingCoeff_sum_pos (n := 2)
      (f := ![(X + C (1 : ℝ)) * (X + C 2), (X - C 1) * (X - C 2)]) (w := fun _ ↦ 1)
      (fun i ↦ by
        fin_cases i
        · exact h0.2.2.1
        · exact h1.2.2.1)
      (fun i ↦ by
        fin_cases i
        · change 0 < ((X + C (1 : ℝ)) * (X + C 2)).leadingCoeff
          rw [h0.2.1.leadingCoeff]; exact zero_lt_one
        · change 0 < ((X - C (1 : ℝ)) * (X - C 2)).leadingCoeff
          rw [h1.2.1.leadingCoeff]; exact zero_lt_one)
      (fun _ ↦ zero_le_one) ⟨0, zero_lt_one⟩
    rwa [← hsum_q] at hd
  intro hsp
  have hcard : q.roots.card = 2 :=
    (_root_.Polynomial.splits_iff_card_roots.mp hsp).trans
      (natDegree_eq_of_degree_eq_natCast hdeg_q).1
  have hne : q.roots ≠ ∅ := fun h ↦ by simp [h] at hcard
  obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero hne
  have hev := (_root_.Polynomial.mem_roots hq_ne).mp hr
  rw [_root_.Polynomial.IsRoot.def, hq_eval] at hev
  nlinarith [sq_nonneg r]

end Witnesses

end PaperLib.Polynomial
