module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Algebra.Polynomial

/-!
# Interval Strict Zero Interlacing, Root Limits, and Root Differentiation

Interval-relative strict zero interlacing `PaperLib.Polynomial.StrictInterlacesOn` and global
strict zero interlacing `PaperLib.Polynomial.StrictInterlaces` for real polynomials, sorted
interval root lists `PaperLib.Polynomial.rootsInSet`, `0`-indexed global ordered root selectors
`PaperLib.Polynomial.orderedRoot`, separated-interval linear-factor gluing, sign alternation,
positive linear-combination preservation, and filter limits and implicit differentiation of ordered
simple real roots. All results are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Polynomial.rootsInSet`: distinct real roots of a real polynomial in a set `s`, sorted
  in strictly ascending order.
* `PaperLib.Polynomial.orderedRoot`: `0`-indexed ascending real root selector for a polynomial with
  `d` distinct real roots.
* `PaperLib.Polynomial.StrictInterlacesOn`: interval-relative strict zero interlacing on `s ⊆ ℝ`.
* `PaperLib.Polynomial.StrictInterlaces`: global strict zero interlacing on `ℝ` for splitting
  polynomials.

## Main results

* `PaperLib.Polynomial.rootsInSet_def`, `PaperLib.Polynomial.pairwise_lt_rootsInSet`,
  `PaperLib.Polynomial.nodup_rootsInSet`, `PaperLib.Polynomial.strictMono_getElem_rootsInSet`,
  `PaperLib.Polynomial.mem_rootsInSet_iff`, `PaperLib.Polynomial.rootsInSet_union_of_lt`,
  `PaperLib.Polynomial.length_rootsInSet_univ_of_splits_of_nodup`,
  `PaperLib.Polynomial.getElem_rootsInSet_univ_eq_orderEmbOfFin`.
* `PaperLib.Polynomial.orderedRoot_def`, `PaperLib.Polynomial.strictMono_orderedRoot`,
  `PaperLib.Polynomial.isRoot_orderedRoot`,
  `PaperLib.Polynomial.eq_leadingCoeff_mul_prod_orderedRoot`.
* `PaperLib.Polynomial.strictInterlacesOn_iff`, `PaperLib.Polynomial.strictInterlaces_iff`,
  `PaperLib.Polynomial.not_strictInterlacesOn_self`,
  `PaperLib.Polynomial.not_strictInterlaces_self`,
  `PaperLib.Polynomial.strictInterlacesOn_C_mul_left`,
  `PaperLib.Polynomial.strictInterlacesOn_C_mul_right`,
  `PaperLib.Polynomial.strictInterlaces_C_mul_left`,
  `PaperLib.Polynomial.strictInterlaces_C_mul_right`,
  `PaperLib.Polynomial.strictInterlacesOn_of_root_enum_eq`,
  `PaperLib.Polynomial.strictInterlacesOn_of_root_enum_pred`,
  `PaperLib.Polynomial.strictInterlaces_of_root_enum_eq`,
  `PaperLib.Polynomial.strictInterlaces_of_root_enum_pred`,
  `PaperLib.Polynomial.strictInterlacesOn_comp_C_mul_X_add_C`,
  `PaperLib.Polynomial.strictInterlaces_comp_C_mul_X_add_C`,
  `PaperLib.Polynomial.strictInterlaces_comp_neg_X_of_natDegree_eq`.
* `PaperLib.Polynomial.strictInterlaces_X_sub_C_mul_left_iff`,
  `PaperLib.Polynomial.strictInterlaces_X_sub_C_mul_right_iff`,
  `PaperLib.Polynomial.strictInterlaces_X_sub_C_mul_iff_on_separated`,
  `PaperLib.Polynomial.strictInterlaces_X_mul_X_sub_C_iff_Ioo`,
  `PaperLib.Polynomial.strictInterlaces_X_mul_X_sub_one_iff_Ioo`.
* `PaperLib.Polynomial.eval_derivative_orderedRoot_sign_pos`,
  `PaperLib.Polynomial.derivative_eval_orderedRoot_ne_zero`,
  `PaperLib.Polynomial.StrictInterlaces.eval_left_orderedRoot_sign_pos`,
  `PaperLib.Polynomial.StrictInterlaces.eval_right_orderedRoot_sign_pos`,
  `PaperLib.Polynomial.StrictInterlaces.strictInterlaces_left_add_smul`,
  `PaperLib.Polynomial.StrictInterlaces.strictInterlaces_right_add_smul`,
  `PaperLib.Polynomial.strictInterlaces_linearCombination_pos`.
* `PaperLib.Polynomial.eventually_and_tendsto_orderedRoot`,
  `PaperLib.Polynomial.eventually_splits_nodup_of_tendsto_coeff`,
  `PaperLib.Polynomial.tendsto_orderedRoot_of_tendsto_coeff`,
  `PaperLib.Polynomial.strictInterlaces_of_tendsto`,
  `PaperLib.Polynomial.hasDerivAt_orderedRoot`,
  `PaperLib.Polynomial.hasDerivAt_orderedRoot_of_natDegree_le`.
* `PaperLib.Polynomial.strictInterlaces_X_sub_one_one`,
  `PaperLib.Polynomial.not_strictInterlaces_mul_X_sq_add_one`,
  `PaperLib.Polynomial.not_strictInterlacesOn_univ_one_one`.

## References

* G. Szegő, *Orthogonal Polynomials*, AMS Colloquium Publications **23**, American Mathematical
  Society, 1939, doi:10.1090/coll/023.
* M. E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*, Cambridge
  University Press, 2005, doi:10.1017/cbo9781107325982.
* W. Gautschi, *Orthogonal Polynomials: Computation and Approximation*, Oxford University Press,
  2004, doi:10.1093/oso/9780198506720.001.0001.
* E. M. Nikishin and V. N. Sorokin, *Rational Approximations and Orthogonality*, Translations of
  Mathematical Monographs **92**, American Mathematical Society, 1991, doi:10.1090/mmono/092.
* M. Haneczok and W. Van Assche, *Interlacing properties of zeros of multiple orthogonal
  polynomials*, J. Math. Anal. Appl. **389** (2012), no. 1, 429–438,
  doi:10.1016/j.jmaa.2011.11.077.

## Tags

orthogonal polynomials, multiple orthogonal polynomials, zero interlacing, real roots,
implicit differentiation
-/

public section

open Filter Finset Polynomial
open scoped Polynomial Topology

namespace PaperLib.Polynomial

section RootsInSet

/-- The distinct real roots of `p` lying in `s`, sorted in strictly ascending order. -/
noncomputable def rootsInSet (s : Set ℝ) (p : ℝ[X]) : List ℝ := by
  classical exact (p.roots.toFinset.filter (· ∈ s)).sort (· ≤ ·)
theorem rootsInSet_def (s : Set ℝ) [DecidablePred (· ∈ s)] (p : ℝ[X]) :
    rootsInSet s p = (p.roots.toFinset.filter (· ∈ s)).sort (· ≤ ·) := by
  unfold rootsInSet; congr 2
@[simp] theorem rootsInSet_univ (p : ℝ[X]) :
    rootsInSet Set.univ p = p.roots.toFinset.sort (· ≤ ·) := by rw [rootsInSet_def]; simp
@[simp] theorem rootsInSet_C_mul (s : Set ℝ) {c : ℝ} (hc : c ≠ 0) (p : ℝ[X]) :
    rootsInSet s (C c * p) = rootsInSet s p := by
  classical rw [rootsInSet_def, rootsInSet_def, roots_C_mul p hc]
/-- The list `rootsInSet s p` has no duplicate entries. -/
theorem nodup_rootsInSet (s : Set ℝ) (p : ℝ[X]) : (rootsInSet s p).Nodup := by
  classical rw [rootsInSet_def]; exact Finset.sort_nodup _ _
private lemma sortedLT_rootsInSet (s : Set ℝ) (p : ℝ[X]) : (rootsInSet s p).SortedLT := by
  classical rw [rootsInSet_def]; exact Finset.sortedLT_sort _
/-- The list `rootsInSet s p` is pairwise strictly increasing (`· < ·`). -/
theorem pairwise_lt_rootsInSet (s : Set ℝ) (p : ℝ[X]) : (rootsInSet s p).Pairwise (· < ·) :=
  (sortedLT_rootsInSet s p).pairwise
/-- Indexing `rootsInSet s p` on `Fin (rootsInSet s p).length` is strictly monotone. -/
theorem strictMono_getElem_rootsInSet (s : Set ℝ) (p : ℝ[X]) :
    StrictMono (fun i : Fin (rootsInSet s p).length ↦ (rootsInSet s p)[i.val]) := fun i j hij ↦
  List.pairwise_iff_getElem.mp (pairwise_lt_rootsInSet s p) i.val j.val i.isLt j.isLt hij
private lemma getElem_rootsInSet_le_iff {s : Set ℝ} {p : ℝ[X]} {i j : ℕ}
    (hi : i < (rootsInSet s p).length) (hj : j < (rootsInSet s p).length) :
    (rootsInSet s p)[i] ≤ (rootsInSet s p)[j] ↔ i ≤ j := by
  simpa using (strictMono_getElem_rootsInSet s p).le_iff_le (a := ⟨i, hi⟩) (b := ⟨j, hj⟩)
@[grind =] theorem mem_rootsInSet_iff_mem_roots {s : Set ℝ} {p : ℝ[X]} {x : ℝ} :
    x ∈ rootsInSet s p ↔ x ∈ p.roots ∧ x ∈ s := by
  classical rw [rootsInSet_def, Finset.mem_sort, Finset.mem_filter, Multiset.mem_toFinset]
/-- For a nonzero polynomial `p`, `x ∈ rootsInSet s p` if and only if `x ∈ s` and `p.IsRoot x`. -/
theorem mem_rootsInSet_iff {s : Set ℝ} {p : ℝ[X]} (hp : p ≠ 0) {x : ℝ} :
    x ∈ rootsInSet s p ↔ x ∈ s ∧ p.IsRoot x := by
  rw [mem_rootsInSet_iff_mem_roots, mem_roots hp, and_comm]
/-- If `x : Fin k → ℝ` is strictly increasing and enumerates the roots of `p ≠ 0` in `s`, then
`rootsInSet s p = List.ofFn x`. -/
theorem rootsInSet_eq_ofFn_of_strictMono {s : Set ℝ} {p : ℝ[X]} (hp : p ≠ 0) {k : ℕ}
    {x : Fin k → ℝ} (hx : StrictMono x) (hmem : ∀ r, r ∈ s ∧ p.IsRoot r ↔ ∃ i, x i = r) :
    rootsInSet s p = List.ofFn x :=
  (sortedLT_rootsInSet s p).eq_of_mem_iff
    ((List.pairwise_ofFn.mpr fun _ _ hij ↦ hx hij).sortedLT) fun r ↦ by
      rw [mem_rootsInSet_iff hp, hmem, List.mem_ofFn]
/-- If `s₁ < s₂` elementwise, `rootsInSet (s₁ ∪ s₂) p = rootsInSet s₁ p ++ rootsInSet s₂ p`. -/
theorem rootsInSet_union_of_lt {s₁ s₂ : Set ℝ} (hlt : ∀ x ∈ s₁, ∀ y ∈ s₂, x < y) (p : ℝ[X]) :
    rootsInSet (s₁ ∪ s₂) p = rootsInSet s₁ p ++ rootsInSet s₂ p := by
  have hpair : (rootsInSet s₁ p ++ rootsInSet s₂ p).Pairwise (· < ·) :=
    List.pairwise_append.mpr ⟨pairwise_lt_rootsInSet s₁ p, pairwise_lt_rootsInSet s₂ p,
      fun x hx y hy ↦
        hlt x (mem_rootsInSet_iff_mem_roots.mp hx).2 y (mem_rootsInSet_iff_mem_roots.mp hy).2⟩
  refine (sortedLT_rootsInSet (s₁ ∪ s₂) p).eq_of_mem_iff hpair.sortedLT fun x ↦ ?_
  simp only [mem_rootsInSet_iff_mem_roots, Set.mem_union, List.mem_append]; tauto
private lemma rootsInSet_eq_univ_of_subset {s : Set ℝ} {p : ℝ[X]} (hsub : ∀ x ∈ p.roots, x ∈ s) :
    rootsInSet s p = rootsInSet Set.univ p :=
  (sortedLT_rootsInSet s p).eq_of_mem_iff (sortedLT_rootsInSet Set.univ p) fun x ↦ by
    simp only [mem_rootsInSet_iff_mem_roots, Set.mem_univ, and_true]
    exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, hsub x hx⟩⟩
/-- The length of `rootsInSet Set.univ p` equals the cardinality of `p.roots.toFinset`. -/
theorem length_rootsInSet_univ (p : ℝ[X]) :
    (rootsInSet Set.univ p).length = p.roots.toFinset.card := by
  rw [rootsInSet_univ, Finset.length_sort]
/-- If `p` splits over `ℝ` with simple roots, `(rootsInSet Set.univ p).length = p.natDegree`. -/
theorem length_rootsInSet_univ_of_splits_of_nodup {p : ℝ[X]} (hspl : p.Splits)
    (hnd : p.roots.Nodup) : (rootsInSet Set.univ p).length = p.natDegree := by
  rw [length_rootsInSet_univ, Multiset.toFinset_card_of_nodup hnd,
    hspl.natDegree_eq_card_roots.symm]
/-- Bridge between `rootsInSet Set.univ p` and `Finset.orderEmbOfFin` on `p.roots.toFinset`. -/
theorem getElem_rootsInSet_univ_eq_orderEmbOfFin {p : ℝ[X]} {d : ℕ}
    (hd : p.roots.toFinset.card = d) (j : Fin d)
    (hj : j.val < (rootsInSet Set.univ p).length := by simp [hd]) :
    (rootsInSet Set.univ p)[j.val] = p.roots.toFinset.orderEmbOfFin hd j := by
  simp only [rootsInSet_univ, Finset.orderEmbOfFin_apply, Fin.getElem_fin]
/-- The `j`-th ascending distinct real root of `p` when `p.roots.toFinset.card = d`, else `0`. -/
noncomputable def orderedRoot (p : ℝ[X]) (d : ℕ) (j : Fin d) : ℝ :=
  if h : p.roots.toFinset.card = d then p.roots.toFinset.orderEmbOfFin h j else 0
theorem orderedRoot_def (p : ℝ[X]) (d : ℕ) (j : Fin d) :
    orderedRoot p d j =
      if h : p.roots.toFinset.card = d then p.roots.toFinset.orderEmbOfFin h j else 0 := by rfl
/-- Evaluation of `orderedRoot p d j` via `Finset.orderEmbOfFin`. -/
theorem orderedRoot_eq_orderEmbOfFin {p : ℝ[X]} {d : ℕ} (hd : p.roots.toFinset.card = d)
    (j : Fin d) : orderedRoot p d j = p.roots.toFinset.orderEmbOfFin hd j := by
  simp [orderedRoot_def, hd]
/-- Bridge between `rootsInSet Set.univ p` and `orderedRoot p d`. -/
theorem getElem_rootsInSet_univ_eq_orderedRoot {p : ℝ[X]} {d : ℕ}
    (hd : p.roots.toFinset.card = d) (j : Fin d)
    (hj : j.val < (rootsInSet Set.univ p).length := by simp [hd]) :
    (rootsInSet Set.univ p)[j.val] = orderedRoot p d j := by
  rw [getElem_rootsInSet_univ_eq_orderEmbOfFin hd j hj, orderedRoot_eq_orderEmbOfFin hd j]
private lemma card_roots_toFinset_eq {p : ℝ[X]} {d : ℕ} (hdeg : p.natDegree = d)
    (hspl : p.Splits) (hnd : p.roots.Nodup) : p.roots.toFinset.card = d := by
  rw [Multiset.toFinset_card_of_nodup hnd, ← hspl.natDegree_eq_card_roots, hdeg]
/-- When `p.roots.toFinset.card = d`, `orderedRoot p d` is strictly increasing on `Fin d`. -/
theorem strictMono_orderedRoot {p : ℝ[X]} {d : ℕ} (hd : p.roots.toFinset.card = d) :
    StrictMono (orderedRoot p d) := fun i j hij ↦ by
  rw [orderedRoot_eq_orderEmbOfFin hd i, orderedRoot_eq_orderEmbOfFin hd j]
  exact (p.roots.toFinset.orderEmbOfFin hd).strictMono hij
/-- When `p.roots.toFinset.card = d`, every `orderedRoot p d j` belongs to `p.roots`. -/
theorem orderedRoot_mem_roots {p : ℝ[X]} {d : ℕ} (hd : p.roots.toFinset.card = d) (j : Fin d) :
    orderedRoot p d j ∈ p.roots := by
  rw [orderedRoot_eq_orderEmbOfFin hd j, ← Multiset.mem_toFinset]
  exact Finset.orderEmbOfFin_mem _ hd j
/-- When `p.roots.toFinset.card = d`, every `orderedRoot p d j` is a real root of `p`. -/
theorem isRoot_orderedRoot {p : ℝ[X]} {d : ℕ} (hd : p.roots.toFinset.card = d) (j : Fin d) :
    p.IsRoot (orderedRoot p d j) := by
  have hp : p ≠ 0 := fun hp0 ↦ by
    subst hp0; simp only [roots_zero, Multiset.toFinset_zero, card_empty] at hd
    exact Fin.elim0 (hd ▸ j)
  exact (mem_roots hp).mp (orderedRoot_mem_roots hd j)
@[simp] theorem eval_orderedRoot {p : ℝ[X]} {d : ℕ} (hd : p.roots.toFinset.card = d) (j : Fin d) :
    p.eval (orderedRoot p d j) = 0 := isRoot_orderedRoot hd j
@[simp] theorem orderedRoot_C_mul {p : ℝ[X]} {c : ℝ} (hc : c ≠ 0) (d : ℕ) (j : Fin d) :
    orderedRoot (C c * p) d j = orderedRoot p d j := by simp [orderedRoot_def, roots_C_mul p hc]
/-- Factorization of a simple-rooted splitting polynomial `p` of natural degree `d` over
`orderedRoot p d`. -/
theorem eq_leadingCoeff_mul_prod_orderedRoot {p : ℝ[X]} {d : ℕ} (hdeg : p.natDegree = d)
    (hspl : p.Splits) (hnd : p.roots.Nodup) :
    p = C p.leadingCoeff * ∏ j : Fin d, (X - C (orderedRoot p d j)) := by
  by_cases hp : p = 0; · subst hp; simp only [natDegree_zero] at hdeg; subst hdeg; simp
  have hd := card_roots_toFinset_eq hdeg hspl hnd
  conv_lhs => rw [hspl.eq_prod_roots]
  congr 1
  have hval : p.roots = p.roots.toFinset.val := by rw [Multiset.toFinset_val, hnd.dedup]
  rw [hval, ← Finset.prod_eq_multiset_prod, ← Finset.map_orderEmbOfFin_univ p.roots.toFinset hd,
    Finset.prod_map]
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [RelEmbedding.coe_toEmbedding, orderedRoot_eq_orderEmbOfFin hd j]

end RootsInSet

section StrictInterlaces

/-- Strict zero interlacing `p ≺ q` on `s ⊆ ℝ`: `p, q ≠ 0`, every root of `p` or `q` in `s` has
multiplicity `1`, `p` has `k ≥ 1` roots in `s`, and `q` has `j ∈ {k, k - 1}` strictly alternating
roots in `s`. -/
def StrictInterlacesOn (s : Set ℝ) (p q : ℝ[X]) : Prop :=
  p ≠ 0 ∧ q ≠ 0 ∧ (∀ x ∈ s, p.IsRoot x → p.rootMultiplicity x = 1) ∧
  (∀ x ∈ s, q.IsRoot x → q.rootMultiplicity x = 1) ∧ 1 ≤ (rootsInSet s p).length ∧
  (((rootsInSet s q).length = (rootsInSet s p).length ∧
      (∀ (i : ℕ) (hi : i < (rootsInSet s p).length) (hi' : i < (rootsInSet s q).length),
        (rootsInSet s p)[i] < (rootsInSet s q)[i]) ∧
      (∀ (i : ℕ) (hi : i + 1 < (rootsInSet s p).length) (hi' : i < (rootsInSet s q).length),
        (rootsInSet s q)[i] < (rootsInSet s p)[i + 1])) ∨
    ((rootsInSet s p).length = (rootsInSet s q).length + 1 ∧
      ∀ (i : ℕ) (hi : i < (rootsInSet s q).length) (hi' : i + 1 < (rootsInSet s p).length),
        (rootsInSet s p)[i] < (rootsInSet s q)[i] ∧ (rootsInSet s q)[i] < (rootsInSet s p)[i + 1]))
theorem strictInterlacesOn_def (s : Set ℝ) (p q : ℝ[X]) :
    StrictInterlacesOn s p q =
      (p ≠ 0 ∧ q ≠ 0 ∧ (∀ x ∈ s, p.IsRoot x → p.rootMultiplicity x = 1) ∧
      (∀ x ∈ s, q.IsRoot x → q.rootMultiplicity x = 1) ∧ 1 ≤ (rootsInSet s p).length ∧
      (((rootsInSet s q).length = (rootsInSet s p).length ∧
          (∀ (i : ℕ) (hi : i < (rootsInSet s p).length) (hi' : i < (rootsInSet s q).length),
            (rootsInSet s p)[i] < (rootsInSet s q)[i]) ∧
          (∀ (i : ℕ) (hi : i + 1 < (rootsInSet s p).length) (hi' : i < (rootsInSet s q).length),
            (rootsInSet s q)[i] < (rootsInSet s p)[i + 1])) ∨
        ((rootsInSet s p).length = (rootsInSet s q).length + 1 ∧
          ∀ (i : ℕ) (hi : i < (rootsInSet s q).length) (hi' : i + 1 < (rootsInSet s p).length),
            (rootsInSet s p)[i] < (rootsInSet s q)[i] ∧
              (rootsInSet s q)[i] < (rootsInSet s p)[i + 1]))) := by rfl
@[grind =] theorem strictInterlacesOn_iff (s : Set ℝ) (p q : ℝ[X]) :
    StrictInterlacesOn s p q ↔
      p ≠ 0 ∧ q ≠ 0 ∧ (∀ x ∈ s, p.IsRoot x → p.rootMultiplicity x = 1) ∧
      (∀ x ∈ s, q.IsRoot x → q.rootMultiplicity x = 1) ∧ 1 ≤ (rootsInSet s p).length ∧
      (((rootsInSet s q).length = (rootsInSet s p).length ∧
          (∀ (i : ℕ) (hi : i < (rootsInSet s p).length) (hi' : i < (rootsInSet s q).length),
            (rootsInSet s p)[i] < (rootsInSet s q)[i]) ∧
          (∀ (i : ℕ) (hi : i + 1 < (rootsInSet s p).length) (hi' : i < (rootsInSet s q).length),
            (rootsInSet s q)[i] < (rootsInSet s p)[i + 1])) ∨
        ((rootsInSet s p).length = (rootsInSet s q).length + 1 ∧
          ∀ (i : ℕ) (hi : i < (rootsInSet s q).length) (hi' : i + 1 < (rootsInSet s p).length),
            (rootsInSet s p)[i] < (rootsInSet s q)[i] ∧
              (rootsInSet s q)[i] < (rootsInSet s p)[i + 1])) := by rfl
/-- Global strict zero interlacing `p ≺ q`: both `p` and `q` split over `ℝ` and strictly interlace
on `Set.univ`. -/
def StrictInterlaces (p q : ℝ[X]) : Prop := p.Splits ∧ q.Splits ∧ StrictInterlacesOn Set.univ p q
theorem strictInterlaces_def (p q : ℝ[X]) :
    StrictInterlaces p q = (p.Splits ∧ q.Splits ∧ StrictInterlacesOn Set.univ p q) := by rfl
@[grind =] theorem strictInterlaces_iff (p q : ℝ[X]) :
    StrictInterlaces p q ↔ p.Splits ∧ q.Splits ∧ StrictInterlacesOn Set.univ p q := by rfl
/-- Two polynomials satisfying `StrictInterlacesOn s p q` have no common root in `s`. -/
theorem StrictInterlacesOn.not_common_root {s : Set ℝ} {p q : ℝ[X]}
    (h : StrictInterlacesOn s p q) {x : ℝ} (hx : x ∈ s) (hp : p.IsRoot x) (hq : q.IsRoot x) :
    False := by
  rcases h with ⟨hp0, hq0, _, _, _, hcases⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((mem_rootsInSet_iff hp0).mpr ⟨hx, hp⟩)
  obtain ⟨m, hm, heq⟩ := List.getElem_of_mem ((mem_rootsInSet_iff hq0).mpr ⟨hx, hq⟩)
  rcases hcases with ⟨_, hlt1, hlt2⟩ | ⟨_, hlt⟩ <;> rcases le_or_gt i m with him | hmi
  · linarith [(getElem_rootsInSet_le_iff hi (by omega)).mpr him, hlt1 m (by omega) hm]
  · linarith [hlt2 m (by omega) hm, (getElem_rootsInSet_le_iff (by omega) hi).mpr hmi]
  · linarith [(getElem_rootsInSet_le_iff hi (by omega)).mpr him, (hlt m hm (by omega)).1]
  · linarith [(hlt m hm (by omega)).2, (getElem_rootsInSet_le_iff (by omega) hi).mpr hmi]
/-- `StrictInterlacesOn s` is irreflexive. -/
theorem not_strictInterlacesOn_self (s : Set ℝ) (p : ℝ[X]) : ¬ StrictInterlacesOn s p p := by
  intro ⟨hp0, _, hm1, hm2, hlen, hcases⟩
  obtain ⟨hx, hr⟩ := (mem_rootsInSet_iff hp0).mp (List.getElem_mem hlen)
  exact (StrictInterlacesOn.not_common_root ⟨hp0, hp0, hm1, hm2, hlen, hcases⟩) hx hr hr
/-- `StrictInterlaces` is irreflexive. -/
theorem not_strictInterlaces_self (p : ℝ[X]) : ¬ StrictInterlaces p p :=
  fun h ↦ not_strictInterlacesOn_self Set.univ p h.2.2
/-- `StrictInterlacesOn s` is asymmetric. -/
theorem StrictInterlacesOn.asymm {s : Set ℝ} {p q : ℝ[X]} (h : StrictInterlacesOn s p q) :
    ¬ StrictInterlacesOn s q p := fun hqp ↦ by
  rcases h with ⟨_, _, _, _, hp1, ⟨_, hlt1, _⟩ | ⟨_, _⟩⟩ <;>
    rcases hqp with ⟨_, _, _, _, hq1, ⟨_, hlt2, _⟩ | ⟨_, _⟩⟩
  · exact lt_irrefl _ ((hlt1 0 hp1 hq1).trans (hlt2 0 hq1 hp1))
  all_goals omega
/-- `StrictInterlaces` is asymmetric. -/
theorem StrictInterlaces.asymm {p q : ℝ[X]} (h : StrictInterlaces p q) : ¬ StrictInterlaces q p :=
  fun hqp ↦ h.2.2.asymm hqp.2.2
private lemma nodup_of_rootMult_univ {p : ℝ[X]}
    (hmul : ∀ x ∈ (Set.univ : Set ℝ), p.IsRoot x → p.rootMultiplicity x = 1) : p.roots.Nodup := by
  rw [Multiset.nodup_iff_count_le_one]; intro x; rw [count_roots]
  by_cases hx : p.IsRoot x; · rw [hmul x (Set.mem_univ x) hx]
  rw [rootMultiplicity_eq_zero hx]; exact Nat.zero_le 1
/-- If `StrictInterlaces p q`, all real roots of `p` are simple. -/
theorem StrictInterlaces.nodup_roots_left {p q : ℝ[X]} (h : StrictInterlaces p q) : p.roots.Nodup :=
  nodup_of_rootMult_univ h.2.2.2.2.1
/-- If `StrictInterlaces p q`, all real roots of `q` are simple. -/
theorem StrictInterlaces.nodup_roots_right {p q : ℝ[X]} (h : StrictInterlaces p q) :
    q.roots.Nodup := nodup_of_rootMult_univ h.2.2.2.2.2.1
/-- If `StrictInterlaces p q`, `1 ≤ p.natDegree`. -/
theorem StrictInterlaces.one_le_natDegree_left {p q : ℝ[X]} (h : StrictInterlaces p q) :
    1 ≤ p.natDegree := by
  rcases h.2.2 with ⟨_, _, _, _, hlen, _⟩
  rwa [length_rootsInSet_univ_of_splits_of_nodup h.1 h.nodup_roots_left] at hlen
/-- If `StrictInterlaces p q`, `q.natDegree = p.natDegree ∨ p.natDegree = q.natDegree + 1`. -/
theorem StrictInterlaces.natDegree_eq_or_succ {p q : ℝ[X]} (h : StrictInterlaces p q) :
    q.natDegree = p.natDegree ∨ p.natDegree = q.natDegree + 1 := by
  have hp := length_rootsInSet_univ_of_splits_of_nodup h.1 h.nodup_roots_left
  have hq := length_rootsInSet_univ_of_splits_of_nodup h.2.1 h.nodup_roots_right
  rcases h.2.2 with ⟨_, _, _, _, _, ⟨hlen, _⟩ | ⟨hlen, _⟩⟩
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)
/-- Globally strictly interlacing polynomials over `ℝ` are coprime. -/
theorem StrictInterlaces.isCoprime {p q : ℝ[X]} (h : StrictInterlaces p q) : IsCoprime p q := by
  classical
  rw [← EuclideanDomain.gcd_isUnit_iff]; set g := EuclideanDomain.gcd p q
  have hgp : g ∣ p := EuclideanDomain.gcd_dvd_left p q
  have hgq : g ∣ q := EuclideanDomain.gcd_dvd_right p q
  have hg0 : g ≠ 0 := fun hg ↦ h.2.2.1 (zero_dvd_iff.mp (hg ▸ hgp))
  by_cases hdeg : g.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hdeg]; exact isUnit_C.mpr (IsUnit.mk0 _ fun hc0 ↦
      hg0 (by rw [eq_C_of_natDegree_eq_zero hdeg, hc0, C_0]))
  · have hgspl := h.1.of_dvd h.2.2.1 hgp
    obtain ⟨r, hr⟩ := Multiset.card_pos_iff_exists_mem.mp
      (by rw [← hgspl.natDegree_eq_card_roots]; omega : 0 < g.roots.card)
    have hrg := (mem_roots hg0).mp hr
    exact (h.2.2.not_common_root (Set.mem_univ r) (eval_eq_zero_of_dvd_of_eval_eq_zero hgp hrg)
      (eval_eq_zero_of_dvd_of_eval_eq_zero hgq hrg)).elim
private lemma rootMult_C_mul {c : ℝ} (hc : c ≠ 0) (f : ℝ[X]) (x : ℝ) :
    (C c * f).rootMultiplicity x = f.rootMultiplicity x := by
  by_cases hf : f = 0; · simp [hf]
  rw [← count_roots, ← count_roots, roots_C_mul f hc]
private lemma splits_C_mul_iff {c : ℝ} (hc : c ≠ 0) (f : ℝ[X]) : (C c * f).Splits ↔ f.Splits :=
  ⟨fun h ↦ by
    have := h.C_mul c⁻¹; rwa [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul] at this,
   fun h ↦ h.C_mul c⟩
/-- Left nonzero scalar-multiple invariance of `StrictInterlacesOn`. -/
theorem strictInterlacesOn_C_mul_left {s : Set ℝ} {p q : ℝ[X]} {c : ℝ} (hc : c ≠ 0) :
    StrictInterlacesOn s (C c * p) q ↔ StrictInterlacesOn s p q := by
  simp only [strictInterlacesOn_iff, rootsInSet_C_mul s hc p,
    mul_ne_zero_iff_left (C_ne_zero.mpr hc), IsRoot.def, eval_mul, eval_C, mul_eq_zero, hc,
    false_or, rootMult_C_mul hc]
/-- Right nonzero scalar-multiple invariance of `StrictInterlacesOn`. -/
theorem strictInterlacesOn_C_mul_right {s : Set ℝ} {p q : ℝ[X]} {c : ℝ} (hc : c ≠ 0) :
    StrictInterlacesOn s p (C c * q) ↔ StrictInterlacesOn s p q := by
  simp only [strictInterlacesOn_iff, rootsInSet_C_mul s hc q,
    mul_ne_zero_iff_left (C_ne_zero.mpr hc), IsRoot.def, eval_mul, eval_C, mul_eq_zero, hc,
    false_or, rootMult_C_mul hc]
/-- Left nonzero scalar-multiple invariance of `StrictInterlaces`. -/
theorem strictInterlaces_C_mul_left {p q : ℝ[X]} {c : ℝ} (hc : c ≠ 0) :
    StrictInterlaces (C c * p) q ↔ StrictInterlaces p q := by
  simp only [strictInterlaces_iff, splits_C_mul_iff hc, strictInterlacesOn_C_mul_left hc]
/-- Right nonzero scalar-multiple invariance of `StrictInterlaces`. -/
theorem strictInterlaces_C_mul_right {p q : ℝ[X]} {c : ℝ} (hc : c ≠ 0) :
    StrictInterlaces p (C c * q) ↔ StrictInterlaces p q := by
  simp only [strictInterlaces_iff, splits_C_mul_iff hc, strictInterlacesOn_C_mul_right hc]
/-- Forward nonzero left scalar invariance for `StrictInterlaces`. -/
theorem StrictInterlaces.C_mul_left {p q : ℝ[X]} (h : StrictInterlaces p q) {c : ℝ}
    (hc : c ≠ 0) : StrictInterlaces (C c * p) q := (strictInterlaces_C_mul_left hc).mpr h
/-- Forward nonzero right scalar invariance for `StrictInterlaces`. -/
theorem StrictInterlaces.C_mul_right {p q : ℝ[X]} (h : StrictInterlaces p q) {c : ℝ}
    (hc : c ≠ 0) : StrictInterlaces p (C c * q) := (strictInterlaces_C_mul_right hc).mpr h

private lemma strictMono_fin_succ {k : ℕ} {f : Fin k → ℝ}
    (h : ∀ (i : ℕ) (hi : i + 1 < k), f ⟨i, Nat.lt_of_succ_lt hi⟩ < f ⟨i + 1, hi⟩) :
    StrictMono f := by
  intro a b hab; obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hab
  have hstep : ∀ m (hm : a.val + m + 1 < k), f a < f ⟨a.val + m + 1, hm⟩ := fun m ↦ by
    induction m with
    | zero => intro hm; simpa using h a.val hm
    | succ m ih => intro hm; exact (ih (by omega)).trans (h (a.val + m + 1) hm)
  have hfin : (⟨a.val + d + 1, by omega⟩ : Fin k) = b := Fin.ext (by dsimp; omega)
  rw [← hfin]; exact hstep d (by omega)
/-- Criterion for `StrictInterlacesOn s p q` from equal-length root enumerations `x, y : Fin k → ℝ`
(`1 ≤ k`) satisfying `x i < y i` and `y i < x (i + 1)`. -/
theorem strictInterlacesOn_of_root_enum_eq {s : Set ℝ} {p q : ℝ[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (hp_mul : ∀ r ∈ s, p.IsRoot r → p.rootMultiplicity r = 1)
    (hq_mul : ∀ r ∈ s, q.IsRoot r → q.rootMultiplicity r = 1) {k : ℕ} (hk : 1 ≤ k)
    {x y : Fin k → ℝ} (hx_mem : ∀ r, r ∈ s ∧ p.IsRoot r ↔ ∃ i, x i = r)
    (hy_mem : ∀ r, r ∈ s ∧ q.IsRoot r ↔ ∃ i, y i = r) (hxy : ∀ i : Fin k, x i < y i)
    (hyx : ∀ (i : ℕ) (hi : i + 1 < k), y ⟨i, Nat.lt_of_succ_lt hi⟩ < x ⟨i + 1, hi⟩) :
    StrictInterlacesOn s p q := by
  have hlp := rootsInSet_eq_ofFn_of_strictMono hp
    (strictMono_fin_succ fun i hi ↦ (hxy ⟨i, Nat.lt_of_succ_lt hi⟩).trans (hyx i hi)) hx_mem
  have hlq := rootsInSet_eq_ofFn_of_strictMono hq
    (strictMono_fin_succ fun i hi ↦ (hyx i hi).trans (hxy ⟨i + 1, hi⟩)) hy_mem
  refine ⟨hp, hq, hp_mul, hq_mul, by simp [hlp, hk], Or.inl ⟨by simp [hlp, hlq], ?_, ?_⟩⟩
  · intro i hi hi'; simp only [hlp, hlq, List.length_ofFn, List.getElem_ofFn] at hi hi' ⊢
    exact hxy ⟨i, hi⟩
  · intro i hi hi'; simp only [hlp, hlq, List.length_ofFn, List.getElem_ofFn] at hi hi' ⊢
    exact hyx i hi
/-- Criterion for `StrictInterlacesOn s p q` from root enumerations `x : Fin (m + 1) → ℝ` and
`y : Fin m → ℝ` satisfying `x i.castSucc < y i < x i.succ`. -/
theorem strictInterlacesOn_of_root_enum_pred {s : Set ℝ} {p q : ℝ[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (hp_mul : ∀ r ∈ s, p.IsRoot r → p.rootMultiplicity r = 1)
    (hq_mul : ∀ r ∈ s, q.IsRoot r → q.rootMultiplicity r = 1) {m : ℕ} {x : Fin (m + 1) → ℝ}
    {y : Fin m → ℝ} (hx_mem : ∀ r, r ∈ s ∧ p.IsRoot r ↔ ∃ i, x i = r)
    (hy_mem : ∀ r, r ∈ s ∧ q.IsRoot r ↔ ∃ i, y i = r)
    (hxy : ∀ i : Fin m, x i.castSucc < y i ∧ y i < x i.succ) : StrictInterlacesOn s p q := by
  have hlp := rootsInSet_eq_ofFn_of_strictMono hp (strictMono_fin_succ fun i hi ↦
    (hxy ⟨i, Nat.lt_of_succ_lt_succ hi⟩).1.trans (hxy ⟨i, Nat.lt_of_succ_lt_succ hi⟩).2) hx_mem
  have hlq := rootsInSet_eq_ofFn_of_strictMono hq (strictMono_fin_succ fun i hi ↦
    (hxy ⟨i, Nat.lt_of_succ_lt hi⟩).2.trans (hxy ⟨i + 1, hi⟩).1) hy_mem
  refine ⟨hp, hq, hp_mul, hq_mul, by simp [hlp], Or.inr ⟨by simp [hlp, hlq], fun i hi hi' ↦ ?_⟩⟩
  simp only [hlp, hlq, List.length_ofFn, List.getElem_ofFn] at hi hi' ⊢; exact hxy ⟨i, hi⟩
private lemma splits_of_strictMono_roots {p : ℝ[X]} {k : ℕ} (hp : p ≠ 0) (hdeg : p.natDegree = k)
    {x : Fin k → ℝ} (hx_mono : StrictMono x) (hx_root : ∀ i : Fin k, p.IsRoot (x i)) :
    p.Splits ∧ p.roots.Nodup ∧ p.roots.toFinset.card = k ∧
      (∀ r, p.IsRoot r ↔ ∃ i, x i = r) ∧ (∀ r, p.IsRoot r → p.rootMultiplicity r = 1) := by
  have hsub : Finset.univ.image x ⊆ p.roots.toFinset := fun r hr ↦ by
    rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
    exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (hx_root i))
  have himg : (Finset.univ.image x).card = k := by
    rw [Finset.card_image_of_injective _ hx_mono.injective, Finset.card_fin]
  have hle1 : k ≤ p.roots.toFinset.card := himg ▸ Finset.card_le_card hsub
  have hle2 : p.roots.toFinset.card ≤ p.roots.card := Multiset.toFinset_card_le _
  have hle3 : p.roots.card ≤ k := hdeg ▸ card_roots' p
  have hcr : p.roots.card = k := by omega
  have hcf : p.roots.toFinset.card = k := by omega
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hnd := Multiset.toFinset_card_eq_card_iff_nodup.mp (hcf.trans hcr.symm)
  refine ⟨splits_iff_card_roots.mpr (hcr.trans hdeg.symm), hnd, hcf, fun r ↦ ?_, fun r hr ↦ ?_⟩
  · rw [← mem_roots hp, ← Multiset.mem_toFinset, ← heq, Finset.mem_image]; simp
  · have hle : p.rootMultiplicity r ≤ 1 := by
      rw [← count_roots]; exact Multiset.nodup_iff_count_le_one.mp hnd r
    have := (rootMultiplicity_pos hp).mpr hr; omega
/-- Global `StrictInterlaces` criterion from equal-degree root enumerations `x, y : Fin k → ℝ`
(`1 ≤ k`). -/
theorem strictInterlaces_of_root_enum_eq {p q : ℝ[X]} {k : ℕ} (hp_deg : p.natDegree = k)
    (hq_deg : q.natDegree = k) (hk : 1 ≤ k) {x y : Fin k → ℝ}
    (hx_root : ∀ i : Fin k, p.IsRoot (x i)) (hy_root : ∀ i : Fin k, q.IsRoot (y i))
    (hxy : ∀ i : Fin k, x i < y i)
    (hyx : ∀ (i : ℕ) (hi : i + 1 < k), y ⟨i, Nat.lt_of_succ_lt hi⟩ < x ⟨i + 1, hi⟩) :
    StrictInterlaces p q := by
  have hp0 : p ≠ 0 := fun h ↦ by subst h; simp only [natDegree_zero] at hp_deg; omega
  have hq0 : q ≠ 0 := fun h ↦ by subst h; simp only [natDegree_zero] at hq_deg; omega
  obtain ⟨hpspl, _, _, hpmem, hpmul⟩ := splits_of_strictMono_roots hp0 hp_deg
    (strictMono_fin_succ fun i hi ↦ (hxy ⟨i, Nat.lt_of_succ_lt hi⟩).trans (hyx i hi)) hx_root
  obtain ⟨hqspl, _, _, hqmem, hqmul⟩ := splits_of_strictMono_roots hq0 hq_deg
    (strictMono_fin_succ fun i hi ↦ (hyx i hi).trans (hxy ⟨i + 1, hi⟩)) hy_root
  exact ⟨hpspl, hqspl, strictInterlacesOn_of_root_enum_eq hp0 hq0
    (fun r _ hr ↦ hpmul r hr) (fun r _ hr ↦ hqmul r hr) hk
    (fun r ↦ ⟨fun h ↦ (hpmem r).mp h.2, fun h ↦ ⟨Set.mem_univ r, (hpmem r).mpr h⟩⟩)
    (fun r ↦ ⟨fun h ↦ (hqmem r).mp h.2, fun h ↦ ⟨Set.mem_univ r, (hqmem r).mpr h⟩⟩) hxy hyx⟩
/-- Global `StrictInterlaces` criterion from root enumerations `x : Fin (m + 1) → ℝ` and
`y : Fin m → ℝ` when `p.natDegree = m + 1`, `q.natDegree = m`, and `q ≠ 0`. -/
theorem strictInterlaces_of_root_enum_pred {p q : ℝ[X]} {m : ℕ} (hp_deg : p.natDegree = m + 1)
    (hq_deg : q.natDegree = m) (hq_ne : q ≠ 0) {x : Fin (m + 1) → ℝ} {y : Fin m → ℝ}
    (hx_root : ∀ i : Fin (m + 1), p.IsRoot (x i)) (hy_root : ∀ i : Fin m, q.IsRoot (y i))
    (hxy : ∀ i : Fin m, x i.castSucc < y i ∧ y i < x i.succ) : StrictInterlaces p q := by
  have hp0 : p ≠ 0 := fun h ↦ by subst h; simp only [natDegree_zero] at hp_deg; omega
  obtain ⟨hpspl, _, _, hpmem, hpmul⟩ := splits_of_strictMono_roots hp0 hp_deg
    (strictMono_fin_succ fun i hi ↦
      (hxy ⟨i, Nat.lt_of_succ_lt_succ hi⟩).1.trans (hxy ⟨i, Nat.lt_of_succ_lt_succ hi⟩).2) hx_root
  obtain ⟨hqspl, _, _, hqmem, hqmul⟩ := splits_of_strictMono_roots hq_ne hq_deg
    (strictMono_fin_succ fun i hi ↦
      (hxy ⟨i, Nat.lt_of_succ_lt hi⟩).2.trans (hxy ⟨i + 1, hi⟩).1) hy_root
  exact ⟨hpspl, hqspl, strictInterlacesOn_of_root_enum_pred hp0 hq_ne
    (fun r _ hr ↦ hpmul r hr) (fun r _ hr ↦ hqmul r hr)
    (fun r ↦ ⟨fun h ↦ (hpmem r).mp h.2, fun h ↦ ⟨Set.mem_univ r, (hpmem r).mpr h⟩⟩)
    (fun r ↦ ⟨fun h ↦ (hqmem r).mp h.2, fun h ↦ ⟨Set.mem_univ r, (hqmem r).mpr h⟩⟩) hxy⟩
/-- Ordered-root inequalities from `StrictInterlaces p q` when `p.natDegree = q.natDegree = d`. -/
theorem StrictInterlaces.orderedRoot_lt_of_natDegree_eq {p q : ℝ[X]} (h : StrictInterlaces p q)
    {d : ℕ} (hp_deg : p.natDegree = d) (hq_deg : q.natDegree = d) :
    (∀ i : Fin d, orderedRoot p d i < orderedRoot q d i) ∧
    (∀ (i : ℕ) (hi : i + 1 < d),
      orderedRoot q d ⟨i, Nat.lt_of_succ_lt hi⟩ < orderedRoot p d ⟨i + 1, hi⟩) := by
  have hdp := card_roots_toFinset_eq hp_deg h.1 h.nodup_roots_left
  have hdq := card_roots_toFinset_eq hq_deg h.2.1 h.nodup_roots_right
  have hlp : (rootsInSet Set.univ p).length = d := by simp [hdp]
  have hlq : (rootsInSet Set.univ q).length = d := by simp [hdq]
  rcases h.2.2 with ⟨_, _, _, _, _, ⟨_, hlt1, hlt2⟩ | ⟨hlen, _⟩⟩
  · refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
    · rw [← getElem_rootsInSet_univ_eq_orderedRoot hdp i (by omega),
        ← getElem_rootsInSet_univ_eq_orderedRoot hdq i (by omega)]
      exact hlt1 i.val (by omega) (by omega)
    · rw [← getElem_rootsInSet_univ_eq_orderedRoot hdq ⟨i, Nat.lt_of_succ_lt hi⟩ (by omega),
        ← getElem_rootsInSet_univ_eq_orderedRoot hdp ⟨i + 1, hi⟩ (by omega)]
      exact hlt2 i (by omega) (by omega)
  · omega
/-- Ordered-root inequalities from `StrictInterlaces p q` when `p.natDegree = m + 1` and
`q.natDegree = m`. -/
theorem StrictInterlaces.orderedRoot_lt_of_natDegree_succ {p q : ℝ[X]} (h : StrictInterlaces p q)
    {m : ℕ} (hp_deg : p.natDegree = m + 1) (hq_deg : q.natDegree = m) (i : Fin m) :
    orderedRoot p (m + 1) i.castSucc < orderedRoot q m i ∧
      orderedRoot q m i < orderedRoot p (m + 1) i.succ := by
  have hdp := card_roots_toFinset_eq hp_deg h.1 h.nodup_roots_left
  have hdq := card_roots_toFinset_eq hq_deg h.2.1 h.nodup_roots_right
  have hlp : (rootsInSet Set.univ p).length = m + 1 := by simp [hdp]
  have hlq : (rootsInSet Set.univ q).length = m := by simp [hdq]
  rcases h.2.2 with ⟨_, _, _, _, _, ⟨hlen, _⟩ | ⟨_, hlt⟩⟩; · omega
  rw [← getElem_rootsInSet_univ_eq_orderedRoot hdp i.castSucc (by simp [hdp]),
    ← getElem_rootsInSet_univ_eq_orderedRoot hdq i (by simp [hdq]),
    ← getElem_rootsInSet_univ_eq_orderedRoot hdp i.succ (by simp [hdp])]
  exact hlt i.val (by simp [hdq]) (by simp [hdp])

end StrictInterlaces

section AffineAndGluing

private lemma comp_affine_inv {c d : ℝ} (hc : c ≠ 0) (p : ℝ[X]) :
    (p.comp (C c * X + C d)).comp (C c⁻¹ * (X - C d)) = p := by
  have hlin : (C c * X + C d).comp (C c⁻¹ * (X - C d)) = X := by
    simp only [add_comp, mul_comp, C_comp, X_comp]
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul, sub_add_cancel]
  rw [comp_assoc, hlin, comp_X]
private lemma comp_affine_ne_zero_iff {c : ℝ} (d : ℝ) (hc : c ≠ 0) (p : ℝ[X]) :
    p.comp (C c * X + C d) ≠ 0 ↔ p ≠ 0 := by
  refine ⟨fun h hp ↦ h (by simp [hp]), fun hp h0 ↦ hp ?_⟩
  have h1 := congrArg (fun q : ℝ[X] ↦ q.comp (C c⁻¹ * (X - C d))) h0
  rwa [comp_affine_inv hc p, zero_comp] at h1
private lemma rootMult_comp_affine {c d : ℝ} (hc : c ≠ 0) (p : ℝ[X]) (x : ℝ) :
    (p.comp (C c * X + C d)).rootMultiplicity x = p.rootMultiplicity (c * x + d) := by
  by_cases hp : p = 0; · simp [hp]
  have hp' := (comp_affine_ne_zero_iff d hc p).mpr hp; apply le_antisymm
  · rw [le_rootMultiplicity_iff hp]
    rcases pow_rootMultiplicity_dvd (p.comp (C c * X + C d)) x with ⟨r, hr⟩
    have h1 := congrArg (fun q : ℝ[X] ↦ q.comp (C c⁻¹ * (X - C d))) hr
    rw [comp_affine_inv hc p, mul_comp, pow_comp, sub_comp, X_comp, C_comp] at h1
    have hc1 : C c⁻¹ * C c = (1 : ℝ[X]) := by rw [← map_mul, inv_mul_cancel₀ hc, map_one]
    have hfac : C c⁻¹ * (X - C d) - C x = C c⁻¹ * (X - C (c * x + d)) := by
      rw [C_add, C_mul]; linear_combination C x * hc1
    rw [hfac, mul_pow] at h1
    exact ⟨C c⁻¹ ^ (p.comp (C c * X + C d)).rootMultiplicity x * r.comp (C c⁻¹ * (X - C d)),
      by linear_combination h1⟩
  · rw [le_rootMultiplicity_iff hp']
    rcases pow_rootMultiplicity_dvd p (c * x + d) with ⟨r, hr⟩
    have h1 := congrArg (fun q : ℝ[X] ↦ q.comp (C c * X + C d)) hr
    rw [mul_comp, pow_comp, sub_comp, X_comp, C_comp,
      show C c * X + C d - C (c * x + d) = C c * (X - C x) by rw [C_add, C_mul]; ring,
      mul_pow] at h1
    exact ⟨C c ^ p.rootMultiplicity (c * x + d) * r.comp (C c * X + C d), by linear_combination h1⟩
private lemma splits_comp_affine_iff {c d : ℝ} (hc : c ≠ 0) (p : ℝ[X]) :
    (p.comp (C c * X + C d)).Splits ↔ p.Splits := by
  have aux : ∀ (a b : ℝ), a ≠ 0 → ∀ q : ℝ[X], q.Splits → (q.comp (C a * X + C b)).Splits := by
    intro a b ha q hq; by_cases hq0 : q = 0; · subst hq0; simp [Splits.zero]
    rw [hq.eq_prod_roots, mul_comp, C_comp]; refine Splits.C_mul ?_ _
    have hmap : ∀ m : Multiset ℝ,
        ((m.map fun r ↦ X - C r).prod.comp (C a * X + C b)).Splits := fun m ↦ by
      induction m using Multiset.induction_on with
      | empty => simp
      | @cons r m ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, mul_comp]; refine Splits.mul ?_ ih
        have hlin : (X - C r).comp (C a * X + C b) = C a * (X + C ((b - r) / a)) := by
          simp only [sub_comp, X_comp, C_comp]; rw [mul_add, ← C_mul, mul_div_cancel₀ _ ha, C_sub]
          ring
        rw [hlin]; exact (Splits.X_add_C _).C_mul a
    exact hmap q.roots
  refine ⟨fun h ↦ ?_, aux c d hc p⟩
  have h' := aux c⁻¹ (-d / c) (inv_ne_zero hc) (p.comp (C c * X + C d)) h
  rwa [show C c⁻¹ * X + C (-d / c) = C c⁻¹ * (X - C d) by
    rw [mul_sub, ← C_mul, div_eq_inv_mul, mul_neg, C_neg]; ring, comp_affine_inv hc p] at h'
/-- Positive affine rescaling of `rootsInSet` for `0 < c`. -/
theorem rootsInSet_comp_C_mul_X_add_C (s : Set ℝ) (p : ℝ[X]) {c d : ℝ} (hc : 0 < c) :
    rootsInSet ((fun x ↦ c * x + d) ⁻¹' s) (p.comp (C c * X + C d)) =
      (rootsInSet s p).map fun y ↦ (y - d) / c := by
  by_cases hp : p = 0; · subst hp; classical simp [rootsInSet_def]
  have hp' := (comp_affine_ne_zero_iff d hc.ne' p).mpr hp
  have hmono : StrictMono (fun y : ℝ ↦ (y - d) / c) :=
    fun _ _ huv ↦ div_lt_div_of_pos_right (sub_lt_sub_right huv d) hc
  refine (sortedLT_rootsInSet _ _).eq_of_mem_iff
    (((pairwise_lt_rootsInSet s p).map _ fun _ _ huv ↦ hmono huv).sortedLT) fun x ↦ ?_
  rw [mem_rootsInSet_iff hp', List.mem_map]
  simp only [Set.mem_preimage, IsRoot.def, eval_comp, eval_add, eval_mul, eval_C, eval_X,
    mem_rootsInSet_iff hp]
  refine ⟨fun ⟨hxs, hr⟩ ↦ ⟨c * x + d, ⟨hxs, hr⟩, by field_simp [hc.ne']; ring⟩, ?_⟩
  rintro ⟨y, ⟨hys, hr⟩, rfl⟩
  rw [show c * ((y - d) / c) + d = y by field_simp [hc.ne']; ring]; exact ⟨hys, hr⟩
/-- Positive affine rescaling invariance for `StrictInterlacesOn`. -/
theorem strictInterlacesOn_comp_C_mul_X_add_C {s : Set ℝ} {p q : ℝ[X]} {c d : ℝ} (hc : 0 < c) :
    StrictInterlacesOn ((fun x ↦ c * x + d) ⁻¹' s)
        (p.comp (C c * X + C d)) (q.comp (C c * X + C d)) ↔ StrictInterlacesOn s p q := by
  have hmono : StrictMono (fun y : ℝ ↦ (y - d) / c) :=
    fun _ _ huv ↦ div_lt_div_of_pos_right (sub_lt_sub_right huv d) hc
  have hmul_iff : ∀ f : ℝ[X],
      (∀ x ∈ (fun x ↦ c * x + d) ⁻¹' s,
        (f.comp (C c * X + C d)).IsRoot x → (f.comp (C c * X + C d)).rootMultiplicity x = 1) ↔
      (∀ y ∈ s, f.IsRoot y → f.rootMultiplicity y = 1) := fun f ↦
    ⟨fun h y hys hyr ↦ by
      have hy : c * ((y - d) / c) + d = y := by field_simp [hc.ne']; ring
      have hxs : (y - d) / c ∈ (fun x ↦ c * x + d) ⁻¹' s := by
        change c * ((y - d) / c) + d ∈ s; rwa [hy]
      simpa [rootMult_comp_affine hc.ne' f, hy] using
        h ((y - d) / c) hxs (by simp [IsRoot.def, hy, hyr.eq_zero]),
     fun h x hxs hxr ↦ (rootMult_comp_affine hc.ne' f x).trans
      (h (c * x + d) hxs (by simpa [IsRoot.def] using hxr))⟩
  simp only [strictInterlacesOn_iff, comp_affine_ne_zero_iff d hc.ne', hmul_iff,
    rootsInSet_comp_C_mul_X_add_C s p hc, rootsInSet_comp_C_mul_X_add_C s q hc, List.length_map,
    List.getElem_map, hmono.lt_iff_lt]
/-- Global positive affine rescaling invariance for `StrictInterlaces`. -/
theorem strictInterlaces_comp_C_mul_X_add_C {p q : ℝ[X]} {c d : ℝ} (hc : 0 < c) :
    StrictInterlaces (p.comp (C c * X + C d)) (q.comp (C c * X + C d)) ↔
      StrictInterlaces p q := by
  rw [strictInterlaces_iff, strictInterlaces_iff, splits_comp_affine_iff hc.ne',
    splits_comp_affine_iff hc.ne']
  have hpre : (fun x : ℝ ↦ c * x + d) ⁻¹' (Set.univ : Set ℝ) = Set.univ := rfl
  conv_lhs => rw [← hpre, strictInterlacesOn_comp_C_mul_X_add_C hc]
/-- Reflection `X ↦ -X` reverses global strict zero interlacing between equal-degree polynomials. -/
theorem strictInterlaces_comp_neg_X_of_natDegree_eq {p q : ℝ[X]}
    (hdeg : p.natDegree = q.natDegree) :
    StrictInterlaces (p.comp (-X)) (q.comp (-X)) ↔ StrictInterlaces q p := by
  have hneg_deg : ∀ r : ℝ[X], (r.comp (-X)).natDegree = r.natDegree := fun r ↦ by
    rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one]
  have aux : ∀ {f g : ℝ[X]}, f.natDegree = g.natDegree → StrictInterlaces g f →
      StrictInterlaces (f.comp (-X)) (g.comp (-X)) := by
    intro f g hfg hgf; set k := f.natDegree
    obtain ⟨hlt1, hlt2⟩ := hgf.orderedRoot_lt_of_natDegree_eq hfg.symm rfl
    have hdf := card_roots_toFinset_eq rfl hgf.2.1 hgf.nodup_roots_right
    have hdg := card_roots_toFinset_eq hfg.symm hgf.1 hgf.nodup_roots_left
    refine strictInterlaces_of_root_enum_eq (hneg_deg f) ((hneg_deg g).trans hfg.symm)
      (by have := hgf.one_le_natDegree_left; omega)
      (x := fun i ↦ -orderedRoot f k i.rev) (y := fun i ↦ -orderedRoot g k i.rev)
      (fun i ↦ by
        rw [IsRoot.def, eval_comp, eval_neg, eval_X, neg_neg]; exact eval_orderedRoot hdf i.rev)
      (fun i ↦ by
        rw [IsRoot.def, eval_comp, eval_neg, eval_X, neg_neg]; exact eval_orderedRoot hdg i.rev)
      (fun i ↦ neg_lt_neg (hlt1 i.rev)) fun i hi ↦ neg_lt_neg ?_
    have hr1 : (⟨i + 1, hi⟩ : Fin k).rev = ⟨k - 2 - i, by omega⟩ := by ext; simp [Fin.rev]; omega
    have hr2 : (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin k).rev = ⟨k - 2 - i + 1, by omega⟩ := by
      ext; simp [Fin.rev]; omega
    rw [hr1, hr2]; exact hlt2 (k - 2 - i) (by omega)
  refine ⟨fun h ↦ ?_, aux hdeg⟩
  have h' := aux ((hneg_deg q).trans (hdeg.symm.trans (hneg_deg p).symm)) h
  simpa [comp_assoc] using h'

private lemma rootsInSet_X_sub_C_mul_cons {a : ℝ} {u : ℝ[X]} (hu : u ≠ 0)
    (ha : ∀ r ∈ u.roots, a < r) :
    rootsInSet Set.univ ((X - C a) * u) = a :: rootsInSet Set.univ u := by
  have hne := mul_ne_zero (X_sub_C_ne_zero a) hu
  have hpair : (a :: rootsInSet Set.univ u).Pairwise (· < ·) :=
    List.pairwise_cons.mpr ⟨fun r hr ↦ ha r (mem_rootsInSet_iff_mem_roots.mp hr).1,
      pairwise_lt_rootsInSet Set.univ u⟩
  refine (sortedLT_rootsInSet Set.univ _).eq_of_mem_iff hpair.sortedLT fun x ↦ ?_
  simp only [mem_rootsInSet_iff_mem_roots, Set.mem_univ, and_true, roots_mul hne, roots_X_sub_C,
    Multiset.mem_add, Multiset.mem_singleton, List.mem_cons]
private lemma rootsInSet_X_sub_C_mul_append {c : ℝ} {u : ℝ[X]} (hu : u ≠ 0)
    (hc : ∀ r ∈ u.roots, r < c) :
    rootsInSet Set.univ ((X - C c) * u) = rootsInSet Set.univ u ++ [c] := by
  have hne := mul_ne_zero (X_sub_C_ne_zero c) hu
  have hpair : (rootsInSet Set.univ u ++ [c]).Pairwise (· < ·) :=
    List.pairwise_append.mpr ⟨pairwise_lt_rootsInSet Set.univ u, List.pairwise_singleton _ _,
      fun r hr _ hy ↦ (List.mem_singleton.mp hy) ▸ hc r (mem_rootsInSet_iff_mem_roots.mp hr).1⟩
  refine (sortedLT_rootsInSet Set.univ _).eq_of_mem_iff hpair.sortedLT fun x ↦ ?_
  simp only [mem_rootsInSet_iff_mem_roots, Set.mem_univ, and_true, roots_mul hne, roots_X_sub_C,
    Multiset.mem_add, Multiset.mem_singleton, List.mem_append, List.mem_singleton, or_comm]
private lemma rootMult_X_sub_C_mul_iff {a : ℝ} {u : ℝ[X]} (hu : u ≠ 0) (ha : ¬ u.IsRoot a) :
    (∀ r ∈ (Set.univ : Set ℝ),
      ((X - C a) * u).IsRoot r → ((X - C a) * u).rootMultiplicity r = 1) ↔
      (∀ r ∈ (Set.univ : Set ℝ), u.IsRoot r → u.rootMultiplicity r = 1) := by
  have hne := mul_ne_zero (X_sub_C_ne_zero a) hu
  refine ⟨fun h r _ hru ↦ ?_, fun h r _ hr ↦ ?_⟩
  · have hrne : r ≠ a := fun heq ↦ ha (heq ▸ hru)
    have h1 := h r (Set.mem_univ r) (by simp [IsRoot.def, hru.eq_zero])
    rwa [rootMultiplicity_mul hne,
      rootMultiplicity_eq_zero (by simp [IsRoot.def, sub_eq_zero, hrne]), zero_add] at h1
  · rw [rootMultiplicity_mul hne]
    by_cases hra : r = a; · subst hra; simp [rootMultiplicity_X_sub_C, rootMultiplicity_eq_zero ha]
    have hnr : ¬ (X - C a).IsRoot r := by simp [IsRoot.def, sub_eq_zero, hra]
    have hru : u.IsRoot r := (mul_eq_zero.mp (by simpa [IsRoot.def] using hr)).resolve_left
      fun h1 ↦ hra (sub_eq_zero.mp h1)
    rw [rootMultiplicity_eq_zero hnr, zero_add, h r (Set.mem_univ r) hru]
/-- Prepending a root `a` strictly below all real roots of `u` and `v` when
`v.natDegree = u.natDegree + 1`: `((X - C a) * u) ≺ v ↔ v ≺ u`. -/
theorem strictInterlaces_X_sub_C_mul_left_iff {a : ℝ} {u v : ℝ[X]} (hu : u ≠ 0)
    (hdeg : v.natDegree = u.natDegree + 1) (ha_u : ∀ r ∈ u.roots, a < r)
    (ha_v : ∀ r ∈ v.roots, a < r) :
    StrictInterlaces ((X - C a) * u) v ↔ StrictInterlaces v u := by
  have hv : v ≠ 0 := fun h ↦ by subst h; simp only [natDegree_zero] at hdeg; omega
  have hne := mul_ne_zero (X_sub_C_ne_zero a) hu
  have hnu : ¬ u.IsRoot a := fun h ↦ lt_irrefl a (ha_u a ((mem_roots hu).mpr h))
  have hspl_iff : ((X - C a) * u).Splits ↔ u.Splits :=
    ⟨fun h ↦ h.of_dvd hne ⟨X - C a, mul_comm _ _⟩, (Splits.X_sub_C a).mul⟩
  have hcons := rootsInSet_X_sub_C_mul_cons hu ha_u
  have hmul_iff := rootMult_X_sub_C_mul_iff hu hnu
  refine ⟨fun ⟨hspl1, hv_spl, _, _, hmul1, hmul_v, _, hcases⟩ ↦ ?_,
    fun ⟨hv_spl, hu_spl, _, _, hmul_v, hmul_u, _, hcases⟩ ↦ ?_⟩
  · have hu_spl := hspl_iff.mp hspl1; have hmul_u := hmul_iff.mp hmul1
    have hlu := length_rootsInSet_univ_of_splits_of_nodup hu_spl (nodup_of_rootMult_univ hmul_u)
    have hlv := length_rootsInSet_univ_of_splits_of_nodup hv_spl (nodup_of_rootMult_univ hmul_v)
    rcases hcases with ⟨_, hlt1, hlt2⟩ | ⟨hlen, _⟩
    · refine ⟨hv_spl, hu_spl, hv, hu, hmul_v, hmul_u, by omega,
        Or.inr ⟨by omega, fun i hi hi' ↦ ?_⟩⟩
      simpa only [hcons, List.getElem_cons_succ] using
        And.intro (hlt2 i (by rw [hcons, List.length_cons]; omega) (by omega))
          (hlt1 (i + 1) (by rw [hcons, List.length_cons]; omega) hi')
    · rw [hcons, List.length_cons] at hlen; omega
  · have hlu := length_rootsInSet_univ_of_splits_of_nodup hu_spl (nodup_of_rootMult_univ hmul_u)
    have hlv := length_rootsInSet_univ_of_splits_of_nodup hv_spl (nodup_of_rootMult_univ hmul_v)
    rcases hcases with ⟨hlen, _⟩ | ⟨_, hlt⟩; · omega
    refine ⟨hspl_iff.mpr hu_spl, hv_spl, hne, hv, hmul_iff.mpr hmul_u, hmul_v,
      by rw [hcons, List.length_cons]; omega,
      Or.inl ⟨by rw [hcons, List.length_cons]; omega, fun i hi hi' ↦ ?_, fun i hi _ ↦ ?_⟩⟩
    · cases i with
      | zero =>
        simp only [hcons, List.getElem_cons_zero]
        exact ha_v _ (mem_rootsInSet_iff_mem_roots.mp (List.getElem_mem hi')).1
      | succ k =>
        simp only [hcons, List.getElem_cons_succ]
        exact (hlt k (by rw [hcons, List.length_cons] at hi; omega) hi').2
    · have hi_u : i < (rootsInSet Set.univ u).length := by rw [hcons, List.length_cons] at hi; omega
      simp only [hcons, List.getElem_cons_succ]; exact (hlt i hi_u (by omega)).1
/-- Appending a root `c` strictly above all real roots of `u` and `v` when
`v.natDegree = u.natDegree + 1`: `v ≺ ((X - C c) * u) ↔ v ≺ u`. -/
theorem strictInterlaces_X_sub_C_mul_right_iff {c : ℝ} {u v : ℝ[X]} (hu : u ≠ 0)
    (hdeg : v.natDegree = u.natDegree + 1) (hc_u : ∀ r ∈ u.roots, r < c)
    (hc_v : ∀ r ∈ v.roots, r < c) :
    StrictInterlaces v ((X - C c) * u) ↔ StrictInterlaces v u := by
  have hv : v ≠ 0 := fun h ↦ by subst h; simp only [natDegree_zero] at hdeg; omega
  have hne := mul_ne_zero (X_sub_C_ne_zero c) hu
  have hnu : ¬ u.IsRoot c := fun h ↦ lt_irrefl c (hc_u c ((mem_roots hu).mpr h))
  have hspl_iff : ((X - C c) * u).Splits ↔ u.Splits :=
    ⟨fun h ↦ h.of_dvd hne ⟨X - C c, mul_comm _ _⟩, (Splits.X_sub_C c).mul⟩
  have happ := rootsInSet_X_sub_C_mul_append hu hc_u
  have hmul_iff := rootMult_X_sub_C_mul_iff hu hnu
  refine ⟨fun ⟨hv_spl, hspl1, _, _, hmul_v, hmul1, hlen_v, hcases⟩ ↦ ?_,
    fun ⟨hv_spl, hu_spl, _, _, hmul_v, hmul_u, hlen_v, hcases⟩ ↦ ?_⟩
  · have hu_spl := hspl_iff.mp hspl1; have hmul_u := hmul_iff.mp hmul1
    have hlu := length_rootsInSet_univ_of_splits_of_nodup hu_spl (nodup_of_rootMult_univ hmul_u)
    have hlv := length_rootsInSet_univ_of_splits_of_nodup hv_spl (nodup_of_rootMult_univ hmul_v)
    rcases hcases with ⟨_, hlt1, hlt2⟩ | ⟨hlen, _⟩
    · refine ⟨hv_spl, hu_spl, hv, hu, hmul_v, hmul_u, hlen_v,
        Or.inr ⟨by omega, fun i hi hi' ↦ ?_⟩⟩
      simpa only [happ, List.getElem_append_left hi] using And.intro
        (hlt1 i (by omega) (by rw [happ, List.length_append, List.length_singleton]; omega))
        (hlt2 i hi' (by rw [happ, List.length_append, List.length_singleton]; omega))
    · rw [happ, List.length_append, List.length_singleton] at hlen; omega
  · have hlu := length_rootsInSet_univ_of_splits_of_nodup hu_spl (nodup_of_rootMult_univ hmul_u)
    have hlv := length_rootsInSet_univ_of_splits_of_nodup hv_spl (nodup_of_rootMult_univ hmul_v)
    rcases hcases with ⟨hlen, _⟩ | ⟨_, hlt⟩; · omega
    refine ⟨hv_spl, hspl_iff.mpr hu_spl, hv, hne, hmul_v, hmul_iff.mpr hmul_u, hlen_v,
      Or.inl ⟨by rw [happ, List.length_append, List.length_singleton]; omega,
        fun i hi _ ↦ ?_, fun i hi _ ↦ ?_⟩⟩
    · simp only [happ]
      rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt
        (by omega : i < u.natDegree + 1)) with hlt_i | rfl
      · rw [List.getElem_append_left (by omega)]; exact (hlt i (by omega) (by omega)).1
      · rw [List.getElem_append_right (by omega)]
        have hidx : u.natDegree + 1 - 1 - (rootsInSet Set.univ u).length = 0 := by omega
        simp only [hidx, List.getElem_cons_zero]
        exact hc_v _ (mem_rootsInSet_iff_mem_roots.mp (List.getElem_mem hi)).1
    · simp only [happ]; rw [List.getElem_append_left (by omega)]; exact (hlt i (by omega) hi).2

private lemma roots_union_of_length {s₁ s₂ : Set ℝ}
    (hlt : ∀ x ∈ s₁, ∀ y ∈ s₂, x < y) {f : ℝ[X]} (hf : f ≠ 0) {m₁ m₂ : ℕ}
    (hdeg : f.natDegree = m₁ + m₂) (h1 : (rootsInSet s₁ f).length = m₁)
    (h2 : (rootsInSet s₂ f).length = m₂) :
    (∀ r ∈ f.roots, r ∈ s₁ ∪ s₂) ∧ rootsInSet Set.univ f = rootsInSet s₁ f ++ rootsInSet s₂ f ∧
      (∀ r, f.IsRoot r → f.rootMultiplicity r = 1) := by
  classical
  have hunion := rootsInSet_union_of_lt hlt f
  have hcf : (f.roots.toFinset.filter (· ∈ s₁ ∪ s₂)).card = m₁ + m₂ := by
    rw [← Finset.length_sort (r := (· ≤ ·)), ← rootsInSet_def, hunion, List.length_append, h1, h2]
  have hle1 : m₁ + m₂ ≤ f.roots.toFinset.card := hcf ▸ Finset.card_filter_le _ _
  have hle2 : f.roots.toFinset.card ≤ f.roots.card := Multiset.toFinset_card_le _
  have hle3 : f.roots.card ≤ m₁ + m₂ := hdeg ▸ card_roots' f
  have hfeq := Finset.eq_of_subset_of_card_le
    (Finset.filter_subset (· ∈ s₁ ∪ s₂) f.roots.toFinset) (by omega)
  have hsub : ∀ r ∈ f.roots, r ∈ s₁ ∪ s₂ := fun r hr ↦
    (Finset.mem_filter.mp (hfeq ▸ Multiset.mem_toFinset.mpr hr)).2
  have hnd := Multiset.toFinset_card_eq_card_iff_nodup.mp
    (by omega : f.roots.toFinset.card = f.roots.card)
  refine ⟨hsub, (rootsInSet_eq_univ_of_subset hsub).symm.trans hunion, fun r hr ↦ ?_⟩
  have hle : f.rootMultiplicity r ≤ 1 := by
    rw [← count_roots]; exact Multiset.nodup_iff_count_le_one.mp hnd r
  have := (rootMultiplicity_pos hf).mpr hr; omega
/-- **Separated-interval linear-factor gluing (single barrier root)**: with `s₁ < {b} < s₂`,
`StrictInterlacesOn s₁ p q ∧ StrictInterlacesOn s₂ p q ↔ StrictInterlaces p ((X - C b) * q)`. -/
theorem strictInterlaces_X_sub_C_mul_iff_on_separated {s₁ s₂ : Set ℝ} {b : ℝ}
    (hs₁ : ∀ x ∈ s₁, x < b) (hs₂ : ∀ x ∈ s₂, b < x) {n : ℕ} (hn : 1 ≤ n) {p q : ℝ[X]}
    (hp_spl : p.Splits) (hq_spl : q.Splits) (hq_ne : q ≠ 0)
    (hp_deg : p.natDegree = 2 * n) (hq_deg : q.natDegree = 2 * n - 2)
    (hp_s₁ : (rootsInSet s₁ p).length = n) (hp_s₂ : (rootsInSet s₂ p).length = n)
    (hq_s₁ : (rootsInSet s₁ q).length = n - 1) (hq_s₂ : (rootsInSet s₂ q).length = n - 1) :
    (StrictInterlacesOn s₁ p q ∧ StrictInterlacesOn s₂ p q) ↔
      StrictInterlaces p ((X - C b) * q) := by
  have hp_ne : p ≠ 0 := fun h ↦ by subst h; simp only [natDegree_zero] at hp_deg; omega
  have hlt12 : ∀ x ∈ s₁, ∀ y ∈ s₂, x < y := fun x hx y hy ↦ (hs₁ x hx).trans (hs₂ y hy)
  obtain ⟨_, hp_univ, hp_mul⟩ := roots_union_of_length hlt12 hp_ne (by omega) hp_s₁ hp_s₂
  obtain ⟨hq_sub, _, hq_mul⟩ := roots_union_of_length hlt12 hq_ne (by omega) hq_s₁ hq_s₂
  have hbq : ¬ q.IsRoot b := fun hb ↦
    (hq_sub b ((mem_roots hq_ne).mpr hb)).elim (fun h1 ↦ lt_irrefl b (hs₁ b h1))
      fun h2 ↦ lt_irrefl b (hs₂ b h2)
  set Q := (X - C b) * q; have hQ_ne := mul_ne_zero (X_sub_C_ne_zero b) hq_ne
  have hQ_mul := (rootMult_X_sub_C_mul_iff hq_ne hbq).mpr fun r _ hr ↦ hq_mul r hr
  have hQ_univ : rootsInSet Set.univ Q = rootsInSet s₁ q ++ (b :: rootsInSet s₂ q) := by
    have hsort : (rootsInSet s₁ q ++ (b :: rootsInSet s₂ q)).Pairwise (· < ·) :=
      List.pairwise_append.mpr ⟨pairwise_lt_rootsInSet s₁ q,
        List.pairwise_cons.mpr ⟨fun y hy ↦ hs₂ y (mem_rootsInSet_iff_mem_roots.mp hy).2,
          pairwise_lt_rootsInSet s₂ q⟩, fun x hx y hy ↦
        (List.mem_cons.mp hy).elim (fun h ↦ h ▸ hs₁ x (mem_rootsInSet_iff_mem_roots.mp hx).2)
          fun hy2 ↦ hlt12 x (mem_rootsInSet_iff_mem_roots.mp hx).2 y
            (mem_rootsInSet_iff_mem_roots.mp hy2).2⟩
    refine (sortedLT_rootsInSet Set.univ Q).eq_of_mem_iff hsort.sortedLT fun x ↦ ?_
    simp only [mem_rootsInSet_iff_mem_roots, Set.mem_univ, and_true, Q, roots_mul hQ_ne,
      roots_X_sub_C, Multiset.mem_add, Multiset.mem_singleton, List.mem_append, List.mem_cons]
    exact ⟨fun h ↦ h.elim (fun hxb ↦ Or.inr (Or.inl hxb)) fun hxq ↦
        (hq_sub x hxq).elim (fun h1 ↦ Or.inl ⟨hxq, h1⟩) fun h2 ↦ Or.inr (Or.inr ⟨hxq, h2⟩),
      fun h ↦ h.elim (fun h1 ↦ Or.inr h1.1) fun h2 ↦ h2.elim Or.inl fun h3 ↦ Or.inr h3.1⟩
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨hp_spl, (Splits.X_sub_C b).mul hq_spl, hp_ne, hQ_ne,
      fun r _ hr ↦ hp_mul r hr, hQ_mul, by rw [hp_univ, List.length_append, hp_s₁, hp_s₂]; omega,
      Or.inr ⟨by rw [hp_univ, hQ_univ, List.length_append, List.length_append, List.length_cons,
        hp_s₁, hp_s₂, hq_s₁, hq_s₂]; omega, fun i hi _ ↦ ?_⟩⟩, fun h ↦ ?_⟩
  · rcases h1.2.2.2.2.2 with ⟨_, _⟩ | ⟨_, hlt_s₁⟩; · omega
    rcases h2.2.2.2.2.2 with ⟨_, _⟩ | ⟨_, hlt_s₂⟩; · omega
    have hi_len : i < 2 * n - 1 := by
      rw [hQ_univ, List.length_append, List.length_cons, hq_s₁, hq_s₂] at hi; omega
    simp only [hp_univ, hQ_univ]
    rcases lt_trichotomy i (n - 1) with hlt_i | rfl | hgt_i
    · rw [List.getElem_append_left (by rw [hp_s₁]; omega),
        List.getElem_append_left (by rw [hq_s₁]; omega),
        List.getElem_append_left (by rw [hp_s₁]; omega)]
      exact hlt_s₁ i (by rw [hq_s₁]; omega) (by rw [hp_s₁]; omega)
    · rw [List.getElem_append_left (by rw [hp_s₁]; omega),
        List.getElem_append_right (by rw [hq_s₁]),
        List.getElem_append_right (by rw [hp_s₁]; omega)]
      have hidx : n - 1 + 1 - (rootsInSet s₁ p).length = 0 := by rw [hp_s₁]; omega
      have hidx0 : n - 1 - (rootsInSet s₁ q).length = 0 := by rw [hq_s₁]; omega
      simp only [hidx0, List.getElem_cons_zero, hidx]
      exact ⟨hs₁ _ ((mem_rootsInSet_iff hp_ne).mp (List.getElem_mem _)).1,
        hs₂ _ ((mem_rootsInSet_iff hp_ne).mp (List.getElem_mem _)).1⟩
    · set j := i - n
      rw [List.getElem_append_right (by rw [hp_s₁]; omega),
        List.getElem_append_right (by rw [hq_s₁]; omega),
        List.getElem_append_right (by rw [hp_s₁]; omega)]
      have hidx1 : i - (rootsInSet s₁ p).length = j := by rw [hp_s₁]
      have hidx2 : i - (rootsInSet s₁ q).length = j + 1 := by rw [hq_s₁]; omega
      have hidx3 : i + 1 - (rootsInSet s₁ p).length = j + 1 := by rw [hp_s₁]; omega
      simp only [hidx1, hidx2, List.getElem_cons_succ, hidx3]
      exact hlt_s₂ j (by rw [hq_s₂]; omega) (by rw [hp_s₂]; omega)
  · rcases h.2.2 with ⟨_, _, _, _, _, ⟨hlen, _⟩ | ⟨_, hlt⟩⟩
    · rw [hp_univ, hQ_univ, List.length_append, List.length_append, List.length_cons,
        hp_s₁, hp_s₂, hq_s₁, hq_s₂] at hlen; omega
    · refine ⟨⟨hp_ne, hq_ne, fun r _ hr ↦ hp_mul r hr, fun r _ hr ↦ hq_mul r hr,
        by rw [hp_s₁]; exact hn, Or.inr ⟨by rw [hp_s₁, hq_s₁]; omega, fun i hi _ ↦ ?_⟩⟩,
        ⟨hp_ne, hq_ne, fun r _ hr ↦ hp_mul r hr, fun r _ hr ↦ hq_mul r hr,
        by rw [hp_s₂]; exact hn, Or.inr ⟨by rw [hp_s₂, hq_s₂]; omega, fun j hj _ ↦ ?_⟩⟩⟩
      · have hstep := hlt i (by
          rw [hQ_univ, List.length_append, List.length_cons, hq_s₁, hq_s₂]
          rw [hq_s₁] at hi; omega) (by
          rw [hp_univ, List.length_append, hp_s₁, hp_s₂]; rw [hq_s₁] at hi; omega)
        simpa only [hp_univ, hQ_univ,
          List.getElem_append_left (show i < (rootsInSet s₁ p).length by
            rw [hp_s₁]; rw [hq_s₁] at hi; omega),
          List.getElem_append_left hi,
          List.getElem_append_left (show i + 1 < (rootsInSet s₁ p).length by
            rw [hp_s₁]; rw [hq_s₁] at hi; omega)] using hstep
      · have hstep := hlt (n + j) (by
          rw [hQ_univ, List.length_append, List.length_cons, hq_s₁, hq_s₂]; omega) (by
          rw [hp_univ, List.length_append, hp_s₁, hp_s₂]; omega)
        simp only [hp_univ, hQ_univ] at hstep
        rw [List.getElem_append_right (by rw [hp_s₁]; omega),
          List.getElem_append_right (by rw [hq_s₁]; omega),
          List.getElem_append_right (by rw [hp_s₁]; omega)] at hstep
        have hidx1 : n + j - (rootsInSet s₁ p).length = j := by rw [hp_s₁]; omega
        have hidx2 : n + j - (rootsInSet s₁ q).length = j + 1 := by rw [hq_s₁]; omega
        have hidx3 : n + j + 1 - (rootsInSet s₁ p).length = j + 1 := by rw [hp_s₁]; omega
        simpa only [hidx1, hidx2, List.getElem_cons_succ, hidx3] using hstep
/-- Two-interval quadratic-factor characterization on `(a, 0)` and `(0, 1)`:
`StrictInterlacesOn (Set.Ioo a 0) p q ∧ StrictInterlacesOn (Set.Ioo 0 1) p q ↔
  StrictInterlaces (X * (X - C a) * q) p`. -/
theorem strictInterlaces_X_mul_X_sub_C_iff_Ioo {a : ℝ} (ha : a < 0) {n : ℕ} (hn : 1 ≤ n)
    {p q : ℝ[X]} (hp_spl : p.Splits) (hq_spl : q.Splits) (hq_ne : q ≠ 0)
    (hp_deg : p.natDegree = 2 * n) (hq_deg : q.natDegree = 2 * n - 2)
    (hp_s₁ : (rootsInSet (Set.Ioo a 0) p).length = n)
    (hp_s₂ : (rootsInSet (Set.Ioo 0 1) p).length = n)
    (hq_s₁ : (rootsInSet (Set.Ioo a 0) q).length = n - 1)
    (hq_s₂ : (rootsInSet (Set.Ioo 0 1) q).length = n - 1) :
    (StrictInterlacesOn (Set.Ioo a 0) p q ∧ StrictInterlacesOn (Set.Ioo 0 1) p q) ↔
      StrictInterlaces (X * (X - C a) * q) p := by
  have hp_ne : p ≠ 0 := fun h ↦ by subst h; simp only [natDegree_zero] at hp_deg; omega
  have hlt12 : ∀ x ∈ Set.Ioo a 0, ∀ y ∈ Set.Ioo (0 : ℝ) 1, x < y :=
    fun _ hx _ hy ↦ hx.2.trans hy.1
  obtain ⟨hp_sub, _, _⟩ := roots_union_of_length hlt12 hp_ne (by omega) hp_s₁ hp_s₂
  obtain ⟨hq_sub, _, _⟩ := roots_union_of_length hlt12 hq_ne (by omega) hq_s₁ hq_s₂
  have hQ_ne := mul_ne_zero (X_sub_C_ne_zero 0) hq_ne
  have hQ_deg : p.natDegree = ((X - C 0) * q).natDegree + 1 := by
    rw [natDegree_mul (X_sub_C_ne_zero 0) hq_ne, natDegree_X_sub_C, hp_deg, hq_deg]; omega
  rw [show X * (X - C a) * q = (X - C a) * ((X - C 0) * q) by simp [mul_comm, mul_assoc],
    strictInterlaces_X_sub_C_mul_left_iff hQ_ne hQ_deg,
    strictInterlaces_X_sub_C_mul_iff_on_separated (s₁ := Set.Ioo a 0) (s₂ := Set.Ioo 0 1)
      (fun _ hx ↦ hx.2) (fun _ hx ↦ hx.1) hn hp_spl hq_spl hq_ne hp_deg hq_deg
      hp_s₁ hp_s₂ hq_s₁ hq_s₂]
  · intro r hr; rw [roots_mul hQ_ne, roots_X_sub_C, Multiset.mem_add, Multiset.mem_singleton] at hr
    exact hr.elim (fun hr0 ↦ hr0 ▸ ha) fun hrq ↦
      (hq_sub r hrq).elim (fun h1 ↦ h1.1) fun h2 ↦ ha.trans h2.1
  · exact fun r hr ↦ (hp_sub r hr).elim (fun h1 ↦ h1.1) fun h2 ↦ ha.trans h2.1
/-- Dual two-interval quadratic-factor characterization on `(a, 0)` and `(0, 1)`:
`StrictInterlacesOn (Set.Ioo a 0) p q ∧ StrictInterlacesOn (Set.Ioo 0 1) p q ↔
  StrictInterlaces p (X * (X - 1) * q)`. -/
theorem strictInterlaces_X_mul_X_sub_one_iff_Ioo {a : ℝ} {n : ℕ} (hn : 1 ≤ n)
    {p q : ℝ[X]} (hp_spl : p.Splits) (hq_spl : q.Splits) (hq_ne : q ≠ 0)
    (hp_deg : p.natDegree = 2 * n) (hq_deg : q.natDegree = 2 * n - 2)
    (hp_s₁ : (rootsInSet (Set.Ioo a 0) p).length = n)
    (hp_s₂ : (rootsInSet (Set.Ioo 0 1) p).length = n)
    (hq_s₁ : (rootsInSet (Set.Ioo a 0) q).length = n - 1)
    (hq_s₂ : (rootsInSet (Set.Ioo 0 1) q).length = n - 1) :
    (StrictInterlacesOn (Set.Ioo a 0) p q ∧ StrictInterlacesOn (Set.Ioo 0 1) p q) ↔
      StrictInterlaces p (X * (X - 1) * q) := by
  have hp_ne : p ≠ 0 := fun h ↦ by subst h; simp only [natDegree_zero] at hp_deg; omega
  have hlt12 : ∀ x ∈ Set.Ioo a 0, ∀ y ∈ Set.Ioo (0 : ℝ) 1, x < y :=
    fun _ hx _ hy ↦ hx.2.trans hy.1
  obtain ⟨hp_sub, _, _⟩ := roots_union_of_length hlt12 hp_ne (by omega) hp_s₁ hp_s₂
  obtain ⟨hq_sub, _, _⟩ := roots_union_of_length hlt12 hq_ne (by omega) hq_s₁ hq_s₂
  have hQ_ne := mul_ne_zero (X_sub_C_ne_zero 0) hq_ne
  have hQ_deg : p.natDegree = ((X - C 0) * q).natDegree + 1 := by
    rw [natDegree_mul (X_sub_C_ne_zero 0) hq_ne, natDegree_X_sub_C, hp_deg, hq_deg]; omega
  rw [show X * (X - 1) * q = (X - C 1) * ((X - C 0) * q) by simp [mul_comm, mul_assoc],
    strictInterlaces_X_sub_C_mul_right_iff hQ_ne hQ_deg,
    strictInterlaces_X_sub_C_mul_iff_on_separated (s₁ := Set.Ioo a 0) (s₂ := Set.Ioo 0 1)
      (fun _ hx ↦ hx.2) (fun _ hx ↦ hx.1) hn hp_spl hq_spl hq_ne hp_deg hq_deg
      hp_s₁ hp_s₂ hq_s₁ hq_s₂]
  · intro r hr; rw [roots_mul hQ_ne, roots_X_sub_C, Multiset.mem_add, Multiset.mem_singleton] at hr
    exact hr.elim (fun hr0 ↦ hr0 ▸ zero_lt_one) fun hrq ↦
      (hq_sub r hrq).elim (fun h1 ↦ h1.2.trans zero_lt_one) fun h2 ↦ h2.2
  · exact fun r hr ↦ (hp_sub r hr).elim (fun h1 ↦ h1.2.trans zero_lt_one) fun h2 ↦ h2.2

end AffineAndGluing

section SignAlternationAndLinearComb

private lemma card_fin_filter_ge (d k : ℕ) :
    (Finset.univ.filter fun i : Fin d ↦ k ≤ i.val).card = d - k := by
  rw [← Finset.card_image_of_injective _ Fin.val_injective]
  have himg : (Finset.univ.filter fun i : Fin d ↦ k ≤ i.val).image Fin.val = Finset.Ico k d := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    exact ⟨fun ⟨i, hki, hi⟩ ↦ ⟨hi ▸ hki, hi ▸ i.isLt⟩, fun ⟨hkm, hmd⟩ ↦ ⟨⟨m, hmd⟩, hkm, rfl⟩⟩
  rw [himg, Nat.card_Ico]
private lemma sign_prod_sub_pos {d k : ℕ} {r : Fin d → ℝ} {x : ℝ}
    (hgt : ∀ i : Fin d, i.val < k → r i < x) (hlt : ∀ i : Fin d, k ≤ i.val → x < r i) :
    0 < (-1 : ℝ) ^ (d - k) * ∏ i : Fin d, (x - r i) := by
  rw [show (-1 : ℝ) ^ (d - k) = ∏ i : Fin d, if k ≤ i.val then (-1 : ℝ) else 1 by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, card_fin_filter_ge d k],
    ← Finset.prod_mul_distrib]
  refine Finset.prod_pos fun i _ ↦ ?_
  split_ifs with hi; · linarith [hlt i hi]
  · linarith [hgt i (Nat.lt_of_not_ge hi)]
/-- At the `j`-th ascending simple root of a positive-leading splitting polynomial `p` of natural
degree `d`, `(-1) ^ (d - 1 - j) * p'(orderedRoot p d j) > 0`. -/
theorem eval_derivative_orderedRoot_sign_pos {p : ℝ[X]} {d : ℕ} (hdeg : p.natDegree = d)
    (hlc : 0 < p.leadingCoeff) (hspl : p.Splits) (hnd : p.roots.Nodup) (j : Fin d) :
    0 < (-1 : ℝ) ^ (d - 1 - j.val) * p.derivative.eval (orderedRoot p d j) := by
  have hmono := strictMono_orderedRoot (card_roots_toFinset_eq hdeg hspl hnd)
  have hfac : p = (X - C (orderedRoot p d j)) *
      (C p.leadingCoeff * ∏ i ∈ Finset.univ.erase j, (X - C (orderedRoot p d i))) := by
    conv_lhs => rw [eq_leadingCoeff_mul_prod_orderedRoot hdeg hspl hnd,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    ring
  have hder : p.derivative.eval (orderedRoot p d j) =
      p.leadingCoeff * ∏ i ∈ Finset.univ.erase j, (orderedRoot p d j - orderedRoot p d i) := by
    have hd1 := congrArg derivative hfac
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul] at hd1
    simp [hd1, eval_prod]
  have hcard : ((Finset.univ.erase j).filter fun i : Fin d ↦ j.val + 1 ≤ i.val).card =
      d - 1 - j.val := by
    have hfeq : ((Finset.univ.erase j).filter fun i : Fin d ↦ j.val + 1 ≤ i.val) =
        Finset.univ.filter fun i : Fin d ↦ j.val + 1 ≤ i.val := by
      ext i; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun hij ↦ by subst hij; omega, h⟩⟩
    rw [hfeq, card_fin_filter_ge d (j.val + 1)]; omega
  rw [hder, mul_left_comm, show (-1 : ℝ) ^ (d - 1 - j.val) =
      ∏ i ∈ Finset.univ.erase j, if j.val + 1 ≤ i.val then (-1 : ℝ) else 1 by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hcard],
    ← Finset.prod_mul_distrib]
  refine mul_pos hlc (Finset.prod_pos fun i hi ↦ ?_)
  have hij : i ≠ j := (Finset.mem_erase.mp hi).1
  split_ifs with hlt
  · linarith [hmono (Fin.lt_def.mpr hlt)]
  · linarith [hmono (Fin.lt_def.mpr (show i.val < j.val by have := Fin.val_ne_of_ne hij; omega))]
/-- Every ordered simple root of a splitting polynomial `p` of natural degree `d` satisfies
`p.derivative.eval (orderedRoot p d j) ≠ 0`. -/
theorem derivative_eval_orderedRoot_ne_zero {p : ℝ[X]} {d : ℕ} (hdeg : p.natDegree = d)
    (hspl : p.Splits) (hnd : p.roots.Nodup) (j : Fin d) :
    p.derivative.eval (orderedRoot p d j) ≠ 0 := by
  have hp : p ≠ 0 := fun h0 ↦ by
    subst h0; simp only [natDegree_zero] at hdeg; exact Fin.elim0 (hdeg ▸ j)
  rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.mpr hp) with hneg | hpos
  · have hord : orderedRoot (-p) d j = orderedRoot p d j := by
      rw [show (-p : ℝ[X]) = C (-1) * p by simp, orderedRoot_C_mul (by norm_num)]
    have hsign := eval_derivative_orderedRoot_sign_pos (by rwa [natDegree_neg])
      (by rw [leadingCoeff_neg]; linarith) (by simpa using hspl.C_mul (-1)) (by rwa [roots_neg]) j
    rw [hord, derivative_neg, eval_neg, mul_neg] at hsign
    exact fun hz ↦ lt_irrefl (0 : ℝ) (by rw [hz, mul_zero, neg_zero] at hsign; exact hsign)
  · have hsign := eval_derivative_orderedRoot_sign_pos hdeg hpos hspl hnd j
    exact fun hz ↦ lt_irrefl (0 : ℝ) (by rw [hz, mul_zero] at hsign; exact hsign)
/-- Sign alternation of `p` at the ascending roots of `q` when `StrictInterlaces p q` and
`0 < p.leadingCoeff`. -/
theorem StrictInterlaces.eval_left_orderedRoot_sign_pos {p q : ℝ[X]} (h : StrictInterlaces p q)
    (hlc : 0 < p.leadingCoeff) {d m : ℕ} (hp_deg : p.natDegree = d) (hq_deg : q.natDegree = m)
    (j : Fin m) : 0 < (-1 : ℝ) ^ (d - 1 - j.val) * p.eval (orderedRoot q m j) := by
  have hp_mono := strictMono_orderedRoot (card_roots_toFinset_eq hp_deg h.1 h.nodup_roots_left)
  have hev : p.eval (orderedRoot q m j) =
      p.leadingCoeff * ∏ i : Fin d, (orderedRoot q m j - orderedRoot p d i) := by
    conv_lhs => rw [eq_leadingCoeff_mul_prod_orderedRoot hp_deg h.1 h.nodup_roots_left]
    simp [eval_prod]
  have hprod := sign_prod_sub_pos (d := d) (k := j.val + 1)
    (r := orderedRoot p d) (x := orderedRoot q m j)
    (fun i hi ↦ by
      rcases h.natDegree_eq_or_succ with hmd | hdm
      · obtain rfl : d = m := by omega
        exact (hp_mono.monotone (Fin.le_def.mpr (by omega))).trans_lt
          ((h.orderedRoot_lt_of_natDegree_eq hp_deg hq_deg).1 j)
      · obtain rfl : d = m + 1 := by omega
        exact (hp_mono.monotone (Fin.le_def.mpr (by rw [Fin.val_castSucc]; omega))).trans_lt
          (h.orderedRoot_lt_of_natDegree_succ hp_deg hq_deg j).1)
    (fun i hi ↦ by
      rcases h.natDegree_eq_or_succ with hmd | hdm
      · obtain rfl : d = m := by omega
        exact ((h.orderedRoot_lt_of_natDegree_eq hp_deg hq_deg).2 j.val (by omega)).trans_le
          (hp_mono.monotone (Fin.le_def.mpr hi))
      · obtain rfl : d = m + 1 := by omega
        exact (h.orderedRoot_lt_of_natDegree_succ hp_deg hq_deg j).2.trans_le
          (hp_mono.monotone (Fin.le_def.mpr hi)))
  rw [show d - (j.val + 1) = d - 1 - j.val by omega] at hprod
  rw [hev, mul_left_comm]; exact mul_pos hlc hprod
/-- Sign alternation of `q` at the ascending roots of `p` when `StrictInterlaces p q` and
`0 < q.leadingCoeff`. -/
theorem StrictInterlaces.eval_right_orderedRoot_sign_pos {p q : ℝ[X]} (h : StrictInterlaces p q)
    (hlc : 0 < q.leadingCoeff) {d m : ℕ} (hp_deg : p.natDegree = d) (hq_deg : q.natDegree = m)
    (j : Fin d) : 0 < (-1 : ℝ) ^ (m - j.val) * q.eval (orderedRoot p d j) := by
  have hp_mono := strictMono_orderedRoot (card_roots_toFinset_eq hp_deg h.1 h.nodup_roots_left)
  have hq_mono := strictMono_orderedRoot (card_roots_toFinset_eq hq_deg h.2.1 h.nodup_roots_right)
  have hev : q.eval (orderedRoot p d j) =
      q.leadingCoeff * ∏ i : Fin m, (orderedRoot p d j - orderedRoot q m i) := by
    conv_lhs => rw [eq_leadingCoeff_mul_prod_orderedRoot hq_deg h.2.1 h.nodup_roots_right]
    simp [eval_prod]
  have hprod := sign_prod_sub_pos (d := m) (k := j.val)
    (r := orderedRoot q m) (x := orderedRoot p d j)
    (fun i hi ↦ by
      rcases h.natDegree_eq_or_succ with hmd | hdm
      · obtain rfl : m = d := by omega
        exact ((h.orderedRoot_lt_of_natDegree_eq hp_deg hq_deg).2 i.val (by omega)).trans_le
          (hp_mono.monotone (Fin.le_def.mpr hi))
      · obtain rfl : d = m + 1 := by omega
        exact (h.orderedRoot_lt_of_natDegree_succ hp_deg hq_deg i).2.trans_le
          (hp_mono.monotone (Fin.le_def.mpr hi)))
    (fun i hi ↦ by
      rcases h.natDegree_eq_or_succ with hmd | hdm
      · obtain rfl : m = d := by omega
        exact ((h.orderedRoot_lt_of_natDegree_eq hp_deg hq_deg).1 j).trans_le
          (hq_mono.monotone (Fin.le_def.mpr hi))
      · obtain rfl : d = m + 1 := by omega
        exact (hp_mono.monotone (Fin.le_def.mpr (by rw [Fin.val_castSucc]; exact hi))).trans_lt
          (h.orderedRoot_lt_of_natDegree_succ hp_deg hq_deg i).1)
  rw [hev, mul_left_comm]; exact mul_pos hlc hprod
private lemma exists_root_in_Ioo_of_mul_neg {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hab : a < b) (hsign : f a * f b < 0) : ∃ c ∈ Set.Ioo a b, f c = 0 := by
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul hsign.ne) with ha | ha
  · exact intermediate_value_Ioo hab.le hf.continuousOn ⟨ha, pos_of_mul_neg_right hsign ha.le⟩
  · exact intermediate_value_Ioo' hab.le hf.continuousOn ⟨neg_of_mul_neg_right hsign ha.le, ha⟩
/-- **Positive linear-combination preservation**: for equal-degree positive-leading polynomials
with `StrictInterlaces p q` and `0 < a, b`, `p ≺ C a * p + C b * q ≺ q`. -/
theorem strictInterlaces_linearCombination_pos {p q : ℝ[X]} (h : StrictInterlaces p q)
    (hp_lc : 0 < p.leadingCoeff) (hq_lc : 0 < q.leadingCoeff)
    (hdeg : p.natDegree = q.natDegree) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictInterlaces p (C a * p + C b * q) ∧ StrictInterlaces (C a * p + C b * q) q := by
  set d := p.natDegree with hd_def; have hd_pos : 1 ≤ d := h.one_le_natDegree_left
  set g := C a * p + C b * q
  have hg_deg : g.natDegree = d := le_antisymm
    ((natDegree_add_le _ _).trans
      (max_le (natDegree_C_mul_le a p) ((natDegree_C_mul_le b q).trans hdeg.symm.le)))
    (le_natDegree_of_ne_zero fun h0 ↦ by
      simp only [g, coeff_add, coeff_C_mul] at h0
      have hp_c : p.coeff d = p.leadingCoeff := rfl
      have hq_c : q.coeff d = q.leadingCoeff := by rw [hdeg]; rfl
      rw [hp_c, hq_c] at h0; linarith [mul_pos ha hp_lc, mul_pos hb hq_lc])
  have hdp := card_roots_toFinset_eq hd_def.symm h.1 h.nodup_roots_left
  have hdq := card_roots_toFinset_eq hdeg.symm h.2.1 h.nodup_roots_right
  obtain ⟨hlt1, hlt2⟩ := h.orderedRoot_lt_of_natDegree_eq hd_def.symm hdeg.symm
  have hex_z : ∀ j : Fin d,
      ∃ z ∈ Set.Ioo (orderedRoot p d j) (orderedRoot q d j), g.IsRoot z := fun j ↦ by
    have hs1 := mul_pos hb (h.eval_right_orderedRoot_sign_pos hq_lc hd_def.symm hdeg.symm j)
    have hs2 := mul_pos ha (h.eval_left_orderedRoot_sign_pos hp_lc hd_def.symm hdeg.symm j)
    have hg_x : g.eval (orderedRoot p d j) = b * q.eval (orderedRoot p d j) := by
      simp [g, eval_orderedRoot hdp j]
    have hg_y : g.eval (orderedRoot q d j) = a * p.eval (orderedRoot q d j) := by
      simp [g, eval_orderedRoot hdq j]
    have hpow : (-1 : ℝ) ^ (d - j.val) * (-1 : ℝ) ^ (d - 1 - j.val) = -1 := by
      rw [← pow_add, show d - j.val + (d - 1 - j.val) = 2 * (d - 1 - j.val) + 1 by omega,
        pow_succ, pow_mul]; norm_num
    have hmul := mul_pos hs1 hs2
    have hrew : (b * ((-1 : ℝ) ^ (d - j.val) * q.eval (orderedRoot p d j))) *
        (a * ((-1 : ℝ) ^ (d - 1 - j.val) * p.eval (orderedRoot q d j))) =
        ((-1 : ℝ) ^ (d - j.val) * (-1 : ℝ) ^ (d - 1 - j.val)) *
          (g.eval (orderedRoot p d j) * g.eval (orderedRoot q d j)) := by rw [hg_x, hg_y]; ring
    rw [hrew, hpow] at hmul
    exact exists_root_in_Ioo_of_mul_neg g.continuous (hlt1 j) (by linarith)
  choose z hz_Ioo hz_root using hex_z
  exact ⟨strictInterlaces_of_root_enum_eq hd_def.symm hg_deg hd_pos (isRoot_orderedRoot hdp)
      hz_root (fun j ↦ (hz_Ioo j).1)
      (fun i hi ↦ (hz_Ioo ⟨i, Nat.lt_of_succ_lt hi⟩).2.trans (hlt2 i hi)),
    strictInterlaces_of_root_enum_eq hg_deg hdeg.symm hd_pos hz_root (isRoot_orderedRoot hdq)
      (fun j ↦ (hz_Ioo j).2)
      (fun i hi ↦ (hlt2 i hi).trans (hz_Ioo ⟨i + 1, hi⟩).1)⟩
/-- Left half of positive linear-combination preservation: `p ≺ C a * p + C b * q`. -/
theorem StrictInterlaces.strictInterlaces_left_add_smul {p q : ℝ[X]} (h : StrictInterlaces p q)
    (hp_lc : 0 < p.leadingCoeff) (hq_lc : 0 < q.leadingCoeff) (hdeg : p.natDegree = q.natDegree)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : StrictInterlaces p (C a * p + C b * q) :=
  (strictInterlaces_linearCombination_pos h hp_lc hq_lc hdeg ha hb).1
/-- Right half of positive linear-combination preservation: `C a * p + C b * q ≺ q`. -/
theorem StrictInterlaces.strictInterlaces_right_add_smul {p q : ℝ[X]} (h : StrictInterlaces p q)
    (hp_lc : 0 < p.leadingCoeff) (hq_lc : 0 < q.leadingCoeff) (hdeg : p.natDegree = q.natDegree)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : StrictInterlaces (C a * p + C b * q) q :=
  (strictInterlaces_linearCombination_pos h hp_lc hq_lc hdeg ha hb).2

end SignAlternationAndLinearComb

section RootLimitAndDeriv

private lemma exists_sign_change_at_simple_root {Q : ℝ[X]} {r : ℝ}
    (hr : Q.eval r = 0) (hd : Q.derivative.eval r ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η ∈ Set.Ioo 0 δ, Q.eval (r - η) * Q.eval (r + η) < 0 := by
  set s := Q.derivative.eval r
  have hslope : Tendsto (fun h : ℝ ↦ h⁻¹ • (Q.eval (r + h) - Q.eval r)) (𝓝[≠] 0) (𝓝 s) :=
    hasDerivAt_iff_tendsto_slope_zero.mp (Q.hasDerivAt r)
  have hpos_lim : Tendsto (fun h : ℝ ↦ Q.eval (r + h) / h) (𝓝[>] 0) (𝓝 s) :=
    (hslope.mono_left (nhdsGT_le_nhdsNE 0)).congr fun h ↦ by simp [hr, smul_eq_mul, div_eq_inv_mul]
  have hneg_map : Tendsto (fun h : ℝ ↦ -h) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with h hh; exact neg_ne_zero.mpr hh.ne'
  have hneg_lim : Tendsto (fun h : ℝ ↦ Q.eval (r - h) / (-h)) (𝓝[>] 0) (𝓝 s) :=
    (hslope.comp hneg_map).congr fun h ↦ by simp [hr, smul_eq_mul, sub_eq_add_neg, div_eq_inv_mul]
  obtain ⟨η, hη_Ioo, hη_pos⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT hδ)
    ((hneg_lim.mul hpos_lim).eventually (lt_mem_nhds (mul_self_pos.mpr hd)))).exists
  refine ⟨η, hη_Ioo, ?_⟩
  have hrew : (Q.eval (r - η) / (-η)) * (Q.eval (r + η) / η) =
      -(Q.eval (r - η) * Q.eval (r + η)) / η ^ 2 := by field_simp [hη_Ioo.1.ne']
  rw [hrew, div_pos_iff_of_pos_right (sq_pos_of_pos hη_Ioo.1)] at hη_pos; linarith
private lemma tendsto_eval_of_tendsto_coeff {ι : Type*} {l : Filter ι} {P : ι → ℝ[X]} {Q : ℝ[X]}
    {d : ℕ} (hQ_deg : Q.natDegree ≤ d) (hP_deg : ∀ᶠ t in l, (P t).natDegree ≤ d)
    (hP_lim : ∀ k ≤ d, Tendsto (fun t ↦ (P t).coeff k) l (𝓝 (Q.coeff k))) (x : ℝ) :
    Tendsto (fun t ↦ (P t).eval x) l (𝓝 (Q.eval x)) := by
  have hsum : Tendsto (fun t ↦ ∑ k ∈ Finset.range (d + 1), (P t).coeff k * x ^ k) l
      (𝓝 (∑ k ∈ Finset.range (d + 1), Q.coeff k * x ^ k)) :=
    tendsto_finsetSum _ fun k hk ↦
      (hP_lim k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).mul_const (x ^ k)
  rw [← Q.eval_eq_sum_range' (Nat.lt_succ_of_le hQ_deg) x] at hsum
  refine hsum.congr' ?_; filter_upwards [hP_deg] with t ht
  exact ((P t).eval_eq_sum_range' (Nat.lt_succ_of_le ht) x).symm
private lemma eventually_close_orderedRoot_aux {ι : Type*} {l : Filter ι} {P : ι → ℝ[X]}
    {Q : ℝ[X]} {d : ℕ} (hd_pos : 0 < d) (hQ_deg : Q.natDegree = d) (hQ_spl : Q.Splits)
    (hQ_nd : Q.roots.Nodup) (hP_deg : ∀ᶠ t in l, (P t).natDegree ≤ d)
    (hP_lim : ∀ k ≤ d, Tendsto (fun t ↦ (P t).coeff k) l (𝓝 (Q.coeff k)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in l, (P t).natDegree = d ∧ (P t).Splits ∧ (P t).roots.Nodup ∧
      (P t).roots.toFinset.card = d ∧
      ∀ j : Fin d, |orderedRoot (P t) d j - orderedRoot Q d j| < ε := by
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by subst h0; simp only [natDegree_zero] at hQ_deg; omega
  have hQd_ne : Q.coeff d ≠ 0 := by rw [← hQ_deg]; exact leadingCoeff_ne_zero.mpr hQ_ne
  have hev_deg : ∀ᶠ t in l, (P t).natDegree = d ∧ P t ≠ 0 := by
    filter_upwards [hP_deg, (hP_lim d le_rfl).eventually_ne hQd_ne] with t hle hne
    exact ⟨le_antisymm hle (le_natDegree_of_ne_zero hne), fun h0 ↦ hne (by simp [h0])⟩
  have hdQ := card_roots_toFinset_eq hQ_deg hQ_spl hQ_nd; let r : Fin d → ℝ := orderedRoot Q d
  let gaps : Finset ℝ :=
    insert ε ((Finset.univ.filter fun p : Fin d × Fin d ↦ p.1 < p.2).image
      fun p ↦ (r p.2 - r p.1) / 3)
  let δ₀ : ℝ := gaps.min' (Finset.insert_nonempty _ _)
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_min'_iff gaps _).mpr fun y hy ↦ by
    rcases Finset.mem_insert.mp hy with rfl | hy'; · exact hε
    rcases Finset.mem_image.mp hy' with ⟨p, hp, rfl⟩
    linarith [strictMono_orderedRoot hdQ (Finset.mem_filter.mp hp).2]
  have hδ₀_le_ε : δ₀ ≤ ε := Finset.min'_le gaps ε (Finset.mem_insert_self _ _)
  have hδ₀_le_gap : ∀ i j : Fin d, i < j → δ₀ ≤ (r j - r i) / 3 := fun i j hij ↦
    Finset.min'_le gaps _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩))
  choose η hη_Ioo hη_sign using fun i : Fin d ↦
    exists_sign_change_at_simple_root (eval_orderedRoot hdQ i)
      (derivative_eval_orderedRoot_ne_zero hQ_deg hQ_spl hQ_nd i) hδ₀_pos
  have hev_sign : ∀ᶠ t in l, ∀ i : Fin d,
      (P t).eval (r i - η i) * (P t).eval (r i + η i) < 0 :=
    eventually_all.mpr fun i ↦
      ((tendsto_eval_of_tendsto_coeff hQ_deg.le hP_deg hP_lim (r i - η i)).mul
        (tendsto_eval_of_tendsto_coeff hQ_deg.le hP_deg hP_lim (r i + η i))).eventually
        (gt_mem_nhds (hη_sign i))
  filter_upwards [hev_deg, hev_sign] with t ⟨ht_deg, ht_ne⟩ ht_sign
  choose y hy_Ioo hy_root using fun i : Fin d ↦
    exists_root_in_Ioo_of_mul_neg (P t).continuous (by linarith [(hη_Ioo i).1]) (ht_sign i)
  have hy_mono : StrictMono y := fun i j hij ↦ by
    linarith [hδ₀_le_gap i j hij, (hy_Ioo i).2, (hy_Ioo j).1, (hη_Ioo i).2, (hη_Ioo j).2]
  obtain ⟨ht_spl, ht_nd, ht_card, _, _⟩ := splits_of_strictMono_roots ht_ne ht_deg hy_mono hy_root
  have huniq := Finset.orderEmbOfFin_unique ht_card
    (fun i ↦ Multiset.mem_toFinset.mpr ((mem_roots ht_ne).mpr (hy_root i))) hy_mono
  refine ⟨ht_deg, ht_spl, ht_nd, ht_card, fun j ↦ ?_⟩
  rw [orderedRoot_eq_orderEmbOfFin ht_card j, ← congrFun huniq j, abs_lt]
  exact ⟨by linarith [(hy_Ioo j).1, (hη_Ioo j).2, hδ₀_le_ε],
    by linarith [(hy_Ioo j).2, (hη_Ioo j).2, hδ₀_le_ε]⟩
/-- **Ordered simple real root filter-limit theorem**: eventual exact degree, splitting, simplicity,
and convergence of `orderedRoot (P t) d j → orderedRoot Q d j` along `l`. -/
theorem eventually_and_tendsto_orderedRoot {ι : Type*} {l : Filter ι} {P : ι → ℝ[X]} {Q : ℝ[X]}
    {d : ℕ} (hQ_deg : Q.natDegree = d) (hQ_spl : Q.Splits) (hQ_nd : Q.roots.Nodup)
    (hP_deg : ∀ᶠ t in l, (P t).natDegree ≤ d)
    (hP_lim : ∀ k ≤ d, Tendsto (fun t ↦ (P t).coeff k) l (𝓝 (Q.coeff k))) :
    (∀ᶠ t in l, (P t).natDegree = d ∧ (P t).Splits ∧ (P t).roots.Nodup ∧
        (P t).roots.toFinset.card = d) ∧
      ∀ j : Fin d, Tendsto (fun t ↦ orderedRoot (P t) d j) l (𝓝 (orderedRoot Q d j)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · refine ⟨?_, fun j ↦ j.elim0⟩; filter_upwards [hP_deg] with t ht
    have ht0 := Nat.eq_zero_of_le_zero ht
    have hroots : (P t).roots = 0 := by
      by_cases h0 : P t = 0; · simp [h0]
      rw [eq_C_of_natDegree_eq_zero ht0, roots_C]
    exact ⟨ht0, Splits.of_natDegree_eq_zero ht0, by simp [hroots], by simp [hroots]⟩
  · refine ⟨?_, fun j ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
    · filter_upwards [eventually_close_orderedRoot_aux hd_pos hQ_deg hQ_spl hQ_nd hP_deg hP_lim
        zero_lt_one] with _ ht; exact ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1⟩
    · filter_upwards [eventually_close_orderedRoot_aux hd_pos hQ_deg hQ_spl hQ_nd hP_deg hP_lim
        hε] with _ ht; simpa [Real.dist_eq] using ht.2.2.2.2 j
/-- Eventual exact degree, real splitting, simplicity, and distinct root count under coefficientwise
filter convergence. -/
theorem eventually_splits_nodup_of_tendsto_coeff {ι : Type*} {l : Filter ι} {P : ι → ℝ[X]}
    {Q : ℝ[X]} {d : ℕ} (hQ_deg : Q.natDegree = d) (hQ_spl : Q.Splits) (hQ_nd : Q.roots.Nodup)
    (hP_deg : ∀ᶠ t in l, (P t).natDegree ≤ d)
    (hP_lim : ∀ k ≤ d, Tendsto (fun t ↦ (P t).coeff k) l (𝓝 (Q.coeff k))) :
    ∀ᶠ t in l, (P t).natDegree = d ∧ (P t).Splits ∧ (P t).roots.Nodup ∧
      (P t).roots.toFinset.card = d :=
  (eventually_and_tendsto_orderedRoot hQ_deg hQ_spl hQ_nd hP_deg hP_lim).1
/-- Convergence of each `j`-th ascending real root `orderedRoot (P t) d j → orderedRoot Q d j`. -/
theorem tendsto_orderedRoot_of_tendsto_coeff {ι : Type*} {l : Filter ι} {P : ι → ℝ[X]}
    {Q : ℝ[X]} {d : ℕ} (hQ_deg : Q.natDegree = d) (hQ_spl : Q.Splits) (hQ_nd : Q.roots.Nodup)
    (hP_deg : ∀ᶠ t in l, (P t).natDegree ≤ d)
    (hP_lim : ∀ k ≤ d, Tendsto (fun t ↦ (P t).coeff k) l (𝓝 (Q.coeff k))) (j : Fin d) :
    Tendsto (fun t ↦ orderedRoot (P t) d j) l (𝓝 (orderedRoot Q d j)) :=
  (eventually_and_tendsto_orderedRoot hQ_deg hQ_spl hQ_nd hP_deg hP_lim).2 j
/-- **Limit transfer of global strict zero interlacing** along a nontrivial filter when the limit
polynomials have no common real root. -/
theorem strictInterlaces_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {P Q : ι → ℝ[X]}
    {P₀ Q₀ : ℝ[X]} {d m : ℕ} (hP₀_deg : P₀.natDegree = d) (hP₀_spl : P₀.Splits)
    (hP₀_nd : P₀.roots.Nodup) (hQ₀_deg : Q₀.natDegree = m) (hQ₀_spl : Q₀.Splits)
    (hQ₀_nd : Q₀.roots.Nodup) (hQ₀_ne : Q₀ ≠ 0)
    (hP_deg : ∀ᶠ t in l, (P t).natDegree ≤ d) (hQ_deg : ∀ᶠ t in l, (Q t).natDegree ≤ m)
    (hP_lim : ∀ k ≤ d, Tendsto (fun t ↦ (P t).coeff k) l (𝓝 (P₀.coeff k)))
    (hQ_lim : ∀ k ≤ m, Tendsto (fun t ↦ (Q t).coeff k) l (𝓝 (Q₀.coeff k)))
    (hint : ∀ᶠ t in l, StrictInterlaces (P t) (Q t))
    (hdisj : ∀ x : ℝ, ¬ (P₀.IsRoot x ∧ Q₀.IsRoot x)) : StrictInterlaces P₀ Q₀ := by
  obtain ⟨hevP, hlimP⟩ := eventually_and_tendsto_orderedRoot hP₀_deg hP₀_spl hP₀_nd hP_deg hP_lim
  obtain ⟨hevQ, hlimQ⟩ := eventually_and_tendsto_orderedRoot hQ₀_deg hQ₀_spl hQ₀_nd hQ_deg hQ_lim
  have hdP₀ := card_roots_toFinset_eq hP₀_deg hP₀_spl hP₀_nd
  have hdQ₀ := card_roots_toFinset_eq hQ₀_deg hQ₀_spl hQ₀_nd
  obtain ⟨_, ht₁P, ht₁Q, ht₁I⟩ := (hevP.and (hevQ.and hint)).exists
  have hd_pos : 1 ≤ d := ht₁P.1 ▸ ht₁I.one_le_natDegree_left
  rcases ht₁I.natDegree_eq_or_succ with hmd | hdm
  · obtain rfl : m = d := by omega
    refine strictInterlaces_of_root_enum_eq hP₀_deg hQ₀_deg hd_pos
      (isRoot_orderedRoot hdP₀) (isRoot_orderedRoot hdQ₀)
      (fun i ↦ lt_of_le_of_ne (le_of_tendsto_of_tendsto (hlimP i) (hlimQ i)
        (by filter_upwards [hevP, hevQ, hint] with _ htP htQ htI
            exact ((htI.orderedRoot_lt_of_natDegree_eq htP.1 htQ.1).1 i).le)) fun heq ↦
        hdisj _ ⟨isRoot_orderedRoot hdP₀ i, heq ▸ isRoot_orderedRoot hdQ₀ i⟩)
      (fun i hi ↦ lt_of_le_of_ne (le_of_tendsto_of_tendsto (hlimQ ⟨i, Nat.lt_of_succ_lt hi⟩)
        (hlimP ⟨i + 1, hi⟩)
        (by filter_upwards [hevP, hevQ, hint] with _ htP htQ htI
            exact ((htI.orderedRoot_lt_of_natDegree_eq htP.1 htQ.1).2 i hi).le)) fun heq ↦
        hdisj _ ⟨heq ▸ isRoot_orderedRoot hdP₀ ⟨i + 1, hi⟩,
          isRoot_orderedRoot hdQ₀ ⟨i, Nat.lt_of_succ_lt hi⟩⟩)
  · obtain rfl : d = m + 1 := by omega
    refine strictInterlaces_of_root_enum_pred hP₀_deg hQ₀_deg hQ₀_ne
      (isRoot_orderedRoot hdP₀) (isRoot_orderedRoot hdQ₀) fun i ↦
      ⟨lt_of_le_of_ne (le_of_tendsto_of_tendsto (hlimP i.castSucc) (hlimQ i)
        (by filter_upwards [hevP, hevQ, hint] with _ htP htQ htI
            exact (htI.orderedRoot_lt_of_natDegree_succ htP.1 htQ.1 i).1.le)) fun heq ↦
        hdisj _ ⟨isRoot_orderedRoot hdP₀ i.castSucc, heq ▸ isRoot_orderedRoot hdQ₀ i⟩,
       lt_of_le_of_ne (le_of_tendsto_of_tendsto (hlimQ i) (hlimP i.succ)
        (by filter_upwards [hevP, hevQ, hint] with _ htP htQ htI
            exact (htI.orderedRoot_lt_of_natDegree_succ htP.1 htQ.1 i).2.le)) fun heq ↦
        hdisj _ ⟨heq ▸ isRoot_orderedRoot hdP₀ i.succ, isRoot_orderedRoot hdQ₀ i⟩⟩

private lemma sub_mul_sum_pow_sub (x y : ℝ) (k : ℕ) :
    (x - y) * ∑ m ∈ Finset.range k, x ^ m * y ^ (k - 1 - m) = x ^ k - y ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hsplit : ∑ m ∈ Finset.range n, x ^ m * y ^ (n - m) =
        y * ∑ m ∈ Finset.range n, x ^ m * y ^ (n - 1 - m) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [show n - m = (n - 1 - m) + 1 by have := Finset.mem_range.mp hm; omega, pow_succ]; ring
    rw [hsplit, pow_succ, pow_succ]; linear_combination y * ih
private lemma eval_sub_eval_eq_mul_sum {q : ℝ[X]} {d : ℕ} (hq : q.natDegree ≤ d) (x y : ℝ) :
    q.eval x - q.eval y = (x - y) * ∑ k ∈ Finset.range (d + 1), q.coeff k *
      ∑ m ∈ Finset.range k, x ^ m * y ^ (k - 1 - m) := by
  rw [q.eval_eq_sum_range' (Nat.lt_succ_of_le hq) x, q.eval_eq_sum_range' (Nat.lt_succ_of_le hq) y,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by linear_combination -q.coeff k * sub_mul_sum_pow_sub x y k
private lemma sum_coeff_mul_nat_pow_eq_derivative_eval {q : ℝ[X]} {d : ℕ} (hq : q.natDegree ≤ d)
    (r₀ : ℝ) :
    (∑ k ∈ Finset.range (d + 1), q.coeff k * (k * r₀ ^ (k - 1))) = q.derivative.eval r₀ := by
  conv_rhs => rw [q.as_sum_range' (d + 1) (Nat.lt_succ_of_le hq)]
  rw [derivative_sum, eval_finsetSum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  cases k with
  | zero => simp
  | succ n =>
    rw [derivative_monomial, eval_monomial]; simp only [Nat.add_sub_cancel]; push_cast; ring
/-- **Implicit differentiation of ordered simple real roots (bounded-degree `P'` form)**: if
`(P t).natDegree ≤ d` near `t₀`, `(P t₀)` has natural degree `d`, splits over `ℝ`, and has simple
roots, `P'.natDegree ≤ d`, and `t ↦ (P t).coeff k` has derivative `P'.coeff k` at `t₀` for `k ≤ d`,
then `t ↦ orderedRoot (P t) d j` has derivative
`-P'.eval (orderedRoot (P t₀) d j) / (P t₀).derivative.eval (orderedRoot (P t₀) d j)` at `t₀`. -/
theorem hasDerivAt_orderedRoot_of_natDegree_le {P : ℝ → ℝ[X]} {P' : ℝ[X]} {t₀ : ℝ} {d : ℕ}
    (hdeg₀ : (P t₀).natDegree = d) (hspl₀ : (P t₀).Splits) (hnd₀ : (P t₀).roots.Nodup)
    (hdeg : ∀ᶠ t in 𝓝 t₀, (P t).natDegree ≤ d) (hP'_deg : P'.natDegree ≤ d)
    (hderiv : ∀ k ≤ d, HasDerivAt (fun t ↦ (P t).coeff k) (P'.coeff k) t₀) (j : Fin d) :
    HasDerivAt (fun t ↦ orderedRoot (P t) d j)
      (-P'.eval (orderedRoot (P t₀) d j) /
        (P t₀).derivative.eval (orderedRoot (P t₀) d j)) t₀ := by
  set r : ℝ → ℝ := fun t ↦ orderedRoot (P t) d j; set r₀ : ℝ := r t₀
  have hcont : ∀ k ≤ d, Tendsto (fun t ↦ (P t).coeff k) (𝓝 t₀) (𝓝 ((P t₀).coeff k)) :=
    fun k hk ↦ (hderiv k hk).continuousAt.tendsto
  obtain ⟨hev_reg, hlim_r⟩ := eventually_and_tendsto_orderedRoot hdeg₀ hspl₀ hnd₀ hdeg hcont
  have hr₀_eval := eval_orderedRoot (card_roots_toFinset_eq hdeg₀ hspl₀ hnd₀) j
  have hder_ne := derivative_eval_orderedRoot_ne_zero hdeg₀ hspl₀ hnd₀ j
  let Φ : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.range (d + 1), (P t).coeff k *
    ∑ m ∈ Finset.range k, (r t) ^ m * r₀ ^ (k - 1 - m)
  have hΦ_lim : Tendsto Φ (𝓝 t₀) (𝓝 ((P t₀).derivative.eval r₀)) := by
    have h1 : Tendsto Φ (𝓝 t₀) (𝓝 (∑ k ∈ Finset.range (d + 1), (P t₀).coeff k *
        ∑ m ∈ Finset.range k, r₀ ^ m * r₀ ^ (k - 1 - m))) :=
      tendsto_finsetSum _ fun k hk ↦
        (hcont k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).mul
          (tendsto_finsetSum _ fun m _ ↦ ((hlim_r j).pow m).mul_const _)
    have htarget : (∑ k ∈ Finset.range (d + 1), (P t₀).coeff k *
        ∑ m ∈ Finset.range k, r₀ ^ m * r₀ ^ (k - 1 - m)) = (P t₀).derivative.eval r₀ := by
      rw [← sum_coeff_mul_nat_pow_eq_derivative_eval hdeg₀.le r₀]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
      have hconst : ∀ m ∈ Finset.range k, r₀ ^ m * r₀ ^ (k - 1 - m) = r₀ ^ (k - 1) := fun m hm ↦ by
        rw [← pow_add, show m + (k - 1 - m) = k - 1 by have := Finset.mem_range.mp hm; omega]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rwa [htarget] at h1
  let G : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.range (d + 1), (P t).coeff k * r₀ ^ k
  have hG_deriv : HasDerivAt G (P'.eval r₀) t₀ := by
    rw [P'.eval_eq_sum_range' (Nat.lt_succ_of_le hP'_deg) r₀]
    exact HasDerivAt.fun_sum fun k hk ↦
      (hderiv k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).mul_const (r₀ ^ k)
  have hG₀ : G t₀ = 0 := by
    dsimp only [G]; rw [← (P t₀).eval_eq_sum_range' (Nat.lt_succ_of_le hdeg₀.le) r₀, hr₀_eval]
  have hG_slope : Tendsto (fun t ↦ (t - t₀)⁻¹ * G t) (𝓝[≠] t₀) (𝓝 (P'.eval r₀)) :=
    (hasDerivAt_iff_tendsto_slope.mp hG_deriv).congr fun t ↦ by
      simp [slope_def_field, hG₀, div_eq_inv_mul]
  rw [hasDerivAt_iff_tendsto_slope]
  have hquot : Tendsto (fun t ↦ -((t - t₀)⁻¹ * G t) / Φ t) (𝓝[≠] t₀)
      (𝓝 (-P'.eval r₀ / (P t₀).derivative.eval r₀)) :=
    Filter.Tendsto.div hG_slope.neg (hΦ_lim.mono_left nhdsWithin_le_nhds) hder_ne
  refine hquot.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (hev_reg.and (hΦ_lim.eventually_ne hder_ne)),
    self_mem_nhdsWithin] with t ⟨⟨ht_deg, _, _, ht_card⟩, ht_Φ⟩ ht_ne
  have ht_root : (P t).eval (r t) = 0 := eval_orderedRoot ht_card j
  have ht_G : (P t).eval r₀ = G t := (P t).eval_eq_sum_range' (Nat.lt_succ_of_le ht_deg.le) r₀
  have hrel : 0 - G t = (r t - r₀) * Φ t := by
    rw [← ht_root, ← ht_G]; exact eval_sub_eval_eq_mul_sum ht_deg.le (r t) r₀
  have hsub_ne : t - t₀ ≠ 0 := sub_ne_zero.mpr ht_ne
  simp only [slope_def_field]; field_simp [hsub_ne, ht_Φ]; linear_combination hrel
/-- **Implicit differentiation of ordered simple real roots (all-coefficients form)**. -/
theorem hasDerivAt_orderedRoot {P : ℝ → ℝ[X]} {P' : ℝ[X]} {t₀ : ℝ} {d : ℕ}
    (hdeg₀ : (P t₀).natDegree = d) (hspl₀ : (P t₀).Splits) (hnd₀ : (P t₀).roots.Nodup)
    (hdeg : ∀ᶠ t in 𝓝 t₀, (P t).natDegree ≤ d)
    (hderiv : ∀ k : ℕ, HasDerivAt (fun t ↦ (P t).coeff k) (P'.coeff k) t₀) (j : Fin d) :
    HasDerivAt (fun t ↦ orderedRoot (P t) d j)
      (-P'.eval (orderedRoot (P t₀) d j) /
        (P t₀).derivative.eval (orderedRoot (P t₀) d j)) t₀ := by
  have hP'_deg : P'.natDegree ≤ d := natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    have hzero : (fun t ↦ (P t).coeff k) =ᶠ[𝓝 t₀] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hdeg] with t ht; exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ht hk)
    exact (hderiv k).unique ((hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq hzero)
  exact hasDerivAt_orderedRoot_of_natDegree_le hdeg₀ hspl₀ hnd₀ hdeg hP'_deg
    (fun k _ ↦ hderiv k) j

end RootLimitAndDeriv

section Benchmarks

/-- Positive witness: `X * (X - 2)` and `(X - 1) * (X - 3)` satisfy `StrictInterlaces`. -/
private theorem strictInterlaces_witness_quadratics :
    StrictInterlaces (X * (X - 2) : ℝ[X]) ((X - 1) * (X - 3)) := by
  have hc : ∀ r : ℝ, (X - C r : ℝ[X]).natDegree = 1 := natDegree_X_sub_C
  have hd1 : (X * (X - 2) : ℝ[X]).natDegree = 2 := by
    rw [show (X - 2 : ℝ[X]) = X - C 2 by rw [← C_ofNat],
      natDegree_mul X_ne_zero (X_sub_C_ne_zero 2), natDegree_X, hc]
  have hd2 : ((X - 1) * (X - 3) : ℝ[X]).natDegree = 2 := by
    rw [show (X - 1 : ℝ[X]) = X - C 1 by rw [← C_1],
      show (X - 3 : ℝ[X]) = X - C 3 by rw [← C_ofNat],
      natDegree_mul (X_sub_C_ne_zero 1) (X_sub_C_ne_zero 3), hc, hc]
  exact strictInterlaces_of_root_enum_eq hd1 hd2 (by omega) (x := ![0, 2]) (y := ![1, 3])
    (fun ⟨i, hi⟩ ↦ by rcases i with _ | _ | i <;> [simp [IsRoot.def]; simp [IsRoot.def]; omega])
    (fun ⟨i, hi⟩ ↦ by rcases i with _ | _ | i <;> [simp [IsRoot.def]; simp [IsRoot.def]; omega])
    (fun ⟨i, hi⟩ ↦ by rcases i with _ | _ | i <;> [norm_num; norm_num; omega])
    (fun i hi ↦ by cases i with | zero => change (1 : ℝ) < 2; norm_num | succ k => omega)
/-- Base-case `(k = 1, j = 0)` positive witness: `StrictInterlaces (X - 1) 1`. -/
theorem strictInterlaces_X_sub_one_one : StrictInterlaces (X - 1 : ℝ[X]) 1 :=
  strictInterlaces_of_root_enum_pred (by simpa using natDegree_X_sub_C (1 : ℝ)) natDegree_one
    one_ne_zero (x := ![1]) (y := Fin.elim0)
    (fun ⟨i, hi⟩ ↦ by rcases i with _ | i <;> [simp [IsRoot.def]; omega])
    (fun i ↦ i.elim0) (fun i ↦ i.elim0)
/-- Negative witness: `X * (X ^ 2 + 1)` and `(X - 1) * (X ^ 2 + 1)` fail `StrictInterlaces`. -/
theorem not_strictInterlaces_mul_X_sq_add_one :
    ¬ StrictInterlaces (X * (X ^ 2 + 1) : ℝ[X]) ((X - 1) * (X ^ 2 + 1)) := by
  intro h
  have hne : (X ^ 2 + 1 : ℝ[X]) ≠ 0 := fun h0 ↦ by have := congrArg (eval 0) h0; simp at this
  have hspl : (X ^ 2 + 1 : ℝ[X]).Splits := h.1.of_dvd h.2.2.1 ⟨X, mul_comm _ _⟩
  have hdeg : (X ^ 2 + 1 : ℝ[X]).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
  obtain ⟨r, hr⟩ := Multiset.card_pos_iff_exists_mem.mp
    (by rw [← hspl.natDegree_eq_card_roots, hdeg]; omega : 0 < (X ^ 2 + 1 : ℝ[X]).roots.card)
  have hev := (mem_roots hne).mp hr
  simp only [IsRoot.def, eval_add, eval_pow, eval_X, eval_one] at hev; nlinarith [sq_nonneg r]
/-- Negative witness: constant polynomial `1` does not satisfy `StrictInterlacesOn Set.univ 1 1`. -/
theorem not_strictInterlacesOn_univ_one_one : ¬ StrictInterlacesOn Set.univ (1 : ℝ[X]) 1 :=
  not_strictInterlacesOn_self Set.univ 1

end Benchmarks

end PaperLib.Polynomial
