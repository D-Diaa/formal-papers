module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.FieldTheory.Perfect

/-!
# Hyperbolic Polynomials, Ordered Roots, and Logarithmic-Derivative Separation

Foundational theory of univariate hyperbolic (real-rooted) and strictly hyperbolic polynomials in
`ℝ[X]`: monic root-product representations, nondecreasing ordered root and critical-point tuples,
closure under scalar multiples, products, divisors, and nondegenerate affine substitutions,
multiplicity drop and Rolle interlacing, and logarithmic-derivative separation of critical points.

## Main declarations

- `PaperLib.Polynomial.IsHyperbolic`, `PaperLib.Polynomial.IsStrictlyHyperbolic`,
  `PaperLib.Polynomial.isStrictlyHyperbolic_iff_rootMultiplicity_le_one`,
  `PaperLib.Polynomial.isStrictlyHyperbolic_iff_squarefree`,
  `PaperLib.Polynomial.fromRootsAsc`, `PaperLib.Polynomial.sortedRootsAsc`,
  `PaperLib.Polynomial.sortedRootAsc`, `PaperLib.Polynomial.sortedRootAscTuple`,
  `PaperLib.Polynomial.criticalPoint`, `PaperLib.Polynomial.criticalPointTuple`,
  `PaperLib.Polynomial.eq_C_leadingCoeff_mul_fromRootsAsc_sortedRootAscTuple`,
  `PaperLib.Polynomial.eq_sortedRootAsc_of_monotone_of_eq_C_mul_fromRootsAsc`.
- `PaperLib.Polynomial.IsHyperbolic.C_mul`, `PaperLib.Polynomial.IsHyperbolic.mul`,
  `PaperLib.Polynomial.isStrictlyHyperbolic_mul_iff`, `PaperLib.Polynomial.IsHyperbolic.of_dvd`,
  `PaperLib.Polynomial.IsStrictlyHyperbolic.of_dvd`, `PaperLib.Polynomial.affineComp`,
  `PaperLib.Polynomial.sortedRootAsc_affineComp_of_pos`,
  `PaperLib.Polynomial.sortedRootAsc_affineComp_of_neg`,
  `PaperLib.Polynomial.criticalPoint_affineComp_of_pos`,
  `PaperLib.Polynomial.criticalPoint_affineComp_of_neg`.
- `PaperLib.Polynomial.rootMultiplicity_derivative_of_pos`,
  `PaperLib.Polynomial.IsHyperbolic.derivative`,
  `PaperLib.Polynomial.natDegree_derivative_of_isHyperbolic`,
  `PaperLib.Polynomial.isStrictlyHyperbolic_derivative_iff`,
  `PaperLib.Polynomial.IsStrictlyHyperbolic.derivative`,
  `PaperLib.Polynomial.IsStrictlyHyperbolic.isCoprime_derivative`,
  `PaperLib.Polynomial.sortedRootAsc_le_criticalPoint`,
  `PaperLib.Polynomial.criticalPoint_le_sortedRootAsc_succ`,
  `PaperLib.PaperLib.Polynomial.sortedRootAsc_lt_criticalPoint`,
  `PaperLib.PaperLib.Polynomial.criticalPoint_lt_sortedRootAsc_succ`,
  `PaperLib.Polynomial.eval_derivative_eq_zero_iff_eq_criticalPoint_of_mem_Ioo`,
  `PaperLib.Polynomial.criticalPoint_eq_sortedRootAsc_of_eq`,
  `PaperLib.Polynomial.IsHyperbolic.iterate_derivative`,
  `PaperLib.Polynomial.IsStrictlyHyperbolic.iterate_derivative`.
- `PaperLib._root_.Polynomial.derivative_eq_leadingCoeff_mul_sum_prod_erase`,
  `PaperLib.Polynomial.eval_derivative_div_eval_eq_sum_sortedRootAsc`,
  `PaperLib.Polynomial.hasDerivAt_eval_derivative_div_eval`,
  `PaperLib.Polynomial.deriv_eval_derivative_div_eval_neg`,
  `PaperLib.Polynomial.strictAntiOn_eval_derivative_div_eval`,
  `PaperLib.Polynomial.tendsto_logDeriv_nhdsGT_sortedRootAsc`,
  `PaperLib.Polynomial.tendsto_logDeriv_nhdsLT_sortedRootAsc_succ`,
  `PaperLib.Polynomial.sign_eval_pos_of_mem_Ioo_sortedRootAsc`,
  `PaperLib.Polynomial.lt_criticalPoint_iff_logDeriv_pos`,
  `PaperLib.Polynomial.lt_criticalPoint_iff_sign_eval_derivative_pos`,
  `PaperLib.Polynomial.lt_criticalPoint_iff_of_monic`,
  `PaperLib.Polynomial.isStrictlyHyperbolic_X_sq_sub_one`,
  `PaperLib.Polynomial.isHyperbolic_and_not_isStrictlyHyperbolic_X_sub_one_sq`,
  `PaperLib.Polynomial.not_isHyperbolic_X_sq_add_one`.

## References

- M. Marden, *Geometry of Polynomials*, American Mathematical Society, 1949,
  DOI: `10.1090/surv/003`.
- Q. I. Rahman and G. Schmeisser, *Analytic Theory of Polynomials*, Oxford University Press, 2002,
  DOI: `10.1093/oso/9780198534938.001.0001`.
- J. Borcea and P. Brändén, *The Lee-Yang and Pólya-Schur programs. I. Linear operators preserving
  stability*, Inventiones mathematicae **177** (2009), no. 3, 541–569,
  DOI: `10.1007/s00222-009-0189-3`.
- D. Dimitrov, *A refinement of the Gauss-Lucas theorem*, Proceedings of the American Mathematical
  Society **126** (1998), no. 7, 2065–2070, DOI: `10.1090/s0002-9939-98-04381-0`.
-/

public section

open scoped Polynomial

namespace PaperLib.Polynomial

open _root_.Polynomial

/-! ### Hyperbolic polynomials, root-product representation, and ordered roots -/

section BasicDefs

variable {P : ℝ[X]}

/-- A real polynomial `P` is hyperbolic (real-rooted) if `P ≠ 0` and `P` splits over `ℝ`. -/
@[expose] def IsHyperbolic (P : ℝ[X]) : Prop := P ≠ 0 ∧ P.Splits

lemma isHyperbolic_def (P : ℝ[X]) : IsHyperbolic P = (P ≠ 0 ∧ P.Splits) := rfl

@[simp, grind =] lemma isHyperbolic_iff (P : ℝ[X]) : IsHyperbolic P ↔ P ≠ 0 ∧ P.Splits := Iff.rfl

lemma IsHyperbolic.ne_zero (hP : IsHyperbolic P) : P ≠ 0 := hP.1

lemma IsHyperbolic.splits (hP : IsHyperbolic P) : P.Splits := hP.2

lemma IsHyperbolic.leadingCoeff_ne_zero (hP : IsHyperbolic P) : P.leadingCoeff ≠ 0 :=
  _root_.Polynomial.leadingCoeff_ne_zero.mpr hP.ne_zero

lemma IsHyperbolic.card_roots_eq_natDegree (hP : IsHyperbolic P) : P.roots.card = P.natDegree :=
  hP.splits.natDegree_eq_card_roots.symm

/-- A nonzero real polynomial is hyperbolic iff its real root multiset has size `natDegree`. -/
theorem isHyperbolic_iff_card_roots_eq_natDegree :
    IsHyperbolic P ↔ P ≠ 0 ∧ P.roots.card = P.natDegree := by
  rw [isHyperbolic_iff, splits_iff_card_roots]

lemma not_isHyperbolic_zero : ¬ IsHyperbolic (0 : ℝ[X]) := by simp

lemma isHyperbolic_C_iff {c : ℝ} : IsHyperbolic (C c) ↔ c ≠ 0 := by simp [Splits.C]

lemma isHyperbolic_one : IsHyperbolic (1 : ℝ[X]) := ⟨one_ne_zero, Splits.one⟩

lemma isHyperbolic_X : IsHyperbolic (X : ℝ[X]) := ⟨X_ne_zero, Splits.X⟩

lemma isHyperbolic_X_sub_C (r : ℝ) : IsHyperbolic (X - C r) :=
  ⟨X_sub_C_ne_zero r, Splits.X_sub_C r⟩

lemma isHyperbolic_X_add_C (r : ℝ) : IsHyperbolic (X + C r) :=
  ⟨X_add_C_ne_zero r, Splits.X_add_C r⟩

/-- A real polynomial `P` is strictly hyperbolic if it is hyperbolic and `P.roots.Nodup`. -/
@[expose] def IsStrictlyHyperbolic (P : ℝ[X]) : Prop := IsHyperbolic P ∧ P.roots.Nodup

lemma isStrictlyHyperbolic_def (P : ℝ[X]) :
    IsStrictlyHyperbolic P = (IsHyperbolic P ∧ P.roots.Nodup) := rfl

@[simp, grind =] lemma isStrictlyHyperbolic_iff (P : ℝ[X]) :
    IsStrictlyHyperbolic P ↔ IsHyperbolic P ∧ P.roots.Nodup := Iff.rfl

lemma IsStrictlyHyperbolic.isHyperbolic (hP : IsStrictlyHyperbolic P) : IsHyperbolic P := hP.1

lemma IsStrictlyHyperbolic.ne_zero (hP : IsStrictlyHyperbolic P) : P ≠ 0 := hP.1.ne_zero

lemma IsStrictlyHyperbolic.splits (hP : IsStrictlyHyperbolic P) : P.Splits := hP.1.splits

lemma IsStrictlyHyperbolic.nodup_roots (hP : IsStrictlyHyperbolic P) : P.roots.Nodup := hP.2

/-- Strict hyperbolicity holds iff `P` is hyperbolic and all real root multiplicities are `≤ 1`. -/
theorem isStrictlyHyperbolic_iff_rootMultiplicity_le_one :
    IsStrictlyHyperbolic P ↔ IsHyperbolic P ∧ ∀ r : ℝ, P.rootMultiplicity r ≤ 1 := by
  simp_rw [isStrictlyHyperbolic_iff, Multiset.nodup_iff_count_le_one, count_roots]

/-- Strict hyperbolicity holds iff `P` is hyperbolic and squarefree in `ℝ[X]`. -/
theorem isStrictlyHyperbolic_iff_squarefree :
    IsStrictlyHyperbolic P ↔ IsHyperbolic P ∧ Squarefree P :=
  ⟨fun ⟨hP, hnd⟩ ↦ ⟨hP, ((nodup_roots_iff_of_splits hP.ne_zero hP.splits).mp hnd).squarefree⟩,
   fun ⟨hP, hsq⟩ ↦ ⟨hP, nodup_roots (PerfectField.separable_iff_squarefree.mpr hsq)⟩⟩

lemma isStrictlyHyperbolic_C_iff {c : ℝ} : IsStrictlyHyperbolic (C c) ↔ c ≠ 0 := by simp

lemma isStrictlyHyperbolic_one : IsStrictlyHyperbolic (1 : ℝ[X]) := by simp

lemma isStrictlyHyperbolic_X : IsStrictlyHyperbolic (X : ℝ[X]) := by simp

lemma isStrictlyHyperbolic_X_sub_C (r : ℝ) : IsStrictlyHyperbolic (X - C r) :=
  ⟨isHyperbolic_X_sub_C r, by rw [roots_X_sub_C]; exact Multiset.nodup_singleton r⟩

lemma isStrictlyHyperbolic_X_add_C (r : ℝ) : IsStrictlyHyperbolic (X + C r) :=
  ⟨isHyperbolic_X_add_C r, by rw [roots_X_add_C]; exact Multiset.nodup_singleton (-r)⟩

/-- The monic degree-`d` hyperbolic polynomial `∏ i : Fin d, (X - C (x i))`. -/
@[expose] noncomputable def fromRootsAsc {d : ℕ} (x : Fin d → ℝ) : ℝ[X] :=
  ∏ i : Fin d, (X - C (x i))

lemma fromRootsAsc_def {d : ℕ} (x : Fin d → ℝ) : fromRootsAsc x = ∏ i : Fin d, (X - C (x i)) := rfl

@[simp] lemma monic_fromRootsAsc {d : ℕ} (x : Fin d → ℝ) : (fromRootsAsc x).Monic :=
  monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (x i)

lemma fromRootsAsc_ne_zero {d : ℕ} (x : Fin d → ℝ) : fromRootsAsc x ≠ 0 :=
  (monic_fromRootsAsc x).ne_zero

@[simp, grind =] lemma natDegree_fromRootsAsc {d : ℕ} (x : Fin d → ℝ) :
    (fromRootsAsc x).natDegree = d := by
  rw [fromRootsAsc, natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (x i)]; simp

lemma splits_fromRootsAsc {d : ℕ} (x : Fin d → ℝ) : (fromRootsAsc x).Splits :=
  Splits.prod fun i _ ↦ Splits.X_sub_C (x i)

/-- Every root-product polynomial `fromRootsAsc x` is hyperbolic. -/
theorem isHyperbolic_fromRootsAsc {d : ℕ} (x : Fin d → ℝ) : IsHyperbolic (fromRootsAsc x) :=
  ⟨fromRootsAsc_ne_zero x, splits_fromRootsAsc x⟩

@[simp, grind =] lemma eval_fromRootsAsc {d : ℕ} (x : Fin d → ℝ) (u : ℝ) :
    (fromRootsAsc x).eval u = ∏ i : Fin d, (u - x i) := by simp [fromRootsAsc, eval_prod]

/-- Formal derivative of `fromRootsAsc x` via the product rule over `Fin d`. -/
theorem derivative_fromRootsAsc {d : ℕ} (x : Fin d → ℝ) :
    (fromRootsAsc x).derivative = ∑ i : Fin d, ∏ k ∈ Finset.univ.erase i, (X - C (x k)) := by
  simp [fromRootsAsc, derivative_prod_finset]

/-- The real root multiset of `fromRootsAsc x` is `(List.ofFn x : Multiset ℝ)`. -/
theorem roots_fromRootsAsc {d : ℕ} (x : Fin d → ℝ) :
    (fromRootsAsc x).roots = (List.ofFn x : Multiset ℝ) := by
  have hprod : fromRootsAsc x = ((List.ofFn x : Multiset ℝ).map (X - C ·)).prod := by
    rw [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]; rfl
  rw [hprod, roots_multiset_prod_X_sub_C]

/-- `fromRootsAsc x` is strictly hyperbolic if and only if `x` is injective. -/
theorem isStrictlyHyperbolic_fromRootsAsc_iff {d : ℕ} {x : Fin d → ℝ} :
    IsStrictlyHyperbolic (fromRootsAsc x) ↔ Function.Injective x := by
  rw [isStrictlyHyperbolic_iff, and_iff_right (isHyperbolic_fromRootsAsc x),
    nodup_roots_iff_of_splits (fromRootsAsc_ne_zero x) (splits_fromRootsAsc x),
    fromRootsAsc, separable_prod_X_sub_C_iff]

/-- For `Monotone x`, `fromRootsAsc x` is strictly hyperbolic if and only if `StrictMono x`. -/
theorem isStrictlyHyperbolic_fromRootsAsc_iff_strictMono {d : ℕ} {x : Fin d → ℝ} (hx : Monotone x) :
    IsStrictlyHyperbolic (fromRootsAsc x) ↔ StrictMono x := by
  rw [isStrictlyHyperbolic_fromRootsAsc_iff, hx.strictMono_iff_injective]

/-- The real roots of `P` sorted in nondecreasing order, counted with multiplicity. -/
@[expose] noncomputable def sortedRootsAsc (P : ℝ[X]) : List ℝ := P.roots.sort (· ≤ ·)

lemma sortedRootsAsc_def (P : ℝ[X]) : sortedRootsAsc P = P.roots.sort (· ≤ ·) := rfl

/-- The `i`-th nondecreasing real root of `P` (`0`-indexed, defaulting to `0` out of bounds). -/
@[expose] noncomputable def sortedRootAsc (P : ℝ[X]) (i : ℕ) : ℝ := (sortedRootsAsc P).getD i 0

lemma sortedRootAsc_def (P : ℝ[X]) (i : ℕ) : sortedRootAsc P i = (sortedRootsAsc P).getD i 0 := rfl

/-- The `P.natDegree`-tuple of nondecreasing real roots of `P`. -/
@[expose] noncomputable def sortedRootAscTuple (P : ℝ[X]) : Fin P.natDegree → ℝ :=
  fun i ↦ sortedRootAsc P i.val

lemma sortedRootAscTuple_def (P : ℝ[X]) :
    sortedRootAscTuple P = fun i ↦ sortedRootAsc P i.val := rfl

@[simp, grind =] lemma sortedRootAscTuple_apply (P : ℝ[X]) (i : Fin P.natDegree) :
    sortedRootAscTuple P i = sortedRootAsc P i.val := rfl

/-- The `j`-th nondecreasing critical point of `P` (the `j`-th ordered root of `P.derivative`). -/
@[expose] noncomputable def criticalPoint (P : ℝ[X]) (j : ℕ) : ℝ := sortedRootAsc P.derivative j

lemma criticalPoint_def (P : ℝ[X]) (j : ℕ) : criticalPoint P j = sortedRootAsc P.derivative j := rfl

/-- The `(P.natDegree - 1)`-tuple of nondecreasing critical points of `P`. -/
@[expose] noncomputable def criticalPointTuple (P : ℝ[X]) : Fin (P.natDegree - 1) → ℝ :=
  fun j ↦ criticalPoint P j.val

lemma criticalPointTuple_def (P : ℝ[X]) :
    criticalPointTuple P = fun j ↦ criticalPoint P j.val := rfl

@[simp, grind =] lemma criticalPointTuple_apply (P : ℝ[X]) (j : Fin (P.natDegree - 1)) :
    criticalPointTuple P j = criticalPoint P j.val := rfl

@[simp, grind =] lemma length_sortedRootsAsc (P : ℝ[X]) :
    (sortedRootsAsc P).length = P.roots.card := Multiset.length_sort _

lemma length_sortedRootsAsc_of_isHyperbolic (hP : IsHyperbolic P) :
    (sortedRootsAsc P).length = P.natDegree := by
  rw [length_sortedRootsAsc, hP.card_roots_eq_natDegree]

lemma coe_sortedRootsAsc (P : ℝ[X]) : (sortedRootsAsc P : Multiset ℝ) = P.roots :=
  Multiset.sort_eq P.roots (· ≤ ·)

@[simp, grind =] lemma mem_sortedRootsAsc {r : ℝ} : r ∈ sortedRootsAsc P ↔ r ∈ P.roots :=
  Multiset.mem_sort _

@[simp, grind =] lemma count_sortedRootsAsc (P : ℝ[X]) (r : ℝ) :
    (sortedRootsAsc P).count r = P.roots.count r := by rw [← Multiset.coe_count, coe_sortedRootsAsc]

lemma pairwise_le_sortedRootsAsc (P : ℝ[X]) : (sortedRootsAsc P).Pairwise (· ≤ ·) :=
  Multiset.pairwise_sort P.roots (· ≤ ·)

private lemma list_getD_eq_getElem {l : List ℝ} {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i] := by simp [List.getElem?_eq_getElem hi]

private lemma sortedRootAsc_eq_getElem {i : ℕ} (hi : i < (sortedRootsAsc P).length) :
    sortedRootAsc P i = (sortedRootsAsc P)[i] := list_getD_eq_getElem hi

private lemma sort_le_eq_of_pairwise {m : Multiset ℝ} {l : List ℝ} (hm : (l : Multiset ℝ) = m)
    (hl : l.Pairwise (· ≤ ·)) : m.sort (· ≤ ·) = l :=
  (Multiset.coe_eq_coe.mp ((Multiset.sort_eq m (· ≤ ·)).trans hm.symm)).eq_of_pairwise'
    (Multiset.pairwise_sort m (· ≤ ·)) hl

/-- Every in-bounds ordered root of a hyperbolic polynomial belongs to `P.roots`. -/
theorem sortedRootAsc_mem_roots (hP : IsHyperbolic P) {i : ℕ} (hi : i < P.natDegree) :
    sortedRootAsc P i ∈ P.roots := by
  have hi' : i < (sortedRootsAsc P).length := by rwa [length_sortedRootsAsc_of_isHyperbolic hP]
  rw [sortedRootAsc_eq_getElem hi', ← mem_sortedRootsAsc]; exact List.getElem_mem hi'

/-- Every in-bounds ordered root of a hyperbolic polynomial is a root of `P`. -/
theorem isRoot_sortedRootAsc (hP : IsHyperbolic P) {i : ℕ} (hi : i < P.natDegree) :
    P.IsRoot (sortedRootAsc P i) := (mem_roots hP.ne_zero).mp (sortedRootAsc_mem_roots hP hi)

/-- Indexing `sortedRootAsc` within `0 ≤ i ≤ j < P.natDegree` is nondecreasing for hyperbolic
`P`. -/
theorem sortedRootAsc_monotone (hP : IsHyperbolic P) {i j : ℕ} (hij : i ≤ j)
    (hj : j < P.natDegree) : sortedRootAsc P i ≤ sortedRootAsc P j := by
  have hlen := length_sortedRootsAsc_of_isHyperbolic hP
  have hi' : i < (sortedRootsAsc P).length := by omega
  have hj' : j < (sortedRootsAsc P).length := by omega
  rw [sortedRootAsc_eq_getElem hi', sortedRootAsc_eq_getElem hj']
  rcases eq_or_lt_of_le hij with rfl | hlt; · exact le_rfl
  exact List.pairwise_iff_getElem.mp (pairwise_le_sortedRootsAsc P) i j hi' hj' hlt

/-- The ordered root tuple `P.sortedRootAscTuple` of a hyperbolic polynomial `P` is monotone. -/
theorem monotone_sortedRootAscTuple (hP : IsHyperbolic P) : Monotone (sortedRootAscTuple P) :=
  fun _ j hij ↦ sortedRootAsc_monotone hP hij j.isLt

/-- For strictly hyperbolic `P`, `sortedRootAsc` is strictly increasing on `i < j < P.natDegree`. -/
theorem sortedRootAsc_strictMono_of_isStrictlyHyperbolic (hP : IsStrictlyHyperbolic P) {i j : ℕ}
    (hij : i < j) (hj : j < P.natDegree) : sortedRootAsc P i < sortedRootAsc P j := by
  have hlen := length_sortedRootsAsc_of_isHyperbolic hP.isHyperbolic
  refine lt_of_le_of_ne (sortedRootAsc_monotone hP.isHyperbolic hij.le hj) ?_
  rw [sortedRootAsc_eq_getElem (by omega), sortedRootAsc_eq_getElem (by omega)]
  have hnd : (sortedRootsAsc P).Nodup := by
    rw [← Multiset.coe_nodup, coe_sortedRootsAsc]; exact hP.nodup_roots
  exact fun heq ↦ by have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega

/-- Monic root-product factorization of a hyperbolic polynomial `P` over `P.sortedRootAscTuple`. -/
theorem eq_C_leadingCoeff_mul_fromRootsAsc_sortedRootAscTuple (hP : IsHyperbolic P) :
    P = C P.leadingCoeff * fromRootsAsc (sortedRootAscTuple P) := by
  conv_lhs => rw [hP.splits.eq_prod_roots, ← coe_sortedRootsAsc P]
  rw [Multiset.map_coe, Multiset.prod_coe, fromRootsAsc, ← List.prod_ofFn]; congr 2
  have hlen := length_sortedRootsAsc_of_isHyperbolic hP
  refine List.ext_getElem (by simp [hlen]) fun i hi₁ _ ↦ ?_
  simp only [List.getElem_map, List.getElem_ofFn, sortedRootAscTuple_apply]
  rw [sortedRootAsc_eq_getElem (by simpa using hi₁)]

/-- Factored evaluation of a hyperbolic polynomial `P` over its ordered roots. -/
theorem eval_eq_leadingCoeff_mul_prod_sortedRootAsc (hP : IsHyperbolic P) (u : ℝ) :
    P.eval u = P.leadingCoeff * ∏ i : Fin P.natDegree, (u - sortedRootAsc P i.val) := by
  conv_lhs => rw [eq_C_leadingCoeff_mul_fromRootsAsc_sortedRootAscTuple hP]; simp

/-- A hyperbolic polynomial `P` is strictly hyperbolic iff `StrictMono P.sortedRootAscTuple`. -/
theorem isStrictlyHyperbolic_iff_strictMono_sortedRootAscTuple (hP : IsHyperbolic P) :
    IsStrictlyHyperbolic P ↔ StrictMono (sortedRootAscTuple P) := by
  refine ⟨fun hPs _ j hij ↦ sortedRootAsc_strictMono_of_isStrictlyHyperbolic hPs hij j.isLt,
    fun hsm ↦ ⟨hP, ?_⟩⟩
  have hsh :=
    (isStrictlyHyperbolic_fromRootsAsc_iff_strictMono (monotone_sortedRootAscTuple hP)).mpr hsm
  conv => enter [1, 1]; rw [eq_C_leadingCoeff_mul_fromRootsAsc_sortedRootAscTuple hP]
  rw [roots_C_mul _ hP.leadingCoeff_ne_zero]; exact hsh.nodup_roots

lemma sortedRootsAsc_fromRootsAsc {d : ℕ} {x : Fin d → ℝ} (hx : Monotone x) :
    sortedRootsAsc (fromRootsAsc x) = List.ofFn x :=
  sort_le_eq_of_pairwise (roots_fromRootsAsc x).symm
    (List.pairwise_ofFn.mpr fun _ _ hij ↦ hx hij.le)

@[simp] theorem sortedRootAsc_fromRootsAsc {d : ℕ} {x : Fin d → ℝ} (hx : Monotone x) (i : Fin d) :
    sortedRootAsc (fromRootsAsc x) i.val = x i := by
  rw [sortedRootAsc, sortedRootsAsc_fromRootsAsc hx, list_getD_eq_getElem (by simp)]; simp

/-- Uniqueness of the nondecreasing ordered root tuple in `P = C c * fromRootsAsc x` (`c ≠ 0`). -/
theorem eq_sortedRootAsc_of_monotone_of_eq_C_mul_fromRootsAsc {d : ℕ} {c : ℝ} {x : Fin d → ℝ}
    (hc : c ≠ 0) (hx : Monotone x) (hP : P = C c * fromRootsAsc x) :
    P.natDegree = d ∧ ∀ i : Fin d, sortedRootAsc P i.val = x i := by
  refine ⟨by rw [hP, natDegree_C_mul hc, natDegree_fromRootsAsc], fun i ↦ ?_⟩
  rw [hP, sortedRootAsc, sortedRootsAsc, roots_C_mul _ hc, ← sortedRootsAsc_def,
    ← sortedRootAsc_def, sortedRootAsc_fromRootsAsc hx]

/-- Sum of the ordered roots of a hyperbolic polynomial equals `P.roots.sum`. -/
theorem sum_sortedRootAsc_eq_sum_roots (hP : IsHyperbolic P) :
    ∑ i : Fin P.natDegree, sortedRootAsc P i.val = P.roots.sum := by
  conv_rhs => rw [eq_C_leadingCoeff_mul_fromRootsAsc_sortedRootAscTuple hP,
    roots_C_mul _ hP.leadingCoeff_ne_zero, roots_fromRootsAsc]
  rw [Multiset.sum_coe, List.sum_ofFn]; rfl
end BasicDefs

/-! ### Algebraic closure properties and nondegenerate affine substitutions -/

section ClosureAndAffine

variable {P Q : ℝ[X]}

/-- Scaling a hyperbolic polynomial by `c ≠ 0` preserves hyperbolicity. -/
theorem IsHyperbolic.C_mul (hP : IsHyperbolic P) {c : ℝ} (hc : c ≠ 0) : IsHyperbolic (C c * P) :=
  ⟨mul_ne_zero (C_ne_zero.mpr hc) hP.ne_zero, hP.splits.C_mul c⟩

/-- For `c ≠ 0`, `C c * P` is hyperbolic if and only if `P` is hyperbolic. -/
theorem isHyperbolic_C_mul_iff {c : ℝ} (hc : c ≠ 0) : IsHyperbolic (C c * P) ↔ IsHyperbolic P :=
  ⟨fun h ↦ by
    have h' := h.C_mul (inv_ne_zero hc)
    rwa [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul] at h', fun h ↦ h.C_mul hc⟩

/-- Scaling a strictly hyperbolic polynomial by `c ≠ 0` preserves strict hyperbolicity. -/
theorem IsStrictlyHyperbolic.C_mul (hP : IsStrictlyHyperbolic P) {c : ℝ} (hc : c ≠ 0) :
    IsStrictlyHyperbolic (C c * P) :=
  ⟨hP.isHyperbolic.C_mul hc, by rw [roots_C_mul P hc]; exact hP.nodup_roots⟩

/-- For `c ≠ 0`, `C c * P` is strictly hyperbolic if and only if `P` is strictly hyperbolic. -/
theorem isStrictlyHyperbolic_C_mul_iff {c : ℝ} (hc : c ≠ 0) :
    IsStrictlyHyperbolic (C c * P) ↔ IsStrictlyHyperbolic P := by
  rw [isStrictlyHyperbolic_iff, isStrictlyHyperbolic_iff, isHyperbolic_C_mul_iff hc,
    roots_C_mul P hc]

@[simp] lemma sortedRootsAsc_C_mul {c : ℝ} (hc : c ≠ 0) (P : ℝ[X]) :
    sortedRootsAsc (C c * P) = sortedRootsAsc P := by simp [sortedRootsAsc, roots_C_mul P hc]

@[simp] lemma sortedRootAsc_C_mul {c : ℝ} (hc : c ≠ 0) (P : ℝ[X]) (i : ℕ) :
    sortedRootAsc (C c * P) i = sortedRootAsc P i := by
  simp [sortedRootAsc, sortedRootsAsc_C_mul hc]

@[simp] lemma criticalPoint_C_mul {c : ℝ} (hc : c ≠ 0) (P : ℝ[X]) (j : ℕ) :
    criticalPoint (C c * P) j = criticalPoint P j := by
  rw [criticalPoint, derivative_C_mul, sortedRootAsc_C_mul hc, criticalPoint]

@[simp] lemma sortedRootsAsc_neg (P : ℝ[X]) : sortedRootsAsc (-P) = sortedRootsAsc P := by
  simp [sortedRootsAsc]

@[simp] lemma sortedRootAsc_neg (P : ℝ[X]) (i : ℕ) : sortedRootAsc (-P) i = sortedRootAsc P i := by
  simp [sortedRootAsc]

@[simp] lemma criticalPoint_neg (P : ℝ[X]) (j : ℕ) : criticalPoint (-P) j = criticalPoint P j := by
  rw [criticalPoint, derivative_neg, sortedRootAsc_neg, criticalPoint]

lemma isHyperbolic_neg_iff : IsHyperbolic (-P) ↔ IsHyperbolic P := by
  simp [isHyperbolic_iff]

lemma isStrictlyHyperbolic_neg_iff :
    IsStrictlyHyperbolic (-P) ↔ IsStrictlyHyperbolic P := by simp [isStrictlyHyperbolic_iff]

/-- The product of two hyperbolic polynomials is hyperbolic. -/
theorem IsHyperbolic.mul (hP : IsHyperbolic P) (hQ : IsHyperbolic Q) : IsHyperbolic (P * Q) :=
  ⟨mul_ne_zero hP.ne_zero hQ.ne_zero, hP.splits.mul hQ.splits⟩

/-- Any nonzero divisor `Q` of a hyperbolic polynomial `P` is hyperbolic. -/
theorem IsHyperbolic.of_dvd (hP : IsHyperbolic P) (hQ : Q ≠ 0) (hdvd : Q ∣ P) : IsHyperbolic Q :=
  ⟨hQ, hP.splits.of_dvd hP.ne_zero hdvd⟩

/-- Any nonzero divisor `Q` of a strictly hyperbolic polynomial `P` is strictly hyperbolic. -/
theorem IsStrictlyHyperbolic.of_dvd (hP : IsStrictlyHyperbolic P) (hQ : Q ≠ 0) (hdvd : Q ∣ P) :
    IsStrictlyHyperbolic Q :=
  ⟨hP.isHyperbolic.of_dvd hQ hdvd,
    Multiset.nodup_of_le (roots.le_of_dvd hP.ne_zero hdvd) hP.nodup_roots⟩

/-- `P * Q` is strictly hyperbolic iff `P` and `Q` are strictly hyperbolic and coprime. -/
theorem isStrictlyHyperbolic_mul_iff :
    IsStrictlyHyperbolic (P * Q) ↔
      IsStrictlyHyperbolic P ∧ IsStrictlyHyperbolic Q ∧ IsCoprime P Q := by
  refine ⟨fun hPQ ↦ ?_, fun ⟨hP, hQ, hcop⟩ ↦ ?_⟩
  · have hP0 := left_ne_zero_of_mul hPQ.ne_zero
    have hQ0 := right_ne_zero_of_mul hPQ.ne_zero
    have hPs := hPQ.of_dvd hP0 (dvd_mul_right P Q)
    refine ⟨hPs, hPQ.of_dvd hQ0 (dvd_mul_left Q P), ?_⟩
    have hdisj := (Multiset.nodup_add.mp (roots_mul hPQ.ne_zero ▸ hPQ.nodup_roots)).2.2
    rw [← EuclideanDomain.gcd_isUnit_iff]; by_contra hnu
    have hdvdP := EuclideanDomain.gcd_dvd_left P Q; have hdvdQ := EuclideanDomain.gcd_dvd_right P Q
    have hgcdH := hPs.isHyperbolic.of_dvd (fun h0 ↦ hP0 (zero_dvd_iff.mp (h0 ▸ hdvdP))) hdvdP
    obtain ⟨r, hr⟩ := hgcdH.splits.exists_eval_eq_zero (mt isUnit_iff_degree_eq_zero.mpr hnu)
    exact Multiset.disjoint_left.mp hdisj
      ((mem_roots hP0).mpr (dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr hr).trans hdvdP)))
      ((mem_roots hQ0).mpr (dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr hr).trans hdvdQ)))
  · have hPQh := hP.isHyperbolic.mul hQ.isHyperbolic; refine ⟨hPQh, ?_⟩
    rw [roots_mul hPQh.ne_zero, Multiset.nodup_add]
    refine ⟨hP.nodup_roots, hQ.nodup_roots, Multiset.disjoint_left.mpr fun {r} hrP hrQ ↦ ?_⟩
    rcases hcop with ⟨u, v, huv⟩; have h1 := congrArg (fun p : ℝ[X] ↦ p.eval r) huv
    simp [((mem_roots hP.ne_zero).mp hrP).eq_zero, ((mem_roots hQ.ne_zero).mp hrQ).eq_zero] at h1

/-- Affine substitution `P.affineComp a b = P(a X + b)` of a real polynomial `P`. -/
@[expose] noncomputable def affineComp (P : ℝ[X]) (a b : ℝ) : ℝ[X] := P.comp (C a * X + C b)

lemma affineComp_def (P : ℝ[X]) (a b : ℝ) : affineComp P a b = P.comp (C a * X + C b) := rfl

@[simp, grind =] lemma eval_affineComp (P : ℝ[X]) (a b u : ℝ) :
    (affineComp P a b).eval u = P.eval (a * u + b) := by simp [affineComp, eval_comp]

/-- Chain rule for formal differentiation of `P.affineComp a b`. -/
theorem derivative_affineComp (P : ℝ[X]) (a b : ℝ) :
    (affineComp P a b).derivative = C a * affineComp P.derivative a b := by
  rw [affineComp, affineComp, derivative_comp]; simp

private lemma natDegree_C_mul_X_add_C {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    (C a * X + C b).natDegree = 1 := by rw [natDegree_add_C, natDegree_C_mul ha, natDegree_X]

private lemma leadingCoeff_C_mul_X_add_C {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    (C a * X + C b).leadingCoeff = a := by rw [leadingCoeff, natDegree_C_mul_X_add_C ha b]; simp

/-- Nondegenerate affine substitution `P(a X + b)` (`a ≠ 0`) preserves `natDegree`. -/
theorem natDegree_affineComp (P : ℝ[X]) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    (affineComp P a b).natDegree = P.natDegree := by
  rw [affineComp, natDegree_comp, natDegree_C_mul_X_add_C ha b, mul_one]

/-- Leading coefficient of `P(a X + b)` for `a ≠ 0`. -/
theorem leadingCoeff_affineComp (P : ℝ[X]) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    (affineComp P a b).leadingCoeff = P.leadingCoeff * a ^ P.natDegree := by
  rw [affineComp, leadingCoeff_comp (by rw [natDegree_C_mul_X_add_C ha b]; exact one_ne_zero),
    leadingCoeff_C_mul_X_add_C ha b]

/-- For `a ≠ 0`, `P(a X + b)` is hyperbolic if and only if `P` is hyperbolic. -/
theorem isHyperbolic_affineComp_iff {a : ℝ} (ha : a ≠ 0) {b : ℝ} :
    IsHyperbolic (affineComp P a b) ↔ IsHyperbolic P := by
  have hne : affineComp P a b ≠ 0 ↔ P ≠ 0 := by
    rw [← leadingCoeff_ne_zero, leadingCoeff_affineComp P ha b, mul_ne_zero_iff,
      leadingCoeff_ne_zero, and_iff_left (pow_ne_zero _ ha)]
  rw [isHyperbolic_iff, isHyperbolic_iff, hne, affineComp,
    ← splits_iff_comp_splits_of_natDegree_eq_one (natDegree_C_mul_X_add_C ha b)]

private lemma roots_affineComp {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    (affineComp P a b).roots = P.roots.map fun t ↦ (t - b) / a := by
  rw [affineComp, roots_comp_C_mul_X_add_C P a b (IsUnit.mk0 a ha)]
  exact Multiset.map_congr rfl fun t _ ↦ by simp [div_eq_inv_mul]

/-- For `a ≠ 0`, `P(a X + b)` is strictly hyperbolic if and only if `P` is strictly hyperbolic. -/
theorem isStrictlyHyperbolic_affineComp_iff {a : ℝ} (ha : a ≠ 0) {b : ℝ} :
    IsStrictlyHyperbolic (affineComp P a b) ↔ IsStrictlyHyperbolic P := by
  have hinj : Function.Injective fun t : ℝ ↦ (t - b) / a := fun x y hxy ↦ by
    have := congrArg (· * a + b) hxy; dsimp at this
    rwa [div_mul_cancel₀ _ ha, div_mul_cancel₀ _ ha, sub_add_cancel, sub_add_cancel] at this
  rw [isStrictlyHyperbolic_iff, isStrictlyHyperbolic_iff, isHyperbolic_affineComp_iff ha,
    roots_affineComp ha b, Multiset.nodup_map_iff_of_injective hinj]

private lemma sortedRootsAsc_affineComp_of_pos (P : ℝ[X]) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    sortedRootsAsc (affineComp P a b) = (sortedRootsAsc P).map fun t ↦ (t - b) / a := by
  refine sort_le_eq_of_pairwise ?_ ((pairwise_le_sortedRootsAsc P).map _ fun _ _ hxy ↦
    div_le_div_of_nonneg_right (sub_le_sub_right hxy b) ha.le)
  rw [roots_affineComp ha.ne' b, ← coe_sortedRootsAsc P, Multiset.map_coe]

private lemma sortedRootsAsc_affineComp_of_neg (P : ℝ[X]) {a : ℝ} (ha : a < 0) (b : ℝ) :
    sortedRootsAsc (affineComp P a b) = (sortedRootsAsc P).reverse.map fun t ↦ (t - b) / a := by
  refine sort_le_eq_of_pairwise ?_ ((List.pairwise_reverse.mpr
    ((pairwise_le_sortedRootsAsc P).imp fun h ↦ h)).map _ fun _ _ hxy ↦ by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonpos_right (sub_le_sub_right hxy b) (inv_nonpos.mpr ha.le))
  rw [roots_affineComp ha.ne b, ← Multiset.map_coe, Multiset.coe_reverse, coe_sortedRootsAsc]

/-- Order-preserving transformation of ordered roots under `P(a X + b)` when `0 < a`. -/
theorem sortedRootAsc_affineComp_of_pos (hP : IsHyperbolic P) {a : ℝ} (ha : 0 < a) (b : ℝ) {i : ℕ}
    (hi : i < P.natDegree) : sortedRootAsc (affineComp P a b) i = (sortedRootAsc P i - b) / a := by
  have hi' : i < (sortedRootsAsc P).length := by rwa [length_sortedRootsAsc_of_isHyperbolic hP]
  rw [sortedRootAsc, sortedRootsAsc_affineComp_of_pos P ha b,
    list_getD_eq_getElem (by simpa using hi'), List.getElem_map, sortedRootAsc_eq_getElem hi']

/-- Order-reversing transformation of ordered roots under `P(a X + b)` when `a < 0`. -/
theorem sortedRootAsc_affineComp_of_neg (hP : IsHyperbolic P) {a : ℝ} (ha : a < 0) (b : ℝ) {i : ℕ}
    (hi : i < P.natDegree) :
    sortedRootAsc (affineComp P a b) i = (sortedRootAsc P (P.natDegree - 1 - i) - b) / a := by
  have hlen := length_sortedRootsAsc_of_isHyperbolic hP
  have hrev_len : (sortedRootsAsc P).reverse.length = P.natDegree := by simp [hlen]
  have hi_rev : i < ((sortedRootsAsc P).reverse.map fun t ↦ (t - b) / a).length := by
    simp [hlen, hi]
  rw [sortedRootAsc, sortedRootsAsc_affineComp_of_neg P ha b, list_getD_eq_getElem hi_rev,
    List.getElem_map, List.getElem_reverse (by omega), ← sortedRootAsc_eq_getElem (by omega)]
  congr 3; omega

end ClosureAndAffine

/-! ### Logarithmic-derivative expansion, strict decrease, and endpoint blowup -/

section LogDerivExpansion

variable {P : ℝ[X]}

/-- Formal derivative identity expanding `P.derivative` over its ordered roots. -/
theorem derivative_eq_leadingCoeff_mul_sum_prod_erase (hP : IsHyperbolic P) :
    P.derivative = C P.leadingCoeff *
      ∑ i : Fin P.natDegree, ∏ k ∈ Finset.univ.erase i, (X - C (sortedRootAsc P k.val)) := by
  conv_lhs => rw [eq_C_leadingCoeff_mul_fromRootsAsc_sortedRootAscTuple hP]
  rw [derivative_C_mul, derivative_fromRootsAsc]; rfl

/-- Partial-fraction expansion of `P'(u) / P(u)` over the ordered roots of `P` at `P.eval u ≠ 0`. -/
theorem eval_derivative_div_eval_eq_sum_sortedRootAsc (hP : IsHyperbolic P) {u : ℝ}
    (hu : P.eval u ≠ 0) :
    P.derivative.eval u / P.eval u = ∑ i : Fin P.natDegree, 1 / (u - sortedRootAsc P i.val) := by
  rw [hP.splits.eval_derivative_div_eval_of_ne_zero hu]
  conv_lhs => enter [1, 2]; rw [eq_C_leadingCoeff_mul_fromRootsAsc_sortedRootAscTuple hP,
    roots_C_mul _ hP.leadingCoeff_ne_zero, roots_fromRootsAsc]
  rw [Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]; rfl

private lemma sub_sortedRootAsc_ne_zero_of_eval_ne_zero (hP : IsHyperbolic P) {u : ℝ}
    (hu : P.eval u ≠ 0) (i : Fin P.natDegree) : u - sortedRootAsc P i.val ≠ 0 := fun h0 ↦ hu <| by
  rw [eval_eq_leadingCoeff_mul_prod_sortedRootAsc hP u]
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) h0)

private lemma hasDerivAt_one_div_sub_const {c u : ℝ} (hne : u - c ≠ 0) :
    HasDerivAt (fun t ↦ 1 / (t - c)) (-(1 / (u - c) ^ 2)) u := by
  convert ((hasDerivAt_id' u).sub_const c).inv hne using 1; · ext t; exact one_div (t - c)
  ring

/-- Analytic derivative of `t ↦ P.derivative.eval t / P.eval t` at any `u` with `P.eval u ≠ 0`. -/
theorem hasDerivAt_eval_derivative_div_eval (hP : IsHyperbolic P) {u : ℝ} (hu : P.eval u ≠ 0) :
    HasDerivAt (fun t ↦ P.derivative.eval t / P.eval t)
      (- ∑ i : Fin P.natDegree, 1 / (u - sortedRootAsc P i.val) ^ 2) u := by
  have hsum : HasDerivAt (fun t ↦ ∑ i : Fin P.natDegree, 1 / (t - sortedRootAsc P i.val))
      (- ∑ i : Fin P.natDegree, 1 / (u - sortedRootAsc P i.val) ^ 2) u := by
    rw [← Finset.sum_neg_distrib]; exact HasDerivAt.fun_sum fun i _ ↦
      hasDerivAt_one_div_sub_const (sub_sortedRootAsc_ne_zero_of_eval_ne_zero hP hu i)
  exact hsum.congr_of_eventuallyEq (((P.hasDerivAt u).continuousAt.eventually_ne hu).mono
    fun t ht ↦ eval_derivative_div_eval_eq_sum_sortedRootAsc hP ht)

/-- For hyperbolic `P` of degree `≥ 1`, `deriv (P' / P) u < 0` whenever `P.eval u ≠ 0`. -/
theorem deriv_eval_derivative_div_eval_neg (hP : IsHyperbolic P) (hd : 1 ≤ P.natDegree) {u : ℝ}
    (hu : P.eval u ≠ 0) : deriv (fun t ↦ P.derivative.eval t / P.eval t) u < 0 := by
  rw [(hasDerivAt_eval_derivative_div_eval hP hu).deriv, neg_lt_zero]
  have hne := sub_sortedRootAsc_ne_zero_of_eval_ne_zero hP hu ⟨0, hd⟩
  exact Finset.sum_pos' (fun _ _ ↦ by positivity) ⟨⟨0, hd⟩, Finset.mem_univ _, by positivity⟩

/-- Strict decrease of `P' / P` on any convex root-free set `s ⊆ ℝ` when `1 ≤ P.natDegree`. -/
theorem strictAntiOn_eval_derivative_div_eval (hP : IsHyperbolic P) (hd : 1 ≤ P.natDegree)
    {s : Set ℝ} (hs : Convex ℝ s) (hno : ∀ t ∈ s, P.eval t ≠ 0) :
    StrictAntiOn (fun t ↦ P.derivative.eval t / P.eval t) s :=
  strictAntiOn_of_deriv_neg hs (P.derivative.differentiable.continuous.continuousOn.div
    P.differentiable.continuous.continuousOn hno)
    fun t ht ↦ deriv_eval_derivative_div_eval_neg hP hd (hno t (interior_subset ht))

/-- A hyperbolic polynomial has no roots strictly between `x_j` and `x_{j+1}`. -/
theorem eval_ne_zero_of_mem_Ioo_sortedRootAsc (hP : IsHyperbolic P) {j : ℕ}
    (hj : j + 1 < P.natDegree) {u : ℝ} (hu₁ : sortedRootAsc P j < u)
    (hu₂ : u < sortedRootAsc P (j + 1)) : P.eval u ≠ 0 := by
  rw [eval_eq_leadingCoeff_mul_prod_sortedRootAsc hP u]
  refine mul_ne_zero hP.leadingCoeff_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
  by_cases hij : i.val ≤ j
  · linarith [sortedRootAsc_monotone hP hij (by omega)]
  · linarith [sortedRootAsc_monotone hP (show j + 1 ≤ i.val by omega) i.isLt]

/-- Strict decrease of `P' / P` on `(P.sortedRootAsc j, P.sortedRootAsc (j + 1))`. -/
theorem strictAntiOn_eval_derivative_div_eval_Ioo (hP : IsHyperbolic P) {j : ℕ}
    (hj : j + 1 < P.natDegree) : StrictAntiOn (fun t ↦ P.derivative.eval t / P.eval t)
      (Set.Ioo (sortedRootAsc P j) (sortedRootAsc P (j + 1))) :=
  strictAntiOn_eval_derivative_div_eval hP (by omega) (convex_Ioo _ _) fun _ ht ↦
    eval_ne_zero_of_mem_Ioo_sortedRootAsc hP hj ht.1 ht.2

/-- Right-endpoint blowup: `P'(u) / P(u) → +∞` as `u ↓ P.sortedRootAsc j` when `x_j < x_{j+1}`. -/
theorem tendsto_logDeriv_nhdsGT_sortedRootAsc (hP : IsHyperbolic P) {j : ℕ}
    (hj : j + 1 < P.natDegree) (hlt : sortedRootAsc P j < sortedRootAsc P (j + 1)) :
    Filter.Tendsto (fun u ↦ P.derivative.eval u / P.eval u)
      (nhdsWithin (sortedRootAsc P j) (Set.Ioi (sortedRootAsc P j))) Filter.atTop := by
  classical
  set a := sortedRootAsc P j
  set A : Finset (Fin P.natDegree) := Finset.univ.filter fun i ↦ sortedRootAsc P i.val = a
  set B : Finset (Fin P.natDegree) := Finset.univ.filter fun i ↦ sortedRootAsc P i.val ≠ a
  have hB_deriv : HasDerivAt (fun u ↦ ∑ i ∈ B, 1 / (u - sortedRootAsc P i.val))
      (∑ i ∈ B, -(1 / (a - sortedRootAsc P i.val) ^ 2)) a := HasDerivAt.fun_sum fun i hi ↦
    hasDerivAt_one_div_sub_const (sub_ne_zero.mpr (Ne.symm (Finset.mem_filter.mp hi).2))
  refine Filter.tendsto_atTop_mono' _ ?_ ((tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
    ⟨by have ht := ((hasDerivAt_id' a).sub_const a).continuousAt.continuousWithinAt
          (s := Set.Ioi a).tendsto; rwa [sub_self] at ht,
      by filter_upwards [self_mem_nhdsWithin] with u hu using Set.mem_Ioi.mpr (sub_pos.mpr hu)⟩
    )).atTop_add hB_deriv.continuousAt.continuousWithinAt.tendsto)
  filter_upwards [Ioo_mem_nhdsGT hlt] with u hu
  rw [eval_derivative_div_eval_eq_sum_sortedRootAsc hP
    (eval_ne_zero_of_mem_Ioo_sortedRootAsc hP hj hu.1 hu.2),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin P.natDegree ↦
      sortedRootAsc P i.val = a)]
  have hsumA : ∑ i ∈ A, 1 / (u - sortedRootAsc P i.val) = (A.card : ℝ) * (u - a)⁻¹ := by
    rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2, one_div]]; simp
  have hA_pos : 1 ≤ (A.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨(⟨j, by omega⟩ : Fin P.natDegree), by simp [A, a]⟩
  rw [hsumA]; dsimp only [Function.comp_apply]; nlinarith [inv_nonneg.mpr (sub_pos.mpr hu.1).le]

/-- Left-endpoint blowup: `P'(u) / P(u) → -∞` as `u ↑ P.sortedRootAsc (j + 1)` for
`x_j < x_{j+1}`. -/
theorem tendsto_logDeriv_nhdsLT_sortedRootAsc_succ (hP : IsHyperbolic P) {j : ℕ}
    (hj : j + 1 < P.natDegree) (hlt : sortedRootAsc P j < sortedRootAsc P (j + 1)) :
    Filter.Tendsto (fun u ↦ P.derivative.eval u / P.eval u)
      (nhdsWithin (sortedRootAsc P (j + 1)) (Set.Iio (sortedRootAsc P (j + 1)))) Filter.atBot := by
  set Q := affineComp P (-1) 0; have hneg1 : (-1 : ℝ) < 0 := by norm_num
  have hQ : IsHyperbolic Q := (isHyperbolic_affineComp_iff hneg1.ne).mpr hP
  set k := P.natDegree - 2 - j
  have hk : k + 1 < Q.natDegree := by rw [natDegree_affineComp P hneg1.ne 0]; omega
  have hQk : sortedRootAsc Q k = -sortedRootAsc P (j + 1) := by
    rw [sortedRootAsc_affineComp_of_neg hP hneg1 0 (by omega),
      show P.natDegree - 1 - k = j + 1 by omega]; ring
  have hQk1 : sortedRootAsc Q (k + 1) = -sortedRootAsc P j := by
    rw [sortedRootAsc_affineComp_of_neg hP hneg1 0 (by omega),
      show P.natDegree - 1 - (k + 1) = j by omega]; ring
  have ht := tendsto_logDeriv_nhdsGT_sortedRootAsc hQ hk (by linarith); rw [hQk] at ht
  refine (Filter.tendsto_neg_atTop_atBot.comp (ht.comp (tendsto_nhdsWithin_iff.mpr
    ⟨continuous_neg.continuousAt.continuousWithinAt,
      by filter_upwards [self_mem_nhdsWithin] with u hu using Set.mem_Ioi.mpr (neg_lt_neg hu)⟩
    ))).congr fun u ↦ ?_
  simp only [Function.comp_apply, Q, derivative_affineComp, eval_mul, eval_C, eval_affineComp,
    neg_one_mul, neg_neg, add_zero, neg_div]
end LogDerivExpansion

/-! ### Multiplicity drop, derivative hyperbolicity, and Rolle interlacing -/

section RolleInterlacing

variable {P : ℝ[X]}

/-- Multiplicity drop at every real root `r` of a nonzero polynomial `P : ℝ[X]`. -/
theorem rootMultiplicity_derivative_of_pos (hP : P ≠ 0) {r : ℝ} (hr : 1 ≤ P.rootMultiplicity r) :
    P.derivative.rootMultiplicity r = P.rootMultiplicity r - 1 :=
  derivative_rootMultiplicity_of_root ((rootMultiplicity_pos hP).mp hr)

private lemma count_ofFn_eq_card_filter {d : ℕ} (f : Fin d → ℝ) (z : ℝ) :
    (List.ofFn f : Multiset ℝ).count z = (Finset.univ.filter fun i : Fin d ↦ f i = z).card := by
  classical
  let F : Finset (Fin d) := ⟨↑(List.finRange d), Multiset.coe_nodup.mpr (List.nodup_finRange d)⟩
  have hF : F = Finset.univ := Finset.eq_univ_iff_forall.mpr fun i ↦
    Multiset.mem_coe.mpr (List.mem_finRange i)
  have hval : (List.ofFn f : Multiset ℝ) = Finset.univ.val.map f := by
    rw [List.ofFn_eq_map, ← Multiset.map_coe, ← hF]
  rw [hval, Multiset.count_map, Finset.card_def, Finset.filter_val]; congr 2; ext i; exact eq_comm

private theorem exists_rolle_tuple (hP : IsHyperbolic P) (hd : 1 ≤ P.natDegree) :
    IsHyperbolic P.derivative ∧ (∀ r ∉ P.roots, P.derivative.roots.count r ≤ 1) ∧
      ∀ (j : ℕ), j + 1 < P.natDegree →
        sortedRootAsc P j ≤ criticalPoint P j ∧ criticalPoint P j ≤ sortedRootAsc P (j + 1) ∧
        (sortedRootAsc P j < sortedRootAsc P (j + 1) →
          sortedRootAsc P j < criticalPoint P j ∧ criticalPoint P j < sortedRootAsc P (j + 1)) := by
  classical
  have hd_ne : P.derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
  have hex : ∀ j : Fin (P.natDegree - 1), ∃ c : ℝ,
      sortedRootAsc P j.val ≤ c ∧ c ≤ sortedRootAsc P (j.val + 1) ∧
      (sortedRootAsc P j.val = sortedRootAsc P (j.val + 1) → c = sortedRootAsc P j.val) ∧
      (sortedRootAsc P j.val < sortedRootAsc P (j.val + 1) →
        sortedRootAsc P j.val < c ∧ c < sortedRootAsc P (j.val + 1) ∧ P.derivative.eval c = 0) :=
    fun j ↦ (eq_or_lt_of_le (sortedRootAsc_monotone hP (Nat.le_succ j.val) (by omega))).elim
      (fun heq ↦ ⟨sortedRootAsc P j.val, le_rfl, heq.le, fun _ ↦ rfl, fun h ↦ absurd heq h.ne⟩)
      fun hlt ↦ by
        obtain ⟨c, ⟨hc₁, hc₂⟩, hc0⟩ := exists_hasDerivAt_eq_zero hlt
          P.differentiable.continuous.continuousOn
          ((isRoot_sortedRootAsc hP (i := j.val) (by omega)).eq_zero.trans
            (isRoot_sortedRootAsc hP (i := j.val + 1) (by omega)).eq_zero.symm)
          fun u _ ↦ P.hasDerivAt u
        exact ⟨c, hc₁.le, hc₂.le, fun h ↦ absurd h hlt.ne, fun _ ↦ ⟨hc₁, hc₂, hc0⟩⟩
  choose y hy using hex
  have hy_mono : Monotone y := fun j₁ j₂ hj ↦ (eq_or_lt_of_le hj).elim (fun h ↦ h ▸ le_rfl)
    fun hlt ↦ (hy j₁).2.1.trans ((sortedRootAsc_monotone hP (Nat.succ_le_of_lt hlt)
      (by omega)).trans (hy j₂).1)
  have hnot_mem : ∀ z ∉ P.roots, (List.ofFn y : Multiset ℝ).count z ≤ 1 ∧
      ((List.ofFn y : Multiset ℝ).count z = 0 ∨ z ∈ P.derivative.roots) := fun z hz ↦ by
    rw [count_ofFn_eq_card_filter]
    set J := Finset.univ.filter fun j : Fin (P.natDegree - 1) ↦ y j = z
    rcases J.eq_empty_or_nonempty with hJ | ⟨j₀, hj₀⟩; · simp [hJ]
    have hlt_of : ∀ j ∈ J, sortedRootAsc P j.val < y j ∧ y j < sortedRootAsc P (j.val + 1) ∧
        P.derivative.eval (y j) = 0 := fun j hj ↦ (hy j).2.2.2 <| lt_of_le_of_ne
      (sortedRootAsc_monotone hP (Nat.le_succ j.val) (by omega)) fun heq ↦ hz <| by
        rw [← (Finset.mem_filter.mp hj).2, (hy j).2.2.1 heq]
        exact sortedRootAsc_mem_roots hP (by omega)
    have hsub : J ⊆ {j₀} := fun j hj ↦ Finset.mem_singleton.mpr <| by
      have hyj := (Finset.mem_filter.mp hj).2; have hyj₀ := (Finset.mem_filter.mp hj₀).2
      rcases lt_trichotomy j j₀ with hlt | rfl | hgt
      · linarith [(hlt_of j hj).2.1, (hlt_of j₀ hj₀).1,
          sortedRootAsc_monotone hP (Nat.succ_le_of_lt hlt) (by omega)]
      · rfl
      · linarith [(hlt_of j₀ hj₀).2.1, (hlt_of j hj).1,
          sortedRootAsc_monotone hP (Nat.succ_le_of_lt hgt) (by omega)]
    exact ⟨Finset.card_le_card hsub, Or.inr ((mem_roots hd_ne).mpr
      ((Finset.mem_filter.mp hj₀).2 ▸ (hlt_of j₀ hj₀).2.2))⟩
  have hle_roots : (List.ofFn y : Multiset ℝ) ≤ P.derivative.roots :=
    Multiset.le_iff_count.mpr fun z ↦ by
      by_cases hz : z ∈ P.roots
      · rw [count_ofFn_eq_card_filter]
        set J := Finset.univ.filter fun j : Fin (P.natDegree - 1) ↦ y j = z
        rcases J.eq_empty_or_nonempty with hJ | hJ; · simp [hJ]
        have hJ_eq : ∀ j ∈ J, sortedRootAsc P j.val = z ∧ sortedRootAsc P (j.val + 1) = z := by
          intro j hj; have hyj := (Finset.mem_filter.mp hj).2
          have hnlt : ¬ sortedRootAsc P j.val < sortedRootAsc P (j.val + 1) := fun hlt ↦
            eval_ne_zero_of_mem_Ioo_sortedRootAsc hP (by omega) (hyj ▸ ((hy j).2.2.2 hlt).1)
              (hyj ▸ ((hy j).2.2.2 hlt).2.1) ((mem_roots hP.ne_zero).mp hz).eq_zero
          have heq := le_antisymm (sortedRootAsc_monotone hP (Nat.le_succ j.val) (by omega))
            (not_lt.mp hnlt)
          have h1 : sortedRootAsc P j.val = z := ((hy j).2.2.1 heq).symm.trans hyj
          exact ⟨h1, heq.symm.trans h1⟩
        set Iz := Finset.univ.filter fun i : Fin P.natDegree ↦ sortedRootAsc P i.val = z
        have hIz_card : Iz.card = P.rootMultiplicity z := by
          have hrootsP : P.roots = (List.ofFn (sortedRootAscTuple P) : Multiset ℝ) := by
            conv_lhs => rw [eq_C_leadingCoeff_mul_fromRootsAsc_sortedRootAscTuple hP,
              roots_C_mul _ hP.leadingCoeff_ne_zero, roots_fromRootsAsc]
          rw [← count_roots, hrootsP, count_ofFn_eq_card_filter]; rfl
        let jmax := J.max' hJ; let itop : Fin P.natDegree := ⟨jmax.val + 1, by omega⟩
        have hitop : itop ∈ Iz := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (hJ_eq jmax (Finset.max'_mem J hJ)).2⟩
        let ι : Fin (P.natDegree - 1) → Fin P.natDegree := fun j ↦ ⟨j.val, by omega⟩
        have hsub : J.image ι ⊆ Iz.erase itop := fun i hi ↦ by
          obtain ⟨j, hjJ, rfl⟩ := Finset.mem_image.mp hi
          have hjle : j ≤ jmax := Finset.le_max' J j hjJ
          exact Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp [ι, itop]; omega),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hJ_eq j hjJ).1⟩⟩
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.ext (Fin.mk.inj h)),
          Finset.card_erase_of_mem hitop] at h1
        have hm1 : 1 ≤ P.rootMultiplicity z := count_roots P ▸ Multiset.count_pos.mpr hz
        rw [count_roots, rootMultiplicity_derivative_of_pos hP.ne_zero hm1]; omega
      · rcases (hnot_mem z hz).2 with h0 | hmem; · omega
        exact (hnot_mem z hz).1.trans (Multiset.count_pos.mpr hmem)
  have hcard_le := (card_roots' P.derivative).trans_eq (natDegree_derivative P)
  have heq_roots : P.derivative.roots = (List.ofFn y : Multiset ℝ) :=
    (Multiset.eq_of_le_of_card_le hle_roots (by simp [hcard_le])).symm
  have hsort : sortedRootsAsc P.derivative = List.ofFn y :=
    sort_le_eq_of_pairwise heq_roots.symm (List.pairwise_ofFn.mpr fun _ _ hij ↦ hy_mono hij.le)
  have hcp : ∀ (j : ℕ) (hj : j + 1 < P.natDegree), criticalPoint P j = y ⟨j, by omega⟩ :=
    fun j hj ↦ by
      rw [criticalPoint, sortedRootAsc, hsort, list_getD_eq_getElem (by simp; omega)]; simp
  refine ⟨⟨hd_ne, splits_iff_card_roots.mpr ?_⟩,
    fun r hr ↦ heq_roots ▸ (hnot_mem r hr).1, fun j hj ↦ ?_⟩
  · rw [heq_roots, Multiset.coe_card, List.length_ofFn, natDegree_derivative]
  · rw [hcp j hj]; exact ⟨(hy ⟨j, by omega⟩).1, (hy ⟨j, by omega⟩).2.1, fun hlt ↦
      ⟨((hy ⟨j, by omega⟩).2.2.2 hlt).1, ((hy ⟨j, by omega⟩).2.2.2 hlt).2.1⟩⟩

/-- The derivative `P.derivative` of a hyperbolic polynomial `P` of degree `≥ 1` is hyperbolic. -/
theorem IsHyperbolic.derivative (hP : IsHyperbolic P) (hd : 1 ≤ P.natDegree) :
    IsHyperbolic P.derivative := (exists_rolle_tuple hP hd).1

/-- Degree of the derivative of a hyperbolic polynomial of degree `≥ 1`. -/
theorem natDegree_derivative_of_isHyperbolic (hP : IsHyperbolic P) (hd : 1 ≤ P.natDegree) :
    P.derivative.natDegree = P.natDegree - 1 := by
  rw [← (hP.derivative hd).card_roots_eq_natDegree, (hP.derivative hd).card_roots_eq_natDegree,
    natDegree_derivative]

/-- For hyperbolic `P` of degree `≥ 1`, `P.derivative` is strictly hyperbolic iff all real root
multiplicities of `P` are `≤ 2`. -/
theorem isStrictlyHyperbolic_derivative_iff (hP : IsHyperbolic P) (hd : 1 ≤ P.natDegree) :
    IsStrictlyHyperbolic P.derivative ↔ ∀ r : ℝ, P.rootMultiplicity r ≤ 2 := by
  obtain ⟨hdH, hnot, _⟩ := exists_rolle_tuple hP hd
  rw [isStrictlyHyperbolic_iff_rootMultiplicity_le_one, and_iff_right hdH]
  refine ⟨fun h r ↦ ?_, fun h r ↦ ?_⟩
  · by_cases hr : 1 ≤ P.rootMultiplicity r
    · have := rootMultiplicity_derivative_of_pos hP.ne_zero hr; have := h r; omega
    · omega
  · by_cases hr : r ∈ P.roots
    · have hm1 : 1 ≤ P.rootMultiplicity r := count_roots P ▸ Multiset.count_pos.mpr hr
      rw [rootMultiplicity_derivative_of_pos hP.ne_zero hm1]; have := h r; omega
    · rw [← count_roots]; exact hnot r hr

/-- The derivative of a strictly hyperbolic polynomial of degree `≥ 1` is strictly hyperbolic. -/
theorem IsStrictlyHyperbolic.derivative (hP : IsStrictlyHyperbolic P) (hd : 1 ≤ P.natDegree) :
    IsStrictlyHyperbolic P.derivative :=
  (isStrictlyHyperbolic_derivative_iff hP.isHyperbolic hd).mpr fun r ↦
    ((isStrictlyHyperbolic_iff_rootMultiplicity_le_one.mp hP).2 r).trans (by omega)

/-- Every strictly hyperbolic polynomial is coprime to its formal derivative in `ℝ[X]`. -/
theorem IsStrictlyHyperbolic.isCoprime_derivative (hP : IsStrictlyHyperbolic P) :
    IsCoprime P P.derivative := (nodup_roots_iff_of_splits hP.ne_zero hP.splits).mp hP.nodup_roots

/-- Order-preserving transformation of ordered critical points under `P(a X + b)` when `0 < a`. -/
theorem criticalPoint_affineComp_of_pos (hP : IsHyperbolic P) {a : ℝ} (ha : 0 < a) (b : ℝ) {j : ℕ}
    (hj : j + 1 < P.natDegree) :
    criticalPoint (affineComp P a b) j = (criticalPoint P j - b) / a := by
  have hdP' := hP.derivative (by omega)
  rw [criticalPoint, derivative_affineComp, sortedRootAsc_C_mul ha.ne',
    sortedRootAsc_affineComp_of_pos hdP' ha b (by rw [natDegree_derivative]; omega), criticalPoint]

/-- Order-reversing transformation of ordered critical points under `P(a X + b)` when `a < 0`. -/
theorem criticalPoint_affineComp_of_neg (hP : IsHyperbolic P) {a : ℝ} (ha : a < 0) (b : ℝ) {j : ℕ}
    (hj : j + 1 < P.natDegree) :
    criticalPoint (affineComp P a b) j = (criticalPoint P (P.natDegree - 2 - j) - b) / a := by
  have hdP' := hP.derivative (by omega)
  rw [criticalPoint, derivative_affineComp, sortedRootAsc_C_mul ha.ne,
    sortedRootAsc_affineComp_of_neg hdP' ha b (by rw [natDegree_derivative]; omega),
    natDegree_derivative, criticalPoint]; congr 3

/-- Indexing `criticalPoint` within `0 ≤ i ≤ j` and `j + 1 < P.natDegree` is nondecreasing. -/
theorem criticalPoint_monotone (hP : IsHyperbolic P) {i j : ℕ} (hij : i ≤ j)
    (hj : j + 1 < P.natDegree) : criticalPoint P i ≤ criticalPoint P j :=
  sortedRootAsc_monotone (hP.derivative (by omega)) hij (by rw [natDegree_derivative]; omega)

/-- The critical point tuple `P.criticalPointTuple` of a hyperbolic polynomial `P` is monotone. -/
theorem monotone_criticalPointTuple (hP : IsHyperbolic P) : Monotone (criticalPointTuple P) :=
  fun _ j hij ↦ criticalPoint_monotone hP hij (by omega)

/-- For strictly hyperbolic `P`, `criticalPoint` is strictly increasing on `i < j`,
`j + 1 < P.natDegree`. -/
theorem criticalPoint_strictMono_of_isStrictlyHyperbolic (hP : IsStrictlyHyperbolic P) {i j : ℕ}
    (hij : i < j) (hj : j + 1 < P.natDegree) : criticalPoint P i < criticalPoint P j :=
  sortedRootAsc_strictMono_of_isStrictlyHyperbolic (hP.derivative (by omega)) hij
    (by rw [natDegree_derivative]; omega)

/-- Weak Rolle lower bound: `x_j ≤ ξ_j` for every `j + 1 < P.natDegree`. -/
theorem sortedRootAsc_le_criticalPoint (hP : IsHyperbolic P) {j : ℕ} (hj : j + 1 < P.natDegree) :
    sortedRootAsc P j ≤ criticalPoint P j := ((exists_rolle_tuple hP (by omega)).2.2 j hj).1

/-- Weak Rolle upper bound: `ξ_j ≤ x_{j+1}` for every `j + 1 < P.natDegree`. -/
theorem criticalPoint_le_sortedRootAsc_succ (hP : IsHyperbolic P) {j : ℕ}
    (hj : j + 1 < P.natDegree) :
    criticalPoint P j ≤ sortedRootAsc P (j + 1) := ((exists_rolle_tuple hP (by omega)).2.2 j hj).2.1

/-- Strict Rolle lower bound: when `x_j < x_{j+1}`, one has `x_j < ξ_j`. -/
theorem sortedRootAsc_lt_criticalPoint (hP : IsHyperbolic P) {j : ℕ} (hj : j + 1 < P.natDegree)
    (hlt : sortedRootAsc P j < sortedRootAsc P (j + 1)) : sortedRootAsc P j < criticalPoint P j :=
  (((exists_rolle_tuple hP (by omega)).2.2 j hj).2.2 hlt).1

/-- Strict Rolle upper bound: when `x_j < x_{j+1}`, one has `ξ_j < x_{j+1}`. -/
theorem criticalPoint_lt_sortedRootAsc_succ (hP : IsHyperbolic P) {j : ℕ} (hj : j + 1 < P.natDegree)
    (hlt : sortedRootAsc P j < sortedRootAsc P (j + 1)) :
    criticalPoint P j < sortedRootAsc P (j + 1) :=
  (((exists_rolle_tuple hP (by omega)).2.2 j hj).2.2 hlt).2

/-- For strictly hyperbolic `P`, `x_j < ξ_j` holds for every `j + 1 < P.natDegree`. -/
theorem IsStrictlyHyperbolic.sortedRootAsc_lt_criticalPoint (hP : IsStrictlyHyperbolic P) {j : ℕ}
    (hj : j + 1 < P.natDegree) : sortedRootAsc P j < criticalPoint P j :=
  PaperLib.Polynomial.sortedRootAsc_lt_criticalPoint hP.isHyperbolic hj
    (sortedRootAsc_strictMono_of_isStrictlyHyperbolic hP (Nat.lt_succ_self j) hj)

/-- For strictly hyperbolic `P`, `ξ_j < x_{j+1}` holds for every `j + 1 < P.natDegree`. -/
theorem IsStrictlyHyperbolic.criticalPoint_lt_sortedRootAsc_succ (hP : IsStrictlyHyperbolic P)
    {j : ℕ} (hj : j + 1 < P.natDegree) : criticalPoint P j < sortedRootAsc P (j + 1) :=
  PaperLib.Polynomial.criticalPoint_lt_sortedRootAsc_succ hP.isHyperbolic hj
    (sortedRootAsc_strictMono_of_isStrictlyHyperbolic hP (Nat.lt_succ_self j) hj)

/-- Every in-bounds critical point `P.criticalPoint j` (`j + 1 < P.natDegree`) is a root of `P'`. -/
theorem eval_derivative_criticalPoint (hP : IsHyperbolic P) {j : ℕ} (hj : j + 1 < P.natDegree) :
    P.derivative.eval (criticalPoint P j) = 0 :=
  (isRoot_sortedRootAsc (hP.derivative (by omega)) (by rw [natDegree_derivative]; omega)).eq_zero

/-- Uniqueness of `P.criticalPoint j` inside `(x_j, x_{j+1})` when `x_j < x_{j+1}`: for
`u ∈ Set.Ioo (P.sortedRootAsc j) (P.sortedRootAsc (j + 1))`, `P'(u) = 0 ↔ u = P.criticalPoint j`. -/
theorem eval_derivative_eq_zero_iff_eq_criticalPoint_of_mem_Ioo (hP : IsHyperbolic P) {j : ℕ}
    (hj : j + 1 < P.natDegree) (hlt : sortedRootAsc P j < sortedRootAsc P (j + 1)) {u : ℝ}
    (hu : u ∈ Set.Ioo (sortedRootAsc P j) (sortedRootAsc P (j + 1))) :
    P.derivative.eval u = 0 ↔ u = criticalPoint P j :=
  ⟨fun hu0 ↦ (strictAntiOn_eval_derivative_div_eval_Ioo hP hj).injOn hu
      ⟨sortedRootAsc_lt_criticalPoint hP hj hlt, criticalPoint_lt_sortedRootAsc_succ hP hj hlt⟩
      (by simp [hu0, eval_derivative_criticalPoint hP hj]),
    fun heq ↦ heq ▸ eval_derivative_criticalPoint hP hj⟩

/-- Coalesced Rolle interlacing: when `x_j = x_{j+1}`, one has `ξ_j = x_j`. -/
theorem criticalPoint_eq_sortedRootAsc_of_eq (hP : IsHyperbolic P) {j : ℕ}
    (hj : j + 1 < P.natDegree) (heq : sortedRootAsc P j = sortedRootAsc P (j + 1)) :
    criticalPoint P j = sortedRootAsc P j :=
  le_antisymm (heq ▸ criticalPoint_le_sortedRootAsc_succ hP hj)
    (sortedRootAsc_le_criticalPoint hP hj)

/-- Iterated differentiation preserves hyperbolicity for `0 ≤ m ≤ P.natDegree`. -/
theorem IsHyperbolic.iterate_derivative (hP : IsHyperbolic P) {m : ℕ} (hm : m ≤ P.natDegree) :
    IsHyperbolic (_root_.Polynomial.derivative^[m] P) := by
  induction m generalizing P with
  | zero => simpa using hP
  | succ m ih => exact ih (hP.derivative (by omega)) (by rw [natDegree_derivative]; omega)

/-- Iterated differentiation preserves strict hyperbolicity for `0 ≤ m ≤ P.natDegree`. -/
theorem IsStrictlyHyperbolic.iterate_derivative (hP : IsStrictlyHyperbolic P) {m : ℕ}
    (hm : m ≤ P.natDegree) : IsStrictlyHyperbolic (_root_.Polynomial.derivative^[m] P) := by
  induction m generalizing P with
  | zero => simpa using hP
  | succ m ih => exact ih (hP.derivative (by omega)) (by rw [natDegree_derivative]; omega)
end RolleInterlacing

/-! ### Exact critical-point separator on `(x_j, x_{j+1})` -/

section SeparatorEquivalences

variable {P : ℝ[X]} {j : ℕ} {u : ℝ}

private lemma card_fin_filter_not_le {L k : ℕ} (hk : k + 1 < L) :
    (Finset.univ.filter fun i : Fin L ↦ ¬ i.val ≤ k).card = L - 1 - k := by
  have heq : (Finset.univ.filter fun i : Fin L ↦ ¬ i.val ≤ k) =
      Finset.Ioi (⟨k, by omega⟩ : Fin L) := by ext i; simp [Fin.lt_def]
  rw [heq, Fin.card_Ioi]

/-- Exact sign of `P(u)` on `(x_j, x_{j+1})`: `(-1)^(d - 1 - j) * P(u) / P.leadingCoeff > 0`. -/
theorem sign_eval_pos_of_mem_Ioo_sortedRootAsc (hP : IsHyperbolic P) (hj : j + 1 < P.natDegree)
    (hu₁ : sortedRootAsc P j < u) (hu₂ : u < sortedRootAsc P (j + 1)) :
    0 < (-1 : ℝ) ^ (P.natDegree - 1 - j) * P.eval u / P.leadingCoeff := by
  rw [eval_eq_leadingCoeff_mul_prod_sortedRootAsc hP u, mul_left_comm,
    mul_div_cancel_left₀ _ hP.leadingCoeff_ne_zero,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin P.natDegree ↦ i.val ≤ j)]
  set A := Finset.univ.filter fun i : Fin P.natDegree ↦ i.val ≤ j
  set B := Finset.univ.filter fun i : Fin P.natDegree ↦ ¬ i.val ≤ j
  have hA_pos : 0 < ∏ i ∈ A, (u - sortedRootAsc P i.val) := Finset.prod_pos fun i hi ↦ by
    linarith [sortedRootAsc_monotone hP (Finset.mem_filter.mp hi).2 (by omega)]
  have hB_eq : (-1 : ℝ) ^ (P.natDegree - 1 - j) * ∏ i ∈ B, (u - sortedRootAsc P i.val) =
      ∏ i ∈ B, (sortedRootAsc P i.val - u) := by
    rw [← card_fin_filter_not_le hj, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by ring
  have hB_pos : 0 < ∏ i ∈ B, (sortedRootAsc P i.val - u) := Finset.prod_pos fun i hi ↦ by
    have := (Finset.mem_filter.mp hi).2
    linarith [sortedRootAsc_monotone hP (show j + 1 ≤ i.val by omega) i.isLt]
  rw [mul_left_comm, hB_eq]; exact mul_pos hA_pos hB_pos

private lemma sign_eval_derivative_eq_mul_logDeriv (hP : IsHyperbolic P) (hj : j + 1 < P.natDegree)
    (hu₁ : sortedRootAsc P j < u) (hu₂ : u < sortedRootAsc P (j + 1)) :
    (-1 : ℝ) ^ (P.natDegree - 1 - j) * P.derivative.eval u / P.leadingCoeff =
      ((-1 : ℝ) ^ (P.natDegree - 1 - j) * P.eval u / P.leadingCoeff) *
        (P.derivative.eval u / P.eval u) := by
  have hu0 := eval_ne_zero_of_mem_Ioo_sortedRootAsc hP hj hu₁ hu₂
  have hc0 := hP.leadingCoeff_ne_zero; field_simp

private lemma logDeriv_criticalPoint_eq_zero (hP : IsHyperbolic P) (hj : j + 1 < P.natDegree) :
    P.derivative.eval (criticalPoint P j) / P.eval (criticalPoint P j) = 0 := by
  rw [eval_derivative_criticalPoint hP hj, zero_div]

private lemma criticalPoint_mem_Ioo (hP : IsHyperbolic P) (hj : j + 1 < P.natDegree)
    (hu₁ : sortedRootAsc P j < u) (hu₂ : u < sortedRootAsc P (j + 1)) :
    criticalPoint P j ∈ Set.Ioo (sortedRootAsc P j) (sortedRootAsc P (j + 1)) :=
  ⟨sortedRootAsc_lt_criticalPoint hP hj (hu₁.trans hu₂),
    criticalPoint_lt_sortedRootAsc_succ hP hj (hu₁.trans hu₂)⟩

private lemma pos_mul_sign_iff {α x : ℝ} (hα : 0 < α) :
    (0 < α * x ↔ 0 < x) ∧ (0 ≤ α * x ↔ 0 ≤ x) ∧ (α * x < 0 ↔ x < 0) ∧ (α * x ≤ 0 ↔ x ≤ 0) :=
  ⟨⟨fun h ↦ by nlinarith, mul_pos hα⟩, ⟨fun h ↦ by nlinarith, mul_nonneg hα.le⟩,
   ⟨fun h ↦ by nlinarith, mul_neg_of_pos_of_neg hα⟩,
   ⟨fun h ↦ by nlinarith, mul_nonpos_of_nonneg_of_nonpos hα.le⟩⟩

/-- Separator equivalence on `(x_j, x_{j+1})`: `u < ξ_j` iff `P'(u) / P(u) > 0`. -/
theorem lt_criticalPoint_iff_logDeriv_pos (hP : IsHyperbolic P) (hj : j + 1 < P.natDegree)
    (hu₁ : sortedRootAsc P j < u) (hu₂ : u < sortedRootAsc P (j + 1)) :
    u < criticalPoint P j ↔ 0 < P.derivative.eval u / P.eval u := by
  rw [← logDeriv_criticalPoint_eq_zero hP hj, (strictAntiOn_eval_derivative_div_eval_Ioo hP hj
    ).lt_iff_gt (criticalPoint_mem_Ioo hP hj hu₁ hu₂) ⟨hu₁, hu₂⟩]

/-- Separator equivalence on `(x_j, x_{j+1})`: `u ≤ ξ_j` iff `P'(u) / P(u) ≥ 0`. -/
theorem le_criticalPoint_iff_logDeriv_nonneg (hP : IsHyperbolic P) (hj : j + 1 < P.natDegree)
    (hu₁ : sortedRootAsc P j < u) (hu₂ : u < sortedRootAsc P (j + 1)) :
    u ≤ criticalPoint P j ↔ 0 ≤ P.derivative.eval u / P.eval u := by
  rw [← logDeriv_criticalPoint_eq_zero hP hj, (strictAntiOn_eval_derivative_div_eval_Ioo hP hj
    ).le_iff_ge (criticalPoint_mem_Ioo hP hj hu₁ hu₂) ⟨hu₁, hu₂⟩]

/-- Separator equivalence on `(x_j, x_{j+1})`: `ξ_j < u` iff `P'(u) / P(u) < 0`. -/
theorem criticalPoint_lt_iff_logDeriv_neg (hP : IsHyperbolic P) (hj : j + 1 < P.natDegree)
    (hu₁ : sortedRootAsc P j < u) (hu₂ : u < sortedRootAsc P (j + 1)) :
    criticalPoint P j < u ↔ P.derivative.eval u / P.eval u < 0 := by
  rw [← logDeriv_criticalPoint_eq_zero hP hj, (strictAntiOn_eval_derivative_div_eval_Ioo hP hj
    ).lt_iff_gt ⟨hu₁, hu₂⟩ (criticalPoint_mem_Ioo hP hj hu₁ hu₂)]

/-- Separator equivalence on `(x_j, x_{j+1})`: `ξ_j ≤ u` iff `P'(u) / P(u) ≤ 0`. -/
theorem criticalPoint_le_iff_logDeriv_nonpos (hP : IsHyperbolic P) (hj : j + 1 < P.natDegree)
    (hu₁ : sortedRootAsc P j < u) (hu₂ : u < sortedRootAsc P (j + 1)) :
    criticalPoint P j ≤ u ↔ P.derivative.eval u / P.eval u ≤ 0 := by
  rw [← logDeriv_criticalPoint_eq_zero hP hj, (strictAntiOn_eval_derivative_div_eval_Ioo hP hj
    ).le_iff_ge ⟨hu₁, hu₂⟩ (criticalPoint_mem_Ioo hP hj hu₁ hu₂)]

/-- Equality characterization on `(x_j, x_{j+1})`: `ξ_j = u` iff `P'(u) / P(u) = 0`. -/
theorem criticalPoint_eq_iff_logDeriv_eq_zero (hP : IsHyperbolic P) (hj : j + 1 < P.natDegree)
    (hu₁ : sortedRootAsc P j < u) (hu₂ : u < sortedRootAsc P (j + 1)) :
    criticalPoint P j = u ↔ P.derivative.eval u / P.eval u = 0 := by
  rw [le_antisymm_iff, le_antisymm_iff, criticalPoint_le_iff_logDeriv_nonpos hP hj hu₁ hu₂,
    le_criticalPoint_iff_logDeriv_nonneg hP hj hu₁ hu₂]

/-- Equality characterization on `(x_j, x_{j+1})`: `ξ_j = u` iff `P'(u) = 0`. -/
theorem criticalPoint_eq_iff_eval_derivative_eq_zero (hP : IsHyperbolic P)
    (hj : j + 1 < P.natDegree) (hu₁ : sortedRootAsc P j < u) (hu₂ : u < sortedRootAsc P (j + 1)) :
    criticalPoint P j = u ↔ P.derivative.eval u = 0 := by
  rw [criticalPoint_eq_iff_logDeriv_eq_zero hP hj hu₁ hu₂, div_eq_zero_iff,
    or_iff_left (eval_ne_zero_of_mem_Ioo_sortedRootAsc hP hj hu₁ hu₂)]

/-- Sign-separator on `(x_j, x_{j+1})`: `u < ξ_j` iff `(-1)^(d - 1 - j) * P'(u) / c_d > 0`. -/
theorem lt_criticalPoint_iff_sign_eval_derivative_pos (hP : IsHyperbolic P)
    (hj : j + 1 < P.natDegree) (hu₁ : sortedRootAsc P j < u) (hu₂ : u < sortedRootAsc P (j + 1)) :
    u < criticalPoint P j ↔
      0 < (-1 : ℝ) ^ (P.natDegree - 1 - j) * P.derivative.eval u / P.leadingCoeff := by
  rw [lt_criticalPoint_iff_logDeriv_pos hP hj hu₁ hu₂,
    sign_eval_derivative_eq_mul_logDeriv hP hj hu₁ hu₂,
    (pos_mul_sign_iff (sign_eval_pos_of_mem_Ioo_sortedRootAsc hP hj hu₁ hu₂)).1]

/-- Sign-separator on `(x_j, x_{j+1})`: `u ≤ ξ_j` iff `(-1)^(d - 1 - j) * P'(u) / c_d ≥ 0`. -/
theorem le_criticalPoint_iff_sign_eval_derivative_nonneg (hP : IsHyperbolic P)
    (hj : j + 1 < P.natDegree) (hu₁ : sortedRootAsc P j < u) (hu₂ : u < sortedRootAsc P (j + 1)) :
    u ≤ criticalPoint P j ↔
      0 ≤ (-1 : ℝ) ^ (P.natDegree - 1 - j) * P.derivative.eval u / P.leadingCoeff := by
  rw [le_criticalPoint_iff_logDeriv_nonneg hP hj hu₁ hu₂,
    sign_eval_derivative_eq_mul_logDeriv hP hj hu₁ hu₂,
    (pos_mul_sign_iff (sign_eval_pos_of_mem_Ioo_sortedRootAsc hP hj hu₁ hu₂)).2.1]

/-- Sign-separator on `(x_j, x_{j+1})`: `ξ_j < u` iff `(-1)^(d - 1 - j) * P'(u) / c_d < 0`. -/
theorem criticalPoint_lt_iff_sign_eval_derivative_neg (hP : IsHyperbolic P)
    (hj : j + 1 < P.natDegree) (hu₁ : sortedRootAsc P j < u) (hu₂ : u < sortedRootAsc P (j + 1)) :
    criticalPoint P j < u ↔
      (-1 : ℝ) ^ (P.natDegree - 1 - j) * P.derivative.eval u / P.leadingCoeff < 0 := by
  rw [criticalPoint_lt_iff_logDeriv_neg hP hj hu₁ hu₂,
    sign_eval_derivative_eq_mul_logDeriv hP hj hu₁ hu₂,
    (pos_mul_sign_iff (sign_eval_pos_of_mem_Ioo_sortedRootAsc hP hj hu₁ hu₂)).2.2.1]

/-- Sign-separator on `(x_j, x_{j+1})`: `ξ_j ≤ u` iff `(-1)^(d - 1 - j) * P'(u) / c_d ≤ 0`. -/
theorem criticalPoint_le_iff_sign_eval_derivative_nonpos (hP : IsHyperbolic P)
    (hj : j + 1 < P.natDegree) (hu₁ : sortedRootAsc P j < u) (hu₂ : u < sortedRootAsc P (j + 1)) :
    criticalPoint P j ≤ u ↔
      (-1 : ℝ) ^ (P.natDegree - 1 - j) * P.derivative.eval u / P.leadingCoeff ≤ 0 := by
  rw [criticalPoint_le_iff_logDeriv_nonpos hP hj hu₁ hu₂,
    sign_eval_derivative_eq_mul_logDeriv hP hj hu₁ hu₂,
    (pos_mul_sign_iff (sign_eval_pos_of_mem_Ioo_sortedRootAsc hP hj hu₁ hu₂)).2.2.2]

/-- Sign-separator equality on `(x_j, x_{j+1})`: `ξ_j = u` iff `(-1)^(d - 1 - j) * P'(u) / c_d = 0`.
-/
theorem criticalPoint_eq_iff_sign_eval_derivative_eq_zero (hP : IsHyperbolic P)
    (hj : j + 1 < P.natDegree) (hu₁ : sortedRootAsc P j < u) (hu₂ : u < sortedRootAsc P (j + 1)) :
    criticalPoint P j = u ↔
      (-1 : ℝ) ^ (P.natDegree - 1 - j) * P.derivative.eval u / P.leadingCoeff = 0 := by
  rw [criticalPoint_eq_iff_logDeriv_eq_zero hP hj hu₁ hu₂,
    sign_eval_derivative_eq_mul_logDeriv hP hj hu₁ hu₂,
    mul_eq_zero_iff_left (sign_eval_pos_of_mem_Ioo_sortedRootAsc hP hj hu₁ hu₂).ne']

/-- Monic specialization: `u < ξ_j` iff `0 < (-1)^(d - 1 - j) * P'(u)`. -/
theorem lt_criticalPoint_iff_of_monic (hP : IsHyperbolic P) (hm : P.Monic)
    (hj : j + 1 < P.natDegree) (hu₁ : sortedRootAsc P j < u) (hu₂ : u < sortedRootAsc P (j + 1)) :
    u < criticalPoint P j ↔ 0 < (-1 : ℝ) ^ (P.natDegree - 1 - j) * P.derivative.eval u := by
  rw [lt_criticalPoint_iff_sign_eval_derivative_pos hP hj hu₁ hu₂, hm.leadingCoeff, div_one]

/-- Monic specialization: `u ≤ ξ_j` iff `0 ≤ (-1)^(d - 1 - j) * P'(u)`. -/
theorem le_criticalPoint_iff_of_monic (hP : IsHyperbolic P) (hm : P.Monic)
    (hj : j + 1 < P.natDegree) (hu₁ : sortedRootAsc P j < u) (hu₂ : u < sortedRootAsc P (j + 1)) :
    u ≤ criticalPoint P j ↔ 0 ≤ (-1 : ℝ) ^ (P.natDegree - 1 - j) * P.derivative.eval u := by
  rw [le_criticalPoint_iff_sign_eval_derivative_nonneg hP hj hu₁ hu₂, hm.leadingCoeff, div_one]

/-- Monic specialization: `ξ_j < u` iff `(-1)^(d - 1 - j) * P'(u) < 0`. -/
theorem criticalPoint_lt_iff_of_monic (hP : IsHyperbolic P) (hm : P.Monic)
    (hj : j + 1 < P.natDegree) (hu₁ : sortedRootAsc P j < u) (hu₂ : u < sortedRootAsc P (j + 1)) :
    criticalPoint P j < u ↔ (-1 : ℝ) ^ (P.natDegree - 1 - j) * P.derivative.eval u < 0 := by
  rw [criticalPoint_lt_iff_sign_eval_derivative_neg hP hj hu₁ hu₂, hm.leadingCoeff, div_one]

/-- Monic specialization: `ξ_j ≤ u` iff `(-1)^(d - 1 - j) * P'(u) ≤ 0`. -/
theorem criticalPoint_le_iff_of_monic (hP : IsHyperbolic P) (hm : P.Monic)
    (hj : j + 1 < P.natDegree) (hu₁ : sortedRootAsc P j < u) (hu₂ : u < sortedRootAsc P (j + 1)) :
    criticalPoint P j ≤ u ↔ (-1 : ℝ) ^ (P.natDegree - 1 - j) * P.derivative.eval u ≤ 0 := by
  rw [criticalPoint_le_iff_sign_eval_derivative_nonpos hP hj hu₁ hu₂, hm.leadingCoeff, div_one]
end SeparatorEquivalences

/-! ### Benchmark witnesses -/

section Benchmarks
/-- Benchmark witness: `X ^ 2 - 1` is strictly hyperbolic over `ℝ`. -/
theorem isStrictlyHyperbolic_X_sq_sub_one : IsStrictlyHyperbolic (X ^ 2 - 1 : ℝ[X]) := by
  have hfac : (X ^ 2 - 1 : ℝ[X]) = (X - C (-1)) * (X - C 1) := by simp [← sq_sub_sq]
  rw [hfac, isStrictlyHyperbolic_mul_iff]
  exact ⟨isStrictlyHyperbolic_X_sub_C (-1), isStrictlyHyperbolic_X_sub_C 1,
    ⟨C (1 / 2 : ℝ), -C (1 / 2 : ℝ), _root_.Polynomial.funext fun _ ↦ by simp; ring⟩⟩

/-- Benchmark witness: `(X - 1) ^ 2` is hyperbolic over `ℝ`, but not strictly hyperbolic. -/
theorem isHyperbolic_and_not_isStrictlyHyperbolic_X_sub_one_sq :
    IsHyperbolic ((X - 1) ^ 2 : ℝ[X]) ∧ ¬ IsStrictlyHyperbolic ((X - 1) ^ 2 : ℝ[X]) := by
  have hrw : (X - 1 : ℝ[X]) = X - C 1 := by simp
  refine ⟨by rw [sq, hrw]; exact (isHyperbolic_X_sub_C 1).mul (isHyperbolic_X_sub_C 1), fun h ↦ ?_⟩
  have hnd := h.nodup_roots
  rw [hrw, roots_pow, roots_X_sub_C, Multiset.nodup_iff_count_le_one] at hnd
  have h2 := hnd 1; simp at h2

/-- Benchmark witness: `X ^ 2 + 1` is not hyperbolic over `ℝ`. -/
theorem not_isHyperbolic_X_sq_add_one : ¬ IsHyperbolic (X ^ 2 + 1 : ℝ[X]) := fun h ↦ by
  have hdeg : (X ^ 2 + 1 : ℝ[X]).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
  have hempty : (X ^ 2 + 1 : ℝ[X]).roots = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun r hr ↦ by
    have hev := ((mem_roots h.ne_zero).mp hr).eq_zero; simp at hev; nlinarith [sq_nonneg r]
  have hcard := h.card_roots_eq_natDegree; rw [hempty, hdeg] at hcard; simp at hcard
end Benchmarks

end PaperLib.Polynomial
