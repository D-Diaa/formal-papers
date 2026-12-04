/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Valuation.AbstractKeyPolynomial.Level
public import PaperLib.RingTheory.Valuation.AbstractKeyPolynomial.QExpansion

/-!
# Polynomial Truncations, Dominance, Valuation Properties, and Novacoski's Bound

This module develops polynomial truncations of additive valuations along base-$q$ expansions,
minimal-value degree sets, ultrametric sum dominance, key-polynomial truncation multiplicativity,
the bundled truncation valuation, and Novacoski's linear slope bound under standard Lean axioms.

Given a nonconstant polynomial $q \in K[X]$ over a field $K$ and an additive valuation
$\nu : K[X] \to \Gamma_0$ into a linearly ordered abelian group with top, we define the
$q$-truncation `PaperLib.Polynomial.qTruncation`, the minimal-value degree set
`PaperLib.Polynomial.qMinDegSet`, and the maximal minimal-value degree `PaperLib.Polynomial.qDelta`.
We establish singleton attainment, strict truncation dominance, and maximal-degree tie-breaking
over arbitrary value groups $\Gamma_0$. Specializing to an abstract key polynomial $Q$ of a
`WithTop ℝ`-valued domain additive valuation (`ν.supp = ⊥`), we prove Euclidean remainder
dominance, monomial product formulas, multiplicativity of the $Q$-truncation together with the
singleton product rule, the bundled truncation valuation
`PaperLib.AddValuation.IsAbstractKeyPolynomial.qTruncationAddValuation`, Novacoski's linear slope
bounds, and concrete witnesses over `ℚ[X]`.

## Main definitions

* `PaperLib.Polynomial.qTruncation`: the $q$-truncation $\min_{0 \le i \le \deg_q(f)} \nu(f_i q^i)$
  of an additive valuation `ν` along the $q$-expansion of `f`.
* `PaperLib.Polynomial.qTruncationReal`: real extraction `(qTruncation q ν f).untopD 0` for
  `WithTop ℝ`-valued valuations.
* `PaperLib.Polynomial.qMinDegSet`: finite set of $q$-expansion indices attaining
  `qTruncation q ν f`.
* `PaperLib.Polynomial.qDelta`: largest $q$-expansion index attaining `qTruncation q ν f`.
* `PaperLib.AddValuation.IsAbstractKeyPolynomial.qTruncationAddValuation`: bundled
  `AddValuation K[X] (WithTop ℝ)` induced by `qTruncation Q ν` for an abstract key polynomial `Q`.

## Main results

* `PaperLib.Polynomial.qTruncation_eq_map_of_qMinDegSet_eq_singleton`,
  `PaperLib.Polynomial.qTruncation_add_eq_right_of_lt`,
  `PaperLib.Polynomial.qMinDegSet_add_eq_right_of_lt`,
  `PaperLib.Polynomial.qDelta_add_eq_right_of_lt`,
  `PaperLib.Polynomial.qTruncation_add_eq_right_of_le_of_qDelta_lt`: singleton attainment, strict
  truncation dominance, and maximal-degree tie-breaking.
* `PaperLib.AddValuation.IsAbstractKeyPolynomial.remainder_dominance`,
  `PaperLib.AddValuation.IsAbstractKeyPolynomial.qMinDegSet_eq_zero_of_polyLevel_lt`,
  `PaperLib.AddValuation.IsAbstractKeyPolynomial.qTruncation_monomial_mul`,
  `PaperLib.AddValuation.IsAbstractKeyPolynomial.qMinDegSet_monomial_mul`,
  `PaperLib.AddValuation.IsAbstractKeyPolynomial.qDelta_monomial_mul`: Euclidean remainder
  dominance and monomial product truncation formulas.
* `PaperLib.AddValuation.IsAbstractKeyPolynomial.qTruncation_mul`,
  `PaperLib.AddValuation.IsAbstractKeyPolynomial.qDelta_mul`,
  `PaperLib.AddValuation.IsAbstractKeyPolynomial.qMinDegSet_mul_of_singleton`,
  `PaperLib.AddValuation.IsAbstractKeyPolynomial.supp_qTruncationAddValuation`: product additivity,
  the singleton product rule, and trivial support of the truncation valuation.
* `PaperLib.AddValuation.valReal_sub_leadingCoeff_le_natDegree_mul_polyLevelReal`,
  `PaperLib.AddValuation.valReal_le_natDegree_mul_polyLevelReal_of_monic`,
  `PaperLib.AddValuation.IsAbstractKeyPolynomial.valReal_le_natDegree_mul_polyLevelReal`,
  `PaperLib.AddValuation.IsAbstractKeyPolynomial.valReal_lt_natDegree_mul_polyLevelReal`:
  Novacoski's linear slope bounds.

## References

* S. Mac Lane, *A construction for absolute values in polynomial rings*, Trans. Amer. Math. Soc.
  40 (1936), 363–395, DOI: `10.1090/s0002-9947-1936-1501879-8`.
* N. Bourbaki, *Commutative Algebra. Chapters 1–7*, Springer-Verlag, Berlin (1989),
  ISBN `3-540-19371-5`.
* M. Vaquié, *Extension d'une valuation*, Trans. Amer. Math. Soc. 359 (2007), 3439–3481,
  DOI: `10.1090/s0002-9947-07-04184-0`.
* J. Novacoski and M. Spivakovsky, *Key polynomials and pseudo-convergent sequences*, J. Algebra
  495 (2018), 199–219, DOI: `10.1016/j.jalgebra.2017.11.006`.

## Tags

additive valuation, polynomial truncation, abstract key polynomial, ultrametric dominance,
Novacoski slope bound
-/

open scoped Polynomial

public section

namespace PaperLib.Polynomial

open _root_.Polynomial
open PaperLib.AddValuation (ne_top_iff_ne_zero_of_supp_eq_bot map_sum_eq_inf_of_unique_min)

/-! ### 1. Polynomial truncation, minimal-value degree set, and maximal minimal-value degree -/

section Truncation

variable {K Γ₀ : Type*} [Field K] [LinearOrderedAddCommMonoidWithTop Γ₀]

/-- The truncation $\nu_q(f) = \min_{0 \le i \le \deg_q(f)} \nu(f_i q^i)$ of an additive
valuation `ν : AddValuation K[X] Γ₀` along the `q`-expansion of `f`. -/
@[expose] noncomputable def qTruncation (q : K[X]) (ν : AddValuation K[X] Γ₀) (f : K[X]) : Γ₀ :=
  (Finset.range (expansionDeg q f + 1)).inf (fun i ↦ ν (qExpansionCoeff q f i * q ^ i))

/-- Definitional unfolding of `PaperLib.Polynomial.qTruncation`. -/
lemma qTruncation_def (q : K[X]) (ν : AddValuation K[X] Γ₀) (f : K[X]) :
    qTruncation q ν f =
      (Finset.range (expansionDeg q f + 1)).inf
        (fun i ↦ ν (qExpansionCoeff q f i * q ^ i)) := rfl

/-- Every term `qExpansionCoeff q f i * q ^ i` in the `q`-expansion of `f` has valuation at least
`qTruncation q ν f`. -/
lemma qTruncation_le_map_qExpansionCoeff_mul_pow (q : K[X]) (ν : AddValuation K[X] Γ₀)
    (f : K[X]) (i : ℕ) : qTruncation q ν f ≤ ν (qExpansionCoeff q f i * q ^ i) := by
  by_cases hq : 0 < q.natDegree
  · by_cases hi : i ≤ expansionDeg q f
    · exact Finset.inf_le (f := fun j ↦ ν (qExpansionCoeff q f j * q ^ j))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    · rw [qExpansionCoeff_eq_zero_of_gt_expansionDeg hq f (lt_of_not_ge hi), zero_mul,
        ν.map_zero]
      exact le_top
  · rw [qExpansionCoeff_eq_zero_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos hq), zero_mul,
      ν.map_zero]
    exact le_top

/-- Lower-bound characterization for `qTruncation`: `x ≤ qTruncation q ν f` if and only if `x`
bounds every term `ν (qExpansionCoeff q f i * q ^ i)`. -/
lemma le_qTruncation_iff_forall (q : K[X]) (ν : AddValuation K[X] Γ₀) (f : K[X]) (x : Γ₀) :
    x ≤ qTruncation q ν f ↔ ∀ i : ℕ, x ≤ ν (qExpansionCoeff q f i * q ^ i) :=
  ⟨fun h i ↦ h.trans (qTruncation_le_map_qExpansionCoeff_mul_pow q ν f i),
    fun h ↦ Finset.le_inf fun i _ ↦ h i⟩

/-- The truncation minimum `qTruncation q ν f` is attained at some index
`i ≤ expansionDeg q f`. -/
lemma exists_mem_range_qTruncation_eq (q : K[X]) (ν : AddValuation K[X] Γ₀) (f : K[X]) :
    ∃ i ∈ Finset.range (expansionDeg q f + 1),
      qTruncation q ν f = ν (qExpansionCoeff q f i * q ^ i) :=
  Finset.exists_mem_eq_inf _ ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    (fun i ↦ ν (qExpansionCoeff q f i * q ^ i))

/-- The `q`-truncation of the zero polynomial is `⊤`. -/
@[simp, grind =] lemma qTruncation_zero (q : K[X]) (ν : AddValuation K[X] Γ₀) :
    qTruncation q ν 0 = ⊤ := by
  rw [qTruncation_def, expansionDeg_zero, zero_add, Finset.range_one, Finset.inf_singleton,
    qExpansionCoeff_zero, zero_mul, ν.map_zero]

/-- When `0 < q.natDegree` and `f = 0 ∨ f.natDegree < q.natDegree`, `qTruncation q ν f = ν f`.
-/
lemma qTruncation_of_natDegree_lt {q : K[X]} (hq : 0 < q.natDegree) (ν : AddValuation K[X] Γ₀)
    {f : K[X]} (hf : f = 0 ∨ f.natDegree < q.natDegree) : qTruncation q ν f = ν f := by
  rcases hf with rfl | hlt
  · simp
  · rw [qTruncation_def, expansionDeg_eq_zero_of_natDegree_lt hlt, zero_add, Finset.range_one,
      Finset.inf_singleton, qExpansionCoeff_of_natDegree_lt hq (Or.inr hlt) 0,
      ite_eq_left rfl, pow_zero, mul_one]

/-- When `0 < q.natDegree`, the `q`-truncation of `1` is `0`. -/
@[simp] lemma qTruncation_one {q : K[X]} (hq : 0 < q.natDegree) (ν : AddValuation K[X] Γ₀) :
    qTruncation q ν 1 = 0 := by
  rw [qTruncation_of_natDegree_lt hq ν (Or.inr (by simpa using hq)), ν.map_one]

/-- For `a = 0 ∨ a.natDegree < q.natDegree`, the `q`-truncation of `a * q ^ n` equals
`ν (a * q ^ n)`. -/
lemma qTruncation_mul_pow_of_natDegree_lt {q : K[X]} (hq : 0 < q.natDegree)
    (ν : AddValuation K[X] Γ₀) {a : K[X]} (ha : a = 0 ∨ a.natDegree < q.natDegree) (n : ℕ) :
    qTruncation q ν (a * q ^ n) = ν (a * q ^ n) := by
  refine le_antisymm ?_ ((le_qTruncation_iff_forall q ν (a * q ^ n) _).mpr fun i ↦ ?_)
  · simpa [qExpansionCoeff_mul_pow_of_natDegree_lt hq ha n n] using
      qTruncation_le_map_qExpansionCoeff_mul_pow q ν (a * q ^ n) n
  · rw [qExpansionCoeff_mul_pow_of_natDegree_lt hq ha n i]
    split_ifs with h <;> [exact h ▸ le_rfl; (rw [zero_mul, ν.map_zero]; exact le_top)]

/-- When `0 < q.natDegree`, `qTruncation q ν (q ^ n) = ν (q ^ n)`. -/
lemma qTruncation_pow_self {q : K[X]} (hq : 0 < q.natDegree) (ν : AddValuation K[X] Γ₀) (n : ℕ) :
    qTruncation q ν (q ^ n) = ν (q ^ n) := by
  simpa using qTruncation_mul_pow_of_natDegree_lt hq ν
    (Or.inr (by simpa using hq) : (1 : K[X]) = 0 ∨ (1 : K[X]).natDegree < q.natDegree) n

/-- When `0 < q.natDegree`, `qTruncation q ν q = ν q`. -/
lemma qTruncation_self {q : K[X]} (hq : 0 < q.natDegree) (ν : AddValuation K[X] Γ₀) :
    qTruncation q ν q = ν q := by simpa using qTruncation_pow_self hq ν 1

/-- Under `ν.supp = ⊥` and `0 < q.natDegree`, `qTruncation q ν f = ⊤ ↔ f = 0`. -/
theorem qTruncation_eq_top_iff {ν : AddValuation K[X] Γ₀} (hν : ν.supp = ⊥) {q : K[X]}
    (hq : 0 < q.natDegree) {f : K[X]} : qTruncation q ν f = ⊤ ↔ f = 0 := by
  refine ⟨fun htop ↦ ?_, fun h0 ↦ h0 ▸ qTruncation_zero q ν⟩
  by_contra hf
  have hne : qExpansionCoeff q f (expansionDeg q f) * q ^ expansionDeg q f ≠ 0 :=
    mul_ne_zero (qExpansionCoeff_expansionDeg_ne_zero hq hf)
      (pow_ne_zero _ fun h ↦ by simp [h] at hq)
  exact ((ne_top_iff_ne_zero_of_supp_eq_bot hν).mpr hne)
    (top_le_iff.mp (htop ▸ qTruncation_le_map_qExpansionCoeff_mul_pow q ν f (expansionDeg q f)))

/-- Under `ν.supp = ⊥` and `0 < q.natDegree`, `qTruncation q ν f ≠ ⊤ ↔ f ≠ 0`. -/
theorem qTruncation_ne_top_iff {ν : AddValuation K[X] Γ₀} (hν : ν.supp = ⊥) {q : K[X]}
    (hq : 0 < q.natDegree) {f : K[X]} : qTruncation q ν f ≠ ⊤ ↔ f ≠ 0 :=
  (qTruncation_eq_top_iff hν hq).not

/-- When `0 < q.natDegree`, `qTruncation q ν (-f) = qTruncation q ν f`. -/
lemma qTruncation_neg {q : K[X]} (hq : 0 < q.natDegree) (ν : AddValuation K[X] Γ₀) (f : K[X]) :
    qTruncation q ν (-f) = qTruncation q ν f := by
  refine le_antisymm ?_ ?_ <;> rw [le_qTruncation_iff_forall] <;> intro i
  · simpa [qExpansionCoeff_neg hq, neg_mul] using
      qTruncation_le_map_qExpansionCoeff_mul_pow q ν (-f) i
  · simpa [qExpansionCoeff_neg hq, neg_mul] using
      qTruncation_le_map_qExpansionCoeff_mul_pow q ν f i

/-- Scalar multiplication rule for truncations:
`qTruncation q ν (C a * f) = ν (C a) + qTruncation q ν f`. -/
lemma qTruncation_C_mul {q : K[X]} (hq : 0 < q.natDegree) (ν : AddValuation K[X] Γ₀) (a : K)
    (f : K[X]) : qTruncation q ν (C a * f) = ν (C a) + qTruncation q ν f := by
  refine le_antisymm ?_ ((le_qTruncation_iff_forall q ν (C a * f) _).mpr fun i ↦ ?_)
  · obtain ⟨i, _, hi⟩ := exists_mem_range_qTruncation_eq q ν f
    exact (qTruncation_le_map_qExpansionCoeff_mul_pow q ν (C a * f) i).trans_eq
      (by rw [qExpansionCoeff_C_mul hq, mul_assoc, ν.map_mul, hi])
  · rw [qExpansionCoeff_C_mul hq, mul_assoc, ν.map_mul]
    exact add_le_add_right (qTruncation_le_map_qExpansionCoeff_mul_pow q ν f i) _

/-- Ultrametric inequality for truncations: $\min\{\nu_q(f), \nu_q(g)\} \le \nu_q(f + g)$. -/
theorem qTruncation_add_ge_min {q : K[X]} (hq : 0 < q.natDegree) (ν : AddValuation K[X] Γ₀)
    (f g : K[X]) : min (qTruncation q ν f) (qTruncation q ν g) ≤ qTruncation q ν (f + g) := by
  rw [le_qTruncation_iff_forall]; intro i; rw [qExpansionCoeff_add hq, add_mul]
  exact (min_le_min (qTruncation_le_map_qExpansionCoeff_mul_pow q ν f i)
    (qTruncation_le_map_qExpansionCoeff_mul_pow q ν g i)).trans (ν.map_add _ _)

/-- Finite-sum ultrametric bound for polynomial truncations. -/
theorem qTruncation_sum_ge_inf {ι : Type*} {q : K[X]} (hq : 0 < q.natDegree)
    (ν : AddValuation K[X] Γ₀) (s : Finset ι) (g : ι → K[X]) :
    s.inf (fun j ↦ qTruncation q ν (g j)) ≤ qTruncation q ν (∑ j ∈ s, g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.inf_insert, Finset.sum_insert ha]
      exact (min_le_min le_rfl ih).trans (qTruncation_add_ge_min hq ν _ _)

/-- A common lower bound on all summands `qTruncation q ν (g j)` bounds
`qTruncation q ν (∑ j ∈ s, g j)`. -/
lemma le_qTruncation_sum {ι : Type*} {q : K[X]} (hq : 0 < q.natDegree)
    (ν : AddValuation K[X] Γ₀) {s : Finset ι} {g : ι → K[X]} {x : Γ₀}
    (h : ∀ j ∈ s, x ≤ qTruncation q ν (g j)) : x ≤ qTruncation q ν (∑ j ∈ s, g j) :=
  (Finset.le_inf h).trans (qTruncation_sum_ge_inf hq ν s g)

/-- A strict non-top lower bound on all summands `qTruncation q ν (g j)` strictly bounds
`qTruncation q ν (∑ j ∈ s, g j)`. -/
lemma lt_qTruncation_sum {ι : Type*} {q : K[X]} (hq : 0 < q.natDegree)
    (ν : AddValuation K[X] Γ₀) {s : Finset ι} {g : ι → K[X]} {x : Γ₀} (hx : x ≠ ⊤)
    (h : ∀ j ∈ s, x < qTruncation q ν (g j)) : x < qTruncation q ν (∑ j ∈ s, g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [lt_top_iff_ne_top] using hx
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (lt_min (h a (Finset.mem_insert_self a s))
        (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))).trans_le
        (qTruncation_add_ge_min hq ν _ _)

/-- The truncation never exceeds the original valuation: $\nu_q(f) \le \nu(f)$. -/
theorem qTruncation_le_map {q : K[X]} (hq : 0 < q.natDegree) (ν : AddValuation K[X] Γ₀)
    (f : K[X]) : qTruncation q ν f ≤ ν f := by
  conv_rhs => rw [← sum_qExpansionCoeff_mul_pow_expansionDeg hq f]
  exact ν.map_le_sum fun i _ ↦ qTruncation_le_map_qExpansionCoeff_mul_pow q ν f i

/-- Minimal-value degree set $S_q(f) = \{i \le \deg_q(f) \mid \nu(f_i q^i) = \nu_q(f)\}$. -/
@[expose] noncomputable def qMinDegSet (q : K[X]) (ν : AddValuation K[X] Γ₀) (f : K[X]) :
    Finset ℕ :=
  (Finset.range (expansionDeg q f + 1)).filter
    (fun i ↦ ν (qExpansionCoeff q f i * q ^ i) = qTruncation q ν f)

/-- Definitional unfolding of `PaperLib.Polynomial.qMinDegSet`. -/
lemma qMinDegSet_def (q : K[X]) (ν : AddValuation K[X] Γ₀) (f : K[X]) :
    qMinDegSet q ν f = (Finset.range (expansionDeg q f + 1)).filter
      (fun i ↦ ν (qExpansionCoeff q f i * q ^ i) = qTruncation q ν f) := rfl

/-- Maximal minimal-value degree $\delta_q(f) = \max S_q(f)$. -/
@[expose] noncomputable def qDelta (q : K[X]) (ν : AddValuation K[X] Γ₀) (f : K[X]) : ℕ :=
  (qMinDegSet q ν f).sup id

/-- Definitional unfolding of `PaperLib.Polynomial.qDelta`. -/
lemma qDelta_def (q : K[X]) (ν : AddValuation K[X] Γ₀) (f : K[X]) :
    qDelta q ν f = (qMinDegSet q ν f).sup id := rfl

/-- Membership characterization for `PaperLib.Polynomial.qMinDegSet`. -/
lemma mem_qMinDegSet_iff (q : K[X]) (ν : AddValuation K[X] Γ₀) (f : K[X]) (i : ℕ) :
    i ∈ qMinDegSet q ν f ↔
      i ≤ expansionDeg q f ∧ ν (qExpansionCoeff q f i * q ^ i) = qTruncation q ν f := by
  rw [qMinDegSet_def, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

/-- Membership in `qMinDegSet q ν f` reduces to the valuation equality whenever
`qTruncation q ν f ≠ ⊤` and `0 < q.natDegree`. -/
lemma mem_qMinDegSet_iff_of_ne_top {q : K[X]} (hq : 0 < q.natDegree) {ν : AddValuation K[X] Γ₀}
    {f : K[X]} (htop : qTruncation q ν f ≠ ⊤) (i : ℕ) :
    i ∈ qMinDegSet q ν f ↔ ν (qExpansionCoeff q f i * q ^ i) = qTruncation q ν f := by
  rw [mem_qMinDegSet_iff]; refine ⟨And.right, fun heq ↦ ⟨?_, heq⟩⟩
  by_contra hgt
  rw [qExpansionCoeff_eq_zero_of_gt_expansionDeg hq f (lt_of_not_ge hgt), zero_mul,
    ν.map_zero] at heq
  exact htop heq.symm

/-- Under `ν.supp = ⊥` and `0 < q.natDegree`, membership in `qMinDegSet q ν f` for `f ≠ 0`
reduces to the valuation equality. -/
lemma mem_qMinDegSet_iff_of_supp_eq_bot {ν : AddValuation K[X] Γ₀} (hν : ν.supp = ⊥) {q : K[X]}
    (hq : 0 < q.natDegree) {f : K[X]} (hf : f ≠ 0) (i : ℕ) :
    i ∈ qMinDegSet q ν f ↔ ν (qExpansionCoeff q f i * q ^ i) = qTruncation q ν f :=
  mem_qMinDegSet_iff_of_ne_top hq ((qTruncation_ne_top_iff hν hq).mpr hf) i

/-- The minimal-value degree set `qMinDegSet q ν f` is always nonempty. -/
lemma qMinDegSet_nonempty (q : K[X]) (ν : AddValuation K[X] Γ₀) (f : K[X]) :
    (qMinDegSet q ν f).Nonempty :=
  let ⟨i, hi, heq⟩ := exists_mem_range_qTruncation_eq q ν f
  ⟨i, Finset.mem_filter.mpr ⟨hi, heq.symm⟩⟩

/-- The maximal minimal-value degree `qDelta q ν f` belongs to `qMinDegSet q ν f`. -/
lemma qDelta_mem_qMinDegSet (q : K[X]) (ν : AddValuation K[X] Γ₀) (f : K[X]) :
    qDelta q ν f ∈ qMinDegSet q ν f := by
  obtain ⟨_, hi, heq⟩ := Finset.exists_mem_eq_sup _ (qMinDegSet_nonempty q ν f) id
  rwa [qDelta_def, heq]

/-- Every index in `qMinDegSet q ν f` is at most `qDelta q ν f`. -/
lemma le_qDelta_of_mem_qMinDegSet {q : K[X]} {ν : AddValuation K[X] Γ₀} {f : K[X]} {i : ℕ}
    (hi : i ∈ qMinDegSet q ν f) : i ≤ qDelta q ν f := Finset.le_sup (f := id) hi

/-- The maximal minimal-value degree satisfies `qDelta q ν f ≤ expansionDeg q f`. -/
lemma qDelta_le_expansionDeg (q : K[X]) (ν : AddValuation K[X] Γ₀) (f : K[X]) :
    qDelta q ν f ≤ expansionDeg q f :=
  ((mem_qMinDegSet_iff q ν f _).mp (qDelta_mem_qMinDegSet q ν f)).1

/-- The `q`-expansion term at index `qDelta q ν f` attains `qTruncation q ν f`. -/
lemma map_qExpansionCoeff_qDelta (q : K[X]) (ν : AddValuation K[X] Γ₀) (f : K[X]) :
    ν (qExpansionCoeff q f (qDelta q ν f) * q ^ qDelta q ν f) = qTruncation q ν f :=
  ((mem_qMinDegSet_iff q ν f _).mp (qDelta_mem_qMinDegSet q ν f)).2

/-- Beyond `qDelta q ν f`, all `q`-expansion terms strictly exceed `qTruncation q ν f` whenever
`qTruncation q ν f ≠ ⊤`. -/
lemma qTruncation_lt_of_qDelta_lt_of_ne_top {q : K[X]} (hq : 0 < q.natDegree)
    {ν : AddValuation K[X] Γ₀} {f : K[X]} (htop : qTruncation q ν f ≠ ⊤) {i : ℕ}
    (hi : qDelta q ν f < i) : qTruncation q ν f < ν (qExpansionCoeff q f i * q ^ i) :=
  lt_of_le_of_ne (qTruncation_le_map_qExpansionCoeff_mul_pow q ν f i) fun heq ↦
    hi.not_ge (le_qDelta_of_mem_qMinDegSet
      ((mem_qMinDegSet_iff_of_ne_top hq htop i).mpr heq.symm))

/-- Under `ν.supp = ⊥` and `f ≠ 0`, all `q`-expansion terms beyond `qDelta q ν f` have valuation
strictly exceeding `qTruncation q ν f`. -/
lemma qTruncation_lt_of_qDelta_lt {ν : AddValuation K[X] Γ₀} (hν : ν.supp = ⊥) {q : K[X]}
    (hq : 0 < q.natDegree) {f : K[X]} (hf : f ≠ 0) {i : ℕ} (hi : qDelta q ν f < i) :
    qTruncation q ν f < ν (qExpansionCoeff q f i * q ^ i) :=
  qTruncation_lt_of_qDelta_lt_of_ne_top hq ((qTruncation_ne_top_iff hν hq).mpr hf) hi

/-- Under `ν.supp = ⊥` and `0 < q.natDegree`, the `q`-expansion coefficient of a nonzero polynomial
at `qDelta q ν f` is nonzero. -/
lemma qExpansionCoeff_qDelta_ne_zero {ν : AddValuation K[X] Γ₀} (hν : ν.supp = ⊥) {q : K[X]}
    (hq : 0 < q.natDegree) {f : K[X]} (hf : f ≠ 0) : qExpansionCoeff q f (qDelta q ν f) ≠ 0 := by
  intro h0; have htop := map_qExpansionCoeff_qDelta q ν f
  rw [h0, zero_mul, ν.map_zero] at htop; exact (qTruncation_ne_top_iff hν hq).mpr hf htop.symm

/-- The minimal-value degree set of `0` is `{0}`. -/
@[simp] lemma qMinDegSet_zero (q : K[X]) (ν : AddValuation K[X] Γ₀) : qMinDegSet q ν 0 = {0} := by
  ext i; rw [mem_qMinDegSet_iff, expansionDeg_zero, Finset.mem_singleton, Nat.le_zero]; simp

/-- The maximal minimal-value degree of `0` is `0`. -/
@[simp, grind =] lemma qDelta_zero (q : K[X]) (ν : AddValuation K[X] Γ₀) :
    qDelta q ν 0 = 0 := by
  rw [qDelta_def, qMinDegSet_zero]; simp

/-- For `f = 0 ∨ f.natDegree < q.natDegree`, `qMinDegSet q ν f = {0}`. -/
lemma qMinDegSet_of_natDegree_lt {q : K[X]} (hq : 0 < q.natDegree) (ν : AddValuation K[X] Γ₀)
    {f : K[X]} (hf : f = 0 ∨ f.natDegree < q.natDegree) : qMinDegSet q ν f = {0} := by
  rcases hf with rfl | hlt
  · exact qMinDegSet_zero q ν
  · ext i
    rw [mem_qMinDegSet_iff, expansionDeg_eq_zero_of_natDegree_lt hlt, Finset.mem_singleton,
      Nat.le_zero]
    refine ⟨And.left, fun h0 ↦ ⟨h0, by
      subst h0
      rw [qTruncation_of_natDegree_lt hq ν (Or.inr hlt),
        qExpansionCoeff_of_natDegree_lt hq (Or.inr hlt) 0, ite_eq_left rfl, pow_zero, mul_one]⟩⟩

/-- For `f = 0 ∨ f.natDegree < q.natDegree`, `qDelta q ν f = 0`. -/
lemma qDelta_of_natDegree_lt {q : K[X]} (hq : 0 < q.natDegree) (ν : AddValuation K[X] Γ₀)
    {f : K[X]} (hf : f = 0 ∨ f.natDegree < q.natDegree) : qDelta q ν f = 0 := by
  rw [qDelta_def, qMinDegSet_of_natDegree_lt hq ν hf]; simp

/-- Under `ν.supp = ⊥` and `0 < q.natDegree`, `qMinDegSet q ν (a * q ^ n) = {n}` for nonzero `a`
with `a.natDegree < q.natDegree`. -/
lemma qMinDegSet_mul_pow_of_natDegree_lt {ν : AddValuation K[X] Γ₀} (hν : ν.supp = ⊥) {q : K[X]}
    (hq : 0 < q.natDegree) {a : K[X]} (ha0 : a ≠ 0) (ha : a.natDegree < q.natDegree) (n : ℕ) :
    qMinDegSet q ν (a * q ^ n) = {n} := by
  have hne : a * q ^ n ≠ 0 := mul_ne_zero ha0 (pow_ne_zero n fun h ↦ by simp [h] at hq)
  ext i
  rw [mem_qMinDegSet_iff_of_supp_eq_bot hν hq hne, Finset.mem_singleton,
    qTruncation_mul_pow_of_natDegree_lt hq ν (Or.inr ha),
    qExpansionCoeff_mul_pow_of_natDegree_lt hq (Or.inr ha) n i]
  by_cases hi : i = n
  · subst hi; simp
  · rw [ite_eq_right hi, zero_mul, ν.map_zero]
    exact iff_of_false ((ne_top_iff_ne_zero_of_supp_eq_bot hν).mpr hne).symm hi

/-- Under `ν.supp = ⊥` and `0 < q.natDegree`, `qDelta q ν (a * q ^ n) = n` for nonzero `a` with
`a.natDegree < q.natDegree`. -/
lemma qDelta_mul_pow_of_natDegree_lt {ν : AddValuation K[X] Γ₀} (hν : ν.supp = ⊥) {q : K[X]}
    (hq : 0 < q.natDegree) {a : K[X]} (ha0 : a ≠ 0) (ha : a.natDegree < q.natDegree) (n : ℕ) :
    qDelta q ν (a * q ^ n) = n := by
  rw [qDelta_def, qMinDegSet_mul_pow_of_natDegree_lt hν hq ha0 ha n]; simp

/-- Under `ν.supp = ⊥` and `0 < q.natDegree`, `qMinDegSet q ν (q ^ n) = {n}`. -/
lemma qMinDegSet_pow_self {ν : AddValuation K[X] Γ₀} (hν : ν.supp = ⊥) {q : K[X]}
    (hq : 0 < q.natDegree) (n : ℕ) : qMinDegSet q ν (q ^ n) = {n} := by
  simpa using qMinDegSet_mul_pow_of_natDegree_lt hν hq (one_ne_zero : (1 : K[X]) ≠ 0)
    (by simpa using hq) n

/-- Under `ν.supp = ⊥` and `0 < q.natDegree`, `qDelta q ν (q ^ n) = n`. -/
lemma qDelta_pow_self {ν : AddValuation K[X] Γ₀} (hν : ν.supp = ⊥) {q : K[X]}
    (hq : 0 < q.natDegree) (n : ℕ) : qDelta q ν (q ^ n) = n := by
  rw [qDelta_def, qMinDegSet_pow_self hν hq n]; simp

/-- Under `ν.supp = ⊥` and `0 < q.natDegree`, `qMinDegSet q ν q = {1}`. -/
lemma qMinDegSet_self {ν : AddValuation K[X] Γ₀} (hν : ν.supp = ⊥) {q : K[X]}
    (hq : 0 < q.natDegree) : qMinDegSet q ν q = {1} := by simpa using qMinDegSet_pow_self hν hq 1

/-- Under `ν.supp = ⊥` and `0 < q.natDegree`, `qDelta q ν q = 1`. -/
lemma qDelta_self {ν : AddValuation K[X] Γ₀} (hν : ν.supp = ⊥) {q : K[X]}
    (hq : 0 < q.natDegree) : qDelta q ν q = 1 := by rw [qDelta_def, qMinDegSet_self hν hq]; simp

/-- Negation preserves the minimal-value degree set when `0 < q.natDegree`. -/
lemma qMinDegSet_neg {q : K[X]} (hq : 0 < q.natDegree) (ν : AddValuation K[X] Γ₀) (f : K[X]) :
    qMinDegSet q ν (-f) = qMinDegSet q ν f := by
  ext i
  rw [mem_qMinDegSet_iff, mem_qMinDegSet_iff, expansionDeg_def, expansionDeg_def, natDegree_neg,
    qExpansionCoeff_neg hq, neg_mul, ν.map_neg, qTruncation_neg hq]

/-- Negation preserves the maximal minimal-value degree when `0 < q.natDegree`. -/
lemma qDelta_neg {q : K[X]} (hq : 0 < q.natDegree) (ν : AddValuation K[X] Γ₀) (f : K[X]) :
    qDelta q ν (-f) = qDelta q ν f := by rw [qDelta_def, qDelta_def, qMinDegSet_neg hq]

end Truncation

section TruncationReal

variable {K : Type*} [Field K]

/-- Real extraction of `qTruncation q ν f` for a real-valued valuation `ν`, returning `0` at `⊤`.
-/
@[expose] noncomputable def qTruncationReal (q : K[X]) (ν : AddValuation K[X] (WithTop ℝ))
    (f : K[X]) : ℝ :=
  (qTruncation q ν f).untopD 0

/-- Definitional unfolding of `PaperLib.Polynomial.qTruncationReal`. -/
lemma qTruncationReal_def (q : K[X]) (ν : AddValuation K[X] (WithTop ℝ)) (f : K[X]) :
    qTruncationReal q ν f = (qTruncation q ν f).untopD 0 := rfl

/-- The real-extracted `q`-truncation of `0` is `0`. -/
@[simp, grind =] lemma qTruncationReal_zero (q : K[X]) (ν : AddValuation K[X] (WithTop ℝ)) :
    qTruncationReal q ν 0 = 0 := by simp [qTruncationReal_def]

/-- Coercing `qTruncationReal q ν f` back to `WithTop ℝ` recovers `qTruncation q ν f` whenever
`qTruncation q ν f ≠ ⊤`. -/
@[simp] lemma coe_qTruncationReal_of_ne_top (q : K[X]) (ν : AddValuation K[X] (WithTop ℝ))
    {f : K[X]} (htop : qTruncation q ν f ≠ ⊤) :
    (qTruncationReal q ν f : WithTop ℝ) = qTruncation q ν f := by
  rw [qTruncationReal_def]; cases h : qTruncation q ν f with
  | top => exact absurd h htop
  | coe r => simp [WithTop.untopD_coe]

/-- Coercing `qTruncationReal q ν f` to `WithTop ℝ` recovers `qTruncation q ν f` when
`ν.supp = ⊥`, `0 < q.natDegree`, and `f ≠ 0`. -/
theorem coe_qTruncationReal {ν : AddValuation K[X] (WithTop ℝ)} (hν : ν.supp = ⊥) {q : K[X]}
    (hq : 0 < q.natDegree) {f : K[X]} (hf : f ≠ 0) :
    (qTruncationReal q ν f : WithTop ℝ) = qTruncation q ν f :=
  coe_qTruncationReal_of_ne_top q ν ((qTruncation_ne_top_iff hν hq).mpr hf)

end TruncationReal

/-! ### 2. Singleton attainment and ultrametric sum dominance -/

section Dominance

variable {K Γ₀ : Type*} [Field K] [LinearOrderedAddCommMonoidWithTop Γ₀]
variable {q : K[X]} {ν : AddValuation K[X] Γ₀}

/-- **Singleton attainment**: if `qMinDegSet q ν f = {k}` and `0 < q.natDegree`, then
`qTruncation q ν f = ν f`. -/
theorem qTruncation_eq_map_of_qMinDegSet_eq_singleton (hq : 0 < q.natDegree) {f : K[X]} {k : ℕ}
    (hk : qMinDegSet q ν f = {k}) : qTruncation q ν f = ν f := by
  obtain ⟨hk_le, hk_eq⟩ := (mem_qMinDegSet_iff q ν f k).mp (hk ▸ Finset.mem_singleton_self k)
  conv_rhs => rw [← sum_qExpansionCoeff_mul_pow_expansionDeg hq f]
  refine (hk_eq.symm.trans (map_sum_eq_inf_of_unique_min ν
    (s := Finset.range (expansionDeg q f + 1)) (f := fun i ↦ qExpansionCoeff q f i * q ^ i)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le)) fun i hi hne ↦ ?_).symm)
  rw [hk_eq]
  refine lt_of_le_of_ne (qTruncation_le_map_qExpansionCoeff_mul_pow q ν f i) fun heq ↦ hne ?_
  exact Finset.mem_singleton.mp (hk ▸ (mem_qMinDegSet_iff q ν f i).mpr
    ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hi), heq.symm⟩)

/-- **Singleton attainment (cardinality form)**: if `(qMinDegSet q ν f).card = 1` and
`0 < q.natDegree`, then `qTruncation q ν f = ν f`. -/
theorem qTruncation_eq_map_of_card_qMinDegSet_eq_one (hq : 0 < q.natDegree) {f : K[X]}
    (hcard : (qMinDegSet q ν f).card = 1) : qTruncation q ν f = ν f :=
  let ⟨_, hk⟩ := Finset.card_eq_one.mp hcard
  qTruncation_eq_map_of_qMinDegSet_eq_singleton hq hk

private lemma strict_dominance_right_core (hq : 0 < q.natDegree) {f g : K[X]}
    (hlt : qTruncation q ν g < qTruncation q ν f) :
    qTruncation q ν (f + g) = qTruncation q ν g ∧
      qMinDegSet q ν (f + g) = qMinDegSet q ν g := by
  have hg_ne_top : qTruncation q ν g ≠ ⊤ := hlt.ne_top
  have hterm_mem : ∀ i ∈ qMinDegSet q ν g,
      ν (qExpansionCoeff q (f + g) i * q ^ i) = qTruncation q ν g := fun i hi ↦ by
    have hgi := ((mem_qMinDegSet_iff q ν g i).mp hi).2
    have hlt_i : ν (qExpansionCoeff q g i * q ^ i) < ν (qExpansionCoeff q f i * q ^ i) :=
      hgi.symm ▸ hlt.trans_le (qTruncation_le_map_qExpansionCoeff_mul_pow q ν f i)
    rw [qExpansionCoeff_add hq, add_mul, ν.map_add_eq_of_lt_right hlt_i, hgi]
  have hterm_notMem : ∀ i, i ∉ qMinDegSet q ν g →
      qTruncation q ν g < ν (qExpansionCoeff q (f + g) i * q ^ i) := fun i hi ↦ by
    have hgi_lt : qTruncation q ν g < ν (qExpansionCoeff q g i * q ^ i) :=
      lt_of_le_of_ne (qTruncation_le_map_qExpansionCoeff_mul_pow q ν g i) fun heq ↦
        hi ((mem_qMinDegSet_iff_of_ne_top hq hg_ne_top i).mpr heq.symm)
    rw [qExpansionCoeff_add hq, add_mul]
    exact (lt_min (hlt.trans_le (qTruncation_le_map_qExpansionCoeff_mul_pow q ν f i))
      hgi_lt).trans_le (ν.map_add _ _)
  have htrunc : qTruncation q ν (f + g) = qTruncation q ν g := by
    refine le_antisymm ?_ ((min_eq_right hlt.le).symm.trans_le (qTruncation_add_ge_min hq ν f g))
    obtain ⟨i, hi⟩ := qMinDegSet_nonempty q ν g
    exact (qTruncation_le_map_qExpansionCoeff_mul_pow q ν (f + g) i).trans_eq (hterm_mem i hi)
  refine ⟨htrunc, ?_⟩
  ext i; rw [mem_qMinDegSet_iff_of_ne_top hq (htrunc ▸ hg_ne_top), htrunc]
  by_cases hi : i ∈ qMinDegSet q ν g
  · exact iff_of_true (hterm_mem i hi) hi
  · exact iff_of_false (hterm_notMem i hi).ne' hi

/-- **Strict truncation dominance (right)**. -/
theorem qTruncation_add_eq_right_of_lt (hq : 0 < q.natDegree) {f g : K[X]}
    (hlt : qTruncation q ν g < qTruncation q ν f) :
    qTruncation q ν (f + g) = qTruncation q ν g :=
  (strict_dominance_right_core hq hlt).1

/-- **Strict truncation dominance on $S_q$ (right)**. -/
theorem qMinDegSet_add_eq_right_of_lt (hq : 0 < q.natDegree) {f g : K[X]}
    (hlt : qTruncation q ν g < qTruncation q ν f) :
    qMinDegSet q ν (f + g) = qMinDegSet q ν g :=
  (strict_dominance_right_core hq hlt).2

/-- **Strict truncation dominance on $\delta_q$ (right)**. -/
theorem qDelta_add_eq_right_of_lt (hq : 0 < q.natDegree) {f g : K[X]}
    (hlt : qTruncation q ν g < qTruncation q ν f) : qDelta q ν (f + g) = qDelta q ν g := by
  rw [qDelta_def, qDelta_def, qMinDegSet_add_eq_right_of_lt hq hlt]

/-- **Strict truncation dominance (left)**. -/
theorem qTruncation_add_eq_left_of_lt (hq : 0 < q.natDegree) {f g : K[X]}
    (hlt : qTruncation q ν f < qTruncation q ν g) :
    qTruncation q ν (f + g) = qTruncation q ν f :=
  by rw [add_comm]; exact qTruncation_add_eq_right_of_lt hq hlt

/-- **Strict truncation dominance on $S_q$ (left)**. -/
theorem qMinDegSet_add_eq_left_of_lt (hq : 0 < q.natDegree) {f g : K[X]}
    (hlt : qTruncation q ν f < qTruncation q ν g) :
    qMinDegSet q ν (f + g) = qMinDegSet q ν f :=
  by rw [add_comm]; exact qMinDegSet_add_eq_right_of_lt hq hlt

/-- **Strict truncation dominance on $\delta_q$ (left)**. -/
theorem qDelta_add_eq_left_of_lt (hq : 0 < q.natDegree) {f g : K[X]}
    (hlt : qTruncation q ν f < qTruncation q ν g) : qDelta q ν (f + g) = qDelta q ν f := by
  rw [add_comm]; exact qDelta_add_eq_right_of_lt hq hlt

private lemma qDelta_dominance_right_core (hq : 0 < q.natDegree) {f g : K[X]}
    (hg_top : qTruncation q ν g ≠ ⊤) (hle : qTruncation q ν g ≤ qTruncation q ν f)
    (hd : qDelta q ν f < qDelta q ν g) :
    qTruncation q ν (f + g) = qTruncation q ν g ∧ qDelta q ν (f + g) = qDelta q ν g := by
  rcases hle.lt_or_eq with hlt | heq
  · exact ⟨qTruncation_add_eq_right_of_lt hq hlt, qDelta_add_eq_right_of_lt hq hlt⟩
  · have hf_top : qTruncation q ν f ≠ ⊤ := heq ▸ hg_top
    set d := qDelta q ν g
    have hgd := map_qExpansionCoeff_qDelta q ν g
    have hfd_lt := heq.trans_lt (qTruncation_lt_of_qDelta_lt_of_ne_top hq hf_top hd)
    have hsum_d : ν (qExpansionCoeff q (f + g) d * q ^ d) = qTruncation q ν g := by
      rw [qExpansionCoeff_add hq, add_mul, ν.map_add_eq_of_lt_right (hgd.symm ▸ hfd_lt), hgd]
    have htrunc : qTruncation q ν (f + g) = qTruncation q ν g :=
      le_antisymm ((qTruncation_le_map_qExpansionCoeff_mul_pow q ν (f + g) d).trans_eq hsum_d)
        ((min_eq_right heq.le).symm.trans_le (qTruncation_add_ge_min hq ν f g))
    refine ⟨htrunc, le_antisymm (Finset.sup_le fun i hi ↦ ?_) ?_⟩
    · by_contra hgt
      have hi_gt : d < i := lt_of_not_ge hgt
      have hsum_lt : qTruncation q ν g < ν (qExpansionCoeff q (f + g) i * q ^ i) := by
        rw [qExpansionCoeff_add hq, add_mul]
        exact (lt_min (heq.trans_lt (qTruncation_lt_of_qDelta_lt_of_ne_top hq hf_top
          (hd.trans hi_gt))) (qTruncation_lt_of_qDelta_lt_of_ne_top hq hg_top hi_gt)).trans_le
          (ν.map_add _ _)
      exact hsum_lt.ne' (htrunc ▸ ((mem_qMinDegSet_iff q ν (f + g) i).mp hi).2)
    · exact le_qDelta_of_mem_qMinDegSet
        ((mem_qMinDegSet_iff_of_ne_top hq (htrunc ▸ hg_top) d).mpr (hsum_d.trans htrunc.symm))

/-- **Maximal-degree tie-breaking (right)**. -/
theorem qTruncation_add_eq_right_of_le_of_qDelta_lt (hq : 0 < q.natDegree) {f g : K[X]}
    (hg_top : qTruncation q ν g ≠ ⊤) (hle : qTruncation q ν g ≤ qTruncation q ν f)
    (hd : qDelta q ν f < qDelta q ν g) : qTruncation q ν (f + g) = qTruncation q ν g :=
  (qDelta_dominance_right_core hq hg_top hle hd).1

/-- **Maximal-degree tie-breaking on $\delta_q$ (right)**. -/
theorem qDelta_add_eq_right_of_le_of_qDelta_lt (hq : 0 < q.natDegree) {f g : K[X]}
    (hg_top : qTruncation q ν g ≠ ⊤) (hle : qTruncation q ν g ≤ qTruncation q ν f)
    (hd : qDelta q ν f < qDelta q ν g) : qDelta q ν (f + g) = qDelta q ν g :=
  (qDelta_dominance_right_core hq hg_top hle hd).2

/-- **Maximal-degree tie-breaking (left)**. -/
theorem qTruncation_add_eq_left_of_le_of_qDelta_lt (hq : 0 < q.natDegree) {f g : K[X]}
    (hf_top : qTruncation q ν f ≠ ⊤) (hle : qTruncation q ν f ≤ qTruncation q ν g)
    (hd : qDelta q ν g < qDelta q ν f) : qTruncation q ν (f + g) = qTruncation q ν f := by
  rw [add_comm]; exact qTruncation_add_eq_right_of_le_of_qDelta_lt hq hf_top hle hd

/-- **Maximal-degree tie-breaking on $\delta_q$ (left)**. -/
theorem qDelta_add_eq_left_of_le_of_qDelta_lt (hq : 0 < q.natDegree) {f g : K[X]}
    (hf_top : qTruncation q ν f ≠ ⊤) (hle : qTruncation q ν f ≤ qTruncation q ν g)
    (hd : qDelta q ν g < qDelta q ν f) : qDelta q ν (f + g) = qDelta q ν f := by
  rw [add_comm]; exact qDelta_add_eq_right_of_le_of_qDelta_lt hq hf_top hle hd

/-- Domain-valuation form of maximal-degree tie-breaking (`ν.supp = ⊥` implies `g ≠ 0`). -/
theorem qTruncation_and_qDelta_add_eq_right_of_supp_eq_bot (hν : ν.supp = ⊥) (hq : 0 < q.natDegree)
    {f g : K[X]} (hle : qTruncation q ν g ≤ qTruncation q ν f) (hd : qDelta q ν f < qDelta q ν g) :
    qTruncation q ν (f + g) = qTruncation q ν g ∧ qDelta q ν (f + g) = qDelta q ν g :=
  qDelta_dominance_right_core hq ((qTruncation_ne_top_iff hν hq).mpr fun h ↦ by simp [h] at hd)
    hle hd

/-- If a finite sum attains truncation value `x ≠ ⊤` and every summand of truncation value `x`
has `qDelta < d`, then the sum has `qDelta < d`. -/
lemma qDelta_sum_lt_of_forall_lt {ι : Type*} (hq : 0 < q.natDegree) {s : Finset ι} {g : ι → K[X]}
    {x : Γ₀} {d : ℕ} (hx : x ≠ ⊤) (hle : ∀ j ∈ s, x ≤ qTruncation q ν (g j))
    (hd : ∀ j ∈ s, qTruncation q ν (g j) = x → qDelta q ν (g j) < d)
    (heq : qTruncation q ν (∑ j ∈ s, g j) = x) : qDelta q ν (∑ j ∈ s, g j) < d := by
  by_contra hge
  set k := qDelta q ν (∑ j ∈ s, g j)
  have hsum_lt : x < ν (qExpansionCoeff q (∑ j ∈ s, g j) k * q ^ k) := by
    rw [qExpansionCoeff_sum hq, Finset.sum_mul]
    refine ν.map_lt_sum hx fun j hj ↦ ?_
    rcases (hle j hj).lt_or_eq with hlt | heqj
    · exact hlt.trans_le (qTruncation_le_map_qExpansionCoeff_mul_pow q ν (g j) k)
    · rw [heqj]
      exact qTruncation_lt_of_qDelta_lt_of_ne_top hq (heqj.symm ▸ hx)
        ((hd j hj heqj.symm).trans_le (le_of_not_gt hge))
  exact hsum_lt.ne' ((map_qExpansionCoeff_qDelta q ν (∑ j ∈ s, g j)).trans heq)

end Dominance

end PaperLib.Polynomial

/-! ### 3. Remainder dominance, product additivity, truncation valuation, and Novacoski's bound -/

namespace PaperLib.AddValuation

open _root_.AddValuation (mem_supp_iff)
open _root_.Polynomial (C C_1 C_ne_zero hasseDeriv_natDegree_eq_C leadingCoeff_ne_zero
  natDegree_mul natDegree_mul_le)
open PaperLib.Polynomial

private lemma add_eq_add_of_le_of_le_of_ne_top {a b a' b' : WithTop ℝ} (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (hle1 : a ≤ a') (hle2 : b ≤ b') (heq : a' + b' = a + b) : a' = a ∧ b' = b := by
  lift a to ℝ using ha
  lift b to ℝ using hb
  have hne : a' + b' ≠ ⊤ := heq ▸ WithTop.coe_add a b ▸ WithTop.coe_ne_top
  lift a' to ℝ using (WithTop.add_ne_top.mp hne).1
  lift b' to ℝ using (WithTop.add_ne_top.mp hne).2
  simp only [← WithTop.coe_add, WithTop.coe_le_coe, WithTop.coe_eq_coe] at hle1 hle2 heq ⊢
  exact ⟨by linarith, by linarith⟩

section KeyPolynomialTruncation

variable {K : Type*} [Field K] {ν : AddValuation K[X] (WithTop ℝ)} {Q : K[X]}

/-- **Euclidean remainder dominance**: for an abstract key polynomial `Q` of a real-valued domain
additive valuation `ν` (`ν.supp = ⊥`), if `f ≠ 0` satisfies `polyLevel ν f < polyLevel ν Q` and
`f = q * Q + r` with `r = 0 ∨ r.natDegree < Q.natDegree`, then `r ≠ 0`, `ν f = ν r`, and
`ν r < ν (q * Q)`. -/
theorem IsAbstractKeyPolynomial.remainder_dominance (hν : ν.supp = ⊥) {f q r : K[X]}
    (hQ : IsAbstractKeyPolynomial ν Q) (hf : f ≠ 0) (hlev : polyLevel ν f < polyLevel ν Q)
    (heq : f = q * Q + r) (hr : r = 0 ∨ r.natDegree < Q.natDegree) :
    r ≠ 0 ∧ ν f = ν r ∧ ν r < ν (q * Q) := by
  have hr0 : r ≠ 0 := by
    rintro rfl; rw [add_zero] at heq
    have hq0 : q ≠ 0 := fun h ↦ hf (by rw [heq, h, zero_mul])
    exact hlev.not_ge (by rw [heq, polyLevel_mul hν hq0 hQ.ne_zero]; exact le_max_right _ _)
  refine ⟨hr0, ?_⟩
  by_cases hq0 : q = 0
  · subst hq0; rw [zero_mul, zero_add] at heq; rw [heq, zero_mul, ν.map_zero]
    exact ⟨rfl, lt_top_iff_ne_top.mpr ((ne_top_iff_ne_zero_of_supp_eq_bot hν).mpr hr0)⟩
  · have hr_lev := hQ.polyLevel_lt_of_natDegree_lt hr0 (hr.resolve_left hr0)
    set p := q * Q
    have hp0 : p ≠ 0 := mul_ne_zero hq0 hQ.ne_zero
    have hp_deg : 0 < p.natDegree := by
      rw [natDegree_mul hq0 hQ.ne_zero]; exact Nat.add_pos_right _ hQ.natDegree_pos
    have hQ_le_p : polyLevel ν Q ≤ polyLevel ν p := by
      rw [polyLevel_mul hν hq0 hQ.ne_zero]; exact le_max_right _ _
    set b := maxHasseOrder ν p
    have hb_pos : 0 < b := maxHasseOrder_pos hν hp_deg
    have hp_deriv := ((mem_maxHasseOrderFinset_iff hν hp_deg).mp (maxHasseOrder_mem ν hp_deg)).2
    have hderiv_sub : p.hasseDeriv b = f.hasseDeriv b - r.hasseDeriv b := by
      rw [show p = f - r from eq_sub_of_add_eq heq.symm, LinearMap.map_sub]
    set γ : ℝ := min (valReal ν f) (valReal ν r)
    have hγ_le_f : ((γ - (b : ℝ) * polyLevelReal ν p : ℝ) : WithTop ℝ) < ν (f.hasseDeriv b) :=
      (WithTop.coe_le_coe.mpr (sub_le_sub_right (min_le_left _ _) _)).trans_lt
        (hasseDeriv_val_gt_of_polyLevel_lt_polyLevel hν hf hp_deg (hlev.trans_le hQ_le_p) hb_pos)
    have hγ_le_r : ((γ - (b : ℝ) * polyLevelReal ν p : ℝ) : WithTop ℝ) < ν (r.hasseDeriv b) :=
      (WithTop.coe_le_coe.mpr (sub_le_sub_right (min_le_right _ _) _)).trans_lt
        (hasseDeriv_val_gt_of_polyLevel_lt_polyLevel hν hr0 hp_deg (hr_lev.trans_le hQ_le_p) hb_pos)
    have hγ_lt_p : ((γ - (b : ℝ) * polyLevelReal ν p : ℝ) : WithTop ℝ) < ν (p.hasseDeriv b) := by
      rw [hderiv_sub, sub_eq_add_neg (f.hasseDeriv b)]
      exact (lt_min hγ_le_f (by simpa using hγ_le_r)).trans_le (ν.map_add _ _)
    rw [hp_deriv, WithTop.coe_lt_coe] at hγ_lt_p
    have hmin_lt : min (ν f) (ν r) < ν p := by
      rw [← coe_valReal_of_ne_zero hν hf, ← coe_valReal_of_ne_zero hν hr0,
        ← coe_valReal_of_ne_zero hν hp0, ← WithTop.coe_min, WithTop.coe_lt_coe]; linarith
    have hfr : ν f = ν r := by
      rcases lt_trichotomy (ν f) (ν r) with hlt | heqv | hgt
      · have hfp_lt : ν f < ν p := (min_eq_left hlt.le) ▸ hmin_lt
        have hr_eq : r = f + -p := by rw [heq]; ring
        exact absurd (by rw [hr_eq, ν.map_add_eq_of_lt_left (by simpa using hfp_lt)]) hlt.ne'
      · exact heqv
      · exact absurd (by rw [heq, ν.map_add_eq_of_lt_right ((min_eq_right hgt.le) ▸ hmin_lt)])
          hgt.ne'
    have hmin_eq : min (ν f) (ν r) = ν r := by rw [hfr, min_self]
    exact ⟨hfr, hmin_eq ▸ hmin_lt⟩

/-- When `f ≠ 0` has `polyLevel ν f < polyLevel ν Q` and `expansionDeg Q f ≤ 1`, its
$Q$-truncation equals `ν f`, `qMinDegSet Q ν f = {0}`, and `qDelta Q ν f = 0`. -/
theorem IsAbstractKeyPolynomial.qMinDegSet_eq_zero_of_polyLevel_lt (hν : ν.supp = ⊥) {f : K[X]}
    (hQ : IsAbstractKeyPolynomial ν Q) (hf : f ≠ 0) (hlev : polyLevel ν f < polyLevel ν Q)
    (hqdeg : expansionDeg Q f ≤ 1) :
    qTruncation Q ν f = ν f ∧ qMinDegSet Q ν f = {0} ∧ qDelta Q ν f = 0 := by
  have hsum := sum_qExpansionCoeff_mul_pow hQ.natDegree_pos f hqdeg
  rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, mul_one, pow_one, add_comm] at hsum
  have hdom := hQ.remainder_dominance hν hf hlev hsum.symm
    (qExpansionCoeff_eq_zero_or_natDegree_lt hQ.natDegree_pos f 0)
  have hmin : qMinDegSet Q ν f = {0} := by
    have htrunc : qTruncation Q ν f = ν (qExpansionCoeff Q f 0) := by
      refine le_antisymm (by simpa using qTruncation_le_map_qExpansionCoeff_mul_pow Q ν f 0)
        ((le_qTruncation_iff_forall Q ν f _).mpr fun i ↦ ?_)
      match i with
      | 0 => simp
      | 1 => simpa using hdom.2.2.le
      | i + 2 =>
          rw [qExpansionCoeff_eq_zero_of_gt_expansionDeg hQ.natDegree_pos f (i := i + 2)
              (by omega),
            zero_mul, ν.map_zero]
          exact le_top
    ext i
    rw [mem_qMinDegSet_iff_of_supp_eq_bot hν hQ.natDegree_pos hf, htrunc, Finset.mem_singleton]
    match i with
    | 0 => simp
    | 1 => rw [pow_one]; exact iff_of_false hdom.2.2.ne' (by omega)
    | i + 2 =>
        rw [qExpansionCoeff_eq_zero_of_gt_expansionDeg hQ.natDegree_pos f (i := i + 2) (by omega),
          zero_mul, ν.map_zero]
        exact iff_of_false ((ne_top_iff_ne_zero_of_supp_eq_bot hν).mpr hdom.1).symm (by omega)
  exact ⟨qTruncation_eq_map_of_qMinDegSet_eq_singleton hQ.natDegree_pos hmin, hmin,
    by rw [qDelta_def, hmin]; simp⟩

private lemma IsAbstractKeyPolynomial.monomial_mul_core (hν : ν.supp = ⊥) {f g : K[X]}
    (hQ : IsAbstractKeyPolynomial ν Q) (hf : f ≠ 0) (hg : g ≠ 0)
    (hfd : f.natDegree < Q.natDegree) (hgd : g.natDegree < Q.natDegree) (n m : ℕ) :
    qTruncation Q ν (f * Q ^ n * (g * Q ^ m)) = ν (f * Q ^ n) + ν (g * Q ^ m) ∧
      qMinDegSet Q ν (f * Q ^ n * (g * Q ^ m)) = {n + m} := by
  have hlev : polyLevel ν (f * g) < polyLevel ν Q := by
    rw [polyLevel_mul hν hf hg]
    exact max_lt (hQ.polyLevel_lt_of_natDegree_lt hf hfd) (hQ.polyLevel_lt_of_natDegree_lt hg hgd)
  have hfg_deg : expansionDeg Q (f * g) ≤ 1 :=
    (expansionDeg_le_iff_natDegree_lt hQ.natDegree_pos (n := 1)).mpr
      (natDegree_mul_le.trans_lt (by omega))
  have hsum := sum_qExpansionCoeff_mul_pow hQ.natDegree_pos (f * g) hfg_deg
  rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, mul_one, pow_one, add_comm] at hsum
  set q := qExpansionCoeff Q (f * g) 1
  set r := qExpansionCoeff Q (f * g) 0
  have hdom := hQ.remainder_dominance hν (mul_ne_zero hf hg) hlev hsum.symm
    (qExpansionCoeff_eq_zero_or_natDegree_lt hQ.natDegree_pos (f * g) 0)
  have hprod_eq : f * Q ^ n * (g * Q ^ m) = q * Q ^ (n + m + 1) + r * Q ^ (n + m) := by
    calc f * Q ^ n * (g * Q ^ m) = (f * g) * Q ^ (n + m) := by rw [pow_add]; ring
      _ = (q * Q + r) * Q ^ (n + m) := by rw [← hsum]
      _ = q * Q ^ (n + m + 1) + r * Q ^ (n + m) := by rw [pow_succ]; ring
  have hcoeff : ∀ i : ℕ, qExpansionCoeff Q (f * Q ^ n * (g * Q ^ m)) i =
      (if i = n + m + 1 then q else 0) + (if i = n + m then r else 0) := fun i ↦ by
    rw [hprod_eq, qExpansionCoeff_add hQ.natDegree_pos,
      qExpansionCoeff_mul_pow_of_natDegree_lt hQ.natDegree_pos
        (qExpansionCoeff_eq_zero_or_natDegree_lt hQ.natDegree_pos (f * g) 1),
      qExpansionCoeff_mul_pow_of_natDegree_lt hQ.natDegree_pos
        (qExpansionCoeff_eq_zero_or_natDegree_lt hQ.natDegree_pos (f * g) 0)]
  have hval_r : ν (r * Q ^ (n + m)) = ν (f * Q ^ n) + ν (g * Q ^ m) := by
    rw [ν.map_mul, ← hdom.2.1, ν.map_mul, pow_add, ν.map_mul, ν.map_mul, ν.map_mul]; abel
  have hval_lt : ν (r * Q ^ (n + m)) < ν (q * Q ^ (n + m + 1)) := by
    rw [show q * Q ^ (n + m + 1) = (q * Q) * Q ^ (n + m) by rw [pow_succ]; ring,
      ν.map_mul, ν.map_mul]
    exact WithTop.add_lt_add_right
      ((ne_top_iff_ne_zero_of_supp_eq_bot hν).mpr (pow_ne_zero _ hQ.ne_zero)) hdom.2.2
  have htrunc : qTruncation Q ν (f * Q ^ n * (g * Q ^ m)) = ν (r * Q ^ (n + m)) := by
    refine le_antisymm ?_
      ((le_qTruncation_iff_forall Q ν (f * Q ^ n * (g * Q ^ m)) _).mpr fun i ↦ ?_)
    · have hi := qTruncation_le_map_qExpansionCoeff_mul_pow Q ν (f * Q ^ n * (g * Q ^ m)) (n + m)
      rwa [hcoeff (n + m), ite_eq_right (by omega), ite_eq_left rfl, zero_add] at hi
    · rw [hcoeff i]
      by_cases h1 : i = n + m; · subst h1; simp
      by_cases h2 : i = n + m + 1; · subst h2; simpa [h1] using hval_lt.le
      simp [h1, h2]
  refine ⟨htrunc.trans hval_r, ?_⟩
  have hprod_ne : f * Q ^ n * (g * Q ^ m) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hf (pow_ne_zero _ hQ.ne_zero))
      (mul_ne_zero hg (pow_ne_zero _ hQ.ne_zero))
  have hr_pow_ne : ν (r * Q ^ (n + m)) ≠ ⊤ :=
    (ne_top_iff_ne_zero_of_supp_eq_bot hν).mpr (mul_ne_zero hdom.1 (pow_ne_zero _ hQ.ne_zero))
  ext i
  rw [mem_qMinDegSet_iff_of_supp_eq_bot hν hQ.natDegree_pos hprod_ne, htrunc,
    Finset.mem_singleton, hcoeff i]
  by_cases h1 : i = n + m; · subst h1; simp
  by_cases h2 : i = n + m + 1
  · subst h2; rw [ite_eq_left rfl, ite_eq_right h1, add_zero]; exact iff_of_false hval_lt.ne' h1
  · rw [ite_eq_right h2, ite_eq_right h1, add_zero, zero_mul, ν.map_zero]
    exact iff_of_false hr_pow_ne.symm h1

/-- **Monomial product truncation value** for nonzero `f, g` of degree `< Q.natDegree`. -/
theorem IsAbstractKeyPolynomial.qTruncation_monomial_mul (hν : ν.supp = ⊥) {f g : K[X]}
    (hQ : IsAbstractKeyPolynomial ν Q) (hf : f ≠ 0) (hg : g ≠ 0)
    (hfd : f.natDegree < Q.natDegree) (hgd : g.natDegree < Q.natDegree) (n m : ℕ) :
    qTruncation Q ν (f * Q ^ n * (g * Q ^ m)) = ν (f * Q ^ n) + ν (g * Q ^ m) :=
  (hQ.monomial_mul_core hν hf hg hfd hgd n m).1

/-- **Monomial product minimal-value degree set** for nonzero `f, g` of degree `< Q.natDegree`. -/
theorem IsAbstractKeyPolynomial.qMinDegSet_monomial_mul (hν : ν.supp = ⊥) {f g : K[X]}
    (hQ : IsAbstractKeyPolynomial ν Q) (hf : f ≠ 0) (hg : g ≠ 0)
    (hfd : f.natDegree < Q.natDegree) (hgd : g.natDegree < Q.natDegree) (n m : ℕ) :
    qMinDegSet Q ν (f * Q ^ n * (g * Q ^ m)) = {n + m} :=
  (hQ.monomial_mul_core hν hf hg hfd hgd n m).2

/-- **Monomial product maximal minimal-value degree** for nonzero `f, g` of degree `< Q.natDegree`.
-/
theorem IsAbstractKeyPolynomial.qDelta_monomial_mul (hν : ν.supp = ⊥) {f g : K[X]}
    (hQ : IsAbstractKeyPolynomial ν Q) (hf : f ≠ 0) (hg : g ≠ 0)
    (hfd : f.natDegree < Q.natDegree) (hgd : g.natDegree < Q.natDegree) (n m : ℕ) :
    qDelta Q ν (f * Q ^ n * (g * Q ^ m)) = n + m := by
  rw [qDelta_def, hQ.qMinDegSet_monomial_mul hν hf hg hfd hgd n m]; simp

private lemma IsAbstractKeyPolynomial.qTruncation_mul_core (hν : ν.supp = ⊥) {f g : K[X]}
    (hQ : IsAbstractKeyPolynomial ν Q) (hf : f ≠ 0) (hg : g ≠ 0) :
    qTruncation Q ν (f * g) = qTruncation Q ν f + qTruncation Q ν g ∧
      qDelta Q ν (f * g) = qDelta Q ν f + qDelta Q ν g ∧
      (qMinDegSet Q ν f = {qDelta Q ν f} → qMinDegSet Q ν g = {qDelta Q ν g} →
        qMinDegSet Q ν (f * g) = {qDelta Q ν f + qDelta Q ν g}) := by
  classical
  have hq := hQ.natDegree_pos
  set d₁ := qDelta Q ν f; set d₂ := qDelta Q ν g
  set γ₀ := qTruncation Q ν f + qTruncation Q ν g
  have hf_top := (qTruncation_ne_top_iff hν hq).mpr hf
  have hg_top := (qTruncation_ne_top_iff hν hq).mpr hg
  have hγ_top : γ₀ ≠ ⊤ := WithTop.add_ne_top.mpr ⟨hf_top, hg_top⟩
  set R := Finset.range (expansionDeg Q f + 1) ×ˢ Finset.range (expansionDeg Q g + 1)
  let h : ℕ × ℕ → K[X] := fun ij ↦
    (qExpansionCoeff Q f ij.1 * Q ^ ij.1) * (qExpansionCoeff Q g ij.2 * Q ^ ij.2)
  have hmem_d : (d₁, d₂) ∈ R := Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (qDelta_le_expansionDeg Q ν f)),
      Finset.mem_range.mpr (Nat.lt_succ_of_le (qDelta_le_expansionDeg Q ν g))⟩
  have hfg_sum : f * g = ∑ ij ∈ R, h ij := by
    conv_lhs =>
      rw [← sum_qExpansionCoeff_mul_pow_expansionDeg hq f,
        ← sum_qExpansionCoeff_mul_pow_expansionDeg hq g]
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
  set P_eq := (R.erase (d₁, d₂)).filter (fun ij ↦ qTruncation Q ν (h ij) = γ₀)
  set P_gt := (R.erase (d₁, d₂)).filter (fun ij ↦ qTruncation Q ν (h ij) ≠ γ₀)
  set A := ∑ ij ∈ P_eq, h ij; set B := ∑ ij ∈ P_gt, h ij
  have hdecomp : f * g = (h (d₁, d₂) + A) + B := by
    rw [hfg_sum, ← Finset.add_sum_erase R h hmem_d,
      ← Finset.sum_filter_add_sum_filter_not (R.erase (d₁, d₂))
        (fun ij ↦ qTruncation Q ν (h ij) = γ₀) h, add_assoc]
  have hle_all : ∀ ij : ℕ × ℕ, γ₀ ≤ qTruncation Q ν (h ij) := fun ij ↦ by
    by_cases h1 : qExpansionCoeff Q f ij.1 = 0; · simp [h, h1]
    by_cases h2 : qExpansionCoeff Q g ij.2 = 0; · simp [h, h2]
    rw [hQ.qTruncation_monomial_mul hν h1 h2 (natDegree_qExpansionCoeff_lt hq f ij.1)
      (natDegree_qExpansionCoeff_lt hq g ij.2)]
    exact add_le_add (qTruncation_le_map_qExpansionCoeff_mul_pow Q ν f ij.1)
      (qTruncation_le_map_qExpansionCoeff_mul_pow Q ν g ij.2)
  have hd_core := hQ.monomial_mul_core hν (qExpansionCoeff_qDelta_ne_zero hν hq hf)
    (qExpansionCoeff_qDelta_ne_zero hν hq hg)
    (natDegree_qExpansionCoeff_lt hq f d₁) (natDegree_qExpansionCoeff_lt hq g d₂) d₁ d₂
  have hd_trunc : qTruncation Q ν (h (d₁, d₂)) = γ₀ := by
    rw [hd_core.1, map_qExpansionCoeff_qDelta Q ν f, map_qExpansionCoeff_qDelta Q ν g]
  have hd_delta : qDelta Q ν (h (d₁, d₂)) = d₁ + d₂ := by
    rw [qDelta_def, hd_core.2]; simp
  have hB_gt : γ₀ < qTruncation Q ν B := lt_qTruncation_sum hq ν hγ_top fun ij hij ↦
    lt_of_le_of_ne (hle_all ij) (Finset.mem_filter.mp hij).2.symm
  have hPeq_props : ∀ ij ∈ P_eq,
      ij.1 ∈ qMinDegSet Q ν f ∧ ij.2 ∈ qMinDegSet Q ν g ∧ qDelta Q ν (h ij) < d₁ + d₂ := by
    intro ij hij
    have hneq_d := Finset.ne_of_mem_erase (Finset.mem_filter.mp hij).1
    have heq_ij : qTruncation Q ν (h ij) = γ₀ := (Finset.mem_filter.mp hij).2
    have h1 : qExpansionCoeff Q f ij.1 ≠ 0 :=
      fun h0 ↦ hγ_top (heq_ij.symm.trans (by simp [h, h0]))
    have h2 : qExpansionCoeff Q g ij.2 ≠ 0 :=
      fun h0 ↦ hγ_top (heq_ij.symm.trans (by simp [h, h0]))
    rw [hQ.qTruncation_monomial_mul hν h1 h2 (natDegree_qExpansionCoeff_lt hq f ij.1)
      (natDegree_qExpansionCoeff_lt hq g ij.2)] at heq_ij
    obtain ⟨heq1, heq2⟩ := add_eq_add_of_le_of_le_of_ne_top hf_top hg_top
      (qTruncation_le_map_qExpansionCoeff_mul_pow Q ν f ij.1)
      (qTruncation_le_map_qExpansionCoeff_mul_pow Q ν g ij.2) heq_ij
    have hmem1 := (mem_qMinDegSet_iff_of_supp_eq_bot hν hq hf _).mpr heq1
    have hmem2 := (mem_qMinDegSet_iff_of_supp_eq_bot hν hq hg _).mpr heq2
    have hle1 := le_qDelta_of_mem_qMinDegSet hmem1
    have hle2 := le_qDelta_of_mem_qMinDegSet hmem2
    have hsum_lt : ij.1 + ij.2 < d₁ + d₂ := by
      by_contra hge; exact hneq_d (Prod.ext (by omega) (by omega))
    refine ⟨hmem1, hmem2, ?_⟩
    rwa [hQ.qDelta_monomial_mul hν h1 h2 (natDegree_qExpansionCoeff_lt hq f ij.1)
      (natDegree_qExpansionCoeff_lt hq g ij.2)]
  have hA_le : γ₀ ≤ qTruncation Q ν A :=
    le_qTruncation_sum hq ν fun ij hij ↦ (Finset.mem_filter.mp hij).2.ge
  have hdA : qTruncation Q ν (h (d₁, d₂) + A) = γ₀ ∧ qDelta Q ν (h (d₁, d₂) + A) = d₁ + d₂ := by
    rcases hA_le.lt_or_eq with hlt | heqA
    · rw [← hd_trunc] at hlt
      exact ⟨(qTruncation_add_eq_left_of_lt hq hlt).trans hd_trunc,
        (qDelta_add_eq_left_of_lt hq hlt).trans hd_delta⟩
    · have hA_delta : qDelta Q ν A < qDelta Q ν (h (d₁, d₂)) := hd_delta.symm ▸
        qDelta_sum_lt_of_forall_lt hq hγ_top
          (fun ij hij ↦ (Finset.mem_filter.mp hij).2.ge)
          (fun ij hij _ ↦ (hPeq_props ij hij).2.2) heqA.symm
      exact ⟨(qTruncation_add_eq_left_of_le_of_qDelta_lt hq (hd_trunc ▸ hγ_top)
          (hd_trunc.trans heqA).le hA_delta).trans hd_trunc,
        (qDelta_add_eq_left_of_le_of_qDelta_lt hq (hd_trunc ▸ hγ_top)
          (hd_trunc.trans heqA).le hA_delta).trans hd_delta⟩
  have hlt_B : qTruncation Q ν (h (d₁, d₂) + A) < qTruncation Q ν B := hdA.1.symm ▸ hB_gt
  refine ⟨by rw [hdecomp, qTruncation_add_eq_left_of_lt hq hlt_B, hdA.1],
    by rw [hdecomp, qDelta_add_eq_left_of_lt hq hlt_B, hdA.2], fun hsf hsg ↦ ?_⟩
  have hPeq_empty : P_eq = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun ij hij ↦ by
    have ⟨h1, h2, _⟩ := hPeq_props ij hij
    rw [hsf, Finset.mem_singleton] at h1; rw [hsg, Finset.mem_singleton] at h2
    exact Finset.ne_of_mem_erase (Finset.mem_filter.mp hij).1 (Prod.ext h1 h2)
  rw [hdecomp, qMinDegSet_add_eq_left_of_lt hq hlt_B, show A = 0 by simp [A, hPeq_empty],
    add_zero, hd_core.2]

/-- **Product additivity of key-polynomial truncations** for all `f, g : K[X]`. -/
theorem IsAbstractKeyPolynomial.qTruncation_mul (hν : ν.supp = ⊥)
    (hQ : IsAbstractKeyPolynomial ν Q) (f g : K[X]) :
    qTruncation Q ν (f * g) = qTruncation Q ν f + qTruncation Q ν g := by
  by_cases hf : f = 0; · subst hf; simp
  by_cases hg : g = 0; · subst hg; simp
  exact (hQ.qTruncation_mul_core hν hf hg).1

/-- **Product additivity of maximal minimal-value degree** for nonzero `f, g : K[X]`. -/
theorem IsAbstractKeyPolynomial.qDelta_mul (hν : ν.supp = ⊥) (hQ : IsAbstractKeyPolynomial ν Q)
    {f g : K[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    qDelta Q ν (f * g) = qDelta Q ν f + qDelta Q ν g :=
  (hQ.qTruncation_mul_core hν hf hg).2.1

/-- **Singleton product rule**: if `qMinDegSet Q ν f = {a}` and `qMinDegSet Q ν g = {b}` for
nonzero `f, g`, then `qMinDegSet Q ν (f * g) = {a + b}`. -/
theorem IsAbstractKeyPolynomial.qMinDegSet_mul_of_singleton (hν : ν.supp = ⊥)
    (hQ : IsAbstractKeyPolynomial ν Q) {f g : K[X]} (hf : f ≠ 0) (hg : g ≠ 0) {a b : ℕ}
    (ha : qMinDegSet Q ν f = {a}) (hb : qMinDegSet Q ν g = {b}) :
    qMinDegSet Q ν (f * g) = {a + b} := by
  have hda : qDelta Q ν f = a := by rw [qDelta_def, ha]; simp
  have hdb : qDelta Q ν g = b := by rw [qDelta_def, hb]; simp
  simpa [hda, hdb] using (hQ.qTruncation_mul_core hν hf hg).2.2 (hda ▸ ha) (hdb ▸ hb)

/-- **Singleton product rule (cardinality form)** for nonzero `f, g`. -/
theorem IsAbstractKeyPolynomial.qMinDegSet_mul_of_card_eq_one (hν : ν.supp = ⊥)
    (hQ : IsAbstractKeyPolynomial ν Q) {f g : K[X]} (hf : f ≠ 0) (hg : g ≠ 0)
    (hcf : (qMinDegSet Q ν f).card = 1) (hcg : (qMinDegSet Q ν g).card = 1) :
    qMinDegSet Q ν (f * g) = {qDelta Q ν f + qDelta Q ν g} ∧
      qTruncation Q ν (f * g) = ν (f * g) := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcf; obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcg
  have hda : qDelta Q ν f = a := by rw [qDelta_def, ha]; simp
  have hdb : qDelta Q ν g = b := by rw [qDelta_def, hb]; simp
  have hset : qMinDegSet Q ν (f * g) = {qDelta Q ν f + qDelta Q ν g} := by
    simpa [hda, hdb] using hQ.qMinDegSet_mul_of_singleton hν hf hg ha hb
  exact ⟨hset, qTruncation_eq_map_of_qMinDegSet_eq_singleton hQ.natDegree_pos hset⟩

/-- **The key-polynomial truncation valuation**: bundled `AddValuation K[X] (WithTop ℝ)` induced
by `qTruncation Q ν` for an abstract key polynomial `Q` of a domain valuation `ν` (`ν.supp = ⊥`).
-/
@[expose] noncomputable def IsAbstractKeyPolynomial.qTruncationAddValuation (hν : ν.supp = ⊥)
    (hQ : IsAbstractKeyPolynomial ν Q) : AddValuation K[X] (WithTop ℝ) :=
  _root_.AddValuation.of (qTruncation Q ν) (qTruncation_zero Q ν)
    (qTruncation_one hQ.natDegree_pos ν)
    (qTruncation_add_ge_min hQ.natDegree_pos ν) (hQ.qTruncation_mul hν)

/-- Evaluation of `PaperLib.AddValuation.IsAbstractKeyPolynomial.qTruncationAddValuation`. -/
@[simp, grind =] theorem IsAbstractKeyPolynomial.qTruncationAddValuation_apply (hν : ν.supp = ⊥)
    (hQ : IsAbstractKeyPolynomial ν Q) (f : K[X]) :
    hQ.qTruncationAddValuation hν f = qTruncation Q ν f := rfl

/-- The key-polynomial truncation valuation has trivial support. -/
@[simp] theorem IsAbstractKeyPolynomial.supp_qTruncationAddValuation (hν : ν.supp = ⊥)
    (hQ : IsAbstractKeyPolynomial ν Q) : (hQ.qTruncationAddValuation hν).supp = ⊥ := by
  ext f; rw [mem_supp_iff, Ideal.mem_bot, qTruncationAddValuation_apply,
    qTruncation_eq_top_iff hν hQ.natDegree_pos]

/-- The key-polynomial truncation valuation is bounded above by `ν`. -/
theorem IsAbstractKeyPolynomial.qTruncationAddValuation_le (hν : ν.supp = ⊥)
    (hQ : IsAbstractKeyPolynomial ν Q) (f : K[X]) : hQ.qTruncationAddValuation hν f ≤ ν f :=
  qTruncation_le_map hQ.natDegree_pos ν f

/-- The key-polynomial truncation valuation agrees with `ν` when `f = 0` or
`f.natDegree < Q.natDegree`. -/
theorem IsAbstractKeyPolynomial.qTruncationAddValuation_eq_of_natDegree_lt (hν : ν.supp = ⊥)
    (hQ : IsAbstractKeyPolynomial ν Q) {f : K[X]} (hf : f = 0 ∨ f.natDegree < Q.natDegree) :
    hQ.qTruncationAddValuation hν f = ν f :=
  qTruncation_of_natDegree_lt hQ.natDegree_pos ν hf

/-- The key-polynomial truncation valuation agrees with `ν` at `Q`. -/
theorem IsAbstractKeyPolynomial.qTruncationAddValuation_self (hν : ν.supp = ⊥)
    (hQ : IsAbstractKeyPolynomial ν Q) :
    hQ.qTruncationAddValuation hν Q = ν Q := qTruncation_self hQ.natDegree_pos ν

end KeyPolynomialTruncation

/-! ### 4. Novacoski's linear slope bound -/

section NovacoskiBound

variable {K : Type*} [Field K] {ν : AddValuation K[X] (WithTop ℝ)}

/-- **Novacoski's linear slope bound (general nonconstant form)**. -/
theorem valReal_sub_leadingCoeff_le_natDegree_mul_polyLevelReal (hν : ν.supp = ⊥) {f : K[X]}
    (hf : 0 < f.natDegree) :
    valReal ν f - valReal ν (C f.leadingCoeff) ≤ (f.natDegree : ℝ) * polyLevelReal ν f := by
  have hlc0 : C f.leadingCoeff ≠ 0 :=
    C_ne_zero.mpr (leadingCoeff_ne_zero.mpr fun h ↦ by simp [h] at hf)
  have hge := hasseDeriv_val_ge hν hf f.natDegree
  rw [hasseDeriv_natDegree_eq_C, ← coe_valReal_of_ne_zero hν hlc0,
    WithTop.coe_le_coe] at hge; linarith

/-- **Novacoski's linear slope bound for monic polynomials**. -/
theorem valReal_le_natDegree_mul_polyLevelReal_of_monic (hν : ν.supp = ⊥) {f : K[X]}
    (hmon : f.Monic) (hf : 0 < f.natDegree) :
    valReal ν f ≤ (f.natDegree : ℝ) * polyLevelReal ν f := by
  have h := valReal_sub_leadingCoeff_le_natDegree_mul_polyLevelReal hν hf
  rwa [hmon.leadingCoeff, C_1, valReal_one, sub_zero] at h

/-- **Novacoski's bound along level comparison** for a key polynomial `Q` and nonconstant `F`. -/
theorem IsAbstractKeyPolynomial.valReal_le_natDegree_mul_polyLevelReal (hν : ν.supp = ⊥)
    {Q F : K[X]} (hQ : IsAbstractKeyPolynomial ν Q) (hF : 0 < F.natDegree)
    (hle : polyLevel ν Q ≤ polyLevel ν F) :
    valReal ν Q ≤ (Q.natDegree : ℝ) * polyLevelReal ν F :=
  (valReal_le_natDegree_mul_polyLevelReal_of_monic hν hQ.monic hQ.natDegree_pos).trans
    (mul_le_mul_of_nonneg_left ((polyLevelReal_le_iff hν hQ.natDegree_pos hF).mpr hle)
      (Nat.cast_nonneg _))

/-- **Novacoski's strict bound below a key polynomial** for monic `g` of smaller positive degree.
-/
theorem IsAbstractKeyPolynomial.valReal_lt_natDegree_mul_polyLevelReal (hν : ν.supp = ⊥)
    {F g : K[X]} (hF : IsAbstractKeyPolynomial ν F) (hg_mon : g.Monic) (hg_pos : 0 < g.natDegree)
    (hdeg : g.natDegree < F.natDegree) :
    valReal ν g < (g.natDegree : ℝ) * polyLevelReal ν F :=
  (valReal_le_natDegree_mul_polyLevelReal_of_monic hν hg_mon hg_pos).trans_lt
    (mul_lt_mul_of_pos_left (hF.polyLevelReal_lt_of_natDegree_lt hν hg_pos hdeg)
      (Nat.cast_pos.mpr hg_pos))

end NovacoskiBound

end PaperLib.AddValuation

/-! ### 5. Counterexample to singleton preservation under addition and witnesses over `ℚ[X]` -/

namespace PaperLib.Polynomial

open _root_.Polynomial
open PaperLib.AddValuation (IsAbstractKeyPolynomial isAbstractKeyPolynomial_X_add_C
  isAbstractKeyPolynomial_of_monic_of_natDegree_eq_one)

section Witnesses

/-- **Counterexample to singleton preservation under addition**: for
`ν := gaussTrailAddValuation ℚ`, `Q = X`, `f = X`, and `g = X ^ 2`, both `qMinDegSet Q ν f = {1}`
and `qMinDegSet Q ν g = {2}` are singletons, yet
`qMinDegSet Q ν (f + g) = {1} ≠ {3} = {qDelta Q ν f + qDelta Q ν g}`. -/
private theorem exists_qMinDegSet_add_ne_singleton_add_qDelta :
    ∃ (ν : AddValuation ℚ[X] (WithTop ℝ)) (Q f g : ℚ[X]),
      ν.supp = ⊥ ∧ IsAbstractKeyPolynomial ν Q ∧ f ≠ 0 ∧ g ≠ 0 ∧
        qMinDegSet Q ν f = {1} ∧ qMinDegSet Q ν g = {2} ∧ qMinDegSet Q ν (f + g) = {1} ∧
        qMinDegSet Q ν (f + g) ≠ {qDelta Q ν f + qDelta Q ν g} := by
  let ν := gaussTrailAddValuation ℚ
  have hν := supp_gaussTrailAddValuation ℚ
  have hX_deg : (0 : ℕ) < (X : ℚ[X]).natDegree := by simp
  have hset1 : qMinDegSet (X : ℚ[X]) ν X = {1} := qMinDegSet_self hν hX_deg
  have hlt : qTruncation (X : ℚ[X]) ν X < qTruncation (X : ℚ[X]) ν (X ^ 2) := by
    rw [qTruncation_self hX_deg, qTruncation_pow_self hX_deg,
      gaussTrailAddValuation_apply_of_ne_zero (X_ne_zero (R := ℚ)),
      gaussTrailAddValuation_apply_of_ne_zero (pow_ne_zero 2 (X_ne_zero (R := ℚ))),
      natTrailingDegree_X, natTrailingDegree_X_pow]; norm_num
  have hsum_set : qMinDegSet (X : ℚ[X]) ν (X + X ^ 2) = {1} :=
    (qMinDegSet_add_eq_left_of_lt hX_deg hlt).trans hset1
  refine ⟨ν, X, X, X ^ 2, hν, isAbstractKeyPolynomial_of_monic_of_natDegree_eq_one hν monic_X
    natDegree_X, X_ne_zero, pow_ne_zero 2 X_ne_zero, hset1, qMinDegSet_pow_self hν hX_deg 2,
    hsum_set, ?_⟩
  rw [hsum_set, qDelta_self hν hX_deg, qDelta_pow_self hν hX_deg 2]; decide

/-- Concrete equality witness over `ℚ[X]`: `qTruncation X ν (X + 1) = 0 = ν (X + 1)`. -/
private theorem qTruncation_eq_witness_rat :
    ∃ (ν : AddValuation ℚ[X] (WithTop ℝ)) (Q f : ℚ[X]),
      ν.supp = ⊥ ∧ IsAbstractKeyPolynomial ν Q ∧ qTruncation Q ν f = 0 ∧ ν f = 0 := by
  let ν := gaussTrailAddValuation ℚ
  have hν := supp_gaussTrailAddValuation ℚ
  have hX_deg : (0 : ℕ) < (X : ℚ[X]).natDegree := by simp
  have hlt : qTruncation (X : ℚ[X]) ν 1 < qTruncation (X : ℚ[X]) ν X := by
    rw [qTruncation_one hX_deg, qTruncation_self hX_deg,
      gaussTrailAddValuation_apply_of_ne_zero (X_ne_zero (R := ℚ)), natTrailingDegree_X]; norm_num
  have hne : (X + 1 : ℚ[X]) ≠ 0 := fun h ↦ by
    have := congrArg (fun p : ℚ[X] ↦ p.coeff 0) h; simp at this
  exact ⟨ν, X, X + 1, hν,
    isAbstractKeyPolynomial_of_monic_of_natDegree_eq_one hν monic_X natDegree_X,
    by rw [qTruncation_add_eq_right_of_lt hX_deg hlt, qTruncation_one hX_deg],
    by rw [gaussTrailAddValuation_apply_of_ne_zero hne,
      natTrailingDegree_eq_zero.mpr (Or.inr (by simp)), Nat.cast_zero, WithTop.coe_zero]⟩

/-- Concrete strict-truncation witness over `ℚ[X]`: for key polynomial `Q = X + 1`,
`qTruncation (X + 1) ν X = 0 < 1 = ν X`. -/
private theorem qTruncation_lt_witness_rat :
    ∃ (ν : AddValuation ℚ[X] (WithTop ℝ)) (Q f : ℚ[X]),
      ν.supp = ⊥ ∧ IsAbstractKeyPolynomial ν Q ∧
        qTruncation Q ν f = 0 ∧ ν f = 1 ∧ qTruncation Q ν f < ν f := by
  let ν := gaussTrailAddValuation ℚ; let Q : ℚ[X] := X + 1
  have hν := supp_gaussTrailAddValuation ℚ
  have hQ : IsAbstractKeyPolynomial ν Q := by
    simpa [Q] using isAbstractKeyPolynomial_X_add_C hν (1 : ℚ)
  have hQ_deg : Q.natDegree = 1 := by simp [Q]
  have hQ_pos : 0 < Q.natDegree := by omega
  have hX_eq : (X : ℚ[X]) = Q + (-1 : ℚ[X]) := by simp [Q]
  have hνQ : ν Q = 0 := by
    rw [gaussTrailAddValuation_apply_of_ne_zero hQ.ne_zero,
      natTrailingDegree_eq_zero.mpr (Or.inr (by simp [Q])), Nat.cast_zero, WithTop.coe_zero]
  have htrunc : qTruncation Q ν X = 0 := le_antisymm
    (by
      have hle := qTruncation_le_map_qExpansionCoeff_mul_pow Q ν X 0
      have hc0 : qExpansionCoeff Q X 0 = -1 := by
        rw [hX_eq, qExpansionCoeff_add hQ_pos, qExpansionCoeff_self hQ_pos,
          qExpansionCoeff_of_natDegree_lt hQ_pos (Or.inr (by simp [hQ_deg]))]; simp
      rwa [hc0, pow_zero, mul_one, ν.map_neg, ν.map_one] at hle)
    (by
      rw [hX_eq]; refine le_trans ?_ (qTruncation_add_ge_min hQ_pos ν Q (-1))
      rw [qTruncation_self hQ_pos, hνQ, qTruncation_neg hQ_pos, qTruncation_one hQ_pos, min_self])
  have hνX : ν X = 1 := by
    rw [gaussTrailAddValuation_apply_of_ne_zero (X_ne_zero (R := ℚ)), natTrailingDegree_X,
      Nat.cast_one, WithTop.coe_one]
  exact ⟨ν, Q, X, hν, hQ, htrunc, hνX, by rw [htrunc, hνX]; exact WithTop.coe_lt_coe.mpr one_pos⟩

end Witnesses

end PaperLib.Polynomial
