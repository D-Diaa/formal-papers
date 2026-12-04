/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import PaperLib.RingTheory.Valuation.KeyPolynomial.Expansion

/-!
# Base-$q$ Polynomial Expansions

This module develops base-$q$ (or $q$-adic) polynomial expansions over commutative semirings,
commutative rings (for monic divisors $q$), and fields (for arbitrary divisors $q$ of positive
degree), building on `PaperLib.Polynomial.expansionDeg` and `PaperLib.Polynomial.expansionCoeff`
from `PaperLib.RingTheory.Valuation.KeyPolynomial.Expansion`, under standard Lean axioms.

Given $q \in R[X]$ of positive degree and $f \in R[X]$, a $q$-expansion of $f$ is a finitely
supported sequence $(c_i)_{i \in \mathbb{N}}$ in $R[X]$ with $c_i = 0$ or $\deg(c_i) < \deg(q)$
and $f = \sum_{i = 0}^{N} c_i q^i$ for all sufficiently large $N$. Over a commutative ring with
$q$ monic of positive degree, or over a field with $\deg(q) > 0$, every polynomial admits a unique
$q$-expansion, computed by iterating division with remainder by $q$. For monic $q_1, q_2 \in R[X]$
of equal positive degree, we prove the complete monic shift theory: the binomial transition
formula for $a q_2^i$, degree and leading-coefficient preservation on the diagonal, exact
preservation of constant leading coefficients, and upper-triangular conversion of
$q_2$-expansions into $q_1$-expansions, along with the corresponding field corollaries.

## Main definitions

* `PaperLib.Polynomial.IsQExpansion`: $q$-expansion predicate over a commutative semiring.
* `PaperLib.Polynomial.qExpansionCoeff`: Euclidean $q$-expansion digits over a field.

## Main results

* `PaperLib.Polynomial.isQExpansion_expansionCoeff`,
  `PaperLib.Polynomial.IsQExpansion.eq_expansionCoeff`,
  `PaperLib.Polynomial.IsQExpansion.eq_of_monic`,
  `PaperLib.Polynomial.leadingCoeff_eq_leadingCoeff_expansionCoeff`: existence, uniqueness, and
  leading-coefficient identity for monic $q$-expansions over a commutative ring.
* `PaperLib.Polynomial.expansionCoeff_monic_of_natDegree_eq`,
  `PaperLib.Polynomial.expansionCoeff_mul_pow_monic_eq_sum_choose`,
  `PaperLib.Polynomial.expansionCoeff_mul_pow_monic_self_of_natDegree_eq_zero`,
  `PaperLib.Polynomial.expansionCoeff_eq_sum_Icc_of_monic_natDegree_eq`: monic same-degree
  shift formulas over a commutative ring.
* `PaperLib.Polynomial.isQExpansion_qExpansionCoeff`,
  `PaperLib.Polynomial.IsQExpansion.eq_qExpansionCoeff`,
  `PaperLib.Polynomial.isQExpansion_iff_eq_qExpansionCoeff`,
  `PaperLib.Polynomial.leadingCoeff_eq_leadingCoeff_qExpansionCoeff_mul_pow`,
  `PaperLib.Polynomial.qExpansionCoeff_eq_sum_Icc_of_monic_natDegree_eq`: existence, uniqueness,
  leading-coefficient identity, and monic shift corollaries over a field.

## References

* S. Mac Lane, *A construction for absolute values in polynomial rings*, Trans. Amer. Math. Soc.
  40 (1936), 363–395, doi:10.1090/s0002-9947-1936-1501879-8.
* M. Vaquié, *Extension d'une valuation*, Trans. Amer. Math. Soc. 359 (2007), 3439–3481,
  doi:10.1090/s0002-9947-07-04184-0.
* J. Novacoski, M. Spivakovsky, *Key polynomials and pseudo-convergent sequences*, J. Algebra 495
  (2018), 199–219, doi:10.1016/j.jalgebra.2017.11.006.
* S. Lang, *Algebra*, Revised 3rd ed., Graduate Texts in Mathematics 211, Springer, New York,
  2002, doi:10.1007/978-1-4613-0041-0.

## Tags

key polynomial, q-adic expansion, polynomial expansion, monic shift, Euclidean division
-/

public section

open scoped Polynomial

namespace PaperLib.Polynomial

open Finset
open _root_.Polynomial

/-! ### 1. $q$-degree helpers and the $q$-expansion predicate over a commutative semiring -/

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- The `0`-expansion degree of any polynomial `f` is `0`. -/
@[simp, grind =]
lemma expansionDeg_zero_left (f : R[X]) : expansionDeg 0 f = 0 := by simp [expansionDeg_def]

/-- If `f.natDegree < q.natDegree`, then `expansionDeg q f = 0`. -/
lemma expansionDeg_eq_zero_of_natDegree_lt {q f : R[X]} (h : f.natDegree < q.natDegree) :
    expansionDeg q f = 0 := Nat.div_eq_of_lt h

/-- If `q.natDegree = 0`, then `expansionDeg q f = 0`. -/
lemma expansionDeg_eq_zero_of_natDegree_eq_zero {q f : R[X]} (hq : q.natDegree = 0) :
    expansionDeg q f = 0 := by simp [expansionDeg_def, hq]

/-- The $q$-expansion degree of `f` is at most `f.natDegree`. -/
lemma expansionDeg_le_natDegree (q f : R[X]) : expansionDeg q f ≤ f.natDegree :=
  Nat.div_le_self _ _

/-- `expansionDeg q` is monotone with respect to `natDegree`. -/
lemma expansionDeg_le_of_natDegree_le {q f g : R[X]} (h : f.natDegree ≤ g.natDegree) :
    expansionDeg q f ≤ expansionDeg q g := Nat.div_le_div_right h

/-- Divisors of equal degree induce the same `expansionDeg` on every polynomial `f`. -/
lemma expansionDeg_eq_of_natDegree_eq_divisor {q₁ q₂ : R[X]} (hdeg : q₁.natDegree = q₂.natDegree)
    (f : R[X]) : expansionDeg q₁ f = expansionDeg q₂ f := by simp [expansionDeg_def, hdeg]

/-- Characterization of `expansionDeg q f ≤ n` by `f.natDegree < (n + 1) * q.natDegree` when
`0 < q.natDegree`. -/
lemma expansionDeg_le_iff_natDegree_lt {q f : R[X]} (hq : 0 < q.natDegree) {n : ℕ} :
    expansionDeg q f ≤ n ↔ f.natDegree < (n + 1) * q.natDegree := by
  rw [expansionDeg_def, Nat.div_le_iff_le_mul_add_pred hq]
  have hmul : (n + 1) * q.natDegree = q.natDegree * n + q.natDegree := by ring
  omega

/-- Multiplication by `q ^ n` shifts `expansionDeg` by `n` when `q` is monic of positive degree
and `a ≠ 0`. -/
lemma expansionDeg_mul_pow_of_monic {q a : R[X]} (hq : q.Monic) (hq_pos : 0 < q.natDegree)
    (ha : a ≠ 0) (n : ℕ) : expansionDeg q (a * q ^ n) = expansionDeg q a + n := by
  rw [expansionDeg_def, mul_comm, (hq.pow n).natDegree_mul' ha, hq.natDegree_pow, add_comm,
    Nat.add_mul_div_right _ _ hq_pos, expansionDeg_def]

/-- For monic `q` of positive degree, `g ≠ 0`, and `r.natDegree < q.natDegree`, the
$q$-expansion degree of `g * q + r` is `expansionDeg q g + 1`. -/
lemma expansionDeg_mul_add_of_natDegree_lt {q g r : R[X]} (hq : q.Monic)
    (hq_pos : 0 < q.natDegree) (hg : g ≠ 0) (hr : r.natDegree < q.natDegree) :
    expansionDeg q (g * q + r) = expansionDeg q g + 1 := by
  have hdeg_gq : (g * q).natDegree = g.natDegree + q.natDegree := by
    rw [mul_comm, hq.natDegree_mul' hg, add_comm]
  rw [expansionDeg_def,
    natDegree_add_eq_left_of_natDegree_lt (by omega : r.natDegree < (g * q).natDegree),
    hdeg_gq, Nat.add_div_right _ hq_pos, expansionDeg_def]

/-- For monic `q₂` of the same positive degree as `q₁` and nonzero `a` with
`a.natDegree < q₁.natDegree`, the `q₁`-expansion degree of `a * q₂ ^ n` is `n`. -/
theorem expansionDeg_mul_pow_monic_of_natDegree_eq {q₁ q₂ a : R[X]}
    (hq₂ : q₂.Monic) (hq_pos : 0 < q₁.natDegree) (hdeg : q₁.natDegree = q₂.natDegree)
    (ha0 : a ≠ 0) (ha : a.natDegree < q₁.natDegree) (n : ℕ) :
    expansionDeg q₁ (a * q₂ ^ n) = n := by
  rw [expansionDeg_def, mul_comm, (hq₂.pow n).natDegree_mul' ha0, hq₂.natDegree_pow, ← hdeg,
    add_comm, Nat.add_mul_div_right _ _ hq_pos, Nat.div_eq_of_lt ha, zero_add]

/-- A sequence `c : ℕ → R[X]` is a `q`-expansion of `f` if every `c i` is `0` or has
`natDegree < q.natDegree`, `c` is eventually `0`, and `f = ∑ i ∈ range (N + 1), c i * q ^ i`
for every `N` above the support of `c`. -/
@[expose] def IsQExpansion (q f : R[X]) (c : ℕ → R[X]) : Prop :=
  (∀ i, c i = 0 ∨ (c i).natDegree < q.natDegree) ∧
    (∃ N, ∀ i > N, c i = 0) ∧
    ∀ N, (∀ i > N, c i = 0) → f = ∑ i ∈ range (N + 1), c i * q ^ i

/-- Unfolding lemma for `PaperLib.Polynomial.IsQExpansion`. -/
lemma isQExpansion_def (q f : R[X]) (c : ℕ → R[X]) :
    IsQExpansion q f c ↔
      (∀ i, c i = 0 ∨ (c i).natDegree < q.natDegree) ∧
        (∃ N, ∀ i > N, c i = 0) ∧
        ∀ N, (∀ i > N, c i = 0) → f = ∑ i ∈ range (N + 1), c i * q ^ i := Iff.rfl

private lemma sum_range_eq_of_eq_zero_of_gt {q : R[X]} {c : ℕ → R[X]} {N M : ℕ}
    (hN : ∀ i > N, c i = 0) (hM : ∀ i > M, c i = 0) :
    ∑ i ∈ range (N + 1), c i * q ^ i = ∑ i ∈ range (M + 1), c i * q ^ i := by
  wlog hNM : N ≤ M generalizing N M
  · exact (this hM hN (le_of_not_ge hNM)).symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hNM)) fun i _ hi ↦ ?_
  simp only [Finset.mem_range, not_lt] at hi
  rw [hN i (by omega), zero_mul]

/-- Characterization of `IsQExpansion q f c` via a single support bound `N`. -/
@[grind =]
lemma isQExpansion_iff {q f : R[X]} {c : ℕ → R[X]} :
    IsQExpansion q f c ↔
      (∀ i, c i = 0 ∨ (c i).natDegree < q.natDegree) ∧
        ∃ N, (∀ i > N, c i = 0) ∧ f = ∑ i ∈ range (N + 1), c i * q ^ i :=
  ⟨fun ⟨hdeg, ⟨N, hN⟩, hsum⟩ ↦ ⟨hdeg, N, hN, hsum N hN⟩,
   fun ⟨hdeg, N, hN, hsum⟩ ↦
     ⟨hdeg, ⟨N, hN⟩, fun _ hM ↦ hsum.trans (sum_range_eq_of_eq_zero_of_gt hN hM)⟩⟩

/-- Every coefficient of a `q`-expansion vanishes or has degree strictly less than `q.natDegree`. -/
lemma IsQExpansion.coeff_eq_zero_or_natDegree_lt {q f : R[X]} {c : ℕ → R[X]}
    (h : IsQExpansion q f c) (i : ℕ) : c i = 0 ∨ (c i).natDegree < q.natDegree := h.1 i

/-- A `q`-expansion is eventually zero. -/
lemma IsQExpansion.exists_bound {q f : R[X]} {c : ℕ → R[X]} (h : IsQExpansion q f c) :
    ∃ N, ∀ i > N, c i = 0 := h.2.1

/-- Summing a `q`-expansion of `f` up to any bound above its support recovers `f`. -/
lemma IsQExpansion.sum_eq {q f : R[X]} {c : ℕ → R[X]} (h : IsQExpansion q f c)
    {N : ℕ} (hN : ∀ i > N, c i = 0) : f = ∑ i ∈ range (N + 1), c i * q ^ i := h.2.2 N hN

/-- Any `q`-expansion with `q.natDegree = 0` is identically zero. -/
lemma IsQExpansion.eq_zero_of_natDegree_eq_zero {q f : R[X]} {c : ℕ → R[X]}
    (h : IsQExpansion q f c) (hq : q.natDegree = 0) : c = 0 :=
  _root_.funext fun i ↦ (h.1 i).elim id fun hlt ↦ (by omega)

/-- The zero sequence is a `q`-expansion of `0`. -/
lemma isQExpansion_zero (q : R[X]) : IsQExpansion q 0 (fun _ ↦ 0) :=
  isQExpansion_iff.mpr ⟨fun _ ↦ Or.inl rfl, 0, fun _ _ ↦ rfl, by simp⟩

/-- A polynomial `f` with `f = 0 ∨ f.natDegree < q.natDegree` has singleton `q`-expansion
supported at `0`. -/
lemma isQExpansion_of_natDegree_lt {q f : R[X]} (hf : f = 0 ∨ f.natDegree < q.natDegree) :
    IsQExpansion q f (fun i ↦ if i = 0 then f else 0) :=
  isQExpansion_iff.mpr ⟨fun i ↦ by split_ifs <;> [exact hf; exact Or.inl rfl],
    0, fun i hi ↦ ite_eq_right (by omega), by simp⟩

/-- Characterization of `IsQExpansion q f c` in terms of finite support `Function.support c`. -/
lemma isQExpansion_iff_finite_support {q f : R[X]} {c : ℕ → R[X]} :
    IsQExpansion q f c ↔
      (∀ i, c i = 0 ∨ (c i).natDegree < q.natDegree) ∧
        (Function.support c).Finite ∧
        ∀ s : Finset ℕ, Function.support c ⊆ (s : Set ℕ) → f = ∑ i ∈ s, c i * q ^ i := by
  rw [isQExpansion_iff]
  constructor
  · rintro ⟨hdeg, N, hN, hsum⟩
    have hsub : Function.support c ⊆ (range (N + 1) : Set ℕ) := fun i hi ↦ by
      simp only [Finset.coe_range, Set.mem_Iio]; by_contra hge; exact hi (hN i (by omega))
    refine ⟨hdeg, (range (N + 1)).finite_toSet.subset hsub, fun s hs ↦ hsum.trans ?_⟩
    exact (Finset.sum_subset_zero_on_sdiff (Finset.subset_union_left (s₂ := s))
        (fun i hi ↦ by simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hi
                       rw [hN i (by omega), zero_mul]) (fun _ _ ↦ rfl)).trans
      (Finset.sum_subset_zero_on_sdiff (Finset.subset_union_right (s₁ := range (N + 1)))
        (fun i hi ↦ by simp only [Finset.mem_sdiff] at hi
                       rw [not_not.mp fun hc ↦ hi.2 (hs hc), zero_mul]) (fun _ _ ↦ rfl)).symm
  · rintro ⟨hdeg, hfin, hsum⟩
    refine ⟨hdeg, hfin.toFinset.sup id, fun i hi ↦ by_contra fun hne ↦
        not_le_of_gt hi (Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hne)),
      hsum (range (hfin.toFinset.sup id + 1)) fun i hi ↦ by
        simp only [Finset.coe_range, Set.mem_Iio]
        exact Nat.lt_succ_of_le (Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hi))⟩

end CommSemiring

/-! ### 2. Monic $q$-expansions, uniqueness, leading coefficients, and shifts over a ring -/

section CommRing

variable {R : Type*} [CommRing R]

private lemma degree_lt_of_eq_zero_or_natDegree_lt {q f : R[X]} (hq_pos : 0 < q.natDegree)
    (hf : f = 0 ∨ f.natDegree < q.natDegree) : f.degree < q.degree := by
  have hq0 : q ≠ 0 := fun h ↦ by simp [h] at hq_pos
  rcases hf with rfl | hlt
  · simp [degree_eq_natDegree hq0]
  · by_cases hf0 : f = 0
    · simp [hf0, degree_eq_natDegree hq0]
    · rw [degree_eq_natDegree hf0, degree_eq_natDegree hq0]; exact WithBot.coe_lt_coe.mpr hlt

private lemma leadingCoeff_mul_monic_pow {q a : R[X]} (hq : q.Monic) (i : ℕ) :
    (a * q ^ i).leadingCoeff = a.leadingCoeff := by
  by_cases ha : a = 0
  · simp [ha]
  · have hlc : a.leadingCoeff * (q ^ i).leadingCoeff ≠ 0 := by
      rw [(hq.pow i).leadingCoeff, mul_one]; exact leadingCoeff_ne_zero.mpr ha
    rw [leadingCoeff_mul' hlc, (hq.pow i).leadingCoeff, mul_one]

private lemma mul_monic_pow_ne_zero {q a : R[X]} (hq : q.Monic) (ha : a ≠ 0) (i : ℕ) :
    a * q ^ i ≠ 0 := fun h0 ↦
  leadingCoeff_ne_zero.mpr ha (by rw [← leadingCoeff_mul_monic_pow hq i, h0, leadingCoeff_zero])

/-- Strict degree upper bound for a partial $q$-expansion sum over `range n` when `q` is monic of
positive degree. -/
lemma natDegree_sum_mul_pow_lt_of_monic {q : R[X]} {c : ℕ → R[X]} (hq : q.Monic)
    (hq_pos : 0 < q.natDegree) (hdeg : ∀ i, c i = 0 ∨ (c i).natDegree < q.natDegree)
    {n : ℕ} (hn : 0 < n) :
    (∑ i ∈ range n, c i * q ^ i).natDegree < n * q.natDegree := by
  refine (natDegree_sum_le_of_forall_le (s := range n) (f := fun i ↦ c i * q ^ i)
    (n := n * q.natDegree - 1) ?_).trans_lt (Nat.sub_lt (Nat.mul_pos hn hq_pos) Nat.one_pos)
  intro i hi; rw [Finset.mem_range] at hi
  rcases hdeg i with hci | hci
  · simp [hci]
  · by_cases hci0 : c i = 0
    · simp [hci0]
    · rw [mul_comm, (hq.pow i).natDegree_mul' hci0, hq.natDegree_pow]
      have hle : (i + 1) * q.natDegree ≤ n * q.natDegree :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hi)
      have hmul : (i + 1) * q.natDegree = i * q.natDegree + q.natDegree := by ring
      have hpos : 0 < n * q.natDegree := Nat.mul_pos hn hq_pos; omega

/-- For monic `q` of positive degree, `c n * q ^ n` strictly dominates `∑ i ∈ range n, c i * q ^ i`.
-/
lemma natDegree_sum_range_succ_of_monic {q : R[X]} {c : ℕ → R[X]} (hq : q.Monic)
    (hq_pos : 0 < q.natDegree) (hdeg : ∀ i, c i = 0 ∨ (c i).natDegree < q.natDegree)
    {n : ℕ} (hcn : c n ≠ 0) :
    (∑ i ∈ range (n + 1), c i * q ^ i).natDegree = (c n).natDegree + n * q.natDegree ∧
      ∑ i ∈ range (n + 1), c i * q ^ i ≠ 0 := by
  rw [Finset.sum_range_succ]
  have hterm_deg : (c n * q ^ n).natDegree = (c n).natDegree + n * q.natDegree := by
    rw [mul_comm, (hq.pow n).natDegree_mul' hcn, hq.natDegree_pow, add_comm]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hcn]
  · have hlt : (∑ i ∈ range n, c i * q ^ i).natDegree < (c n * q ^ n).natDegree := by
      rw [hterm_deg]
      exact (natDegree_sum_mul_pow_lt_of_monic hq hq_pos hdeg hn).trans_le (Nat.le_add_left _ _)
    refine ⟨by rw [natDegree_add_eq_right_of_natDegree_lt hlt, hterm_deg], fun hzero ↦ ?_⟩
    have hdeg_eq := natDegree_add_eq_right_of_natDegree_lt hlt
    rw [hzero, natDegree_zero, hterm_deg] at hdeg_eq
    have _hpos : 0 < n * q.natDegree := Nat.mul_pos hn hq_pos; omega

/-- If `q` is monic of positive degree and `f.natDegree < q.natDegree`, then
`expansionCoeff q f i` equals `f` at `i = 0` and `0` for `i > 0`. -/
@[simp]
lemma expansionCoeff_of_natDegree_lt {q f : R[X]} (hq : q.Monic)
    (hq_pos : 0 < q.natDegree) (hf : f.natDegree < q.natDegree) (i : ℕ) :
    expansionCoeff q f i = if i = 0 then f else 0 := by
  have hdeg_lt := degree_lt_of_eq_zero_or_natDegree_lt hq_pos (Or.inr hf)
  cases i with
  | zero => rw [ite_eq_left rfl]; exact expansionCoeff_of_degree_lt hq hq_pos hdeg_lt
  | succ i =>
    rw [ite_eq_right (Nat.succ_ne_zero i)]
    exact expansionCoeff_succ_of_degree_lt hq hq_pos hdeg_lt i

/-- `expansionCoeff q f` is a `q`-expansion of `f` for monic `q` of positive degree. -/
theorem isQExpansion_expansionCoeff {q : R[X]} (hq : q.Monic) (hq_pos : 0 < q.natDegree)
    (f : R[X]) : IsQExpansion q f (expansionCoeff q f) :=
  isQExpansion_iff.mpr ⟨fun i ↦ Or.inr (natDegree_expansionCoeff_lt hq hq_pos f i),
    expansionDeg q f,
    fun _ hi ↦ expansionCoeff_eq_zero_of_expansionDeg_lt hq hq_pos hi,
    (sum_range_expansionDeg_succ hq hq_pos f).symm⟩

/-- Every `q`-expansion of `f` over a commutative ring with monic `q` of positive degree equals
`expansionCoeff q f`. -/
theorem IsQExpansion.eq_expansionCoeff {q f : R[X]} {c : ℕ → R[X]}
    (hc : IsQExpansion q f c) (hq : q.Monic) (hq_pos : 0 < q.natDegree) :
    c = expansionCoeff q f := by
  obtain ⟨N, hN⟩ := hc.exists_bound
  have hdeg : ∀ i < N + 1, (c i).degree < q.degree :=
    fun i _ ↦ degree_lt_of_eq_zero_or_natDegree_lt hq_pos (hc.1 i)
  have huniq := expansionCoeff_eq_of_sum_eq hq hq_pos hdeg (hc.sum_eq hN)
  refine _root_.funext fun i ↦ ?_
  by_cases hi : i < N + 1
  · exact (huniq.1 i hi).symm
  · rw [hN i (by omega), huniq.2 i (by omega)]

/-- Uniqueness of `q`-expansions over a commutative ring for monic `q` of positive degree. -/
theorem IsQExpansion.eq_of_monic {q f : R[X]} {c₁ c₂ : ℕ → R[X]}
    (h₁ : IsQExpansion q f c₁) (h₂ : IsQExpansion q f c₂)
    (hq : q.Monic) (hq_pos : 0 < q.natDegree) : c₁ = c₂ :=
  (h₁.eq_expansionCoeff hq hq_pos).trans (h₂.eq_expansionCoeff hq hq_pos).symm

/-- For monic `q` of positive degree, every `q`-expansion of `f` vanishes strictly above
`expansionDeg q f`. -/
lemma IsQExpansion.eq_zero_of_gt_expansionDeg_of_monic {q f : R[X]} {c : ℕ → R[X]}
    (hc : IsQExpansion q f c) (hq : q.Monic) (hq_pos : 0 < q.natDegree)
    {i : ℕ} (hi : expansionDeg q f < i) : c i = 0 := by
  rw [hc.eq_expansionCoeff hq hq_pos]
  exact expansionCoeff_eq_zero_of_expansionDeg_lt hq hq_pos hi

/-- Characterization of `IsQExpansion q f c` using the sharp bound `expansionDeg q f` when `q` is
monic of positive degree. -/
lemma isQExpansion_iff_range_expansionDeg_of_monic {q f : R[X]} {c : ℕ → R[X]}
    (hq : q.Monic) (hq_pos : 0 < q.natDegree) :
    IsQExpansion q f c ↔
      (∀ i, c i = 0 ∨ (c i).natDegree < q.natDegree) ∧
        (∀ i > expansionDeg q f, c i = 0) ∧
        f = ∑ i ∈ range (expansionDeg q f + 1), c i * q ^ i :=
  ⟨fun hc ↦
    have hgt : ∀ i > expansionDeg q f, c i = 0 :=
      fun _ hi ↦ hc.eq_zero_of_gt_expansionDeg_of_monic hq hq_pos hi
    ⟨hc.1, hgt, hc.sum_eq hgt⟩,
   fun ⟨hdeg, hgt, hsum⟩ ↦ isQExpansion_iff.mpr ⟨hdeg, expansionDeg q f, hgt, hsum⟩⟩

/-- Leading-coefficient identity for monic `q` of positive degree and nonzero `f : R[X]`:
`f.leadingCoeff = (expansionCoeff q f (expansionDeg q f)).leadingCoeff`. -/
theorem leadingCoeff_eq_leadingCoeff_expansionCoeff {q f : R[X]} (hq : q.Monic)
    (hq_pos : 0 < q.natDegree) (hf : f ≠ 0) :
    f.leadingCoeff = (expansionCoeff q f (expansionDeg q f)).leadingCoeff := by
  set r := expansionDeg q f; set c := expansionCoeff q f
  have hsum : f = (∑ i ∈ range r, c i * q ^ i) + c r * q ^ r := by
    rw [← Finset.sum_range_succ, sum_range_expansionDeg_succ hq hq_pos f]
  have hcr : c r ≠ 0 := expansionCoeff_expansionDeg_ne_zero hq hq_pos hf
  have hterm_lc : (c r * q ^ r).leadingCoeff = (c r).leadingCoeff :=
    leadingCoeff_mul_monic_pow hq r
  rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
  · simp [hsum, hr0]
  · have hdeg_term : (c r * q ^ r).natDegree = (c r).natDegree + r * q.natDegree := by
      rw [mul_comm, (hq.pow r).natDegree_mul' hcr, hq.natDegree_pow, add_comm]
    have hlt : (∑ i ∈ range r, c i * q ^ i).natDegree < (c r * q ^ r).natDegree := by
      rw [hdeg_term]
      exact (natDegree_sum_mul_pow_lt_of_monic hq hq_pos
        (fun i ↦ Or.inr (natDegree_expansionCoeff_lt hq hq_pos f i)) hr_pos).trans_le
        (Nat.le_add_left _ _)
    have hdeg_lt : (∑ i ∈ range r, c i * q ^ i).degree < (c r * q ^ r).degree :=
      degree_le_natDegree.trans_lt
        (by rw [degree_eq_natDegree (mul_monic_pow_ne_zero hq hcr r)]
            exact WithBot.coe_lt_coe.mpr hlt)
    rw [hsum, leadingCoeff_add_of_degree_lt hdeg_lt, hterm_lc]

/-- For monic `q` of positive degree and `a = 0 ∨ a.natDegree < q.natDegree`, the `i`-th
$q$-expansion coefficient of `a * q ^ n` is `a` if `i = n` and `0` otherwise. -/
lemma expansionCoeff_mul_pow_of_natDegree_lt {q a : R[X]} (hq : q.Monic)
    (hq_pos : 0 < q.natDegree) (ha : a = 0 ∨ a.natDegree < q.natDegree) (n i : ℕ) :
    expansionCoeff q (a * q ^ n) i = if i = n then a else 0 := by
  rw [expansionCoeff_mul_pow hq]
  rcases ha with rfl | hlt
  · simp
  · by_cases hin : i = n
    · subst hin; simp [expansionCoeff_of_natDegree_lt hq hq_pos hlt]
    · simp only [hin, ↓reduceIte]; split_ifs with hle
      · rw [expansionCoeff_of_natDegree_lt hq hq_pos hlt, ite_eq_right (by omega)]
      · rfl

/-- For monic `q` of positive degree, the `i`-th $q$-expansion coefficient of `q ^ n` is `1` if
`i = n` and `0` otherwise. -/
@[simp]
lemma expansionCoeff_pow_self {q : R[X]} (hq : q.Monic) (hq_pos : 0 < q.natDegree)
    (n i : ℕ) : expansionCoeff q (q ^ n) i = if i = n then 1 else 0 := by
  simpa using expansionCoeff_mul_pow_of_natDegree_lt hq hq_pos
    (Or.inr (by simpa using hq_pos) : (1 : R[X]) = 0 ∨ (1 : R[X]).natDegree < q.natDegree) n i

/-! #### Monic same-degree shift formulas over a commutative ring -/

/-- If `q₁` and `q₂` are monic polynomials of the same degree over a commutative ring, then
`q₂ - q₁` vanishes or has degree strictly smaller than `q₁.natDegree`. -/
lemma sub_eq_zero_or_natDegree_lt_of_monic_eq_natDegree {q₁ q₂ : R[X]}
    (hq₁ : q₁.Monic) (hq₂ : q₂.Monic) (hdeg : q₁.natDegree = q₂.natDegree) :
    q₂ - q₁ = 0 ∨ (q₂ - q₁).natDegree < q₁.natDegree := by
  by_cases h0 : q₂ - q₁ = 0
  · exact Or.inl h0
  · have : Nontrivial R := Nontrivial.of_polynomial_ne h0
    have hd : q₂.degree = q₁.degree := by
      rw [degree_eq_natDegree hq₂.ne_zero, degree_eq_natDegree hq₁.ne_zero, hdeg]
    exact Or.inr (natDegree_lt_natDegree h0
      (hd ▸ degree_sub_lt_left hd hq₂.ne_zero (by rw [hq₁.leadingCoeff, hq₂.leadingCoeff])))

/-- For monic polynomials `q₁, q₂ : R[X]` of the same positive degree, the `q₁`-expansion of `q₂`
is `q₂ = 1 * q₁ + (q₂ - q₁)`. -/
theorem expansionCoeff_monic_of_natDegree_eq {q₁ q₂ : R[X]}
    (hq₁ : q₁.Monic) (hq₂ : q₂.Monic) (hq_pos : 0 < q₁.natDegree)
    (hdeg : q₁.natDegree = q₂.natDegree) (i : ℕ) :
    expansionCoeff q₁ q₂ i = if i = 1 then 1 else if i = 0 then q₂ - q₁ else 0 := by
  have hsub := sub_eq_zero_or_natDegree_lt_of_monic_eq_natDegree hq₁ hq₂ hdeg
  have hdecomp : q₂ = q₁ + (q₂ - q₁) := by ring
  rw [hdecomp, expansionCoeff_add, expansionCoeff_self hq₁ hq_pos]
  rcases hsub with h0 | hlt
  · simp [h0]
  · rw [expansionCoeff_of_natDegree_lt hq₁ hq_pos hlt]; split_ifs <;> first | omega | simp

/-- For monic `q₁, q₂ : R[X]` of the same positive degree and `a = 0 ∨ a.natDegree < q₁.natDegree`,
all `q₁`-expansion coefficients of `a * q₂ ^ i` at indices `k > i` vanish. -/
theorem expansionCoeff_mul_pow_monic_eq_zero_of_gt {q₁ q₂ a : R[X]}
    (hq₁ : q₁.Monic) (hq₂ : q₂.Monic) (hq_pos : 0 < q₁.natDegree)
    (hdeg : q₁.natDegree = q₂.natDegree)
    (ha : a = 0 ∨ a.natDegree < q₁.natDegree) {i k : ℕ} (hk : i < k) :
    expansionCoeff q₁ (a * q₂ ^ i) k = 0 := by
  rcases ha with rfl | hlt
  · simp
  · by_cases ha0 : a = 0
    · simp [ha0]
    · exact expansionCoeff_eq_zero_of_expansionDeg_lt hq₁ hq_pos
        (by rwa [expansionDeg_mul_pow_monic_of_natDegree_eq hq₂ hq_pos hdeg ha0 hlt i])

/-- Binomial transition formula for monic same-degree shifts: for monic `q₁ : R[X]`, `k ≤ i`,
and any `q₂, a : R[X]`, `expansionCoeff q₁ (a * q₂ ^ i) k` equals
`∑ j ∈ range (k + 1), (i.choose j : R[X]) *`
`expansionCoeff q₁ (a * (q₂ - q₁) ^ (i - j)) (k - j)`. -/
theorem expansionCoeff_mul_pow_monic_eq_sum_choose {q₁ q₂ : R[X]}
    (hq₁ : q₁.Monic) (a : R[X]) {i k : ℕ} (hk : k ≤ i) :
    expansionCoeff q₁ (a * q₂ ^ i) k =
      ∑ j ∈ range (k + 1),
        (i.choose j : R[X]) * expansionCoeff q₁ (a * (q₂ - q₁) ^ (i - j)) (k - j) := by
  have hq2 : q₂ = q₁ + (q₂ - q₁) := by ring
  conv_lhs => rw [hq2, add_pow, Finset.mul_sum]
  rw [expansionCoeff_sum]
  have hterm : ∀ j, expansionCoeff q₁ (a * (q₁ ^ j * (q₂ - q₁) ^ (i - j) * ↑(i.choose j))) k =
      if j ≤ k then (i.choose j : R[X]) *
        expansionCoeff q₁ (a * (q₂ - q₁) ^ (i - j)) (k - j) else 0 := by
    intro j
    have hrw : a * (q₁ ^ j * (q₂ - q₁) ^ (i - j) * (i.choose j : R[X])) =
        C (i.choose j : R) * (a * (q₂ - q₁) ^ (i - j) * q₁ ^ j) := by
      rw [C_eq_natCast]; ring
    rw [hrw, expansionCoeff_C_mul, expansionCoeff_mul_pow hq₁, C_eq_natCast]
    split_ifs <;> simp
  simp_rw [hterm]
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hk))]
  · exact Finset.sum_congr rfl fun j hj ↦
      by rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  · intro j _ hj; simp only [Finset.mem_range, not_lt] at hj; rw [ite_eq_right (by omega)]

/-- For monic `q₁, q₂ : R[X]` of equal positive degree and nonzero `a` with
`a.natDegree < q₁.natDegree`, `(expansionCoeff q₁ (a * q₂ ^ i) i).natDegree = a.natDegree`. -/
theorem natDegree_expansionCoeff_mul_pow_self {q₁ q₂ a : R[X]}
    (hq₁ : q₁.Monic) (hq₂ : q₂.Monic) (hq_pos : 0 < q₁.natDegree)
    (hdeg : q₁.natDegree = q₂.natDegree) (ha0 : a ≠ 0) (ha : a.natDegree < q₁.natDegree) (i : ℕ) :
    (expansionCoeff q₁ (a * q₂ ^ i) i).natDegree = a.natDegree := by
  have haq_ne := mul_monic_pow_ne_zero hq₂ ha0 i
  have hdeg_lhs : (a * q₂ ^ i).natDegree = a.natDegree + i * q₁.natDegree := by
    rw [mul_comm, (hq₂.pow i).natDegree_mul' ha0, hq₂.natDegree_pow, ← hdeg, add_comm]
  have hdeg_rhs := natDegree_eq_add_mul_expansionDeg hq₁ hq_pos haq_ne
  rw [expansionDeg_mul_pow_monic_of_natDegree_eq hq₂ hq_pos hdeg ha0 ha i, hdeg_lhs] at hdeg_rhs
  omega

/-- For monic `q₁, q₂ : R[X]` of equal positive degree and nonzero `a` with
`a.natDegree < q₁.natDegree`,
`(expansionCoeff q₁ (a * q₂ ^ i) i).leadingCoeff = a.leadingCoeff`. -/
theorem leadingCoeff_expansionCoeff_mul_pow_self {q₁ q₂ a : R[X]}
    (hq₁ : q₁.Monic) (hq₂ : q₂.Monic) (hq_pos : 0 < q₁.natDegree)
    (hdeg : q₁.natDegree = q₂.natDegree) (ha0 : a ≠ 0) (ha : a.natDegree < q₁.natDegree) (i : ℕ) :
    (expansionCoeff q₁ (a * q₂ ^ i) i).leadingCoeff = a.leadingCoeff := by
  have hlc := leadingCoeff_eq_leadingCoeff_expansionCoeff hq₁ hq_pos
    (mul_monic_pow_ne_zero hq₂ ha0 i)
  rw [expansionDeg_mul_pow_monic_of_natDegree_eq hq₂ hq_pos hdeg ha0 ha i,
    leadingCoeff_mul_monic_pow hq₂ i] at hlc
  exact hlc.symm

/-- For monic `q₁, q₂ : R[X]` of equal positive degree and constant `a` (`a.natDegree = 0`),
`expansionCoeff q₁ (a * q₂ ^ i) i = a`. -/
theorem expansionCoeff_mul_pow_monic_self_of_natDegree_eq_zero {q₁ q₂ a : R[X]}
    (hq₁ : q₁.Monic) (hq₂ : q₂.Monic) (hq_pos : 0 < q₁.natDegree)
    (hdeg : q₁.natDegree = q₂.natDegree) (ha : a.natDegree = 0) (i : ℕ) :
    expansionCoeff q₁ (a * q₂ ^ i) i = a := by
  rw [expansionCoeff_mul_pow_monic_eq_sum_choose hq₁ a le_rfl, Finset.sum_range_succ]
  have hsub := sub_eq_zero_or_natDegree_lt_of_monic_eq_natDegree hq₁ hq₂ hdeg
  have hlow : ∑ j ∈ range i,
      (i.choose j : R[X]) * expansionCoeff q₁ (a * (q₂ - q₁) ^ (i - j)) (i - j) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hij_pos : 0 < i - j := Nat.sub_pos_of_lt (Finset.mem_range.mp hj)
    rcases hsub with h0 | hlt
    · rw [h0, zero_pow (Nat.ne_of_gt hij_pos), mul_zero, expansionCoeff_zero_poly, mul_zero]
    · have hcoeff0 : expansionCoeff q₁ (a * (q₂ - q₁) ^ (i - j)) (i - j) = 0 := by
        refine expansionCoeff_eq_zero_of_expansionDeg_lt hq₁ hq_pos ?_
        rw [expansionDeg_def, Nat.div_lt_iff_lt_mul hq_pos]
        calc (a * (q₂ - q₁) ^ (i - j)).natDegree
            ≤ a.natDegree + ((q₂ - q₁) ^ (i - j)).natDegree := natDegree_mul_le
          _ ≤ 0 + (i - j) * (q₂ - q₁).natDegree := by
              rw [ha]; exact add_le_add le_rfl natDegree_pow_le
          _ < (i - j) * q₁.natDegree := by
              rw [zero_add]; exact Nat.mul_lt_mul_of_pos_left hlt hij_pos
      rw [hcoeff0, mul_zero]
  rw [hlow, zero_add, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, one_mul,
    expansionCoeff_of_natDegree_lt hq₁ hq_pos (ha.symm ▸ hq_pos), ite_eq_left rfl]

/-- For monic `q₁, q₂ : R[X]` of equal positive degree and scalar `c : R`,
`expansionCoeff q₁ (C c * q₂ ^ i) i = C c`. -/
theorem expansionCoeff_C_mul_pow_monic_self {q₁ q₂ : R[X]}
    (hq₁ : q₁.Monic) (hq₂ : q₂.Monic) (hq_pos : 0 < q₁.natDegree)
    (hdeg : q₁.natDegree = q₂.natDegree) (c : R) (i : ℕ) :
    expansionCoeff q₁ (C c * q₂ ^ i) i = C c :=
  expansionCoeff_mul_pow_monic_self_of_natDegree_eq_zero hq₁ hq₂ hq_pos hdeg (natDegree_C c) i

/-- If `q₁, q₂ : R[X]` are monic of the same positive degree, then
`expansionCoeff q₁ (q₂ ^ n) n = 1`. -/
theorem expansionCoeff_pow_monic_self_deg_eq_one {q₁ q₂ : R[X]}
    (hq₁ : q₁.Monic) (hq₂ : q₂.Monic) (hq_pos : 0 < q₁.natDegree)
    (hdeg : q₁.natDegree = q₂.natDegree) (n : ℕ) :
    expansionCoeff q₁ (q₂ ^ n) n = 1 := by
  simpa using expansionCoeff_C_mul_pow_monic_self hq₁ hq₂ hq_pos hdeg 1 n

/-- Upper-triangular shift formula for monic `q₁, q₂ : R[X]` of equal positive degree. -/
theorem expansionCoeff_eq_sum_Icc_of_monic_natDegree_eq {q₁ q₂ : R[X]}
    (hq₁ : q₁.Monic) (hq₂ : q₂.Monic) (hq_pos : 0 < q₁.natDegree)
    (hdeg : q₁.natDegree = q₂.natDegree) (f : R[X]) (k : ℕ) :
    expansionCoeff q₁ f k =
      ∑ i ∈ Finset.Icc k (expansionDeg q₂ f),
        expansionCoeff q₁ (expansionCoeff q₂ f i * q₂ ^ i) k := by
  have hq2_pos : 0 < q₂.natDegree := hdeg ▸ hq_pos
  conv_lhs => rw [← sum_range_expansionDeg_succ hq₂ hq2_pos f]
  rw [expansionCoeff_sum]
  symm
  refine Finset.sum_subset (fun i hi ↦ ?_) fun i hi hnot ↦ ?_
  · rw [Finset.mem_Icc] at hi; exact Finset.mem_range.mpr (Nat.lt_succ_of_le hi.2)
  · rw [Finset.mem_range] at hi; rw [Finset.mem_Icc, not_and_or] at hnot
    exact expansionCoeff_mul_pow_monic_eq_zero_of_gt hq₁ hq₂ hq_pos hdeg
      (Or.inr (hdeg ▸ natDegree_expansionCoeff_lt hq₂ hq2_pos f i)) (by omega)

/-- For monic `q₁, q₂ : R[X]` of equal positive degree, the leading `q₁`-expansion coefficient of
`f` depends only on the leading `q₂`-expansion term of `f`. -/
theorem expansionCoeff_expansionDeg_eq_of_monic_natDegree_eq {q₁ q₂ : R[X]}
    (hq₁ : q₁.Monic) (hq₂ : q₂.Monic) (hq_pos : 0 < q₁.natDegree)
    (hdeg : q₁.natDegree = q₂.natDegree) (f : R[X]) :
    expansionCoeff q₁ f (expansionDeg q₁ f) =
      expansionCoeff q₁ (expansionCoeff q₂ f (expansionDeg q₂ f) * q₂ ^ expansionDeg q₂ f)
        (expansionDeg q₂ f) := by
  rw [expansionDeg_eq_of_natDegree_eq_divisor hdeg f,
    expansionCoeff_eq_sum_Icc_of_monic_natDegree_eq hq₁ hq₂ hq_pos hdeg f]
  simp

/-- Shifting a polynomial `f : R[X]` whose leading `q₂`-expansion coefficient is `1` to a monic
polynomial `q₁` of the same positive degree preserves `expansionDeg` and leading coefficient `1`.
-/
theorem expansionCoeff_eq_one_of_monic_natDegree_eq {q₁ q₂ f : R[X]}
    (hq₁ : q₁.Monic) (hq₂ : q₂.Monic) (hq_pos : 0 < q₁.natDegree)
    (hdeg : q₁.natDegree = q₂.natDegree)
    (hlead : expansionCoeff q₂ f (expansionDeg q₂ f) = 1) :
    expansionDeg q₁ f = expansionDeg q₂ f ∧ expansionCoeff q₁ f (expansionDeg q₁ f) = 1 := by
  refine ⟨expansionDeg_eq_of_natDegree_eq_divisor hdeg f, ?_⟩
  rw [expansionCoeff_expansionDeg_eq_of_monic_natDegree_eq hq₁ hq₂ hq_pos hdeg f, hlead, one_mul,
    expansionCoeff_pow_monic_self_deg_eq_one hq₁ hq₂ hq_pos hdeg]

end CommRing

/-! ### 3. Euclidean $q$-expansions over a field and same-degree monic shifts -/

section Field

variable {K : Type*} [Field K]

/-- The canonical `i`-th coefficient in the Euclidean `q`-expansion of `f` over a field `K`,
defined by iterating `f / q` `i` times and taking `% q` when `0 < q.natDegree`. -/
@[expose] noncomputable def qExpansionCoeff (q f : K[X]) (i : ℕ) : K[X] :=
  if 0 < q.natDegree then ((· / q)^[i] f) % q else 0

/-- Unfolding lemma for `PaperLib.Polynomial.qExpansionCoeff`. -/
lemma qExpansionCoeff_def (q f : K[X]) (i : ℕ) :
    qExpansionCoeff q f i = if 0 < q.natDegree then ((· / q)^[i] f) % q else 0 := rfl

/-- When `q.natDegree = 0`, all Euclidean $q$-expansion coefficients vanish. -/
lemma qExpansionCoeff_eq_zero_of_natDegree_eq_zero {q : K[X]} (hq : q.natDegree = 0)
    (f : K[X]) (i : ℕ) : qExpansionCoeff q f i = 0 := by simp [qExpansionCoeff, hq]

/-- For `0 < q.natDegree`, the `0`-th Euclidean $q$-expansion coefficient of `f` is `f % q`. -/
lemma qExpansionCoeff_zero_idx_eq_mod {q : K[X]} (hq_pos : 0 < q.natDegree) (f : K[X]) :
    qExpansionCoeff q f 0 = f % q := by simp [qExpansionCoeff, hq_pos]

/-- For `0 < q.natDegree`, shifting the index of `qExpansionCoeff` divides `f` by `q`. -/
lemma qExpansionCoeff_succ_eq_div {q : K[X]} (hq_pos : 0 < q.natDegree) (f : K[X]) (i : ℕ) :
    qExpansionCoeff q f (i + 1) = qExpansionCoeff q (f / q) i := by
  simp [qExpansionCoeff, hq_pos, Function.iterate_succ_apply]

/-- All Euclidean $q$-expansion coefficients of `0` vanish. -/
@[simp, grind =]
lemma qExpansionCoeff_zero (q : K[X]) (i : ℕ) : qExpansionCoeff q 0 i = 0 := by
  by_cases hq : 0 < q.natDegree
  · induction i with
    | zero => simp [qExpansionCoeff_zero_idx_eq_mod hq]
    | succ i ih => rw [qExpansionCoeff_succ_eq_div hq, EuclideanDomain.zero_div, ih]
  · simp [qExpansionCoeff, hq]

/-- For monic `q : K[X]` of positive degree, `qExpansionCoeff q` coincides with
`expansionCoeff q`. -/
@[simp]
lemma qExpansionCoeff_eq_expansionCoeff_of_monic {q : K[X]} (hq : q.Monic)
    (hq_pos : 0 < q.natDegree) (f : K[X]) (i : ℕ) :
    qExpansionCoeff q f i = expansionCoeff q f i := by
  induction i generalizing f with
  | zero =>
    rw [qExpansionCoeff_zero_idx_eq_mod hq_pos, expansionCoeff_zero, modByMonic_eq_mod f hq]
  | succ i ih =>
    rw [qExpansionCoeff_succ_eq_div hq_pos, expansionCoeff_succ, divByMonic_eq_div f hq, ih]

/-- For `0 < q.natDegree` and `f.natDegree < q.natDegree`, `qExpansionCoeff q f i` equals `f` at
`i = 0` and `0` for `i > 0`. -/
@[simp]
lemma qExpansionCoeff_of_natDegree_lt {q f : K[X]} (hq_pos : 0 < q.natDegree)
    (hf : f = 0 ∨ f.natDegree < q.natDegree) (i : ℕ) :
    qExpansionCoeff q f i = if i = 0 then f else 0 := by
  rcases hf with rfl | hlt
  · simp
  · have hq0 : q ≠ 0 := fun h ↦ by simp [h] at hq_pos
    have hdeg_lt := degree_lt_of_eq_zero_or_natDegree_lt hq_pos (Or.inr hlt)
    cases i with
    | zero =>
      rw [qExpansionCoeff_zero_idx_eq_mod hq_pos, (mod_eq_self_iff hq0).mpr hdeg_lt,
        ite_eq_left rfl]
    | succ i =>
      rw [qExpansionCoeff_succ_eq_div hq_pos, (_root_.Polynomial.div_eq_zero_iff hq0).mpr hdeg_lt,
        qExpansionCoeff_zero, ite_eq_right (Nat.succ_ne_zero i)]

/-- For `0 < q.natDegree`, every Euclidean $q$-expansion coefficient has degree strictly less than
`q.natDegree`. -/
lemma natDegree_qExpansionCoeff_lt {q : K[X]} (hq_pos : 0 < q.natDegree) (f : K[X]) (i : ℕ) :
    (qExpansionCoeff q f i).natDegree < q.natDegree := by
  induction i generalizing f with
  | zero =>
    rw [qExpansionCoeff_zero_idx_eq_mod hq_pos]; exact natDegree_mod_lt f (Nat.ne_of_gt hq_pos)
  | succ i ih => rw [qExpansionCoeff_succ_eq_div hq_pos]; exact ih (f / q)

/-- For `0 < q.natDegree`, every Euclidean $q$-expansion coefficient vanishes or has degree strictly
less than `q.natDegree`. -/
lemma qExpansionCoeff_eq_zero_or_natDegree_lt {q : K[X]} (hq_pos : 0 < q.natDegree)
    (f : K[X]) (i : ℕ) :
    qExpansionCoeff q f i = 0 ∨ (qExpansionCoeff q f i).natDegree < q.natDegree :=
  Or.inr (natDegree_qExpansionCoeff_lt hq_pos f i)

private lemma monic_scaled_props {q : K[X]} (hq_pos : 0 < q.natDegree) :
    q ≠ 0 ∧ q.leadingCoeff ≠ 0 ∧ (q * C q.leadingCoeff⁻¹).Monic ∧
      (q * C q.leadingCoeff⁻¹).natDegree = q.natDegree := by
  have hq0 : q ≠ 0 := fun h ↦ by simp [h] at hq_pos
  have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq0
  exact ⟨hq0, hlc, monic_mul_leadingCoeff_inv hq0,
    natDegree_mul_C_eq_of_mul_ne_zero (mul_ne_zero hlc (inv_ne_zero hlc))⟩

/-- Degree formula for Euclidean polynomial division over a field when `0 < q.natDegree`. -/
lemma natDegree_div_eq_sub {q : K[X]} (hq_pos : 0 < q.natDegree) (f : K[X]) :
    (f / q).natDegree = f.natDegree - q.natDegree := by
  obtain ⟨_, hlc0, hmon, hdeg⟩ := monic_scaled_props hq_pos
  rw [_root_.Polynomial.div_def, natDegree_C_mul (inv_ne_zero hlc0),
    natDegree_divByMonic f hmon, hdeg]

private lemma qExpansionCoeff_eq_C_inv_pow_mul_monic {q : K[X]} (hq_pos : 0 < q.natDegree)
    (f : K[X]) (i : ℕ) :
    qExpansionCoeff q f i =
      C (q.leadingCoeff⁻¹ ^ i) * expansionCoeff (q * C q.leadingCoeff⁻¹) f i := by
  induction i generalizing f with
  | zero =>
    rw [qExpansionCoeff_zero_idx_eq_mod hq_pos, expansionCoeff_zero, pow_zero, C_1, one_mul,
      _root_.Polynomial.mod_def]
  | succ i ih =>
    rw [qExpansionCoeff_succ_eq_div hq_pos, expansionCoeff_succ, _root_.Polynomial.div_def, ih,
      expansionCoeff_C_mul, pow_succ, C_mul, ← mul_assoc,
      mul_comm (C (q.leadingCoeff⁻¹ ^ i)) (C q.leadingCoeff⁻¹)]

/-- All Euclidean $q$-expansion coefficients strictly above `expansionDeg q f` vanish. -/
lemma qExpansionCoeff_eq_zero_of_gt_expansionDeg {q : K[X]} (hq_pos : 0 < q.natDegree)
    (f : K[X]) {i : ℕ} (hi : expansionDeg q f < i) : qExpansionCoeff q f i = 0 := by
  obtain ⟨_, _, hmon, hdeg⟩ := monic_scaled_props hq_pos
  rw [qExpansionCoeff_eq_C_inv_pow_mul_monic hq_pos,
    expansionCoeff_eq_zero_of_expansionDeg_lt hmon (hdeg ▸ hq_pos)
      (by rwa [expansionDeg_eq_of_natDegree_eq_divisor hdeg]), mul_zero]

/-- Reconstruction of `f : K[X]` from its Euclidean $q$-expansion up to any `N ≥ expansionDeg q f`.
-/
lemma sum_qExpansionCoeff_mul_pow {q : K[X]} (hq_pos : 0 < q.natDegree) (f : K[X])
    {N : ℕ} (hN : expansionDeg q f ≤ N) :
    ∑ i ∈ range (N + 1), qExpansionCoeff q f i * q ^ i = f := by
  obtain ⟨_, _, hmon, hdeg⟩ := monic_scaled_props hq_pos
  have hN' : expansionDeg (q * C q.leadingCoeff⁻¹) f + 1 ≤ N + 1 := by
    rw [expansionDeg_eq_of_natDegree_eq_divisor hdeg]; exact Nat.succ_le_succ hN
  conv_rhs => rw [← sum_range_expansionCoeff_mul_pow hmon (hdeg ▸ hq_pos) f hN']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [qExpansionCoeff_eq_C_inv_pow_mul_monic hq_pos, C_pow, mul_pow]; ring

/-- Canonical Euclidean $q$-expansion reconstruction summing up to `expansionDeg q f + 1`. -/
@[simp]
lemma sum_qExpansionCoeff_mul_pow_expansionDeg {q : K[X]} (hq_pos : 0 < q.natDegree)
    (f : K[X]) :
    ∑ i ∈ range (expansionDeg q f + 1), qExpansionCoeff q f i * q ^ i = f :=
  sum_qExpansionCoeff_mul_pow hq_pos f le_rfl

/-- `qExpansionCoeff q f` is a `q`-expansion of `f` for any `q : K[X]` of positive degree. -/
theorem isQExpansion_qExpansionCoeff {q : K[X]} (hq_pos : 0 < q.natDegree) (f : K[X]) :
    IsQExpansion q f (qExpansionCoeff q f) :=
  isQExpansion_iff.mpr ⟨qExpansionCoeff_eq_zero_or_natDegree_lt hq_pos f, expansionDeg q f,
    fun _ hi ↦ qExpansionCoeff_eq_zero_of_gt_expansionDeg hq_pos f hi,
    (sum_qExpansionCoeff_mul_pow_expansionDeg hq_pos f).symm⟩

private lemma isQExpansion_scale_monic {q f : K[X]} {c : ℕ → K[X]} (hq_pos : 0 < q.natDegree)
    (hc : IsQExpansion q f c) :
    IsQExpansion (q * C q.leadingCoeff⁻¹) f (fun i ↦ C (q.leadingCoeff ^ i) * c i) := by
  obtain ⟨_, hlc, _, hq_deg⟩ := monic_scaled_props hq_pos; obtain ⟨N, hN⟩ := hc.exists_bound
  refine isQExpansion_iff.mpr ⟨fun i ↦ (hc.1 i).elim (fun h0 ↦ Or.inl (by rw [h0, mul_zero]))
      (fun hlt ↦ Or.inr (by rw [hq_deg, natDegree_C_mul (pow_ne_zero i hlc)]; exact hlt)),
    N, fun i hi ↦ by rw [hN i hi, mul_zero], ?_⟩
  rw [hc.sum_eq hN]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinv : C (q.leadingCoeff ^ i) * C (q.leadingCoeff⁻¹ ^ i) = 1 := by
    rw [← C_mul, ← mul_pow, mul_inv_cancel₀ hlc, one_pow, C_1]
  rw [mul_pow, ← C_pow]; calc c i * q ^ i = c i * q ^ i * (C (q.leadingCoeff ^ i) *
      C (q.leadingCoeff⁻¹ ^ i)) := by rw [hinv, mul_one]
    _ = _ := by ring

/-- Uniqueness of `q`-expansions over a field for any polynomial `q` of positive degree. -/
theorem IsQExpansion.eq_qExpansionCoeff {q f : K[X]} {c : ℕ → K[X]}
    (hc : IsQExpansion q f c) (hq_pos : 0 < q.natDegree) : c = qExpansionCoeff q f := by
  obtain ⟨_, hlc, hmon, hdeg⟩ := monic_scaled_props hq_pos
  have heq := (isQExpansion_scale_monic hq_pos hc).eq_of_monic
    (isQExpansion_scale_monic hq_pos (isQExpansion_qExpansionCoeff hq_pos f)) hmon (hdeg ▸ hq_pos)
  exact _root_.funext fun i ↦ mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero i hlc)) (congrFun heq i)

/-- Over a field with `0 < q.natDegree`, `c` is a `q`-expansion of `f` if and only if
`c = qExpansionCoeff q f`. -/
theorem isQExpansion_iff_eq_qExpansionCoeff {q f : K[X]} {c : ℕ → K[X]}
    (hq_pos : 0 < q.natDegree) : IsQExpansion q f c ↔ c = qExpansionCoeff q f :=
  ⟨fun h ↦ h.eq_qExpansionCoeff hq_pos, fun h ↦ h ▸ isQExpansion_qExpansionCoeff hq_pos f⟩

/-- Pointwise identification of `qExpansionCoeff q f i` with `c i` for any `q`-expansion `c` of
`f`. -/
lemma qExpansionCoeff_eq_of_isQExpansion {q f : K[X]} {c : ℕ → K[X]}
    (hq_pos : 0 < q.natDegree) (hc : IsQExpansion q f c) (i : ℕ) :
    qExpansionCoeff q f i = c i := congrFun (hc.eq_qExpansionCoeff hq_pos).symm i

/-- Additivity of `qExpansionCoeff q` for `0 < q.natDegree`. -/
@[simp]
lemma qExpansionCoeff_add {q : K[X]} (hq_pos : 0 < q.natDegree) (f g : K[X]) (i : ℕ) :
    qExpansionCoeff q (f + g) i = qExpansionCoeff q f i + qExpansionCoeff q g i := by
  simp_rw [qExpansionCoeff_eq_C_inv_pow_mul_monic hq_pos]
  rw [expansionCoeff_add, mul_add]

/-- Negation compatibility of `qExpansionCoeff q` for `0 < q.natDegree`. -/
@[simp]
lemma qExpansionCoeff_neg {q : K[X]} (hq_pos : 0 < q.natDegree) (f : K[X]) (i : ℕ) :
    qExpansionCoeff q (-f) i = -qExpansionCoeff q f i := by
  simp_rw [qExpansionCoeff_eq_C_inv_pow_mul_monic hq_pos]
  rw [expansionCoeff_neg, mul_neg]

/-- Subtraction compatibility of `qExpansionCoeff q` for `0 < q.natDegree`. -/
@[simp]
lemma qExpansionCoeff_sub {q : K[X]} (hq_pos : 0 < q.natDegree) (f g : K[X]) (i : ℕ) :
    qExpansionCoeff q (f - g) i = qExpansionCoeff q f i - qExpansionCoeff q g i := by
  rw [sub_eq_add_neg, qExpansionCoeff_add hq_pos, qExpansionCoeff_neg hq_pos, ← sub_eq_add_neg]

/-- Scalar multiplication compatibility of `qExpansionCoeff q` for `0 < q.natDegree`. -/
@[simp]
lemma qExpansionCoeff_C_mul {q : K[X]} (hq_pos : 0 < q.natDegree) (a : K) (f : K[X])
    (i : ℕ) : qExpansionCoeff q (C a * f) i = C a * qExpansionCoeff q f i := by
  simp_rw [qExpansionCoeff_eq_C_inv_pow_mul_monic hq_pos]
  rw [expansionCoeff_C_mul, mul_left_comm]

/-- Finite-sum compatibility of `qExpansionCoeff q` for `0 < q.natDegree`. -/
lemma qExpansionCoeff_sum {ι : Type*} {q : K[X]} (hq_pos : 0 < q.natDegree)
    (s : Finset ι) (g : ι → K[X]) (i : ℕ) :
    qExpansionCoeff q (∑ j ∈ s, g j) i = ∑ j ∈ s, qExpansionCoeff q (g j) i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, qExpansionCoeff_add hq_pos, ih]

/-- Multiplication by `q ^ k` shifts the `qExpansionCoeff` sequence by `k`. -/
@[simp]
lemma qExpansionCoeff_mul_pow {q : K[X]} (hq_pos : 0 < q.natDegree) (f : K[X])
    (k i : ℕ) :
    qExpansionCoeff q (f * q ^ k) i = if k ≤ i then qExpansionCoeff q f (i - k) else 0 := by
  obtain ⟨_, hlc, hmon, _⟩ := monic_scaled_props hq_pos
  have hinv : C (q.leadingCoeff ^ k) * C (q.leadingCoeff⁻¹ ^ k) = 1 := by
    rw [← C_mul, ← mul_pow, mul_inv_cancel₀ hlc, one_pow, C_1]
  have hrew : f * q ^ k = C (q.leadingCoeff ^ k) * (f * (q * C q.leadingCoeff⁻¹) ^ k) := by
    rw [mul_pow, ← C_pow]; calc f * q ^ k = f * q ^ k * (C (q.leadingCoeff ^ k) *
        C (q.leadingCoeff⁻¹ ^ k)) := by rw [hinv, mul_one]
      _ = _ := by ring
  rw [qExpansionCoeff_eq_C_inv_pow_mul_monic hq_pos, hrew, expansionCoeff_C_mul,
    expansionCoeff_mul_pow hmon]
  split_ifs with hle
  · have hpow : q.leadingCoeff⁻¹ ^ i * q.leadingCoeff ^ k = q.leadingCoeff⁻¹ ^ (i - k) := by
      conv_lhs => rw [← Nat.sub_add_cancel hle]
      rw [pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ hlc, one_pow, mul_one]
    rw [qExpansionCoeff_eq_C_inv_pow_mul_monic hq_pos, ← mul_assoc, ← C_mul, hpow]
  · simp

/-- For `0 < q.natDegree` and `a = 0 ∨ a.natDegree < q.natDegree`, the `i`-th Euclidean
$q$-expansion coefficient of `a * q ^ n` is `a` if `i = n` and `0` otherwise. -/
lemma qExpansionCoeff_mul_pow_of_natDegree_lt {q a : K[X]} (hq_pos : 0 < q.natDegree)
    (ha : a = 0 ∨ a.natDegree < q.natDegree) (n i : ℕ) :
    qExpansionCoeff q (a * q ^ n) i = if i = n then a else 0 := by
  rw [qExpansionCoeff_mul_pow hq_pos]
  by_cases hin : i = n
  · subst hin; simp [qExpansionCoeff_of_natDegree_lt hq_pos ha]
  · simp only [hin, ↓reduceIte]; split_ifs
    · rw [qExpansionCoeff_of_natDegree_lt hq_pos ha, ite_eq_right (by omega)]
    · rfl

/-- For `0 < q.natDegree`, the `i`-th Euclidean $q$-expansion coefficient of `q ^ n` is `1` if
`i = n` and `0` otherwise. -/
@[simp]
lemma qExpansionCoeff_pow_self {q : K[X]} (hq_pos : 0 < q.natDegree) (n i : ℕ) :
    qExpansionCoeff q (q ^ n) i = if i = n then 1 else 0 := by
  simpa using qExpansionCoeff_mul_pow_of_natDegree_lt hq_pos
    (Or.inr (by simpa using hq_pos) : (1 : K[X]) = 0 ∨ (1 : K[X]).natDegree < q.natDegree) n i

/-- For `0 < q.natDegree`, the `i`-th Euclidean $q$-expansion coefficient of `q` is `1` if `i = 1`
and `0` otherwise. -/
@[simp]
lemma qExpansionCoeff_self {q : K[X]} (hq_pos : 0 < q.natDegree) (i : ℕ) :
    qExpansionCoeff q q i = if i = 1 then 1 else 0 := by
  simpa using qExpansionCoeff_pow_self hq_pos 1 i

/-- Degree decomposition and leading-digit nonvanishing for `qExpansionCoeff`. -/
lemma natDegree_eq_natDegree_add_expansionDeg_mul_and_ne_zero {q f : K[X]}
    (hq_pos : 0 < q.natDegree) (hf : f ≠ 0) :
    f.natDegree =
        (qExpansionCoeff q f (expansionDeg q f)).natDegree + expansionDeg q f * q.natDegree ∧
      qExpansionCoeff q f (expansionDeg q f) ≠ 0 := by
  obtain ⟨_, hlc, hmon, hq_deg⟩ := monic_scaled_props hq_pos
  have hqdeg : expansionDeg (q * C q.leadingCoeff⁻¹) f = expansionDeg q f :=
    expansionDeg_eq_of_natDegree_eq_divisor hq_deg f
  have hne := expansionCoeff_expansionDeg_ne_zero hmon (hq_deg ▸ hq_pos) hf
  have hdeg := natDegree_eq_add_mul_expansionDeg hmon (hq_deg ▸ hq_pos) hf
  rw [hqdeg] at hne; rw [hqdeg, hq_deg] at hdeg
  rw [qExpansionCoeff_eq_C_inv_pow_mul_monic hq_pos,
    natDegree_C_mul (pow_ne_zero _ (inv_ne_zero hlc))]
  exact ⟨hdeg, mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero hlc))) hne⟩

/-- For `0 < q.natDegree` and nonzero `f : K[X]`, the leading Euclidean $q$-expansion coefficient
`qExpansionCoeff q f (expansionDeg q f)` is nonzero. -/
lemma qExpansionCoeff_expansionDeg_ne_zero {q f : K[X]} (hq_pos : 0 < q.natDegree)
    (hf : f ≠ 0) : qExpansionCoeff q f (expansionDeg q f) ≠ 0 :=
  (natDegree_eq_natDegree_add_expansionDeg_mul_and_ne_zero hq_pos hf).2

/-- Exact degree identity for Euclidean $q$-expansions over a field when `0 < q.natDegree` and
`f ≠ 0`. -/
lemma natDegree_eq_natDegree_add_expansionDeg_mul {q f : K[X]} (hq_pos : 0 < q.natDegree)
    (hf : f ≠ 0) :
    f.natDegree =
      (qExpansionCoeff q f (expansionDeg q f)).natDegree + expansionDeg q f * q.natDegree :=
  (natDegree_eq_natDegree_add_expansionDeg_mul_and_ne_zero hq_pos hf).1

/-- Leading-coefficient identity over a field `K` for arbitrary `q` of positive degree and
nonzero `f : K[X]`:
`f.leadingCoeff = (qExpansionCoeff q f (expansionDeg q f)).leadingCoeff *`
`q.leadingCoeff ^ expansionDeg q f`. -/
theorem leadingCoeff_eq_leadingCoeff_qExpansionCoeff_mul_pow {q f : K[X]}
    (hq_pos : 0 < q.natDegree) (hf : f ≠ 0) :
    f.leadingCoeff =
      (qExpansionCoeff q f (expansionDeg q f)).leadingCoeff *
        q.leadingCoeff ^ expansionDeg q f := by
  obtain ⟨_, hlc, hmon, hq_deg⟩ := monic_scaled_props hq_pos
  have hlc_mon := leadingCoeff_eq_leadingCoeff_expansionCoeff hmon (hq_deg ▸ hq_pos) hf
  rw [expansionDeg_eq_of_natDegree_eq_divisor hq_deg f] at hlc_mon
  rw [qExpansionCoeff_eq_C_inv_pow_mul_monic hq_pos, leadingCoeff_mul, leadingCoeff_C, ← hlc_mon,
    mul_right_comm, ← mul_pow, inv_mul_cancel₀ hlc, one_pow, one_mul]

/-- For `0 < q.natDegree` and nonzero `f : K[X]`, `expansionDeg q f` is the maximum of the support
of `qExpansionCoeff q f`. -/
lemma expansionDeg_eq_max_support {q f : K[X]} (hq_pos : 0 < q.natDegree) (hf : f ≠ 0)
    {s : Finset ℕ} (hs : ∀ i, i ∈ s ↔ qExpansionCoeff q f i ≠ 0) :
    ∃ hne : s.Nonempty, expansionDeg q f = s.max' hne := by
  have hmem : expansionDeg q f ∈ s :=
    (hs _).mpr (qExpansionCoeff_expansionDeg_ne_zero hq_pos hf)
  refine ⟨⟨expansionDeg q f, hmem⟩, le_antisymm (Finset.le_max' s _ hmem)
    (Finset.max'_le s _ _ fun i hi ↦ ?_)⟩
  by_contra hgt
  exact ((hs i).mp hi) (qExpansionCoeff_eq_zero_of_gt_expansionDeg hq_pos f (lt_of_not_ge hgt))

/-- If the leading Euclidean $q$-expansion coefficient of `f` is `1`, then
`f.natDegree = expansionDeg q f * q.natDegree`. -/
lemma natDegree_eq_expansionDeg_mul_of_qExpansionCoeff_eq_one {q f : K[X]}
    (hq_pos : 0 < q.natDegree) (hlead : qExpansionCoeff q f (expansionDeg q f) = 1) :
    f.natDegree = expansionDeg q f * q.natDegree := by
  have hf : f ≠ 0 := fun h ↦ by simp [h] at hlead
  simpa [hlead] using natDegree_eq_natDegree_add_expansionDeg_mul hq_pos hf

/-! #### Monic same-degree shift corollaries over a field -/

/-- For monic polynomials `q₁, q₂ : K[X]` of the same positive degree, the Euclidean
`q₁`-expansion of `q₂` is `q₂ = 1 * q₁ + (q₂ - q₁)`. -/
theorem qExpansionCoeff_monic_of_natDegree_eq {q₁ q₂ : K[X]} (hq₁ : q₁.Monic) (hq₂ : q₂.Monic)
    (hq_pos : 0 < q₁.natDegree) (hdeg : q₁.natDegree = q₂.natDegree) (i : ℕ) :
    qExpansionCoeff q₁ q₂ i = if i = 1 then 1 else if i = 0 then q₂ - q₁ else 0 := by
  rw [qExpansionCoeff_eq_expansionCoeff_of_monic hq₁ hq_pos]
  exact expansionCoeff_monic_of_natDegree_eq hq₁ hq₂ hq_pos hdeg i

/-- Two polynomials of equal positive degree satisfy `expansionDeg q₁ q₂ = 1`. -/
lemma expansionDeg_monic_of_natDegree_eq {q₁ q₂ : K[X]} (hq_pos : 0 < q₁.natDegree)
    (hdeg : q₁.natDegree = q₂.natDegree) : expansionDeg q₁ q₂ = 1 := by
  rw [expansionDeg_def, ← hdeg, Nat.div_self hq_pos]

/-- For monic `q₂ : K[X]` of the same positive degree as `q₁` and
`a = 0 ∨ a.natDegree < q₁.natDegree`, all Euclidean `q₁`-expansion coefficients of `a * q₂ ^ n`
at indices `i > n` vanish. -/
theorem qExpansionCoeff_mul_pow_monic_eq_zero_of_gt {q₁ q₂ a : K[X]}
    (hq₂ : q₂.Monic) (hq_pos : 0 < q₁.natDegree) (hdeg : q₁.natDegree = q₂.natDegree)
    (ha : a = 0 ∨ a.natDegree < q₁.natDegree) {n i : ℕ} (hi : n < i) :
    qExpansionCoeff q₁ (a * q₂ ^ n) i = 0 := by
  rcases ha with rfl | hlt
  · simp
  · by_cases ha0 : a = 0
    · simp [ha0]
    · exact qExpansionCoeff_eq_zero_of_gt_expansionDeg hq_pos _
        (by rwa [expansionDeg_mul_pow_monic_of_natDegree_eq hq₂ hq_pos hdeg ha0 hlt n])

/-- Binomial transition formula for monic same-degree shifts in `qExpansionCoeff` over a field. -/
theorem qExpansionCoeff_mul_pow_monic_eq_sum_choose {q₁ q₂ : K[X]} (hq₁ : q₁.Monic)
    (hq_pos : 0 < q₁.natDegree) (a : K[X]) {i k : ℕ} (hk : k ≤ i) :
    qExpansionCoeff q₁ (a * q₂ ^ i) k = ∑ j ∈ range (k + 1),
      (i.choose j : K[X]) * qExpansionCoeff q₁ (a * (q₂ - q₁) ^ (i - j)) (k - j) := by
  simp_rw [qExpansionCoeff_eq_expansionCoeff_of_monic hq₁ hq_pos]
  exact expansionCoeff_mul_pow_monic_eq_sum_choose hq₁ a hk

/-- For monic `q₁, q₂ : K[X]` of equal positive degree and nonzero `a` with
`a.natDegree < q₁.natDegree`, `(qExpansionCoeff q₁ (a * q₂ ^ i) i).natDegree = a.natDegree`. -/
theorem natDegree_qExpansionCoeff_mul_pow_self {q₁ q₂ a : K[X]} (hq₁ : q₁.Monic) (hq₂ : q₂.Monic)
    (hq_pos : 0 < q₁.natDegree) (hdeg : q₁.natDegree = q₂.natDegree) (ha0 : a ≠ 0)
    (ha : a.natDegree < q₁.natDegree) (i : ℕ) :
    (qExpansionCoeff q₁ (a * q₂ ^ i) i).natDegree = a.natDegree :=
  (qExpansionCoeff_eq_expansionCoeff_of_monic hq₁ hq_pos _ i).symm ▸
    natDegree_expansionCoeff_mul_pow_self hq₁ hq₂ hq_pos hdeg ha0 ha i

/-- For monic `q₁, q₂ : K[X]` of equal positive degree and nonzero `a` with
`a.natDegree < q₁.natDegree`,
`(qExpansionCoeff q₁ (a * q₂ ^ i) i).leadingCoeff = a.leadingCoeff`. -/
theorem leadingCoeff_qExpansionCoeff_mul_pow_self {q₁ q₂ a : K[X]} (hq₁ : q₁.Monic)
    (hq₂ : q₂.Monic) (hq_pos : 0 < q₁.natDegree) (hdeg : q₁.natDegree = q₂.natDegree)
    (ha0 : a ≠ 0) (ha : a.natDegree < q₁.natDegree) (i : ℕ) :
    (qExpansionCoeff q₁ (a * q₂ ^ i) i).leadingCoeff = a.leadingCoeff :=
  (qExpansionCoeff_eq_expansionCoeff_of_monic hq₁ hq_pos _ i).symm ▸
    leadingCoeff_expansionCoeff_mul_pow_self hq₁ hq₂ hq_pos hdeg ha0 ha i

/-- For monic `q₁, q₂ : K[X]` of equal positive degree and constant `a` (`a.natDegree = 0`),
`qExpansionCoeff q₁ (a * q₂ ^ i) i = a`. -/
theorem qExpansionCoeff_mul_pow_monic_self_of_natDegree_eq_zero {q₁ q₂ a : K[X]}
    (hq₁ : q₁.Monic) (hq₂ : q₂.Monic) (hq_pos : 0 < q₁.natDegree)
    (hdeg : q₁.natDegree = q₂.natDegree) (ha : a.natDegree = 0) (i : ℕ) :
    qExpansionCoeff q₁ (a * q₂ ^ i) i = a :=
  (qExpansionCoeff_eq_expansionCoeff_of_monic hq₁ hq_pos _ i).trans
    (expansionCoeff_mul_pow_monic_self_of_natDegree_eq_zero hq₁ hq₂ hq_pos hdeg ha i)

/-- For monic `q₁, q₂ : K[X]` of equal positive degree and scalar `c : K`,
`qExpansionCoeff q₁ (C c * q₂ ^ i) i = C c`. -/
theorem qExpansionCoeff_C_mul_pow_monic_self {q₁ q₂ : K[X]} (hq₁ : q₁.Monic) (hq₂ : q₂.Monic)
    (hq_pos : 0 < q₁.natDegree) (hdeg : q₁.natDegree = q₂.natDegree) (c : K) (i : ℕ) :
    qExpansionCoeff q₁ (C c * q₂ ^ i) i = C c :=
  (qExpansionCoeff_eq_expansionCoeff_of_monic hq₁ hq_pos _ i).trans
    (expansionCoeff_C_mul_pow_monic_self hq₁ hq₂ hq_pos hdeg c i)

/-- If `q₁, q₂ : K[X]` are monic of the same positive degree, then
`qExpansionCoeff q₁ (q₂ ^ n) n = 1`. -/
theorem qExpansionCoeff_pow_monic_self_deg_eq_one {q₁ q₂ : K[X]} (hq₁ : q₁.Monic) (hq₂ : q₂.Monic)
    (hq_pos : 0 < q₁.natDegree) (hdeg : q₁.natDegree = q₂.natDegree) (n : ℕ) :
    qExpansionCoeff q₁ (q₂ ^ n) n = 1 :=
  (qExpansionCoeff_eq_expansionCoeff_of_monic hq₁ hq_pos _ n).trans
    (expansionCoeff_pow_monic_self_deg_eq_one hq₁ hq₂ hq_pos hdeg n)

/-- Upper-triangular shift formula for `qExpansionCoeff` over a field for monic `q₁, q₂ : K[X]`
of equal positive degree. -/
theorem qExpansionCoeff_eq_sum_Icc_of_monic_natDegree_eq {q₁ q₂ : K[X]} (hq₁ : q₁.Monic)
    (hq₂ : q₂.Monic) (hq_pos : 0 < q₁.natDegree) (hdeg : q₁.natDegree = q₂.natDegree)
    (f : K[X]) (k : ℕ) : qExpansionCoeff q₁ f k =
      ∑ i ∈ Finset.Icc k (expansionDeg q₂ f),
        qExpansionCoeff q₁ (qExpansionCoeff q₂ f i * q₂ ^ i) k := by
  have hq2_pos : 0 < q₂.natDegree := hdeg ▸ hq_pos
  simp_rw [qExpansionCoeff_eq_expansionCoeff_of_monic hq₁ hq_pos,
    qExpansionCoeff_eq_expansionCoeff_of_monic hq₂ hq2_pos]
  exact expansionCoeff_eq_sum_Icc_of_monic_natDegree_eq hq₁ hq₂ hq_pos hdeg f k

/-- For monic `q₁, q₂ : K[X]` of equal positive degree, the leading Euclidean `q₁`-expansion
coefficient of `f` depends only on the leading Euclidean `q₂`-expansion term of `f`. -/
theorem qExpansionCoeff_expansionDeg_eq_of_monic_natDegree_eq {q₁ q₂ : K[X]} (hq₁ : q₁.Monic)
    (hq₂ : q₂.Monic) (hq_pos : 0 < q₁.natDegree) (hdeg : q₁.natDegree = q₂.natDegree)
    (f : K[X]) :
    qExpansionCoeff q₁ f (expansionDeg q₁ f) =
      qExpansionCoeff q₁ (qExpansionCoeff q₂ f (expansionDeg q₂ f) * q₂ ^ expansionDeg q₂ f)
        (expansionDeg q₂ f) := by
  have hq2_pos : 0 < q₂.natDegree := hdeg ▸ hq_pos
  simp_rw [qExpansionCoeff_eq_expansionCoeff_of_monic hq₁ hq_pos,
    qExpansionCoeff_eq_expansionCoeff_of_monic hq₂ hq2_pos]
  exact expansionCoeff_expansionDeg_eq_of_monic_natDegree_eq hq₁ hq₂ hq_pos hdeg f

/-- Shifting `f` with `q₂`-leading coefficient `1` to same-degree monic `q₁` preserves
`expansionDeg` and leading coefficient `1`. -/
theorem qExpansionCoeff_eq_one_of_monic_natDegree_eq {q₁ q₂ f : K[X]} (hq₁ : q₁.Monic)
    (hq₂ : q₂.Monic) (hq_pos : 0 < q₁.natDegree) (hdeg : q₁.natDegree = q₂.natDegree)
    (hlead : qExpansionCoeff q₂ f (expansionDeg q₂ f) = 1) :
    expansionDeg q₁ f = expansionDeg q₂ f ∧ qExpansionCoeff q₁ f (expansionDeg q₁ f) = 1 := by
  have hq2_pos : 0 < q₂.natDegree := hdeg ▸ hq_pos
  rw [qExpansionCoeff_eq_expansionCoeff_of_monic hq₂ hq2_pos] at hlead
  rw [qExpansionCoeff_eq_expansionCoeff_of_monic hq₁ hq_pos]
  exact expansionCoeff_eq_one_of_monic_natDegree_eq hq₁ hq₂ hq_pos hdeg hlead

end Field

/-! ### 4. Concrete witnesses over `ℚ[X]` -/

section Witnesses

/- Concrete `IsQExpansion` positive witness over `ℚ[X]`: the `(X^2 + 1)`-expansion of
`X^5 + 2 * X^3 + X + 3` has coefficients `c 0 = 3`, `c 1 = 0`, `c 2 = X`, and `0` beyond. -/
private theorem isQExpansion_witness_rat :
    ∃ (q f : ℚ[X]) (c : ℕ → ℚ[X]),
      0 < q.natDegree ∧ IsQExpansion q f c ∧ c 0 = C 3 ∧ c 2 = X := by
  let q : ℚ[X] := X ^ 2 + 1; let f : ℚ[X] := X ^ 5 + 2 * X ^ 3 + X + C 3
  let c : ℕ → ℚ[X] := fun i ↦ if i = 0 then C 3 else if i = 2 then X else 0
  have hq_deg : q.natDegree = 2 := by simp [q]
  refine ⟨q, f, c, by omega, isQExpansion_iff.mpr ⟨fun i ↦ ?_, 2,
    fun i hi ↦ by simp [c, show i ≠ 0 by omega, show i ≠ 2 by omega], ?_⟩, by simp [c], by simp [c]⟩
  · dsimp only [c]; split_ifs <;> [exact Or.inr (by simp [hq_deg]);
      exact Or.inr (by simp [hq_deg]); exact Or.inl rfl]
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, c, q, f]
    norm_num; ring

/- Concrete `IsQExpansion` negative witness over `ℚ[X]`: using a coefficient of degree equal to
`q.natDegree` violates `IsQExpansion` even when the weighted sum equals `f`. -/
private theorem not_isQExpansion_witness_rat :
    ∃ (q f : ℚ[X]) (c : ℕ → ℚ[X]),
      0 < q.natDegree ∧ (∀ i > 0, c i = 0) ∧
      f = ∑ i ∈ range 1, c i * q ^ i ∧ ¬ IsQExpansion q f c := by
  let q : ℚ[X] := X ^ 2 + 1; let c : ℕ → ℚ[X] := fun i ↦ if i = 0 then X ^ 2 else 0
  have hq_deg : q.natDegree = 2 := by simp [q]
  refine ⟨q, X ^ 2, c, by omega, fun i hi ↦ ite_eq_right (by omega), by simp [c], fun h ↦ ?_⟩
  exact (h.1 0).elim (fun h0 ↦ by simp [c] at h0) (fun hlt ↦ by simp [c, hq_deg] at hlt)

/- Sharpness witness over `ℚ[X]` showing that the constancy hypothesis on `a` is necessary for
exact preservation of the diagonal leading coefficient under a same-degree monic shift: for
`q₁ = X ^ 2`, `q₂ = X ^ 2 + X`, and `a = X`, one has `qExpansionCoeff q₁ (a * q₂) 1 = X + 1 ≠ a`. -/
private theorem nonconstant_shift_leading_witness_rat :
    ∃ (q₁ q₂ a : ℚ[X]),
      q₁.Monic ∧ q₂.Monic ∧ 0 < q₁.natDegree ∧ q₁.natDegree = q₂.natDegree ∧
      a.natDegree < q₁.natDegree ∧
      qExpansionCoeff q₁ (a * q₂) 1 = X + 1 ∧ qExpansionCoeff q₁ (a * q₂) 1 ≠ a := by
  let q₁ : ℚ[X] := X ^ 2; let q₂ : ℚ[X] := X ^ 2 + X; let a : ℚ[X] := X
  have hq₁_deg : q₁.natDegree = 2 := natDegree_X_pow 2
  have hq₂_deg : q₂.natDegree = 2 := by
    rw [show q₂ = X ^ 2 + X from rfl,
      natDegree_add_eq_left_of_natDegree_lt (p := (X ^ 2 : ℚ[X])) (q := X) (by simp)]; simp
  have hdeg_x1 : (X + 1 : ℚ[X]).natDegree < q₁.natDegree := by
    rw [natDegree_add_eq_left_of_natDegree_lt (p := (X : ℚ[X])) (q := 1) (by simp)]; simp [hq₁_deg]
  have hcoeff : qExpansionCoeff q₁ (a * q₂) 1 = X + 1 := by
    rw [show a * q₂ = (X + 1) * q₁ ^ 1 by dsimp [a, q₁, q₂]; ring,
      qExpansionCoeff_mul_pow_of_natDegree_lt (by omega : 0 < q₁.natDegree) (Or.inr hdeg_x1),
      ite_eq_left rfl]
  refine ⟨q₁, q₂, a, monic_X_pow 2, (monic_X_pow 2).add_of_left
    (by simp : (X : ℚ[X]).degree < (X ^ 2).degree), by omega, by omega, by simp [a, hq₁_deg],
    hcoeff, fun h ↦ ?_⟩
  have h0 := congrArg (fun p : ℚ[X] ↦ p.coeff 0) (hcoeff.symm.trans h); simp [a] at h0

end Witnesses

end PaperLib.Polynomial
