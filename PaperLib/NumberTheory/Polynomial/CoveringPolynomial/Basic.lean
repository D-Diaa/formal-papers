/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Signed-Ternary Covering Polynomial Evaluation Sets over Commutative Rings and Prime Fields

This module develops the foundational theory of degree-$n$ signed-ternary polynomial evaluation
sets $P_n(a) \subseteq R$ over commutative rings and finite prime fields
$\mathbb{F}_p = \mathbb{Z}/p\mathbb{Z}$, working entirely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Evaluation sets and polynomial characterization**: `PaperLib.Polynomial.signedTernaryEvalSet`,
   the equivalence with evaluations of polynomials of `natDegree ≤ n` with coefficients in
   $\{-1, 0, 1\}$, and prime-field specialization.
2. **Algebraic and cardinality properties**: base case $P_0(a) = \{-1, 0, 1\}$, negation
   symmetry $-P_n(a) = P_n(a)$, monotonicity in $n$, additive/affine step recurrences, block
   decomposition $P_{m+k+1}(a) = P_m(a) + a^{m+1} P_k(a)$, and the upper bound
   $|P_n(a)| \le 3^{n+1}$.
3. **Unconditional prime-field covering and zero-collision bounds**: the half-size covering
   criterion ($|P_m(a)| > p / 2 \implies P_{2m+1}(a) = \mathbb{F}_p$), root-counting bound on
   the collision set `PaperLib.Polynomial.signedTernaryCollisionSet`, and super-square-root
   growth at scale $n_1 = \lfloor \frac{1}{2} \log p \rfloor_+$.
4. **Convergent prime-reciprocal sets**: `PaperLib.Polynomial.IsConvergentPrimeReciprocalSet`,
   indicator and bounded-partial-sum equivalences, and closure under finite sets and subsets.
5. **Small-prime witnesses and sharpness obstructions**: covering witnesses at $p = 2, 3, 5$,
   failure at $a \in \{0, 1, -1\}$, and the logarithmic degree lower bound
   $n \ge \frac{\log p}{\log 3} - 1$.

## Main definitions

* `PaperLib.Polynomial.signedTernaryEvalSet`: degree-$n$ signed-ternary evaluation set $P_n(a)$ in
  a commutative ring $R$.
* `PaperLib.Polynomial.signedTernaryCollisionSet`: set of $a \in \mathbb{Z}/p\mathbb{Z}$ for which
  the evaluation map on $\{-1, 0, 1\}^{n+1}$ fails to be injective.
* `PaperLib.Polynomial.IsConvergentPrimeReciprocalSet`: predicate on $T \subseteq \mathbb{N}$
  asserting all elements are prime and $\sum_{p \in T} 1 / p < \infty$.

## Main results

* `PaperLib.Polynomial.mem_signedTernaryEvalSet_iff_exists_polynomial`: polynomial characterization
  of $P_n(a)$.
* `PaperLib.Polynomial.signedTernaryEvalSet_add_add_one`,
  `PaperLib.Polynomial.ncard_signedTernaryEvalSet_le`: block decomposition and $3^{n+1}$ bound.
* `PaperLib.Polynomial.signedTernaryEvalSet_eq_univ_of_half_lt_ncard`: half-size covering
  criterion over $\mathbb{F}_p$.
* `PaperLib.Polynomial.ncard_signedTernaryCollisionSet_le`,
  `PaperLib.Polynomial.ncard_signedTernaryCollisionSet_halfLog_le`: unconditional zero-collision
  bounds over $\mathbb{F}_p$.
* `PaperLib.Polynomial.isConvergentPrimeReciprocalSet_iff_bddAbove_finset_sum`: partial-sum
  characterization of convergent prime-reciprocal sets.
* `PaperLib.Polynomial.not_exists_signedTernaryEvalSet_eq_univ_of_mem_zero_one_neg_one`,
  `PaperLib.Polynomial.not_exists_signedTernaryEvalSet_eq_univ_of_lt_inv_log_three`: sharpness
  obstructions.

## References

* E. Breuillard and P. P. Varjú, *Cut-off phenomenon for the $AX+B$ Markov chain over a finite
  field*, *Probab. Theory Relat. Fields* **184** (2022), no. 1, 85–113,
  `doi:10.1007/s00440-022-01122-z`.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its
  Applications **20**, Cambridge University Press, 1997, `doi:10.1017/cbo9780511525926`.
-/

public section

open scoped Polynomial Pointwise

namespace PaperLib.Polynomial

universe u

/-! ### 1. Signed-Ternary Polynomial Evaluation Sets and Basic Structure -/

/-- The degree-`n` signed-ternary polynomial evaluation set $P_n(a) \subseteq R$ at $a \in R$,
consisting of all evaluations $\sum_{i=0}^n \overline{b_i}\, a^i$ with coefficients
$b_i \in \{-1, 0, 1\}$. -/
def signedTernaryEvalSet {R : Type u} [CommRing R] (a : R) (n : ℕ) : Set R :=
  {x : R | ∃ b : Fin (n + 1) → ℤ,
    (∀ i, b i ∈ ({-1, 0, 1} : Set ℤ)) ∧
    x = ∑ i : Fin (n + 1), (b i : R) * a ^ (i : ℕ)}

/-- Definitional unfolding of `PaperLib.Polynomial.signedTernaryEvalSet`. -/
theorem signedTernaryEvalSet_def {R : Type u} [CommRing R] (a : R) (n : ℕ) :
    signedTernaryEvalSet a n =
      {x : R | ∃ b : Fin (n + 1) → ℤ,
        (∀ i, b i ∈ ({-1, 0, 1} : Set ℤ)) ∧
        x = ∑ i : Fin (n + 1), (b i : R) * a ^ (i : ℕ)} := by
  rfl

/-- Membership characterization for `PaperLib.Polynomial.signedTernaryEvalSet`. -/
theorem mem_signedTernaryEvalSet_iff {R : Type u} [CommRing R] (a x : R) (n : ℕ) :
    x ∈ signedTernaryEvalSet a n ↔
      ∃ b : Fin (n + 1) → ℤ,
        (∀ i, b i ∈ ({-1, 0, 1} : Set ℤ)) ∧
        x = ∑ i : Fin (n + 1), (b i : R) * a ^ (i : ℕ) := by
  rfl

private lemma intCast_mem_ternary_of_mem_int {R : Type u} [CommRing R] {z : ℤ}
    (hz : z ∈ ({-1, 0, 1} : Set ℤ)) : (z : R) ∈ ({-1, 0, 1} : Set R) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
  rcases hz with rfl | rfl | rfl <;> simp

private lemma exists_int_mem_ternary_of_mem_ring {R : Type u} [CommRing R] {c : R}
    (hc : c ∈ ({-1, 0, 1} : Set R)) :
    ∃ z ∈ ({-1, 0, 1} : Set ℤ), (z : R) = c := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with rfl | rfl | rfl
  · exact ⟨-1, by simp, by simp⟩
  · exact ⟨0, by simp, by simp⟩
  · exact ⟨1, by simp, by simp⟩

/-- Polynomial characterization of `PaperLib.Polynomial.signedTernaryEvalSet`: an element
$x \in R$ lies in $P_n(a)$ if and only if $x = f(a)$ for a polynomial $f \in R[X]$ of
`natDegree ≤ n` whose coefficients all belong to $\{-1, 0, 1\} \subseteq R$. -/
theorem mem_signedTernaryEvalSet_iff_exists_polynomial {R : Type u} [CommRing R]
    (a x : R) (n : ℕ) :
    x ∈ signedTernaryEvalSet a n ↔
      ∃ f : R[X], f.natDegree ≤ n ∧
        (∀ i : ℕ, f.coeff i ∈ ({-1, 0, 1} : Set R)) ∧ f.eval a = x := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    refine ⟨∑ i : Fin (n + 1), Polynomial.C (b i : R) * Polynomial.X ^ (i : ℕ), ?_, ?_, ?_⟩
    · refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
      refine Finset.sup_le fun i _ ↦ ?_
      exact le_trans (Polynomial.natDegree_C_mul_X_pow_le (b i : R) (i : ℕ))
        (Nat.lt_succ_iff.mp i.isLt)
    · intro i
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero]
      by_cases hi : i < n + 1
      · let idx : Fin (n + 1) := ⟨i, hi⟩
        have hsum : (∑ j : Fin (n + 1), if i = (j : ℕ) then (b j : R) else 0) = (b idx : R) := by
          rw [Finset.sum_eq_single idx]
          · simp [idx]
          · intro j _ hj
            have hne : i ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
            simp [hne]
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ idx))
        rw [hsum]
        exact intCast_mem_ternary_of_mem_int (hb idx)
      · have hsum : (∑ j : Fin (n + 1), if i = (j : ℕ) then (b j : R) else 0) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hne : i ≠ (j : ℕ) := fun h ↦ hi (h ▸ j.isLt)
          simp [hne]
        rw [hsum]
        simp
    · simp [Polynomial.eval_finsetSum]
  · rintro ⟨f, hfdeg, hfcoeff, hfeval⟩
    have hchoose : ∀ i : Fin (n + 1), ∃ z ∈ ({-1, 0, 1} : Set ℤ), (z : R) = f.coeff i :=
      fun i ↦ exists_int_mem_ternary_of_mem_ring (hfcoeff i)
    choose b hb_mem hb_eq using hchoose
    refine ⟨b, hb_mem, ?_⟩
    have hsum_fin :
        (∑ i : Fin (n + 1), (b i : R) * a ^ (i : ℕ)) =
          ∑ i ∈ Finset.range (n + 1), f.coeff i * a ^ i := by
      rw [← Fin.sum_univ_eq_sum_range (fun i ↦ f.coeff i * a ^ i) (n + 1)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hb_eq i]
    rw [hsum_fin, ← hfeval, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hfdeg)]

/-- Over $\mathbb{F}_p = \mathbb{Z}/p\mathbb{Z}$, `PaperLib.Polynomial.signedTernaryEvalSet a n`
coincides with the set of evaluations at $a$ of polynomials in $\mathbb{F}_p[X]$ of degree at most
$n$ with coefficients in $\{-1, 0, 1\} \subseteq \mathbb{F}_p$. -/
theorem signedTernaryEvalSet_zmod_eq (p : ℕ) (a : ZMod p) (n : ℕ) :
    signedTernaryEvalSet a n =
      {x : ZMod p | ∃ f : (ZMod p)[X], f.natDegree ≤ n ∧
        (∀ i : ℕ, f.coeff i ∈ ({-1, 0, 1} : Set (ZMod p))) ∧ f.eval a = x} := by
  ext x
  exact mem_signedTernaryEvalSet_iff_exists_polynomial a x n

/-- Over $\mathbb{F}_2 = \mathbb{Z}/2\mathbb{Z}$, the signed-ternary coefficient set
$\{-1, 0, 1\}$ coincides with $\{0, 1\} = \mathbb{F}_2$. -/
theorem ternaryCoeffs_zmod_two_eq_univ :
    ({-1, 0, 1} : Set (ZMod 2)) = Set.univ := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  revert x
  decide

/-- Base case $n = 0$: $P_0(a) = \{-1, 0, 1\} \subseteq R$. -/
@[simp]
theorem signedTernaryEvalSet_zero {R : Type u} [CommRing R] (a : R) :
    signedTernaryEvalSet a 0 = ({-1, 0, 1} : Set R) := by
  ext x
  constructor
  · rintro ⟨b, hb, rfl⟩
    simpa using intCast_mem_ternary_of_mem_int (hb 0)
  · intro hx
    rcases exists_int_mem_ternary_of_mem_ring hx with ⟨z, hz, rfl⟩
    refine ⟨fun _ ↦ z, fun _ ↦ hz, ?_⟩
    simp

/-- Negation symmetry: $-P_n(a) = P_n(a)$ in any commutative ring $R$. -/
@[simp]
theorem neg_signedTernaryEvalSet {R : Type u} [CommRing R] (a : R) (n : ℕ) :
    -signedTernaryEvalSet a n = signedTernaryEvalSet a n := by
  have hsub : ∀ S : Set R, (∀ y ∈ S, -y ∈ S) → -S = S := by
    intro S hS
    ext x
    constructor
    · intro hx
      rw [Set.mem_neg] at hx
      simpa using hS (-x) hx
    · intro hx
      rw [Set.mem_neg]
      exact hS x hx
  refine hsub _ ?_
  rintro y ⟨b, hb, rfl⟩
  refine ⟨fun i ↦ -b i, fun i ↦ ?_, ?_⟩
  · have hi := hb i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi ⊢
    rcases hi with h | h | h <;> simp [h]
  · simp [Finset.sum_neg_distrib]

/-- Monotonicity in the degree bound: $m \le n \implies P_m(a) \subseteq P_n(a)$. -/
theorem signedTernaryEvalSet_mono {R : Type u} [CommRing R] (a : R) {m n : ℕ} (hmn : m ≤ n) :
    signedTernaryEvalSet a m ⊆ signedTernaryEvalSet a n := by
  rintro x ⟨b, hb, rfl⟩
  let b_ext : ℕ → ℤ := fun i ↦ if hi : i < m + 1 then b ⟨i, hi⟩ else 0
  refine ⟨fun i ↦ b_ext (i : ℕ), fun i ↦ ?_, ?_⟩
  · dsimp [b_ext]
    split_ifs with hi
    · exact hb ⟨i, hi⟩
    · simp
  · rw [Fin.sum_univ_eq_sum_range (fun i ↦ (b_ext i : R) * a ^ i) (n + 1)]
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hmn))]
    · rw [← Fin.sum_univ_eq_sum_range (fun i ↦ (b_ext i : R) * a ^ i) (m + 1)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [b_ext]
      split_ifs with h
      · rfl
      · exact False.elim (h i.isLt)
    · intro i _ hi
      have hi' : ¬ i < m + 1 := fun h ↦ hi (Finset.mem_range.mpr h)
      dsimp [b_ext]
      split_ifs
      simp

/-- Unit-coefficient containment: $\{-1, 0, 1\} \subseteq P_n(a)$ for every $n \in \mathbb{N}$. -/
theorem ternaryCoeffs_subset_signedTernaryEvalSet {R : Type u} [CommRing R] (a : R) (n : ℕ) :
    ({-1, 0, 1} : Set R) ⊆ signedTernaryEvalSet a n := by
  rw [← signedTernaryEvalSet_zero a]
  exact signedTernaryEvalSet_mono a (Nat.zero_le n)

/-- Step recurrence isolating the leading term:
$P_{n+1}(a) = P_n(a) + \{-a^{n+1}, 0, a^{n+1}\}$. -/
theorem signedTernaryEvalSet_succ_eq_add {R : Type u} [CommRing R] (a : R) (n : ℕ) :
    signedTernaryEvalSet a (n + 1) =
      signedTernaryEvalSet a n + ({-(a ^ (n + 1)), 0, a ^ (n + 1)} : Set R) := by
  ext x
  constructor
  · rintro ⟨b, hb, rfl⟩
    refine ⟨∑ i : Fin (n + 1), (b i.castSucc : R) * a ^ (i : ℕ),
      ⟨fun i ↦ b i.castSucc, fun i ↦ hb i.castSucc, rfl⟩,
      (b (Fin.last (n + 1)) : R) * a ^ (n + 1), ?_, ?_⟩
    · have hlast := hb (Fin.last (n + 1))
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hlast ⊢
      rcases hlast with h | h | h <;> simp [h]
    · conv_rhs => rw [Fin.sum_univ_castSucc]
      simp
  · rintro ⟨y, ⟨b, hb, rfl⟩, z, hz, rfl⟩
    have hz_int : ∃ d ∈ ({-1, 0, 1} : Set ℤ), (d : R) * a ^ (n + 1) = z := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨-1, by simp, by simp⟩
      · exact ⟨0, by simp, by simp⟩
      · exact ⟨1, by simp, by simp⟩
    rcases hz_int with ⟨d, hd, hzd⟩
    refine ⟨Fin.snoc b d, fun i ↦ ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa using hd
      · simpa using hb j
    · conv_rhs => rw [Fin.sum_univ_castSucc]
      simp [hzd]

/-- Step recurrence in Horner / $AX + B$ form:
$P_{n+1}(a) = a \cdot P_n(a) + \{-1, 0, 1\}$. -/
theorem signedTernaryEvalSet_succ_eq_smul_add {R : Type u} [CommRing R] (a : R) (n : ℕ) :
    signedTernaryEvalSet a (n + 1) =
      a • signedTernaryEvalSet a n + ({-1, 0, 1} : Set R) := by
  ext x
  constructor
  · rintro ⟨b, hb, rfl⟩
    refine ⟨a * ∑ j : Fin (n + 1), (b j.succ : R) * a ^ (j : ℕ),
      ⟨∑ j : Fin (n + 1), (b j.succ : R) * a ^ (j : ℕ),
        ⟨fun j ↦ b j.succ, fun j ↦ hb j.succ, rfl⟩, rfl⟩,
      (b 0 : R), intCast_mem_ternary_of_mem_int (hb 0), ?_⟩
    conv_rhs => rw [Fin.sum_univ_succ]
    rw [add_comm ((b 0 : R) * a ^ (0 : Fin (n + 1 + 1)).val)]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', ← mul_assoc,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  · rintro ⟨_, ⟨y, ⟨b, hb, rfl⟩, rfl⟩, z, hz, rfl⟩
    rcases exists_int_mem_ternary_of_mem_ring hz with ⟨d, hd, rfl⟩
    refine ⟨Fin.cons d b, fun i ↦ ?_, ?_⟩
    · refine Fin.cases ?_ (fun j ↦ ?_) i
      · simpa using hd
      · simpa using hb j
    · conv_rhs => rw [Fin.sum_univ_succ]
      simp only [smul_eq_mul, Fin.cons_zero, Fin.val_zero, pow_zero, mul_one, Fin.cons_succ,
        Fin.val_succ, pow_succ', ← mul_assoc, Finset.mul_sum]
      rw [add_comm (d : R)]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring

/-- Block decomposition: $P_{m + k + 1}(a) = P_m(a) + a^{m+1} \cdot P_k(a)$. -/
theorem signedTernaryEvalSet_add_add_one {R : Type u} [CommRing R] (a : R) (m k : ℕ) :
    signedTernaryEvalSet a (m + k + 1) =
      signedTernaryEvalSet a m + (a ^ (m + 1)) • signedTernaryEvalSet a k := by
  have hcast : m + k + 1 + 1 = (m + 1) + (k + 1) := by omega
  ext x
  constructor
  · rintro ⟨b, hb, rfl⟩
    let b₁ : Fin (m + 1) → ℤ := fun i ↦ b (Fin.cast hcast.symm (Fin.castAdd (k + 1) i))
    let b₂ : Fin (k + 1) → ℤ := fun j ↦ b (Fin.cast hcast.symm (Fin.natAdd (m + 1) j))
    refine ⟨∑ i : Fin (m + 1), (b₁ i : R) * a ^ (i : ℕ),
      ⟨b₁, fun i ↦ hb _, rfl⟩,
      a ^ (m + 1) * ∑ j : Fin (k + 1), (b₂ j : R) * a ^ (j : ℕ),
      ⟨∑ j : Fin (k + 1), (b₂ j : R) * a ^ (j : ℕ), ⟨b₂, fun j ↦ hb _, rfl⟩, rfl⟩, ?_⟩
    have hsum_cast :
        (∑ i : Fin (m + k + 2), (b i : R) * a ^ (i : ℕ)) =
          ∑ i : Fin ((m + 1) + (k + 1)),
            (b (Fin.cast hcast.symm i) : R) * a ^ (i : ℕ) := by
      refine Fintype.sum_equiv (finCongr hcast)
        (fun i : Fin (m + k + 2) ↦ (b i : R) * a ^ (i : ℕ))
        (fun i : Fin ((m + 1) + (k + 1)) ↦ (b (Fin.cast hcast.symm i) : R) * a ^ (i : ℕ))
        fun i ↦ ?_
      simp
    rw [hsum_cast]
    conv_rhs => rw [Fin.sum_univ_add]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [b₂, Fin.val_natAdd, pow_add]
    ring
  · rintro ⟨y, ⟨b₁, hb₁, rfl⟩, _, ⟨z, ⟨b₂, hb₂, rfl⟩, rfl⟩, rfl⟩
    let b : Fin (m + k + 2) → ℤ := fun i ↦
      if hi : (i : ℕ) < m + 1 then b₁ ⟨i, hi⟩
      else b₂ ⟨(i : ℕ) - (m + 1), by omega⟩
    refine ⟨b, fun i ↦ ?_, ?_⟩
    · dsimp [b]
      split_ifs
      · exact hb₁ _
      · exact hb₂ _
    · have hsum_cast :
          (∑ i : Fin (m + k + 2), (b i : R) * a ^ (i : ℕ)) =
            ∑ i : Fin ((m + 1) + (k + 1)),
              (b (Fin.cast hcast.symm i) : R) * a ^ (i : ℕ) := by
        refine Fintype.sum_equiv (finCongr hcast)
          (fun i : Fin (m + k + 2) ↦ (b i : R) * a ^ (i : ℕ))
          (fun i : Fin ((m + 1) + (k + 1)) ↦ (b (Fin.cast hcast.symm i) : R) * a ^ (i : ℕ))
          fun i ↦ ?_
        simp
      rw [hsum_cast]
      conv_rhs => rw [Fin.sum_univ_add]
      simp only [smul_eq_mul]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [b]
        split_ifs with h
        · simp
        · exact False.elim (h (by simp [i.isLt]))
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj : ¬ ((Fin.cast hcast.symm (Fin.natAdd (m + 1) j) : Fin (m + k + 2)) : ℕ) <
            m + 1 := by
          simp only [Fin.val_cast, Fin.val_natAdd]
          omega
        dsimp [b]
        split_ifs with h
        · exact False.elim (hj h)
        · simp only [Nat.add_sub_cancel_left, Fin.eta, pow_add]
          ring

private abbrev ternaryCoeffSpace (n : ℕ) : Type :=
  Fin (n + 1) → ({-1, 0, 1} : Finset ℤ)

private lemma card_ternaryCoeffSpace (n : ℕ) :
    Fintype.card (ternaryCoeffSpace n) = 3 ^ (n + 1) := by
  rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  have hcard : ({-1, 0, 1} : Finset ℤ).card = 3 := by decide
  rw [hcard]

private lemma signedTernaryEvalSet_eq_range {R : Type u} [CommRing R] (a : R) (n : ℕ) :
    signedTernaryEvalSet a n =
      Set.range (fun b : ternaryCoeffSpace n ↦
        ∑ i : Fin (n + 1), ((b i : ℤ) : R) * a ^ (i : ℕ)) := by
  ext x
  constructor
  · rintro ⟨b, hb, rfl⟩
    refine ⟨fun i ↦ ⟨b i, ?_⟩, rfl⟩
    have hbi := hb i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hbi
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hbi
  · rintro ⟨b, rfl⟩
    refine ⟨fun i ↦ (b i : ℤ), fun i ↦ ?_, rfl⟩
    have hbi := (b i).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hbi
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact hbi

/-- Finiteness of `PaperLib.Polynomial.signedTernaryEvalSet`. -/
theorem finite_signedTernaryEvalSet {R : Type u} [CommRing R] (a : R) (n : ℕ) :
    (signedTernaryEvalSet a n).Finite := by
  rw [signedTernaryEvalSet_eq_range]
  exact Set.finite_range _

/-- Cardinality upper bound: $\lvert P_n(a) \rvert \le 3^{n+1}$. -/
theorem ncard_signedTernaryEvalSet_le {R : Type u} [CommRing R] (a : R) (n : ℕ) :
    (signedTernaryEvalSet a n).ncard ≤ 3 ^ (n + 1) := by
  rw [signedTernaryEvalSet_eq_range, ← Set.image_univ]
  calc
    ((fun b : ternaryCoeffSpace n ↦
        ∑ i : Fin (n + 1), ((b i : ℤ) : R) * a ^ (i : ℕ)) '' Set.univ).ncard
        ≤ (Set.univ : Set (ternaryCoeffSpace n)).ncard := Set.ncard_image_le Set.finite_univ
    _ = 3 ^ (n + 1) := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, card_ternaryCoeffSpace]

/-! ### 2. Half-Size Covering and Small-Scale Collision-Free Growth over Prime Fields -/

/-- Half-size covering criterion over $\mathbb{F}_p$: if $p$ is prime, $a \in \mathbb{F}_p$ is
nonzero, and $\lvert P_m(a) \rvert > p / 2$, then $P_{2m+1}(a) = \mathbb{F}_p$. -/
theorem signedTernaryEvalSet_eq_univ_of_half_lt_ncard {p : ℕ} (hp : p.Prime) {a : ZMod p}
    (ha : a ≠ 0) {m : ℕ} (hm : (p : ℝ) / 2 < ((signedTernaryEvalSet a m).ncard : ℝ)) :
    signedTernaryEvalSet a (2 * m + 1) = Set.univ := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 : p < 2 * (signedTernaryEvalSet a m).ncard := by
    have hm' : (p : ℝ) < (2 * (signedTernaryEvalSet a m).ncard : ℕ) := by
      push_cast
      linarith
    exact_mod_cast hm'
  have hapow : a ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) ha
  have hdecom :
      signedTernaryEvalSet a (2 * m + 1) =
        signedTernaryEvalSet a m + (a ^ (m + 1)) • signedTernaryEvalSet a m := by
    simpa [two_mul] using signedTernaryEvalSet_add_add_one a m m
  ext x
  simp only [Set.mem_univ, iff_true]
  let Sx : Set (ZMod p) := (fun y : ZMod p ↦ x - a ^ (m + 1) * y) '' signedTernaryEvalSet a m
  have hinj : Function.Injective (fun y : ZMod p ↦ x - a ^ (m + 1) * y) := by
    intro y₁ y₂ hy
    have hmul : a ^ (m + 1) * y₁ = a ^ (m + 1) * y₂ := sub_right_inj.mp hy
    exact mul_left_cancel₀ hapow hmul
  have hSx_card : Sx.ncard = (signedTernaryEvalSet a m).ncard :=
    Set.ncard_image_of_injective (signedTernaryEvalSet a m) hinj
  have h_union_inter :
      (signedTernaryEvalSet a m ∪ Sx).ncard + (signedTernaryEvalSet a m ∩ Sx).ncard =
        (signedTernaryEvalSet a m).ncard + Sx.ncard :=
    Set.ncard_union_add_ncard_inter _ _
  have huniv_le : (signedTernaryEvalSet a m ∪ Sx).ncard ≤ p := by
    calc
      (signedTernaryEvalSet a m ∪ Sx).ncard ≤ (Set.univ : Set (ZMod p)).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _)
      _ = p := by rw [Set.ncard_univ, Nat.card_zmod]
  have hinter_pos : 0 < (signedTernaryEvalSet a m ∩ Sx).ncard := by
    omega
  obtain ⟨u, hu_mem, y, hy_mem, hy_eq⟩ :=
    Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hinter_pos)
  have hx_eq : x = u + a ^ (m + 1) * y := by
    rw [← hy_eq]
    ring
  rw [hdecom, hx_eq]
  exact Set.add_mem_add hu_mem ⟨y, hy_mem, rfl⟩

/-- The small-scale collision set $B(p, n) \subseteq \mathbb{F}_p$ consisting of elements
$a \in \mathbb{F}_p$ for which the evaluation map $b \mapsto \sum_{i=0}^n \overline{b_i}\, a^i$
on $\{-1, 0, 1\}^{\{0, \dots, n\}}$ fails to be injective. -/
def signedTernaryCollisionSet (p n : ℕ) : Set (ZMod p) :=
  {a : ZMod p | ∃ b₁ b₂ : Fin (n + 1) → ℤ,
    (∀ i, b₁ i ∈ ({-1, 0, 1} : Set ℤ)) ∧
    (∀ i, b₂ i ∈ ({-1, 0, 1} : Set ℤ)) ∧
    b₁ ≠ b₂ ∧
    (∑ i : Fin (n + 1), (b₁ i : ZMod p) * a ^ (i : ℕ)) =
      ∑ i : Fin (n + 1), (b₂ i : ZMod p) * a ^ (i : ℕ)}

/-- Definitional unfolding of `PaperLib.Polynomial.signedTernaryCollisionSet`. -/
theorem signedTernaryCollisionSet_def (p n : ℕ) :
    signedTernaryCollisionSet p n =
      {a : ZMod p | ∃ b₁ b₂ : Fin (n + 1) → ℤ,
        (∀ i, b₁ i ∈ ({-1, 0, 1} : Set ℤ)) ∧
        (∀ i, b₂ i ∈ ({-1, 0, 1} : Set ℤ)) ∧
        b₁ ≠ b₂ ∧
        (∑ i : Fin (n + 1), (b₁ i : ZMod p) * a ^ (i : ℕ)) =
          ∑ i : Fin (n + 1), (b₂ i : ZMod p) * a ^ (i : ℕ)} := by
  rfl

/-- When $a \notin B(p, n)$, the evaluation map on $\{-1, 0, 1\}^{n+1}$ is injective and hence
$\lvert P_n(a) \rvert = 3^{n+1}$. -/
theorem ncard_signedTernaryEvalSet_eq_of_notMem_collisionSet {p n : ℕ}
    {a : ZMod p} (ha : a ∉ signedTernaryCollisionSet p n) :
    (signedTernaryEvalSet a n).ncard = 3 ^ (n + 1) := by
  rw [signedTernaryEvalSet_eq_range]
  have hinj :
      Function.Injective (fun b : ternaryCoeffSpace n ↦
        ∑ i : Fin (n + 1), ((b i : ℤ) : ZMod p) * a ^ (i : ℕ)) := by
    intro b₁ b₂ heq
    by_contra hne
    apply ha
    refine ⟨fun i ↦ (b₁ i : ℤ), fun i ↦ (b₂ i : ℤ), ?_, ?_, ?_, heq⟩
    · intro i
      have h1 := (b₁ i).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact h1
    · intro i
      have h2 := (b₂ i).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact h2
    · intro hfun
      apply hne
      ext i
      exact congr_fun hfun i
  rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, card_ternaryCoeffSpace]

private def diffCoeffFinset (n : ℕ) : Finset (Fin (n + 1) → ℤ) :=
  (Fintype.piFinset fun _ : Fin (n + 1) ↦ ({-2, -1, 0, 1, 2} : Finset ℤ)).erase 0

private lemma card_diffCoeffFinset (n : ℕ) :
    (diffCoeffFinset n).card = 5 ^ (n + 1) - 1 := by
  have hzero : (0 : Fin (n + 1) → ℤ) ∈
      Fintype.piFinset fun _ : Fin (n + 1) ↦ ({-2, -1, 0, 1, 2} : Finset ℤ) := by
    simp
  rw [diffCoeffFinset, Finset.card_erase_of_mem hzero, Fintype.card_piFinset]
  have hcard : ({-2, -1, 0, 1, 2} : Finset ℤ).card = 5 := by decide
  simp [hcard]

private lemma neg_mem_diffCoeffFinset {n : ℕ} {c : Fin (n + 1) → ℤ}
    (hc : c ∈ diffCoeffFinset n) : -c ∈ diffCoeffFinset n := by
  rw [diffCoeffFinset, Finset.mem_erase, Fintype.mem_piFinset] at hc ⊢
  refine ⟨neg_ne_zero.mpr hc.1, fun i ↦ ?_⟩
  have hci := hc.2 i
  simp only [Finset.mem_insert, Finset.mem_singleton] at hci ⊢
  rcases hci with h | h | h | h | h <;> simp [h]

private def posDiffCoeffFinset (n : ℕ) : Finset (Fin (n + 1) → ℤ) :=
  (diffCoeffFinset n).filter fun c ↦ ∃ i : Fin (n + 1), 0 < c i ∧ ∀ j < i, c j = 0

private lemma union_posDiffCoeffFinset (n : ℕ) :
    posDiffCoeffFinset n ∪ (posDiffCoeffFinset n).image (fun c ↦ -c) = diffCoeffFinset n := by
  classical
  ext c
  constructor
  · intro hc
    rcases Finset.mem_union.mp hc with hcP | hcN
    · exact (Finset.mem_filter.mp hcP).1
    · rcases Finset.mem_image.mp hcN with ⟨d, hdP, rfl⟩
      exact neg_mem_diffCoeffFinset (Finset.mem_filter.mp hdP).1
  · intro hc
    have hc0 : c ≠ 0 := (Finset.mem_erase.mp hc).1
    have hne : ∃ k : ℕ, ∃ hk : k < n + 1, c ⟨k, hk⟩ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hc0
      ext i
      exact hall i.1 i.2
    let i₀ : ℕ := Nat.find hne
    have hi₀_spec := Nat.find_spec hne
    let idx : Fin (n + 1) := ⟨i₀, hi₀_spec.1⟩
    have hidx_ne : c idx ≠ 0 := hi₀_spec.2
    have hmin : ∀ j : Fin (n + 1), j < idx → c j = 0 := by
      intro j hj
      by_contra hj0
      exact Nat.find_min hne hj ⟨j.2, hj0⟩
    rcases lt_or_gt_of_ne hidx_ne with hneg | hpos
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨-c, ?_, neg_neg c⟩)
      rw [posDiffCoeffFinset, Finset.mem_filter]
      refine ⟨neg_mem_diffCoeffFinset hc, idx, by simp; omega, fun j hj ↦ ?_⟩
      simp [hmin j hj]
    · refine Finset.mem_union_left _ ?_
      rw [posDiffCoeffFinset, Finset.mem_filter]
      exact ⟨hc, idx, hpos, hmin⟩

private lemma card_posDiffCoeffFinset (n : ℕ) :
    (posDiffCoeffFinset n).card = (5 ^ (n + 1) - 1) / 2 := by
  let P := posDiffCoeffFinset n
  let N := P.image (fun c ↦ -c)
  have hdisj : Disjoint P N := by
    rw [Finset.disjoint_left]
    intro c hcP hcN
    dsimp [P] at hcP
    rw [posDiffCoeffFinset, Finset.mem_filter] at hcP
    rw [Finset.mem_image] at hcN
    rcases hcP.2 with ⟨i, hi_pos, hi_min⟩
    rcases hcN with ⟨d, hdP, rfl⟩
    dsimp [P] at hdP
    rw [posDiffCoeffFinset, Finset.mem_filter] at hdP
    rcases hdP.2 with ⟨j, hj_pos, hj_min⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    · have := hj_min i hij
      simp only [Pi.neg_apply] at hi_pos
      omega
    · simp only [Pi.neg_apply] at hi_pos
      omega
    · have := hi_min j hji
      simp only [Pi.neg_apply] at this
      omega
  have hN_card : N.card = P.card :=
    Finset.card_image_of_injective P neg_injective
  have hsum : 2 * P.card = 5 ^ (n + 1) - 1 := by
    rw [← card_diffCoeffFinset n, ← union_posDiffCoeffFinset n,
      Finset.card_union_of_disjoint hdisj, hN_card, two_mul]
  exact (Nat.div_eq_of_eq_mul_right (by decide : 0 < 2) hsum.symm).symm

/-- Small-scale zero-collision bound: for every prime $p \ge 3$ and $n \in \mathbb{N}$,
$\lvert B(p, n) \rvert \le n \cdot \frac{5^{n+1} - 1}{2}$. -/
theorem ncard_signedTernaryCollisionSet_le {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (n : ℕ) :
    (signedTernaryCollisionSet p n).ncard ≤ n * ((5 ^ (n + 1) - 1) / 2) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let Q : (Fin (n + 1) → ℤ) → (ZMod p)[X] :=
    fun c ↦ ∑ i : Fin (n + 1), Polynomial.C (c i : ZMod p) * Polynomial.X ^ (i : ℕ)
  have hQ_ne : ∀ c ∈ posDiffCoeffFinset n, Q c ≠ 0 := by
    intro c hc
    rw [posDiffCoeffFinset, Finset.mem_filter, diffCoeffFinset, Finset.mem_erase,
      Fintype.mem_piFinset] at hc
    rcases hc with ⟨⟨_, hc_mem⟩, i₀, hi₀_pos, _⟩
    have hcoeff_ne : (c i₀ : ZMod p) ≠ 0 := by
      have hci := hc_mem i₀
      simp only [Finset.mem_insert, Finset.mem_singleton] at hci
      have hci_pos : c i₀ = 1 ∨ c i₀ = 2 := by
        rcases hci with h | h | h | h | h <;> omega
      rcases hci_pos with h1 | h2
      · rw [h1, Int.cast_one]
        exact one_ne_zero
      · rw [h2, Int.cast_ofNat]
        intro hzero
        have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hzero
        have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
        omega
    intro hQ0
    have hcoeff0 : (Q c).coeff (i₀ : ℕ) = 0 := by simp [hQ0]
    have hcoeff_eq : (Q c).coeff (i₀ : ℕ) = (c i₀ : ZMod p) := by
      simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro j _ hj
        have hne : (i₀ : ℕ) ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
        simp [hne]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ i₀))
    exact hcoeff_ne (hcoeff_eq ▸ hcoeff0)
  have hQ_deg : ∀ c : Fin (n + 1) → ℤ, (Q c).natDegree ≤ n := by
    intro c
    refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun i _ ↦ ?_)
    exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (Nat.lt_succ_iff.mp i.isLt)
  have hsub :
      signedTernaryCollisionSet p n ⊆
        (((posDiffCoeffFinset n).biUnion fun c ↦ (Q c).roots.toFinset : Finset (ZMod p)) :
          Set (ZMod p)) := by
    intro a ha
    rcases ha with ⟨b₁, b₂, hb₁, hb₂, hne, heq⟩
    have hdiff_mem : b₁ - b₂ ∈ diffCoeffFinset n := by
      rw [diffCoeffFinset, Finset.mem_erase, Fintype.mem_piFinset]
      refine ⟨sub_ne_zero.mpr hne, fun i ↦ ?_⟩
      have h1 := hb₁ i
      have h2 := hb₂ i
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
      rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
        simp [h1, h2]
    have hmem_pos : b₁ - b₂ ∈ posDiffCoeffFinset n ∨ b₂ - b₁ ∈ posDiffCoeffFinset n := by
      have hu := union_posDiffCoeffFinset n ▸ hdiff_mem
      rcases Finset.mem_union.mp hu with hL | hR
      · exact Or.inl hL
      · rcases Finset.mem_image.mp hR with ⟨d, hd, hd_eq⟩
        right
        have : d = b₂ - b₁ := by
          have := congrArg Neg.neg hd_eq
          simpa using this
        exact this ▸ hd
    have heval_zero : ∀ c : Fin (n + 1) → ℤ,
        (c = b₁ - b₂ ∨ c = b₂ - b₁) → (Q c).eval a = 0 := by
      intro c hc
      simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rcases hc with rfl | rfl
      · simp [sub_mul, Finset.sum_sub_distrib, heq]
      · simp [sub_mul, Finset.sum_sub_distrib, heq]
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Multiset.mem_toFinset,
      Polynomial.mem_roots', ne_eq]
    rcases hmem_pos with hc | hc
    · exact ⟨b₁ - b₂, hc, hQ_ne _ hc, heval_zero _ (Or.inl rfl)⟩
    · exact ⟨b₂ - b₁, hc, hQ_ne _ hc, heval_zero _ (Or.inr rfl)⟩
  calc
    (signedTernaryCollisionSet p n).ncard
        ≤ (((posDiffCoeffFinset n).biUnion fun c ↦ (Q c).roots.toFinset : Finset (ZMod p)) :
            Set (ZMod p)).ncard := Set.ncard_le_ncard hsub
    _ = ((posDiffCoeffFinset n).biUnion fun c ↦ (Q c).roots.toFinset).card :=
          Set.ncard_coe_finset _
    _ ≤ ∑ c ∈ posDiffCoeffFinset n, (Q c).roots.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ posDiffCoeffFinset n, n := by
          refine Finset.sum_le_sum fun c _ ↦ ?_
          exact le_trans (Multiset.toFinset_card_le _)
            (le_trans (Polynomial.card_roots' (Q c)) (hQ_deg c))
    _ = (posDiffCoeffFinset n).card * n := by simp
    _ = n * ((5 ^ (n + 1) - 1) / 2) := by rw [card_posDiffCoeffFinset, mul_comm]

private lemma one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])

private lemma half_log_five_lt : (1 / 2 : ℝ) * Real.log 5 < 9 / 10 := by
  have hexp52 : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (5 : ℝ) ^ 5 < Real.exp 9 := by
    calc
      (5 : ℝ) ^ 5 < (5 / 2 : ℝ) ^ 9 := by norm_num
      _ < (Real.exp 1) ^ 9 := pow_lt_pow_left₀ hexp52 (by norm_num) (by decide)
      _ = Real.exp 9 := by rw [← Real.exp_nat_mul]; norm_num
  have hlog : (5 : ℝ) * Real.log 5 < 9 := by
    have h := Real.log_lt_log (by positivity) hpow
    rwa [Real.log_pow, Real.log_exp] at h
  linarith

/-- Super-square-root growth for almost all $a \in \mathbb{F}_p$ at scale
$n_1 = \lfloor \frac{1}{2} \log p \rfloor_+$: for every prime $p \ge 3$,
$\lvert B(p, n_1) \rvert \le \frac{5}{4} (\log p)\, p^{9/10}$. -/
theorem ncard_signedTernaryCollisionSet_halfLog_le {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ((signedTernaryCollisionSet p ⌊(1 / 2 : ℝ) * Real.log p⌋₊).ncard : ℝ) ≤
      (5 / 4 : ℝ) * Real.log p * (p : ℝ) ^ ((9 : ℝ) / 10) := by
  set n₁ : ℕ := ⌊(1 / 2 : ℝ) * Real.log p⌋₊
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp3_real : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hlog_p : (1 : ℝ) < Real.log p :=
    lt_of_lt_of_le one_lt_log_three (Real.log_le_log (by norm_num) hp3_real)
  have h_half_pos : (0 : ℝ) ≤ (1 / 2 : ℝ) * Real.log p := by positivity
  have hn₁_le : (n₁ : ℝ) ≤ (1 / 2 : ℝ) * Real.log p := Nat.floor_le h_half_pos
  have h5_rpow :
      (5 : ℝ) ^ (n₁ + 1) ≤ 5 * (p : ℝ) ^ ((9 : ℝ) / 10) := by
    have h1 : (5 : ℝ) ^ n₁ ≤ (5 : ℝ) ^ ((1 / 2 : ℝ) * Real.log p) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hn₁_le
    have h2 : (5 : ℝ) ^ ((1 / 2 : ℝ) * Real.log p) = (p : ℝ) ^ ((1 / 2 : ℝ) * Real.log 5) := by
      rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hp_pos]
      congr 1
      ring
    have h3 : (p : ℝ) ^ ((1 / 2 : ℝ) * Real.log 5) ≤ (p : ℝ) ^ ((9 : ℝ) / 10) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) half_log_five_lt.le
    calc
      (5 : ℝ) ^ (n₁ + 1) = 5 * (5 : ℝ) ^ n₁ := by rw [pow_succ']
      _ ≤ 5 * (5 : ℝ) ^ ((1 / 2 : ℝ) * Real.log p) := by gcongr
      _ = 5 * (p : ℝ) ^ ((1 / 2 : ℝ) * Real.log 5) := by rw [h2]
      _ ≤ 5 * (p : ℝ) ^ ((9 : ℝ) / 10) := by gcongr
  have hnat : (signedTernaryCollisionSet p n₁).ncard ≤ n₁ * ((5 ^ (n₁ + 1) - 1) / 2) :=
    ncard_signedTernaryCollisionSet_le hp hp3 n₁
  have hdiv_le : (((5 ^ (n₁ + 1) - 1) / 2 : ℕ) : ℝ) ≤ (5 : ℝ) ^ (n₁ + 1) / 2 := by
    have hmul : 2 * ((5 ^ (n₁ + 1) - 1) / 2) ≤ 5 ^ (n₁ + 1) :=
      le_trans (Nat.mul_div_le (5 ^ (n₁ + 1) - 1) 2) (Nat.sub_le _ 1)
    have hmul_r : (2 : ℝ) * (((5 ^ (n₁ + 1) - 1) / 2 : ℕ) : ℝ) ≤ (5 : ℝ) ^ (n₁ + 1) := by
      exact_mod_cast hmul
    linarith
  calc
    ((signedTernaryCollisionSet p n₁).ncard : ℝ)
        ≤ (n₁ : ℝ) * (((5 ^ (n₁ + 1) - 1) / 2 : ℕ) : ℝ) := by
          exact_mod_cast hnat
    _ ≤ (n₁ : ℝ) * ((5 : ℝ) ^ (n₁ + 1) / 2) := by gcongr
    _ ≤ ((1 / 2 : ℝ) * Real.log p) * ((5 * (p : ℝ) ^ ((9 : ℝ) / 10)) / 2) := by
          have hp_rpow_nn : 0 ≤ (p : ℝ) ^ ((9 : ℝ) / 10) := by positivity
          gcongr
    _ = (5 / 4 : ℝ) * Real.log p * (p : ℝ) ^ ((9 : ℝ) / 10) := by ring

/-- For every prime $p \ge 3$ and $a \in \mathbb{F}_p \setminus B(p, n_1)$ where
$n_1 = \lfloor \frac{1}{2} \log p \rfloor_+$, one has
$\lvert P_{n_1}(a) \rvert = 3^{n_1 + 1} > p^{1/2}$. -/
theorem sqrt_lt_ncard_signedTernaryEvalSet_of_notMem_collisionSet {p : ℕ} (hp3 : 3 ≤ p)
    {a : ZMod p} (ha : a ∉ signedTernaryCollisionSet p ⌊(1 / 2 : ℝ) * Real.log p⌋₊) :
    (signedTernaryEvalSet a ⌊(1 / 2 : ℝ) * Real.log p⌋₊).ncard =
        3 ^ (⌊(1 / 2 : ℝ) * Real.log p⌋₊ + 1) ∧
      (p : ℝ) ^ ((1 : ℝ) / 2) <
        ((signedTernaryEvalSet a ⌊(1 / 2 : ℝ) * Real.log p⌋₊).ncard : ℝ) := by
  set n₁ : ℕ := ⌊(1 / 2 : ℝ) * Real.log p⌋₊
  have hcard : (signedTernaryEvalSet a n₁).ncard = 3 ^ (n₁ + 1) :=
    ncard_signedTernaryEvalSet_eq_of_notMem_collisionSet ha
  refine ⟨hcard, ?_⟩
  rw [hcard]
  have hp1 : (1 : ℝ) < p := by
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    linarith
  have hp_pos : (0 : ℝ) < p := by linarith
  have hn₁_lt : (1 / 2 : ℝ) * Real.log p < (n₁ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hpow1 : (p : ℝ) ^ ((1 : ℝ) / 2) < (p : ℝ) ^ ((1 / 2 : ℝ) * Real.log 3) := by
    apply Real.rpow_lt_rpow_of_exponent_lt hp1
    linarith [one_lt_log_three]
  have hpow2 : (p : ℝ) ^ ((1 / 2 : ℝ) * Real.log 3) = (3 : ℝ) ^ ((1 / 2 : ℝ) * Real.log p) := by
    rw [Real.rpow_def_of_pos hp_pos, Real.rpow_def_of_pos (by norm_num)]
    congr 1
    ring
  have hpow3 : (3 : ℝ) ^ ((1 / 2 : ℝ) * Real.log p) < ((3 ^ (n₁ + 1) : ℕ) : ℝ) := by
    push_cast
    rw [← Real.rpow_natCast (3 : ℝ) (n₁ + 1)]
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    simpa [Nat.cast_add, Nat.cast_one] using hn₁_lt
  exact lt_of_lt_of_eq hpow1 hpow2 |>.trans hpow3

/-! ### 3. Convergent Prime-Reciprocal Sets -/

/-- A set $T \subseteq \mathbb{N}$ is a convergent prime-reciprocal set if every $p \in T$ is
prime and the reciprocal family $p \mapsto 1 / p$ indexed by $p \in T$ is summable in
$\mathbb{R}$. -/
def IsConvergentPrimeReciprocalSet (T : Set ℕ) : Prop :=
  (∀ p ∈ T, p.Prime) ∧ Summable (fun p : T ↦ (1 : ℝ) / (p : ℝ))

/-- Definitional unfolding of `PaperLib.Polynomial.IsConvergentPrimeReciprocalSet`. -/
theorem isConvergentPrimeReciprocalSet_def (T : Set ℕ) :
    IsConvergentPrimeReciprocalSet T =
      ((∀ p ∈ T, p.Prime) ∧ Summable (fun p : T ↦ (1 : ℝ) / (p : ℝ))) := by
  rfl

/-- Equivalence between `PaperLib.Polynomial.IsConvergentPrimeReciprocalSet` and summability on
$\mathbb{N}$ of the indicator function $p \mapsto \mathbf{1}_T(p) / p$. -/
theorem isConvergentPrimeReciprocalSet_iff_summable_indicator {T : Set ℕ}
    (hT : ∀ p ∈ T, p.Prime) :
    IsConvergentPrimeReciprocalSet T ↔
      Summable (T.indicator (fun p : ℕ ↦ (1 : ℝ) / (p : ℝ))) := by
  rw [isConvergentPrimeReciprocalSet_def, ← summable_subtype_iff_indicator]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hT, h⟩⟩

/-- Equivalence between `PaperLib.Polynomial.IsConvergentPrimeReciprocalSet` and uniform
boundedness of finite partial sums $\sum_{p \in F} 1 / p \le B$ over finite $F \subseteq T$. -/
theorem isConvergentPrimeReciprocalSet_iff_bddAbove_finset_sum {T : Set ℕ}
    (hT : ∀ p ∈ T, p.Prime) :
    IsConvergentPrimeReciprocalSet T ↔
      ∃ B : ℝ, ∀ F : Finset ℕ, (F : Set ℕ) ⊆ T → ∑ p ∈ F, (1 : ℝ) / (p : ℝ) ≤ B := by
  classical
  rw [isConvergentPrimeReciprocalSet_iff_summable_indicator hT]
  let f : ℕ → ℝ := T.indicator (fun p : ℕ ↦ (1 : ℝ) / (p : ℝ))
  have hf_nn : ∀ p : ℕ, 0 ≤ f p := fun p ↦ by
    dsimp [f]
    rw [Set.indicator_apply]
    split_ifs <;> positivity
  constructor
  · intro hsum
    refine ⟨∑' p : ℕ, f p, fun F hFT ↦ ?_⟩
    have hsum_F : ∑ p ∈ F, (1 : ℝ) / (p : ℝ) = ∑ p ∈ F, f p := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      simp [f, Set.indicator_of_mem (hFT hp)]
    rw [hsum_F]
    exact hsum.sum_le_tsum F (fun p _ ↦ hf_nn p)
  · rintro ⟨B, hB⟩
    refine summable_of_sum_le (c := B) hf_nn fun G ↦ ?_
    have hfilter : ∑ p ∈ G, f p = ∑ p ∈ G.filter (· ∈ T), (1 : ℝ) / (p : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : p ∈ T <;> simp [f, hp]
    rw [hfilter]
    exact hB (G.filter (· ∈ T)) fun p hp ↦ (Finset.mem_filter.mp hp).2

/-- The empty set is a convergent prime-reciprocal set. -/
theorem isConvergentPrimeReciprocalSet_empty : IsConvergentPrimeReciprocalSet ∅ := by
  have : Finite (∅ : Set ℕ) := Set.finite_empty.to_subtype
  exact ⟨fun _ h ↦ False.elim h, Summable.of_finite⟩

/-- Every finite set of primes is a convergent prime-reciprocal set. -/
theorem isConvergentPrimeReciprocalSet_of_finite {T : Set ℕ} (hfin : T.Finite)
    (hT : ∀ p ∈ T, p.Prime) : IsConvergentPrimeReciprocalSet T := by
  have : Finite T := hfin.to_subtype
  exact ⟨hT, Summable.of_finite⟩

/-- Any subset of a convergent prime-reciprocal set is a convergent prime-reciprocal set. -/
theorem IsConvergentPrimeReciprocalSet.mono {T' T : Set ℕ} (hsub : T' ⊆ T)
    (hT : IsConvergentPrimeReciprocalSet T) : IsConvergentPrimeReciprocalSet T' := by
  have hT'_prime : ∀ p ∈ T', p.Prime := fun p hp ↦ hT.1 p (hsub hp)
  refine ⟨hT'_prime, ?_⟩
  have hbdd := (isConvergentPrimeReciprocalSet_iff_bddAbove_finset_sum hT.1).mp hT
  rcases hbdd with ⟨B, hB⟩
  have hiff := (isConvergentPrimeReciprocalSet_iff_bddAbove_finset_sum hT'_prime).mpr
    ⟨B, fun F hF ↦ hB F (hF.trans hsub)⟩
  exact hiff.2

/-! ### 4. Base-Case Witnesses and Sharpness Obstructions -/

/-- Small-prime covering witness at $p = 2$: $P_0(a) = \mathbb{F}_2$ for every $a \in \mathbb{F}_2$,
with $0 \le 10 \log 2$. -/
theorem signedTernaryEvalSet_zmod_two_eq_univ (a : ZMod 2) :
    signedTernaryEvalSet a 0 = Set.univ ∧ (0 : ℝ) ≤ 10 * Real.log 2 := by
  refine ⟨?_, ?_⟩
  · rw [signedTernaryEvalSet_zero, ternaryCoeffs_zmod_two_eq_univ]
  · have hlog : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith

/-- Small-prime covering witness at $p = 3$: $P_0(a) = \mathbb{F}_3$ for every $a \in \mathbb{F}_3$,
with $0 \le 10 \log 3$. -/
theorem signedTernaryEvalSet_zmod_three_eq_univ (a : ZMod 3) :
    signedTernaryEvalSet a 0 = Set.univ ∧ (0 : ℝ) ≤ 10 * Real.log 3 := by
  refine ⟨?_, ?_⟩
  · rw [signedTernaryEvalSet_zero]
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    revert x
    decide
  · have hlog : (0 : ℝ) ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    linarith

private lemma zmod_five_one_cover :
    ∀ a : ZMod 5, a ≠ 0 → ∀ x : ZMod 5,
      ∃ b₀ ∈ ({-1, 0, 1} : Finset ℤ), ∃ b₁ ∈ ({-1, 0, 1} : Finset ℤ),
        (b₀ : ZMod 5) + (b₁ : ZMod 5) * a = x := by
  decide

/-- Small-prime covering witness at $p = 5$: $P_1(a) = \mathbb{F}_5$ for every nonzero
$a \in \mathbb{F}_5$, with $1 \le 10 \log 5$. -/
theorem signedTernaryEvalSet_zmod_five_one {a : ZMod 5} (ha : a ≠ 0) :
    signedTernaryEvalSet a 1 = Set.univ ∧ (1 : ℝ) ≤ 10 * Real.log 5 := by
  refine ⟨?_, ?_⟩
  · ext x
    simp only [Set.mem_univ, iff_true]
    obtain ⟨b₀, hb₀, b₁, hb₁, hsum⟩ := zmod_five_one_cover a ha x
    refine ⟨![b₀, b₁], fun i ↦ ?_, ?_⟩
    · fin_cases i
      · simpa [Finset.mem_insert, Finset.mem_singleton] using hb₀
      · simpa [Finset.mem_insert, Finset.mem_singleton] using hb₁
    · rw [Fin.sum_univ_two]
      simpa using hsum.symm
  · have hlog5 : (1 : ℝ) < Real.log 5 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    linarith

/-- Degenerate base at $p = 5$: $P_n(0) \ne \mathbb{F}_5$ for every $n \in \mathbb{N}$. -/
theorem signedTernaryEvalSet_zmod_five_zero_ne_univ (n : ℕ) :
    signedTernaryEvalSet (0 : ZMod 5) n ≠ Set.univ := by
  intro h
  have h2 : (2 : ZMod 5) ∈ signedTernaryEvalSet (0 : ZMod 5) n := h ▸ Set.mem_univ 2
  rcases h2 with ⟨b, hb, heq⟩
  rw [Fin.sum_univ_succ] at heq
  have hzero : (∑ i : Fin n, (b i.succ : ZMod 5) * (0 : ZMod 5) ^ ((i.succ : ℕ))) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [Fin.val_succ]
  rw [hzero, add_zero, Fin.val_zero, pow_zero, mul_one] at heq
  have hmem : (2 : ZMod 5) ∈ ({-1, 0, 1} : Set (ZMod 5)) := by
    rw [heq]
    exact intCast_mem_ternary_of_mem_int (hb 0)
  have hnot : (2 : ZMod 5) ∉ ({-1, 0, 1} : Set (ZMod 5)) := by decide
  exact hnot hmem

/-- Evaluation set at $a = 0$: $P_n(0) = \{-1, 0, 1\}$ in any commutative ring $R$. -/
theorem signedTernaryEvalSet_zero_base {R : Type u} [CommRing R] (n : ℕ) :
    signedTernaryEvalSet (0 : R) n = ({-1, 0, 1} : Set R) := by
  ext x
  constructor
  · rintro ⟨b, hb, rfl⟩
    rw [Fin.sum_univ_succ]
    have hzero : (∑ i : Fin n, (b i.succ : R) * (0 : R) ^ ((i.succ : ℕ))) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [Fin.val_succ]
    rw [hzero, add_zero, Fin.val_zero, pow_zero, mul_one]
    exact intCast_mem_ternary_of_mem_int (hb 0)
  · intro hx
    exact ternaryCoeffs_subset_signedTernaryEvalSet (0 : R) n hx

/-- Obstruction at $a = 0$ over $\mathbb{F}_p$ ($p \ge 5$): $\lvert P_n(0) \rvert = 3 < p$, so
$P_n(0) \ne \mathbb{F}_p$ for every $n \in \mathbb{N}$. -/
theorem ncard_signedTernaryEvalSet_zero_zmod {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (n : ℕ) :
    (signedTernaryEvalSet (0 : ZMod p) n).ncard = 3 ∧
      signedTernaryEvalSet (0 : ZMod p) n ≠ Set.univ := by
  have : Fact p.Prime := ⟨hp⟩
  rw [signedTernaryEvalSet_zero_base]
  have h10 : (-1 : ZMod p) ≠ 0 := by
    intro h
    have h1 : (1 : ZMod p) = 0 := by simpa using congrArg Neg.neg h
    exact one_ne_zero h1
  have h11 : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h2 : (2 : ZMod p) = 0 := by
      calc
        (2 : ZMod p) = 1 - (-1) := by ring
        _ = 1 - 1 := by rw [h]
        _ = 0 := sub_self 1
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have h01 : (0 : ZMod p) ≠ 1 := zero_ne_one
  have hcard : ({-1, 0, 1} : Set (ZMod p)).ncard = 3 := by
    have hfin : ({-1, 0, 1} : Set (ZMod p)) = ↑({-1, 0, 1} : Finset (ZMod p)) := by
      ext x
      simp
    rw [hfin, Set.ncard_coe_finset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · simp [h01]
    · simp [h10, h11]
  refine ⟨hcard, ?_⟩
  intro huniv
  have hlt : ({-1, 0, 1} : Set (ZMod p)).ncard < (Set.univ : Set (ZMod p)).ncard := by
    rw [hcard, Set.ncard_univ, Nat.card_zmod]
    omega
  rw [huniv] at hlt
  exact lt_irrefl _ hlt

private lemma neg_one_pow_mul_mem_ternary {n : ℕ} {b : Fin (n + 1) → ℤ}
    (hb : ∀ i, b i ∈ ({-1, 0, 1} : Set ℤ)) (i : Fin (n + 1)) :
    (-1 : ℤ) ^ (i : ℕ) * b i ∈ ({-1, 0, 1} : Set ℤ) := by
  have hi := hb i
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi ⊢
  rcases neg_one_pow_eq_or ℤ (i : ℕ) with hp | hp <;> rcases hi with h | h | h <;> simp [hp, h]

/-- Symmetry between $a = -1$ and $a = 1$: $P_n(-1) = P_n(1)$ in any commutative ring $R$. -/
theorem signedTernaryEvalSet_neg_one {R : Type u} [CommRing R] (n : ℕ) :
    signedTernaryEvalSet (-1 : R) n = signedTernaryEvalSet (1 : R) n := by
  ext x
  constructor <;> rintro ⟨b, hb, rfl⟩
  · refine ⟨fun i ↦ (-1 : ℤ) ^ (i : ℕ) * b i, neg_one_pow_mul_mem_ternary hb, ?_⟩
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Int.cast_mul, Int.cast_pow, mul_comm]
  · refine ⟨fun i ↦ (-1 : ℤ) ^ (i : ℕ) * b i, neg_one_pow_mul_mem_ternary hb, ?_⟩
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, one_pow, mul_one]
    calc
      (b i : R) = (b i : R) * ((-1 : R) * (-1 : R)) ^ (i : ℕ) := by norm_num
      _ = (-1 : R) ^ (i : ℕ) * (b i : R) * (-1 : R) ^ (i : ℕ) := by rw [mul_pow]; ring

private lemma exists_ternary_sum_eq_of_le (n : ℕ) {k : ℤ} (hk0 : 0 ≤ k) (hk : k ≤ n + 1) :
    ∃ b : Fin (n + 1) → ℤ, (∀ i, b i ∈ ({-1, 0, 1} : Set ℤ)) ∧ (∑ i : Fin (n + 1), b i) = k := by
  let m : ℕ := k.toNat
  have hm_eq : (m : ℤ) = k := Int.toNat_of_nonneg hk0
  have hm_le : m ≤ n + 1 := by omega
  refine ⟨fun i ↦ if (i : ℕ) < m then 1 else 0, fun i ↦ ?_, ?_⟩
  · dsimp
    split_ifs <;> simp
  · have hsum :
        (∑ i : Fin (n + 1), (if (i : ℕ) < m then (1 : ℤ) else 0)) =
          ∑ i ∈ Finset.range (n + 1), if i < m then (1 : ℤ) else 0 :=
      Fin.sum_univ_eq_sum_range (fun i ↦ if i < m then (1 : ℤ) else 0) (n + 1)
    rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfilt : (Finset.range (n + 1)).filter (· < m) = Finset.range m := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt, Finset.card_range, hm_eq]

/-- Evaluation set at $a = 1$: $P_n(1) = \{\overline{k} : -(n + 1) \le k \le n + 1\}$. -/
theorem signedTernaryEvalSet_one {R : Type u} [CommRing R] (n : ℕ) :
    signedTernaryEvalSet (1 : R) n =
      {x : R | ∃ k : ℤ, -(n + 1 : ℤ) ≤ k ∧ k ≤ (n + 1 : ℤ) ∧ x = (k : R)} := by
  ext x
  constructor
  · rintro ⟨b, hb, rfl⟩
    refine ⟨∑ i : Fin (n + 1), b i, ?_, ?_, ?_⟩
    · calc
        -(n + 1 : ℤ) = ∑ _i : Fin (n + 1), (-1 : ℤ) := by simp
        _ ≤ ∑ i : Fin (n + 1), b i := Finset.sum_le_sum fun i _ ↦ by
          have hi := hb i
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
          rcases hi with h | h | h <;> simp [h]
    · calc
        ∑ i : Fin (n + 1), b i ≤ ∑ _i : Fin (n + 1), (1 : ℤ) :=
          Finset.sum_le_sum fun i _ ↦ by
            have hi := hb i
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
            rcases hi with h | h | h <;> simp [h]
        _ = (n + 1 : ℤ) := by simp
    · simp [Int.cast_sum]
  · rintro ⟨k, hkl, hku, rfl⟩
    rcases le_or_gt 0 k with hk0 | hk0
    · obtain ⟨b, hb, hsum⟩ := exists_ternary_sum_eq_of_le n hk0 hku
      refine ⟨b, hb, ?_⟩
      simp [← Int.cast_sum, hsum]
    · obtain ⟨b, hb, hsum⟩ := exists_ternary_sum_eq_of_le n (by omega) (by omega : -k ≤ n + 1)
      refine ⟨fun i ↦ -b i, fun i ↦ ?_, ?_⟩
      · have hi := hb i
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi ⊢
        rcases hi with h | h | h <;> simp [h]
      · simp [← Int.cast_sum, hsum]

/-- Cardinality bound at $a = 1$: $\lvert P_n(1) \rvert \le 2n + 3$. -/
theorem ncard_signedTernaryEvalSet_one_le {R : Type u} [CommRing R] (n : ℕ) :
    (signedTernaryEvalSet (1 : R) n).ncard ≤ 2 * n + 3 := by
  have himg :
      signedTernaryEvalSet (1 : R) n =
        (fun k : ℤ ↦ (k : R)) '' (Finset.Icc (-(n + 1 : ℤ)) (n + 1) : Set ℤ) := by
    rw [signedTernaryEvalSet_one]
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_Icc]
    constructor
    · rintro ⟨k, hkl, hku, rfl⟩
      exact ⟨k, ⟨by linarith, by linarith⟩, rfl⟩
    · rintro ⟨k, ⟨hkl, hku⟩, rfl⟩
      exact ⟨k, by linarith, by linarith, rfl⟩
  rw [himg]
  calc
    ((fun k : ℤ ↦ (k : R)) '' (Finset.Icc (-(n + 1 : ℤ)) (n + 1) : Set ℤ)).ncard
        ≤ ((Finset.Icc (-(n + 1 : ℤ)) (n + 1) : Finset ℤ) : Set ℤ).ncard :=
          Set.ncard_image_le (Finset.finite_toSet _)
    _ = (Finset.Icc (-(n + 1 : ℤ)) (n + 1)).card := Set.ncard_coe_finset _
    _ = 2 * n + 3 := by
          rw [Int.card_Icc]
          omega

/-- Cardinality bound at $a = -1$: $\lvert P_n(-1) \rvert \le 2n + 3$. -/
theorem ncard_signedTernaryEvalSet_neg_one_le {R : Type u} [CommRing R] (n : ℕ) :
    (signedTernaryEvalSet (-1 : R) n).ncard ≤ 2 * n + 3 := by
  rw [signedTernaryEvalSet_neg_one]
  exact ncard_signedTernaryEvalSet_one_le n

private lemma not_signedTernaryEvalSet_one_eq_univ_of_le_ten_log {p : ℕ} (hp : p.Prime)
    (hp1600 : 1600 ≤ p) {n : ℕ} (hn_le : (n : ℝ) ≤ 10 * Real.log p) :
    signedTernaryEvalSet (1 : ZMod p) n ≠ Set.univ := by
  intro hcov
  have : Fact p.Prime := ⟨hp⟩
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hsqrt_le : (1 : ℝ) + (1 / 2 : ℝ) * Real.log p ≤ Real.sqrt p := by
    have hexp := Real.add_one_le_exp ((1 / 2 : ℝ) * Real.log p)
    have hsq : Real.exp ((1 / 2 : ℝ) * Real.log p) = Real.sqrt p := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp_pos, mul_comm]
    linarith
  have h40 : (40 : ℝ) ≤ Real.sqrt p := by
    have hp_r : (40 : ℝ) ^ 2 ≤ p := by
      have : (1600 : ℝ) ≤ p := by exact_mod_cast hp1600
      linarith
    exact (Real.le_sqrt (by norm_num) hp_pos.le).mpr hp_r
  have hcard : (signedTernaryEvalSet (1 : ZMod p) n).ncard ≤ 2 * n + 3 :=
    ncard_signedTernaryEvalSet_one_le n
  have hcard_p : (p : ℝ) ≤ 2 * (n : ℝ) + 3 := by
    have hcov_card : (Set.univ : Set (ZMod p)).ncard ≤ 2 * n + 3 := hcov ▸ hcard
    rw [Set.ncard_univ, Nat.card_zmod] at hcov_card
    exact_mod_cast hcov_card
  have hsqrt_sq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp_pos.le
  nlinarith

/-- Obstruction at $a \in \{0, 1, -1\}$ ($\varepsilon = 0$ fails): for every prime $p \ge 1600$ and
$a \in \{0, 1, -1\} \subseteq \mathbb{F}_p$, there is no $n \in \mathbb{N}$ with $n \le 10 \log p$
such that $P_n(a) = \mathbb{F}_p$. -/
theorem not_exists_signedTernaryEvalSet_eq_univ_of_mem_zero_one_neg_one {p : ℕ} (hp : p.Prime)
    (hp1600 : 1600 ≤ p) {a : ZMod p} (ha : a = 0 ∨ a = 1 ∨ a = -1) :
    ¬ ∃ n : ℕ, (n : ℝ) ≤ 10 * Real.log p ∧ signedTernaryEvalSet a n = Set.univ := by
  rintro ⟨n, hn_le, hcov⟩
  rcases ha with rfl | rfl | rfl
  · exact (ncard_signedTernaryEvalSet_zero_zmod hp (by omega) n).2 hcov
  · exact not_signedTernaryEvalSet_one_eq_univ_of_le_ten_log hp hp1600 hn_le hcov
  · rw [signedTernaryEvalSet_neg_one] at hcov
    exact not_signedTernaryEvalSet_one_eq_univ_of_le_ten_log hp hp1600 hn_le hcov

/-- Logarithmic degree lower bound: if $P_n(a) = \mathbb{F}_p$ for a prime $p$, then
$n \ge \frac{\log p}{\log 3} - 1$. -/
theorem log_div_log_three_sub_one_le_of_eq_univ {p : ℕ} (hp : p.Prime) (a : ZMod p) (n : ℕ)
    (hcov : signedTernaryEvalSet a n = Set.univ) :
    Real.log p / Real.log 3 - 1 ≤ (n : ℝ) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hle_nat : p ≤ 3 ^ (n + 1) := by
    have huniv : (Set.univ : Set (ZMod p)).ncard = p := by rw [Set.ncard_univ, Nat.card_zmod]
    rw [← huniv, ← hcov]
    exact ncard_signedTernaryEvalSet_le a n
  have hle : (p : ℝ) ≤ (3 : ℝ) ^ (n + 1) := by exact_mod_cast hle_nat
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hlog : Real.log p ≤ ((n : ℝ) + 1) * Real.log 3 := by
    have h := Real.log_le_log hp_pos hle
    rwa [Real.log_pow, Nat.cast_add, Nat.cast_one] at h
  have hlog3_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have hdiv : Real.log p / Real.log 3 ≤ (n : ℝ) + 1 := (div_le_iff₀ hlog3_pos).mpr hlog
  linarith

/-- Sharpness of the logarithmic threshold ($c < 1 / \log 3$ fails): for any real $c < 1 / \log 3$
and any prime $p > \exp((1 / \log 3 - c)^{-1})$, no element $a \in \mathbb{F}_p$ satisfies
$P_n(a) = \mathbb{F}_p$ for any $n \le c \log p$. -/
theorem not_exists_signedTernaryEvalSet_eq_univ_of_lt_inv_log_three {c : ℝ}
    (hc : c < 1 / Real.log 3) {p : ℕ} (hp : p.Prime)
    (hp_large : Real.exp (1 / (1 / Real.log 3 - c)) < (p : ℝ)) (a : ZMod p) :
    ¬ ∃ n : ℕ, (n : ℝ) ≤ c * Real.log p ∧ signedTernaryEvalSet a n = Set.univ := by
  rintro ⟨n, hn_le, hcov⟩
  have hdelta_pos : 0 < 1 / Real.log 3 - c := sub_pos.mpr hc
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hlog_gt : 1 / (1 / Real.log 3 - c) < Real.log p := by
    have h := Real.log_lt_log (Real.exp_pos _) hp_large
    rwa [Real.log_exp] at h
  have hmul : 1 < (1 / Real.log 3 - c) * Real.log p := (div_lt_iff₀' hdelta_pos).mp hlog_gt
  have hlow : Real.log p / Real.log 3 - 1 ≤ (n : ℝ) :=
    log_div_log_three_sub_one_le_of_eq_univ hp a n hcov
  have heq : (1 / Real.log 3 - c) * Real.log p = Real.log p / Real.log 3 - c * Real.log p := by
    ring
  linarith

end PaperLib.Polynomial
