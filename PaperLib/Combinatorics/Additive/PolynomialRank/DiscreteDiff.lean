/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.PolynomialRank.Basic

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import PaperLib.Combinatorics.PolynomialRank.AffineEquidist

/-!
# Schwartz–Zippel, Discrete Differences, Multilinearized Differences, and Derivative Approximation

This module develops four elementary ingredients used in the inductive proof of the full-alphabet
polynomial equidistribution rank dichotomy (`ZMod.exists_equidistThreshold_univ`):

1. The Schwartz–Zippel zero-set bound for nonzero polynomials over finite fields (and in
   particular prime fields `ZMod p`).
2. Discrete difference operators `discreteDiff` and iterated differences `iterDiscreteDiff` over
   any commutative ring `R`, including degree drop and vanishing on cubes and sub-cubes of
   dimension exceeding `totalDegree`.
3. The multilinearized `e`-th difference polynomial `multiDiffPoly e P` over any commutative ring
   `R`, its diagonal specialization `e! · homogeneousComponent e P` when `P.totalDegree ≤ e`, and
   the resulting polynomial-rank transfer from `multiDiffPoly e P` to `P` over `ZMod p`.
4. The Kaufman–Lovett variance-and-Markov derivative approximation lemma over `ZMod p`: a
   polynomial with non-negligible Fourier bias over `𝔽_p^n` is approximated on all but an
   `η`-fraction of inputs by a function of `m = ⌈p^2 / (η ε^2)⌉ + 1` discrete derivatives.

## Main declarations

* `PaperLib.Combinatorics.PolynomialRank.card_eval_eq_zero_mul_card_le_totalDegree_mul`,
  `PaperLib.Combinatorics.PolynomialRank.card_eval_eq_zero_mul_le_totalDegree_mul`:
  Schwartz–Zippel zero-set bound over finite fields `F` and prime fields `ZMod p`.
* `PaperLib.Combinatorics.PolynomialRank.discreteDiff`,
  `PaperLib.Combinatorics.PolynomialRank.iterDiscreteDiff`,
  `PaperLib.Combinatorics.PolynomialRank.eval_discreteDiff`,
  `PaperLib.Combinatorics.PolynomialRank.totalDegree_discreteDiff_le`,
  `PaperLib.Combinatorics.PolynomialRank.eval_iterDiscreteDiff`,
  `PaperLib.Combinatorics.PolynomialRank.iterDiscreteDiff_eq_zero_of_totalDegree_lt`,
  `PaperLib.Combinatorics.PolynomialRank.subCubeDiff_eq_zero_of_totalDegree_lt`:
  discrete difference operators and degree-bounded cube vanishing.
* `PaperLib.Combinatorics.PolynomialRank.multiDiffPoly`,
  `PaperLib.Combinatorics.PolynomialRank.eval_multiDiffPoly`,
  `PaperLib.Combinatorics.PolynomialRank.totalDegree_multiDiffPoly_le`,
  `PaperLib.Combinatorics.PolynomialRank.aeval_diag_multiDiffPoly`,
  `PaperLib.Combinatorics.PolynomialRank.polyRank_le_of_multiDiffPoly`:
  multilinearized `e`-th difference polynomial and polynomial-rank transfer.
* `PaperLib.Combinatorics.PolynomialRank.norm_stdAddChar_sub_ge`,
  `PaperLib.Combinatorics.PolynomialRank.exists_deriv_approx_of_bias`:
  root-of-unity separation and Kaufman–Lovett derivative approximation from Fourier bias.

## References

* J. T. Schwartz, *Fast probabilistic algorithms for verification of polynomial identities*,
  J. Assoc. Comput. Mach. 27(4) (1980), 701–717, Corollary 1,
  DOI `10.1145/322217.322225`.
* T. Kaufman and S. Lovett, *Worst case to average case reductions for polynomials*,
  Proc. 49th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2008), 166–175,
  DOI `10.1109/FOCS.2008.17`.
* B. Green and T. Tao, *The distribution of polynomials over finite fields, with applications to
  the Gowers norms*, Contrib. Discrete Math. 4(2) (2009), 1–36,
  DOI `10.11575/cdm.v4i2.62086`.
-/

public section

open MvPolynomial Finset

namespace PaperLib.Combinatorics.PolynomialRank

section SchwartzZippel

private lemma degree_cons_eq {n : ℕ} (m : Fin n →₀ ℕ) (k : ℕ) :
    (m.cons k).degree = k + m.degree := by
  simp only [Finsupp.degree_eq_sum, Fin.sum_univ_succ, Finsupp.cons_zero, Finsupp.cons_succ]

private lemma card_roots_eval_le_natDegree {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {g : Polynomial F} (hg : g ≠ 0) :
    #{t : F | g.eval t = 0} ≤ g.natDegree := by
  have hsub : Finset.univ.filter (fun t : F ↦ g.eval t = 0) ⊆ g.roots.toFinset := by
    intro t ht
    rw [Finset.mem_filter] at ht
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hg, Polynomial.IsRoot.def]
    exact ht.2
  exact (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le g.roots).trans (Polynomial.card_roots' g))

/-- Schwartz–Zippel lemma over a finite field `F`: for every nonzero polynomial
`Q : MvPolynomial (Fin n) F`,
`#{x | eval x Q = 0} * Fintype.card F ≤ Q.totalDegree * Fintype.card F ^ n`. -/
theorem card_eval_eq_zero_mul_card_le_totalDegree_mul {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] :
    ∀ {n : ℕ} {Q : MvPolynomial (Fin n) F}, Q ≠ 0 →
      #{x : Fin n → F | eval x Q = 0} * Fintype.card F ≤
        Q.totalDegree * Fintype.card F ^ n
  | 0, Q, hQ => by
    have hconst : Q = C (Q.coeff 0) := by
      ext m
      have hm : m = 0 := by ext i; exact Fin.elim0 i
      subst hm
      simp
    have hc : Q.coeff 0 ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hconst
      exact hQ hconst
    have hempty : Finset.univ.filter (fun x : Fin 0 → F ↦ eval x Q = 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _
      rw [hconst, eval_C]
      exact hc
    rw [hempty, Finset.card_empty, zero_mul]
    exact Nat.zero_le _
  | n + 1, Q, hQ => by
    let f : Polynomial (MvPolynomial (Fin n) F) := finSuccEquiv F n Q
    have hf_ne : f ≠ 0 := by
      intro h0
      exact hQ ((finSuccEquiv F n).injective (by simpa [f] using h0))
    let k : ℕ := f.natDegree
    let L : MvPolynomial (Fin n) F := f.leadingCoeff
    have hL_ne : L ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
    have hdeg_sum : k + L.totalDegree ≤ Q.totalDegree := by
      have hL_le : L.totalDegree ≤ Q.totalDegree - k := by
        rw [totalDegree]
        refine Finset.sup_le fun m hm ↦ ?_
        have hcoeff : Q.coeff (m.cons k) ≠ 0 := by
          rw [← finSuccEquiv_coeff_coeff]
          exact mem_support_iff.mp hm
        have hmem : m.cons k ∈ Q.support := mem_support_iff.mpr hcoeff
        have hle : (m.cons k).degree ≤ Q.totalDegree := le_totalDegree hmem
        rw [degree_cons_eq] at hle
        change m.degree ≤ Q.totalDegree - k
        omega
      have hk_le : k ≤ Q.totalDegree := by
        obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr (support_nonempty.mpr hL_ne).ne_empty
        have hcoeff : Q.coeff (m.cons k) ≠ 0 := by
          rw [← finSuccEquiv_coeff_coeff]
          exact mem_support_iff.mp hm
        have hle : (m.cons k).degree ≤ Q.totalDegree :=
          le_totalDegree (mem_support_iff.mpr hcoeff)
        rw [degree_cons_eq] at hle
        omega
      omega
    have hfiber :
        #{x : Fin (n + 1) → F | eval x Q = 0} =
          ∑ y : Fin n → F, #{t : F | eval (Fin.cons t y) Q = 0} := by
      rw [Finset.card_filter]
      have hbij :
          (∑ x : Fin (n + 1) → F, if eval x Q = 0 then 1 else 0) =
          ∑ q : F × (Fin n → F), if eval (Fin.cons q.1 q.2) Q = 0 then 1 else 0 := by
        refine Fintype.sum_equiv
          (Fin.consEquiv (fun _ : Fin (n + 1) ↦ F)).symm _ _ fun x ↦ ?_
        simp
      rw [hbij, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.card_filter]
    have hterm (y : Fin n → F) :
        #{t : F | eval (Fin.cons t y) Q = 0} ≤
          (if eval y L = 0 then Fintype.card F else k) := by
      by_cases hy : eval y L = 0
      · simp only [hy, ↓reduceIte]
        exact (Finset.card_le_univ _).trans_eq Finset.card_univ
      · simp only [hy, ↓reduceIte]
        let g : Polynomial F := f.map (eval y)
        have hg_coeff : g.coeff k ≠ 0 := by
          rw [Polynomial.coeff_map]
          exact hy
        have hg_ne : g ≠ 0 := fun h0 ↦ hg_coeff (by rw [h0, Polynomial.coeff_zero])
        have hg_deg : g.natDegree ≤ k := Polynomial.natDegree_map_le
        have hset : Finset.univ.filter (fun t : F ↦ eval (Fin.cons t y) Q = 0) =
            Finset.univ.filter (fun t : F ↦ g.eval t = 0) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, f]
          rw [eval_eq_eval_mv_eval']
        rw [hset]
        exact (card_roots_eval_le_natDegree hg_ne).trans hg_deg
    have hcount_le :
        #{x : Fin (n + 1) → F | eval x Q = 0} ≤
          #{y : Fin n → F | eval y L = 0} * Fintype.card F + k * Fintype.card F ^ n := by
      calc #{x : Fin (n + 1) → F | eval x Q = 0}
          = ∑ y : Fin n → F, #{t : F | eval (Fin.cons t y) Q = 0} := hfiber
        _ ≤ ∑ y : Fin n → F, (if eval y L = 0 then Fintype.card F else k) :=
            Finset.sum_le_sum fun y _ ↦ hterm y
        _ ≤ ∑ y : Fin n → F, ((if eval y L = 0 then Fintype.card F else 0) + k) :=
            Finset.sum_le_sum fun y _ ↦ by split_ifs <;> omega
        _ = (∑ y : Fin n → F, if eval y L = 0 then Fintype.card F else 0) +
              ∑ _y : Fin n → F, k := Finset.sum_add_distrib
        _ = #{y : Fin n → F | eval y L = 0} * Fintype.card F + k * Fintype.card F ^ n := by
            congr 1
            · rw [Finset.card_filter, Finset.sum_mul]
              refine Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp
            · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
                Fintype.card_fin, smul_eq_mul, mul_comm]
    have hIH :
        #{y : Fin n → F | eval y L = 0} * Fintype.card F ≤
          L.totalDegree * Fintype.card F ^ n :=
      card_eval_eq_zero_mul_card_le_totalDegree_mul hL_ne
    have hle : #{x : Fin (n + 1) → F | eval x Q = 0} ≤ Q.totalDegree * Fintype.card F ^ n := by
      calc #{x : Fin (n + 1) → F | eval x Q = 0}
          ≤ #{y : Fin n → F | eval y L = 0} * Fintype.card F + k * Fintype.card F ^ n :=
            hcount_le
        _ ≤ L.totalDegree * Fintype.card F ^ n + k * Fintype.card F ^ n :=
            Nat.add_le_add_right hIH _
        _ = (k + L.totalDegree) * Fintype.card F ^ n := by ring
        _ ≤ Q.totalDegree * Fintype.card F ^ n := Nat.mul_le_mul_right _ hdeg_sum
    calc #{x : Fin (n + 1) → F | eval x Q = 0} * Fintype.card F
        ≤ Q.totalDegree * Fintype.card F ^ n * Fintype.card F :=
          Nat.mul_le_mul_right (Fintype.card F) hle
      _ = Q.totalDegree * Fintype.card F ^ (n + 1) := by rw [pow_succ, mul_assoc]

/-- Schwartz–Zippel lemma over a prime field `ZMod p`: for every nonzero polynomial
`Q : MvPolynomial (Fin n) (ZMod p)`, `#{x | eval x Q = 0} * p ≤ Q.totalDegree * p ^ n`. -/
theorem card_eval_eq_zero_mul_le_totalDegree_mul {p : ℕ} [Fact p.Prime] :
    ∀ {n : ℕ} {Q : MvPolynomial (Fin n) (ZMod p)}, Q ≠ 0 →
      #{x : Fin n → ZMod p | eval x Q = 0} * p ≤ Q.totalDegree * p ^ n := by
  intro n Q hQ
  have h := card_eval_eq_zero_mul_card_le_totalDegree_mul hQ
  rwa [ZMod.card] at h

end SchwartzZippel

section DiscreteDiff

/-- First discrete difference `(Δ_y P)(x) = P(x + y) - P(x)` of a multivariate polynomial. -/
@[expose]
noncomputable def discreteDiff {n : ℕ} {R : Type*} [CommRing R] (y : Fin n → R)
    (P : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  aeval (fun i ↦ X i + C (y i)) P - P

/-- Evaluation of `discreteDiff y P` at `x` equals `eval (x + y) P - eval x P`. -/
theorem eval_discreteDiff {n : ℕ} {R : Type*} [CommRing R] (y x : Fin n → R)
    (P : MvPolynomial (Fin n) R) :
    eval x (discreteDiff y P) = eval (x + y) P - eval x P := by
  simp only [discreteDiff, map_sub]
  congr 1
  rw [← aeval_eq_eval, comp_aeval_apply, aeval_eq_eval]
  have hf : (fun i : Fin n ↦ (aeval x) ((X i : MvPolynomial (Fin n) R) + C (y i))) = x + y :=
    funext fun i ↦ by simp
  rw [hf]

/-- `discreteDiff y` is additive in `P`. -/
theorem discreteDiff_add {n : ℕ} {R : Type*} [CommRing R] (y : Fin n → R)
    (P Q : MvPolynomial (Fin n) R) :
    discreteDiff y (P + Q) = discreteDiff y P + discreteDiff y Q := by
  simp only [discreteDiff, map_add]
  ring

/-- `discreteDiff y` commutes with scalar multiplication. -/
theorem discreteDiff_C_mul {n : ℕ} {R : Type*} [CommRing R] (y : Fin n → R) (c : R)
    (P : MvPolynomial (Fin n) R) :
    discreteDiff y (C c * P) = C c * discreteDiff y P := by
  simp only [discreteDiff, map_mul, aeval_C, algebraMap_eq]
  ring

/-- `discreteDiff y` annihilates constants. -/
@[simp]
theorem discreteDiff_C {n : ℕ} {R : Type*} [CommRing R] (y : Fin n → R) (c : R) :
    discreteDiff y (C c) = 0 := by
  simp [discreteDiff]

/-- `discreteDiff y` annihilates zero. -/
@[simp]
theorem discreteDiff_zero {n : ℕ} {R : Type*} [CommRing R] (y : Fin n → R) :
    discreteDiff y (0 : MvPolynomial (Fin n) R) = 0 := by
  simp [discreteDiff]

private lemma totalDegree_X_le' {σ R : Type*} [CommRing R] (s : σ) :
    (X s : MvPolynomial σ R).totalDegree ≤ 1 := by
  rw [X]
  exact (totalDegree_monomial_le _ _).trans (by simp)

private lemma totalDegree_discreteDiff_monomial_le {n : ℕ} {R : Type*} [CommRing R]
    (y : Fin n → R) (m : Fin n →₀ ℕ) (c : R) :
    (discreteDiff y (monomial m c)).totalDegree ≤ m.degree - 1 := by
  have h1 :
      discreteDiff y (monomial m c) =
        C c * (∏ i ∈ m.support, (X i + C (y i)) ^ m i - ∏ i ∈ m.support, (X i) ^ m i) := by
    simp only [discreteDiff, monomial_eq, map_mul, aeval_C, algebraMap_eq, Finsupp.prod, map_prod,
      map_pow, aeval_X]
    ring
  rw [h1]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  have hprod_le :
      ∀ (s : Finset (Fin n)),
        (∏ i ∈ s, (X i + C (y i)) ^ m i - ∏ i ∈ s, (X i) ^ m i).totalDegree ≤
          (∑ i ∈ s, m i) - 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
      have hdecomp :
          (X a + C (y a)) ^ m a * ∏ i ∈ s, (X i + C (y i)) ^ m i -
            X a ^ m a * ∏ i ∈ s, X i ^ m i =
          ((X a + C (y a)) ^ m a - X a ^ m a) * ∏ i ∈ s, (X i + C (y i)) ^ m i +
            X a ^ m a * (∏ i ∈ s, (X i + C (y i)) ^ m i - ∏ i ∈ s, X i ^ m i) := by ring
      rw [hdecomp]
      refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · have hpow_diff :
            ((X a + C (y a)) ^ m a - X a ^ m a).totalDegree ≤ m a - 1 := by
          cases hma : m a with
          | zero => simp
          | succ k =>
            rw [add_pow, Finset.sum_range_succ]
            have hlast : (X a : MvPolynomial (Fin n) R) ^ (k + 1) * C (y a) ^ (k + 1 - (k + 1)) *
                (((k + 1).choose (k + 1) : ℕ) : MvPolynomial (Fin n) R) = X a ^ (k + 1) := by
              simp
            rw [hlast, add_sub_cancel_right]
            refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun r hr ↦ ?_)
            have hrk : r < k + 1 := Finset.mem_range.mp hr
            refine (totalDegree_mul _ _).trans ?_
            have hch_deg :
                ((((k + 1).choose r : ℕ) : MvPolynomial (Fin n) R)).totalDegree = 0 := by
              rw [← map_natCast C, totalDegree_C]
            refine (add_le_add (totalDegree_mul _ _) hch_deg.le).trans ?_
            have hXdeg : ((X a : MvPolynomial (Fin n) R) ^ r).totalDegree ≤ r :=
              (totalDegree_pow _ _).trans
                ((Nat.mul_le_mul_left _ (totalDegree_X_le' a)).trans (by simp))
            have hCdeg :
                ((C (y a) : MvPolynomial (Fin n) R) ^ (k + 1 - r)).totalDegree = 0 := by
              rw [← map_pow, totalDegree_C]
            rw [hCdeg, add_zero, add_zero]
            omega
        have hprod_deg :
            (∏ i ∈ s, (X i + C (y i)) ^ m i).totalDegree ≤ ∑ i ∈ s, m i := by
          refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          refine (totalDegree_pow _ _).trans ?_
          have hlin : (X i + C (y i)).totalDegree ≤ 1 :=
            (totalDegree_add _ _).trans (max_le (totalDegree_X_le' i) (by simp))
          exact (Nat.mul_le_mul_left _ hlin).trans (by simp)
        by_cases hma0 : m a = 0
        · simp [hma0]
        · refine (totalDegree_mul _ _).trans ?_
          have hadd := add_le_add hpow_diff hprod_deg
          omega
      · by_cases hs0 : ∑ i ∈ s, m i = 0
        · have hall0 : ∀ i ∈ s, m i = 0 := fun i hi ↦
            Nat.eq_zero_of_le_zero
              ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi).trans_eq hs0)
          have h0 : ∏ i ∈ s, (X i + C (y i)) ^ m i - ∏ i ∈ s, X i ^ m i = 0 := by
            have h1 : ∏ i ∈ s, (X i + C (y i)) ^ m i = 1 :=
              Finset.prod_eq_one fun i hi ↦ by rw [hall0 i hi, pow_zero]
            have h2 : ∏ i ∈ s, (X i : MvPolynomial (Fin n) R) ^ m i = 1 :=
              Finset.prod_eq_one fun i hi ↦ by rw [hall0 i hi, pow_zero]
            rw [h1, h2, sub_self]
          rw [h0, mul_zero, totalDegree_zero]
          exact Nat.zero_le _
        · refine (totalDegree_mul _ _).trans ?_
          have hXdeg : ((X a : MvPolynomial (Fin n) R) ^ m a).totalDegree ≤ m a :=
            (totalDegree_pow _ _).trans
              ((Nat.mul_le_mul_left _ (totalDegree_X_le' a)).trans (by simp))
          have hadd := add_le_add hXdeg ih
          omega
  exact hprod_le m.support

/-- Taking a discrete difference drops `totalDegree` by at least `1`. -/
theorem totalDegree_discreteDiff_le {n : ℕ} {R : Type*} [CommRing R] (y : Fin n → R)
    (P : MvPolynomial (Fin n) R) :
    (discreteDiff y P).totalDegree ≤ P.totalDegree - 1 := by
  have hP : P = ∑ m ∈ P.support, monomial m (P.coeff m) := P.as_sum
  conv_lhs => rw [hP]
  have hsum : discreteDiff y (∑ m ∈ P.support, monomial m (P.coeff m)) =
      ∑ m ∈ P.support, discreteDiff y (monomial m (P.coeff m)) := by
    simp only [discreteDiff, map_sum, Finset.sum_sub_distrib]
  rw [hsum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm ↦ ?_)
  exact (totalDegree_discreteDiff_monomial_le y m (P.coeff m)).trans
    (Nat.sub_le_sub_right (le_totalDegree hm) 1)

/-- Iterated discrete difference along a tuple of `k` shifts `h : Fin k → Fin n → R`. -/
@[expose]
noncomputable def iterDiscreteDiff {n : ℕ} {R : Type*} [CommRing R] :
    ∀ {k : ℕ}, (Fin k → Fin n → R) → MvPolynomial (Fin n) R → MvPolynomial (Fin n) R
  | 0, _, P => P
  | _ + 1, h, P => discreteDiff (h 0) (iterDiscreteDiff (Fin.tail h) P)

/-- `k`-fold iterated discrete difference drops `totalDegree` by at least `k`. -/
theorem totalDegree_iterDiscreteDiff_le {n : ℕ} {R : Type*} [CommRing R] :
    ∀ {k : ℕ} (h : Fin k → Fin n → R) (P : MvPolynomial (Fin n) R),
      (iterDiscreteDiff h P).totalDegree ≤ P.totalDegree - k
  | 0, _, P => by simp [iterDiscreteDiff]
  | k + 1, h, P => by
    simp only [iterDiscreteDiff]
    have h1 := totalDegree_discreteDiff_le (h 0) (iterDiscreteDiff (Fin.tail h) P)
    have h2 := totalDegree_iterDiscreteDiff_le (Fin.tail h) P
    omega

/-- If `P.totalDegree < k`, then every `k`-fold iterated discrete difference vanishes
identically. -/
theorem iterDiscreteDiff_eq_zero_of_totalDegree_lt {n : ℕ} {R : Type*} [CommRing R] :
    ∀ {k : ℕ} (h : Fin k → Fin n → R) {P : MvPolynomial (Fin n) R},
      P.totalDegree < k → iterDiscreteDiff h P = 0
  | 0, _, _, hlt => by omega
  | k + 1, h, P, hlt => by
    simp only [iterDiscreteDiff]
    have hdeg : (iterDiscreteDiff (Fin.tail h) P).totalDegree = 0 := by
      have hle := totalDegree_iterDiscreteDiff_le (Fin.tail h) P
      omega
    rw [totalDegree_eq_zero_iff_eq_C.mp hdeg, discreteDiff_C]

/-- Explicit alternating-sum evaluation of `iterDiscreteDiff`. -/
theorem eval_iterDiscreteDiff {n : ℕ} {R : Type*} [CommRing R] :
    ∀ {k : ℕ} (h : Fin k → Fin n → R) (x : Fin n → R) (P : MvPolynomial (Fin n) R),
      eval x (iterDiscreteDiff h P) =
        ∑ I : Finset (Fin k), (-1 : R) ^ (k - #I) * eval (x + ∑ j ∈ I, h j) P
  | 0, h, x, P => by
    simp [iterDiscreteDiff, Finset.eq_empty_of_isEmpty (default : Finset (Fin 0))]
  | k + 1, h, x, P => by
    simp only [iterDiscreteDiff, eval_discreteDiff]
    rw [eval_iterDiscreteDiff (Fin.tail h) (x + h 0) P, eval_iterDiscreteDiff (Fin.tail h) x P]
    let e : Finset (Fin (k + 1)) ≃ Bool × Finset (Fin k) :=
      { toFun := fun I ↦ (0 ∈ I, I.preimage Fin.succ (Fin.succ_injective k).injOn)
        invFun := fun p ↦
          if p.1 then insert 0 (p.2.image Fin.succ) else p.2.image Fin.succ
        left_inv := fun I ↦ by
          ext a
          refine Fin.cases ?_ (fun b ↦ ?_) a
          · by_cases h0 : (0 : Fin (k + 1)) ∈ I <;> simp [h0]
          · by_cases h0 : (0 : Fin (k + 1)) ∈ I <;> simp [h0]
        right_inv := fun ⟨b, J⟩ ↦ by
          cases b
          · ext
            · simp
            · simp
          · ext
            · simp
            · simp }
    symm
    rw [Fintype.sum_equiv e _ (fun p ↦ (-1 : R) ^ (k + 1 - #(e.symm p)) *
        eval (x + ∑ j ∈ e.symm p, h j) P) (fun I ↦ by simp)]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have htrue :
        (∑ J : Finset (Fin k), (-1 : R) ^ (k + 1 - #(e.symm (true, J))) *
          eval (x + ∑ j ∈ e.symm (true, J), h j) P) =
        ∑ J : Finset (Fin k), (-1 : R) ^ (k - #J) *
          eval (x + h 0 + ∑ j ∈ J, Fin.tail h j) P := by
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      have h0not : (0 : Fin (k + 1)) ∉ J.image Fin.succ := by simp
      have hcard : #(e.symm (true, J)) = #J + 1 := by
        simp [e, Finset.card_insert_of_notMem h0not,
          Finset.card_image_of_injective _ (Fin.succ_injective k)]
      have hsum : ∑ j ∈ e.symm (true, J), h j = h 0 + ∑ j ∈ J, Fin.tail h j := by
        simp [e, Finset.sum_insert h0not, Fin.tail]
      rw [hcard, hsum, Nat.add_sub_add_right, add_assoc]
    have hfalse :
        (∑ J : Finset (Fin k), (-1 : R) ^ (k + 1 - #(e.symm (false, J))) *
          eval (x + ∑ j ∈ e.symm (false, J), h j) P) =
        - ∑ J : Finset (Fin k), (-1 : R) ^ (k - #J) *
          eval (x + ∑ j ∈ J, Fin.tail h j) P := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      have hcard : #(e.symm (false, J)) = #J := by
        simp [e, Finset.card_image_of_injective _ (Fin.succ_injective k)]
      have hcard_le : #J ≤ k := (Finset.card_le_univ J).trans_eq (Fintype.card_fin k)
      have hsum : ∑ j ∈ e.symm (false, J), h j = ∑ j ∈ J, Fin.tail h j := by
        simp [e, Fin.tail]
      rw [hcard, hsum, show k + 1 - #J = (k - #J) + 1 by omega, pow_succ]
      ring
    rw [htrue, hfalse, sub_eq_add_neg]

/-- Sub-cube Möbius difference of a polynomial of degree `< #J` vanishes identically. -/
theorem subCubeDiff_eq_zero_of_totalDegree_lt {K n : ℕ} {R : Type*} [CommRing R]
    (h : Fin K → Fin n → R) (x : Fin n → R) {P : MvPolynomial (Fin n) R}
    {J : Finset (Fin K)} (hdeg : P.totalDegree < #J) :
    ∑ I ∈ J.powerset, (-1 : R) ^ (#J - #I) * eval (x + ∑ j ∈ I, h j) P = 0 := by
  let emb : Fin #J ↪ Fin K :=
    (J.orderIsoOfFin rfl).toEquiv.toEmbedding.trans (Function.Embedding.subtype _)
  let h' : Fin #J → Fin n → R := fun t ↦ h (emb t)
  have hzero : eval x (iterDiscreteDiff h' P) = 0 := by
    rw [iterDiscreteDiff_eq_zero_of_totalDegree_lt h' hdeg, map_zero]
  rw [eval_iterDiscreteDiff] at hzero
  rw [← hzero]
  refine Finset.sum_bij (fun I _ ↦ I.preimage emb emb.injective.injOn)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun I₁ hI₁ I₂ hI₂ heq ↦ ?_)
    (fun A _ ↦ ⟨A.map emb, Finset.mem_powerset.mpr fun a ha ↦ by
      rcases Finset.mem_map.mp ha with ⟨t, _, rfl⟩
      exact (J.orderIsoOfFin rfl t).2, by
      ext t; simp⟩)
    (fun I hI ↦ ?_)
  · have hI₁J : I₁ ⊆ J := Finset.mem_powerset.mp hI₁
    have hI₂J : I₂ ⊆ J := Finset.mem_powerset.mp hI₂
    ext a
    by_cases haJ : a ∈ J
    · let t : Fin #J := (J.orderIsoOfFin rfl).symm ⟨a, haJ⟩
      have het : emb t = a := by simp [emb, t]
      have hmem := Finset.ext_iff.mp heq t
      simpa [het] using hmem
    · exact iff_of_false (fun h ↦ haJ (hI₁J h)) (fun h ↦ haJ (hI₂J h))
  · have hIJ : I ⊆ J := Finset.mem_powerset.mp hI
    have hmap : (I.preimage emb emb.injective.injOn).map emb = I := by
      ext a
      simp only [Finset.mem_map, Finset.mem_preimage]
      constructor
      · rintro ⟨t, ht, rfl⟩; exact ht
      · intro ha
        let t : Fin #J := (J.orderIsoOfFin rfl).symm ⟨a, hIJ ha⟩
        exact ⟨t, by simpa [emb, t] using ha, by simp [emb, t]⟩
    have hcard : #(I.preimage emb emb.injective.injOn) = #I := by
      rw [← Finset.card_map emb, hmap]
    have hsum : ∑ t ∈ I.preimage emb emb.injective.injOn, h' t = ∑ j ∈ I, h j := by
      conv_rhs => rw [← hmap]
      rw [Finset.sum_map]
    rw [hcard, hsum]

end DiscreteDiff

section MultiDiffPoly

/-- Multilinearized `e`-th difference polynomial
`multiDiffPoly e P(z_1, ..., z_e) = ∑_{I ⊆ [e]} (-1)^(e - |I|) P(∑_{k ∈ I} z_k)`. -/
@[expose]
noncomputable def multiDiffPoly (e : ℕ) {n : ℕ} {R : Type*} [CommRing R]
    (P : MvPolynomial (Fin n) R) : MvPolynomial (Fin e × Fin n) R :=
  ∑ I : Finset (Fin e), C ((-1 : R) ^ (e - #I)) *
    aeval (fun i : Fin n ↦ ∑ k ∈ I, X (k, i)) P

/-- Evaluation formula for `multiDiffPoly e P`. -/
theorem eval_multiDiffPoly (e : ℕ) {n : ℕ} {R : Type*} [CommRing R]
    (P : MvPolynomial (Fin n) R) (z : Fin e × Fin n → R) :
    eval z (multiDiffPoly e P) =
      ∑ I : Finset (Fin e), (-1 : R) ^ (e - #I) *
        eval (fun i : Fin n ↦ ∑ k ∈ I, z (k, i)) P := by
  simp only [multiDiffPoly, map_sum, map_mul, eval_C]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  congr 1
  rw [← aeval_eq_eval, comp_aeval_apply, aeval_eq_eval]
  have hf : (fun i : Fin n ↦
      (aeval z) (∑ k ∈ I, (X (k, i) : MvPolynomial (Fin e × Fin n) R))) =
      fun i : Fin n ↦ ∑ k ∈ I, z (k, i) :=
    funext fun i ↦ by simp
  rw [hf]

/-- `multiDiffPoly e P` has total degree at most `P.totalDegree`. -/
theorem totalDegree_multiDiffPoly_le (e : ℕ) {n : ℕ} {R : Type*} [CommRing R]
    (P : MvPolynomial (Fin n) R) :
    (multiDiffPoly e P).totalDegree ≤ P.totalDegree := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun I _ ↦ ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  have hlin (i : Fin n) :
      (∑ k ∈ I, (X (k, i) : MvPolynomial (Fin e × Fin n) R)).totalDegree ≤ 1 :=
    (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ ↦ totalDegree_X_le' _)
  have hP : P = ∑ m ∈ P.support, monomial m (P.coeff m) := P.as_sum
  conv_lhs => rw [hP]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm ↦ ?_)
  rw [monomial_eq, map_mul, aeval_C, algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finsupp.prod, map_prod]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ m.support, (aeval (fun i ↦ ∑ k ∈ I, X (k, i)) (X i ^ m i)).totalDegree
      ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum fun i _ ↦ by
        rw [map_pow, aeval_X]
        exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (hlin i)).trans (by simp))
    _ = m.degree := rfl
    _ ≤ P.totalDegree := le_totalDegree hm

private lemma sum_neg_one_pow_sub_card_mul_pow {R : Type*} [CommRing R] (e m : ℕ)
    (hm : m ≤ e) :
    (∑ I : Finset (Fin e), (-1 : R) ^ (e - #I) * (#I : R) ^ m) =
      if m = e then (e.factorial : R) else 0 := by
  classical
  have hpow (I : Finset (Fin e)) :
      (#I : R) ^ m =
        ∑ f : Fin m → Fin e, if Set.range f ⊆ (I : Set (Fin e)) then (1 : R) else 0 := by
    have hcard : #{f : Fin m → Fin e | ∀ j, f j ∈ I} = (#I) ^ m := by
      have heq : Finset.univ.filter (fun f : Fin m → Fin e ↦ ∀ j, f j ∈ I) =
          Fintype.piFinset (fun _ : Fin m ↦ I) := by
        ext f; simp
      rw [heq, Fintype.card_piFinset_const]
    have hcast : ((#I : R) ^ m) = (#{f : Fin m → Fin e | ∀ j, f j ∈ I} : R) := by
      rw [hcard, Nat.cast_pow]
    rw [hcast, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hiff : (∀ j, f j ∈ I) ↔ Set.range f ⊆ (I : Set (Fin e)) := by
      simp [Set.range_subset_iff]
    by_cases h : ∀ j, f j ∈ I
    · simp [h, hiff.mp h]
    · simp [h, mt hiff.mpr h]
  simp_rw [hpow, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner (f : Fin m → Fin e) :
      (∑ I : Finset (Fin e), (-1 : R) ^ (e - #I) *
        if Set.range f ⊆ (I : Set (Fin e)) then (1 : R) else 0) =
      if Function.Surjective f then (1 : R) else 0 := by
    let S : Finset (Fin e) := Finset.univ.image f
    have hiff (I : Finset (Fin e)) : Set.range f ⊆ (I : Set (Fin e)) ↔ S ⊆ I := by
      simp [S, Set.range_subset_iff, Finset.subset_iff]
    have hsum_eq :
        (∑ I : Finset (Fin e), (-1 : R) ^ (e - #I) *
          if Set.range f ⊆ (I : Set (Fin e)) then (1 : R) else 0) =
        ∑ T ∈ (Finset.univ \ S).powerset, (-1 : R) ^ (#(Finset.univ \ S) - #T) := by
      have hfilt :
          (∑ I : Finset (Fin e), (-1 : R) ^ (e - #I) *
            if Set.range f ⊆ (I : Set (Fin e)) then (1 : R) else 0) =
          ∑ I ∈ Finset.univ.filter
              (fun I : Finset (Fin e) ↦ Set.range f ⊆ (I : Set (Fin e))),
            (-1 : R) ^ (e - #I) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        by_cases h : Set.range f ⊆ (I : Set (Fin e)) <;> simp [h]
      rw [hfilt]
      refine Finset.sum_bij (fun I _ ↦ I \ S)
        (fun I _ ↦ Finset.mem_powerset.mpr
          (Finset.sdiff_subset_sdiff (Finset.subset_univ I) (Finset.Subset.refl S)))
        (fun I₁ hI₁ I₂ hI₂ heq ↦ ?_)
        (fun T hT ↦ ⟨S ∪ T, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (hiff _).mpr Finset.subset_union_left⟩, by
          have hdisj : Disjoint S T := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hT)
          exact Finset.union_sdiff_cancel_left hdisj⟩)
        (fun I hI ↦ ?_)
      · have hS₁ : S ⊆ I₁ := (hiff I₁).mp (Finset.mem_filter.mp hI₁).2
        have hS₂ : S ⊆ I₂ := (hiff I₂).mp (Finset.mem_filter.mp hI₂).2
        rw [← Finset.union_sdiff_of_subset hS₁, ← Finset.union_sdiff_of_subset hS₂, heq]
      · have hSI : S ⊆ I := (hiff I).mp (Finset.mem_filter.mp hI).2
        have h1 : #(Finset.univ \ S) = e - #S := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ S),
            Finset.card_univ, Fintype.card_fin]
        have h2 : #(I \ S) = #I - #S := Finset.card_sdiff_of_subset hSI
        have h3 : #S ≤ #I := Finset.card_le_card hSI
        have h4 : #I ≤ e := (Finset.card_le_univ I).trans_eq (Fintype.card_fin e)
        rw [h1, h2, show e - #S - (#I - #S) = e - #I by omega]
    rw [hsum_eq]
    have hprod :
        ∑ T ∈ (Finset.univ \ S).powerset, (-1 : R) ^ (#(Finset.univ \ S) - #T) =
          ∏ _x ∈ (Finset.univ \ S), ((1 : R) + (-1 : R)) := by
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      have hsub : T ⊆ Finset.univ \ S := Finset.mem_powerset.mp hT
      simp [Finset.card_sdiff_of_subset hsub]
    rw [hprod]
    by_cases hsurj : Function.Surjective f
    · have hSuniv : S = Finset.univ := by
        ext x
        simp only [S, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        exact hsurj x
      simp [hsurj, hSuniv]
    · simp only [hsurj, ↓reduceIte]
      have hne : (Finset.univ \ S).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        apply hsurj
        intro x
        have hx : x ∈ S := by
          by_contra hxS
          have hmem : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxS⟩
          rw [hemp] at hmem
          exact Finset.notMem_empty x hmem
        rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        exact ⟨j, rfl⟩
      obtain ⟨x, hx⟩ := hne
      exact Finset.prod_eq_zero hx (by ring)
  simp_rw [hinner]
  by_cases hme : m = e
  · subst hme
    simp only [↓reduceIte]
    have hcard : #{f : Fin m → Fin m | Function.Surjective f} = m.factorial := by
      have hbij : #{f : Fin m → Fin m | Function.Surjective f} =
          Fintype.card (Equiv.Perm (Fin m)) := by
        refine Finset.card_bij (fun f hf ↦ Equiv.ofBijective f
            ⟨(Finite.injective_iff_surjective (f := f)).mpr (Finset.mem_filter.mp hf).2,
              (Finset.mem_filter.mp hf).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun f₁ _ f₂ _ heq ↦ by
            funext x; exact congrArg (fun σ : Equiv.Perm (Fin m) ↦ σ x) heq)
          (fun σ _ ↦ ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.surjective⟩, by
            ext x; rfl⟩)
      rw [hbij, Fintype.card_perm, Fintype.card_fin]
    have hcast : (∑ f : Fin m → Fin m, if Function.Surjective f then (1 : R) else 0) =
        (#{f : Fin m → Fin m | Function.Surjective f} : R) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun f _ ↦ by split_ifs <;> simp
    rw [hcast, hcard]
  · simp only [hme, ↓reduceIte]
    refine Finset.sum_eq_zero fun f _ ↦ ?_
    have hnot : ¬ Function.Surjective f := fun hsurj ↦ by
      have hle := Fintype.card_le_of_surjective f hsurj
      simp only [Fintype.card_fin] at hle
      omega
    simp [hnot]

/-- Diagonal specialization `X (k, i) ↦ X i` maps `multiDiffPoly e P` to
`C (e! : R) * P.homogeneousComponent e` whenever `P.totalDegree ≤ e`. -/
theorem aeval_diag_multiDiffPoly {e n : ℕ} {R : Type*} [CommRing R]
    {P : MvPolynomial (Fin n) R} (hP : P.totalDegree ≤ e) :
    aeval (fun q : Fin e × Fin n ↦ (X q.2 : MvPolynomial (Fin n) R)) (multiDiffPoly e P) =
      C (e.factorial : R) * P.homogeneousComponent e := by
  have hmono (m : Fin n →₀ ℕ) (c : R) (hm : m.degree ≤ e) :
      aeval (fun q : Fin e × Fin n ↦ (X q.2 : MvPolynomial (Fin n) R))
        (multiDiffPoly e (monomial m c)) =
      C (if m.degree = e then (e.factorial : R) else 0) * monomial m c := by
    simp only [multiDiffPoly, map_sum, map_mul, aeval_C, algebraMap_eq]
    have hterm (I : Finset (Fin e)) :
        aeval (fun q : Fin e × Fin n ↦ (X q.2 : MvPolynomial (Fin n) R))
          (aeval (fun i : Fin n ↦ ∑ k ∈ I, (X (k, i) : MvPolynomial (Fin e × Fin n) R))
            (monomial m c)) =
        C ((#I : R) ^ m.degree) * monomial m c := by
      rw [comp_aeval_apply, monomial_eq, map_mul, aeval_C, algebraMap_eq, Finsupp.prod, map_prod]
      have hcomp (i : Fin n) :
          aeval (fun q : Fin e × Fin n ↦ (X q.2 : MvPolynomial (Fin n) R))
            (∑ k ∈ I, (X (k, i) : MvPolynomial (Fin e × Fin n) R)) = C (#I : R) * X i := by
        rw [map_sum]
        have h1 :
            ∑ k ∈ I, aeval (fun q : Fin e × Fin n ↦ (X q.2 : MvPolynomial (Fin n) R))
              (X (k, i) : MvPolynomial (Fin e × Fin n) R) =
            ∑ _k ∈ I, (X i : MvPolynomial (Fin n) R) :=
          Finset.sum_congr rfl fun k _ ↦ by simp
        rw [h1, Finset.sum_const, nsmul_eq_mul, map_natCast]
      have hprod :
          (∏ i ∈ m.support,
            aeval (fun i ↦ aeval (fun q : Fin e × Fin n ↦ (X q.2 : MvPolynomial (Fin n) R))
              (∑ k ∈ I, (X (k, i) : MvPolynomial (Fin e × Fin n) R)))
              ((X i : MvPolynomial (Fin n) R) ^ m i)) =
          C ((#I : R) ^ m.degree) * ∏ i ∈ m.support, (X i : MvPolynomial (Fin n) R) ^ m i := by
        have h1 : ∀ i ∈ m.support,
            aeval (fun i ↦ aeval (fun q : Fin e × Fin n ↦ (X q.2 : MvPolynomial (Fin n) R))
              (∑ k ∈ I, (X (k, i) : MvPolynomial (Fin e × Fin n) R)))
              ((X i : MvPolynomial (Fin n) R) ^ m i) =
            C ((#I : R) ^ m i) * (X i : MvPolynomial (Fin n) R) ^ m i := fun i _ ↦ by
          rw [map_pow, aeval_X, hcomp, mul_pow, ← map_pow]
        have hpow_prod : ∀ s : Finset (Fin n),
            (∏ i ∈ s, (#I : R) ^ m i) = (#I : R) ^ (∑ i ∈ s, m i) := fun s ↦ by
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add, ih]
        rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, ← map_prod, hpow_prod m.support]
        rfl
      rw [hprod]
      ring
    simp_rw [hterm, ← mul_assoc, ← Finset.sum_mul, ← map_mul, ← map_sum]
    rw [sum_neg_one_pow_sub_card_mul_pow e m.degree hm]
  have hPsum : P = ∑ m ∈ P.support, monomial m (P.coeff m) := P.as_sum
  have hlin :
      multiDiffPoly e P = ∑ m ∈ P.support, multiDiffPoly e (monomial m (P.coeff m)) := by
    conv_lhs => rw [hPsum]
    simp only [multiDiffPoly, map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hlin, map_sum]
  have h1 :
      ∑ m ∈ P.support, aeval (fun q : Fin e × Fin n ↦ (X q.2 : MvPolynomial (Fin n) R))
        (multiDiffPoly e (monomial m (P.coeff m))) =
      ∑ m ∈ P.support,
        C (if m.degree = e then (e.factorial : R) else 0) * monomial m (P.coeff m) :=
    Finset.sum_congr rfl fun m hm ↦ hmono m (P.coeff m) ((le_totalDegree hm).trans hP)
  rw [h1]
  ext d
  rw [coeff_C_mul, coeff_homogeneousComponent]
  simp only [coeff_sum, coeff_C_mul, coeff_monomial]
  by_cases hd : d ∈ P.support
  · rw [Finset.sum_eq_single d]
    · by_cases hde : d.degree = e <;> simp [hde]
    · intro m _ hmd; simp [hmd]
    · intro h; exact absurd hd h
  · have hcoeff0 : P.coeff d = 0 := notMem_support_iff.mp hd
    rw [Finset.sum_eq_zero]
    · by_cases hde : d.degree = e <;> simp [hde, hcoeff0]
    · intro m hm
      have hmd : m ≠ d := fun h ↦ hd (h ▸ hm)
      simp [hmd]

private lemma totalDegree_aeval_X_le {σ τ : Type*} {R : Type*} [CommRing R]
    (f : σ → τ) (P : MvPolynomial σ R) :
    (aeval (fun s ↦ (X (f s) : MvPolynomial τ R)) P).totalDegree ≤ P.totalDegree := by
  have hsum : P = ∑ m ∈ P.support, monomial m (P.coeff m) := P.as_sum
  conv_lhs => rw [hsum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm ↦ ?_)
  rw [monomial_eq, map_mul, aeval_C, algebraMap_eq, Finsupp.prod, map_prod]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ m.support,
          (aeval (fun s ↦ (X (f s) : MvPolynomial τ R)) (X i ^ m i)).totalDegree
      ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum fun i _ ↦ by
        rw [map_pow, aeval_X]
        exact (totalDegree_pow _ _).trans
          ((Nat.mul_le_mul_left _ (totalDegree_X_le' _)).trans (by simp))
    _ = m.degree := rfl
    _ ≤ P.totalDegree := le_totalDegree hm

private lemma hasPolyProductRank_aeval_var {σ τ : Type*} {R : Type*} [CommRing R]
    (f : σ → τ) {d : ℕ} {P : MvPolynomial σ R} (hP : HasPolyProductRank d P) :
    HasPolyProductRank d (aeval (fun s ↦ (X (f s) : MvPolynomial τ R)) P) := by
  rcases hP with ⟨m, g, hg, rfl⟩
  refine ⟨m, fun i ↦ aeval (fun s ↦ X (f s)) (g i),
    fun i ↦ (totalDegree_aeval_X_le f (g i)).trans (hg i), ?_⟩
  rw [map_prod]

private lemma hasPolyRankLe_aeval_var_of_totalDegree_le {σ τ : Type*} {R : Type*} [CommRing R]
    (f : σ → τ) {d k : ℕ} {P : MvPolynomial σ R} (hP : HasPolyRankLe d k P)
    (hdeg : P.totalDegree ≤ (aeval (fun s ↦ (X (f s) : MvPolynomial τ R)) P).totalDegree) :
    HasPolyRankLe d k (aeval (fun s ↦ (X (f s) : MvPolynomial τ R)) P) := by
  by_cases hd : d = 0
  · subst hd
    rw [hasPolyRankLe_zero_eq] at hP ⊢
    rcases hP with ⟨c, m, rfl⟩
    refine ⟨c, fun i ↦ (m i).mapDomain f, ?_⟩
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [aeval_monomial, algebraMap_eq, monomial_eq]
    congr 1
    exact (Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)).symm
  · rw [hasPolyRankLe_of_ne_zero hd] at hP ⊢
    rcases hP with ⟨Q, hQ, rfl⟩
    refine ⟨fun i ↦ aeval (fun s ↦ X (f s)) (Q i), fun i ↦ ?_, by rw [map_sum]⟩
    exact ⟨hasPolyProductRank_aeval_var f (hQ i).1,
      (totalDegree_aeval_X_le f (Q i)).trans ((hQ i).2.trans hdeg)⟩

private lemma factorial_cast_ne_zero {p : ℕ} [Fact p.Prime] :
    ∀ {e : ℕ}, e < p → (e.factorial : ZMod p) ≠ 0
  | 0, _ => by simp
  | e + 1, hep => by
    rw [Nat.factorial_succ, Nat.cast_mul]
    refine mul_ne_zero ?_ (factorial_cast_ne_zero (by omega))
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)

private lemma hasPolyRankLe_C_mul_inv {σ : Type*} {p d k : ℕ} [Fact p.Prime]
    {a : ZMod p} (ha : a ≠ 0) {P : MvPolynomial σ (ZMod p)}
    (hP : HasPolyRankLe d k (C a * P)) : HasPolyRankLe d k P := by
  have hinv : C a⁻¹ * (C a * P) = P := by
    rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ ha, C_1, one_mul]
  by_cases hd : d = 0
  · subst hd
    rw [hasPolyRankLe_zero_eq] at hP ⊢
    rcases hP with ⟨c, m, hsum⟩
    refine ⟨fun i ↦ a⁻¹ * c i, m, ?_⟩
    rw [← hinv, hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [C_mul_monomial]
  · rw [hasPolyRankLe_of_ne_zero hd] at hP ⊢
    rcases hP with ⟨Q, hQ, hsum⟩
    have hdeg_eq : (C a * P).totalDegree ≤ P.totalDegree :=
      (totalDegree_mul _ _).trans (by simp)
    refine ⟨fun i ↦ C a⁻¹ * Q i, fun i ↦ ?_, ?_⟩
    · refine ⟨(hasPolyProductRank_C d a⁻¹).mul (hQ i).1, ?_⟩
      exact ((totalDegree_mul _ _).trans (by simp)).trans ((hQ i).2.trans hdeg_eq)
    · rw [← hinv, hsum, Finset.mul_sum]

/-- Rank transfer from `multiDiffPoly e P` to `P`: for `1 ≤ e < p` prime and
`P.totalDegree ≤ e`, if `polyRank (e - 1) (multiDiffPoly e P) ≤ r`, then
`polyRank (e - 1) P ≤ r + 1`. -/
theorem polyRank_le_of_multiDiffPoly {p e n r : ℕ} [Fact p.Prime] (he1 : 1 ≤ e) (hep : e < p)
    {P : MvPolynomial (Fin n) (ZMod p)} (hP : P.totalDegree ≤ e)
    (hrk : polyRank (e - 1) (multiDiffPoly e P) ≤ r) :
    polyRank (e - 1) P ≤ r + 1 := by
  by_cases hlt : P.totalDegree < e
  · exact (polyRank_le_one_of_totalDegree_le (by omega)).trans (by omega)
  have hPeq_e : P.totalDegree = e := by omega
  have hfact_ne : (e.factorial : ZMod p) ≠ 0 := factorial_cast_ne_zero hep
  have hhom_deg : (C (e.factorial : ZMod p) * P.homogeneousComponent e).totalDegree = e := by
    have hle : (C (e.factorial : ZMod p) * P.homogeneousComponent e).totalDegree ≤ e := by
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add, totalDegree]
      refine Finset.sup_le fun m hm ↦ ?_
      have hne : (P.homogeneousComponent e).coeff m ≠ 0 := mem_support_iff.mp hm
      rw [coeff_homogeneousComponent] at hne
      split_ifs at hne with hme
      · exact hme.le
      · exact absurd rfl hne
    have hge : e ≤ (C (e.factorial : ZMod p) * P.homogeneousComponent e).totalDegree := by
      have hPne : P ≠ 0 := by intro h0; rw [h0, totalDegree_zero] at hPeq_e; omega
      have hsup : P.support.Nonempty := support_nonempty.mpr hPne
      obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup P.support hsup Finsupp.degree
      have hm_deg : m.degree = e := by
        rw [← hPeq_e, totalDegree]
        exact hmax.symm
      have hm_mem : m ∈ (C (e.factorial : ZMod p) * P.homogeneousComponent e).support := by
        rw [mem_support_iff, coeff_C_mul, coeff_homogeneousComponent]
        simp only [hm_deg, ↓reduceIte]
        exact mul_ne_zero hfact_ne (mem_support_iff.mp hm)
      have hle_m : m.degree ≤ (C (e.factorial : ZMod p) * P.homogeneousComponent e).totalDegree :=
        le_totalDegree hm_mem
      rwa [hm_deg] at hle_m
    omega
  have hdiag : HasPolyRankLe (e - 1) r (C (e.factorial : ZMod p) * P.homogeneousComponent e) := by
    rw [← aeval_diag_multiDiffPoly hP]
    refine hasPolyRankLe_aeval_var_of_totalDegree_le Prod.snd (polyRank_le_iff.mp hrk) ?_
    rw [aeval_diag_multiDiffPoly hP, hhom_deg]
    exact (totalDegree_multiDiffPoly_le e P).trans hP
  have hhom : HasPolyRankLe (e - 1) r (P.homogeneousComponent e) :=
    hasPolyRankLe_C_mul_inv hfact_ne hdiag
  have hrem_deg : (P - P.homogeneousComponent e).totalDegree ≤ e - 1 := by
    rw [totalDegree]
    refine Finset.sup_le fun m hm ↦ ?_
    have hcoeff : (P - P.homogeneousComponent e).coeff m ≠ 0 := mem_support_iff.mp hm
    rw [coeff_sub, coeff_homogeneousComponent] at hcoeff
    by_cases hme : m.degree = e
    · exfalso; apply hcoeff; simp [hme]
    · have hmemP : m ∈ P.support := by
        rw [mem_support_iff]
        intro h0; apply hcoeff; simp [hme, h0]
      have hle : m.degree ≤ e := (le_totalDegree hmemP).trans hP
      change m.degree ≤ e - 1
      omega
  have hrem : HasPolyRankLe (e - 1) 1 (P - P.homogeneousComponent e) :=
    hasPolyRankLe_one_of_totalDegree_le hrem_deg
  have hsum_eq :
      ∑ j : Fin 2, ![P.homogeneousComponent e, P - P.homogeneousComponent e] j = P := by
    simp [Fin.sum_univ_two]
  have hhom_le : (P.homogeneousComponent e).totalDegree ≤ e := by
    rw [totalDegree]
    refine Finset.sup_le fun m hm ↦ ?_
    have hne : (P.homogeneousComponent e).coeff m ≠ 0 := mem_support_iff.mp hm
    rw [coeff_homogeneousComponent] at hne
    split_ifs at hne with hme
    · exact hme.le
    · exact absurd rfl hne
  have htot := hasPolyRankLe_sum_of_degree_le
    (Q := ![P.homogeneousComponent e, P - P.homogeneousComponent e])
    (k := ![r, 1])
    (fun j ↦ by fin_cases j <;> simpa using ‹_›)
    (fun j ↦ by
      rw [hsum_eq, hPeq_e]
      fin_cases j
      · exact hhom_le
      · exact hrem_deg.trans (by omega))
  rw [hsum_eq, Fin.sum_univ_two] at htot
  exact polyRank_le_iff.mpr htot

end MultiDiffPoly

section KaufmanLovettDerivApprox

private lemma norm_stdAddChar_eq_one {p : ℕ} [NeZero p] (x : ZMod p) :
    ‖(ZMod.stdAddChar (N := p) x : ℂ)‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

/-- Lower bound `2 / p ≤ ‖e(a) - e(b)‖` for distinct `a ≠ b` in `ZMod p` (`p` prime),
derived purely algebraically via the parallelogram identity from
`ZMod.norm_stdAddChar_add_stdAddChar_le`. -/
theorem norm_stdAddChar_sub_ge {p : ℕ} [Fact p.Prime] {a b : ZMod p} (hab : a ≠ b) :
    2 / (p : ℝ) ≤ ‖(ZMod.stdAddChar (N := p) a : ℂ) - ZMod.stdAddChar (N := p) b‖ := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp_pos : (0 : ℝ) < p := by linarith
  have hadd := ZMod.norm_stdAddChar_add_stdAddChar_le hab
  have hpara :
      ‖(ZMod.stdAddChar (N := p) a : ℂ) + ZMod.stdAddChar (N := p) b‖ ^ 2 +
      ‖(ZMod.stdAddChar (N := p) a : ℂ) - ZMod.stdAddChar (N := p) b‖ ^ 2 = 4 := by
    have h1 := parallelogram_law_with_norm (𝕜 := ℝ)
      (ZMod.stdAddChar (N := p) a : ℂ) (ZMod.stdAddChar (N := p) b : ℂ)
    rw [norm_stdAddChar_eq_one, norm_stdAddChar_eq_one] at h1
    nlinarith
  have hadd_sq :
      ‖(ZMod.stdAddChar (N := p) a : ℂ) + ZMod.stdAddChar (N := p) b‖ ^ 2 ≤
        4 * (1 - 2 / (p : ℝ) ^ 2) ^ 2 := by
    have hnn : 0 ≤ ‖(ZMod.stdAddChar (N := p) a : ℂ) + ZMod.stdAddChar (N := p) b‖ :=
      norm_nonneg _
    have h := pow_le_pow_left₀ hnn hadd 2
    linarith [show (2 * (1 - 2 / (p : ℝ) ^ 2)) ^ 2 = 4 * (1 - 2 / (p : ℝ) ^ 2) ^ 2 by ring]
  have hsub_sq : (2 / (p : ℝ)) ^ 2 ≤
      ‖(ZMod.stdAddChar (N := p) a : ℂ) - ZMod.stdAddChar (N := p) b‖ ^ 2 := by
    have hdiff :
        4 - 4 * (1 - 2 / (p : ℝ) ^ 2) ^ 2 - (2 / (p : ℝ)) ^ 2 =
          (12 * (p : ℝ) ^ 2 - 16) / (p : ℝ) ^ 4 := by
      field_simp [hp_pos.ne']
      ring
    have hnum : 0 ≤ 12 * (p : ℝ) ^ 2 - 16 := by nlinarith
    have hquot : 0 ≤ (12 * (p : ℝ) ^ 2 - 16) / (p : ℝ) ^ 4 := by positivity
    linarith
  have h2 : 0 ≤ 2 / (p : ℝ) := by positivity
  nlinarith [norm_nonneg ((ZMod.stdAddChar (N := p) a : ℂ) - ZMod.stdAddChar (N := p) b)]

/-- Kaufman–Lovett derivative approximation lemma: if `P : MvPolynomial (Fin n) (ZMod p)` has
full-alphabet Fourier bias `‖ZMod.polyBoxAvg Finset.univ 1 P‖ ≥ ε > 0`, then for any `η > 0`
and `m := Nat.ceil (p ^ 2 / (η * ε ^ 2)) + 1`, there exist shifts `y : Fin m → Fin n → ZMod p`
and a function `G₀ : (Fin m → ZMod p) → ZMod p` such that
`eval x P = G₀ (fun j ↦ eval x (discreteDiff (y j) P))` on all but at most an `η`-fraction of
`x ∈ (ZMod p) ^ n`. -/
theorem exists_deriv_approx_of_bias {p n : ℕ} [Fact p.Prime]
    (P : MvPolynomial (Fin n) (ZMod p)) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hbias : ε ≤ ‖ZMod.polyBoxAvg Finset.univ 1 P‖) :
    let m : ℕ := Nat.ceil ((p : ℝ) ^ 2 / (η * ε ^ 2)) + 1
    ∃ (y : Fin m → Fin n → ZMod p) (G₀ : (Fin m → ZMod p) → ZMod p),
      (#{x : Fin n → ZMod p |
        eval x P ≠ G₀ (fun j ↦ eval x (discreteDiff (y j) P))} : ℝ) ≤
        η * (p : ℝ) ^ n := by
  intro m
  classical
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hpn_pos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos hp_pos n
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_ge : (p : ℝ) ^ 2 / (η * ε ^ 2) ≤ m := by
    have h1 : (p : ℝ) ^ 2 / (η * ε ^ 2) ≤ (Nat.ceil ((p : ℝ) ^ 2 / (η * ε ^ 2)) : ℝ) :=
      Nat.le_ceil _
    have h2 : (Nat.ceil ((p : ℝ) ^ 2 / (η * ε ^ 2)) : ℝ) ≤ m := by
      dsimp [m]; push_cast; linarith
    exact h1.trans h2
  let e : ZMod p → ℂ := fun a ↦ (ZMod.stdAddChar (N := p) a : ℂ)
  let μ : ℂ := ZMod.polyBoxAvg Finset.univ 1 P
  have hμ_eq : μ = ((p : ℝ) ^ n : ℂ)⁻¹ * ∑ x : Fin n → ZMod p, e (eval x P) := by
    simp only [μ, ZMod.polyBoxAvg_def, one_mul, Finset.card_univ, ZMod.card, e]
    have hpi :
        Fintype.piFinset (fun _ : Fin n ↦ (Finset.univ : Finset (ZMod p))) = Finset.univ := by
      ext x; simp
    rw [hpi, inv_pow]
    push_cast
    rfl
  let target (x : Fin n → ZMod p) : ℂ := μ * e (-eval x P)
  let Z (x : Fin n → ZMod p) (y : Fin m → Fin n → ZMod p) : ℂ :=
    (m : ℂ)⁻¹ * ∑ j : Fin m, e (eval x (discreteDiff (y j) P))
  have hsqC (w : ℂ) : ((‖w‖ : ℂ) ^ 2) = w * starRingEnd ℂ w := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  have hshift_avg (x : Fin n → ZMod p) :
      ((p : ℝ) ^ n : ℂ)⁻¹ * ∑ z : Fin n → ZMod p, e (eval x (discreteDiff z P)) =
        target x := by
    have h1 : ∀ z : Fin n → ZMod p,
        e (eval x (discreteDiff z P)) = e (eval (x + z) P) * e (-eval x P) := fun z ↦ by
      simp only [e, eval_discreteDiff, sub_eq_add_neg, AddChar.map_add_eq_mul]
    simp_rw [h1, ← Finset.sum_mul, ← mul_assoc]
    congr 1
    rw [hμ_eq]
    congr 1
    exact Fintype.sum_equiv (Equiv.addLeft x) _ _ fun z ↦ rfl
  have hterm_var (x : Fin n → ZMod p) :
      ((p : ℝ) ^ n)⁻¹ * ∑ z : Fin n → ZMod p,
          ‖e (eval x (discreteDiff z P)) - target x‖ ^ 2 ≤ 1 := by
    have hexpand :
        ∑ z : Fin n → ZMod p, ((‖e (eval x (discreteDiff z P)) - target x‖ : ℂ) ^ 2) =
        ∑ z : Fin n → ZMod p,
          ((1 : ℂ) - e (eval x (discreteDiff z P)) * starRingEnd ℂ (target x) -
            target x * starRingEnd ℂ (e (eval x (discreteDiff z P))) +
            ((‖target x‖ : ℂ) ^ 2)) := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [hsqC, map_sub, sub_mul, mul_sub, mul_sub, ← hsqC, ← hsqC]
      rw [show ‖e (eval x (discreteDiff z P))‖ = 1 from norm_stdAddChar_eq_one _]
      push_cast
      ring
    have hsum_val :
        ((p : ℝ) ^ n : ℂ)⁻¹ *
          ∑ z : Fin n → ZMod p, ((‖e (eval x (discreteDiff z P)) - target x‖ : ℂ) ^ 2) =
        (1 : ℂ) - ((‖target x‖ : ℂ) ^ 2) := by
      rw [hexpand]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul,
        ← Finset.mul_sum]
      have hcard_ne : ((p : ℝ) ^ n : ℂ) ≠ 0 := by exact_mod_cast hpn_pos.ne'
      have hconj_avg :
          ((p : ℝ) ^ n : ℂ)⁻¹ *
            ∑ z : Fin n → ZMod p, starRingEnd ℂ (e (eval x (discreteDiff z P))) =
          starRingEnd ℂ (target x) := by
        rw [← map_sum, ← hshift_avg x, map_mul, map_inv₀]
        have hreal : starRingEnd ℂ ((p : ℝ) ^ n : ℂ) = ((p : ℝ) ^ n : ℂ) := by
          rw [← Complex.ofReal_pow, Complex.conj_ofReal]
        rw [hreal]
      have h1 : ((p : ℝ) ^ n : ℂ)⁻¹ * ((p ^ n : ℕ) : ℂ) = 1 := by
        push_cast; exact inv_mul_cancel₀ hcard_ne
      calc ((p : ℝ) ^ n : ℂ)⁻¹ *
            ((p ^ n : ℕ) * 1 -
              (∑ z, e (eval x (discreteDiff z P))) * starRingEnd ℂ (target x) -
              target x * ∑ z, starRingEnd ℂ (e (eval x (discreteDiff z P))) +
              (p ^ n : ℕ) * ((‖target x‖ : ℂ) ^ 2))
          = ((p : ℝ) ^ n : ℂ)⁻¹ * (p ^ n : ℕ) -
            (((p : ℝ) ^ n : ℂ)⁻¹ * ∑ z, e (eval x (discreteDiff z P))) *
              starRingEnd ℂ (target x) -
            target x * (((p : ℝ) ^ n : ℂ)⁻¹ *
              ∑ z, starRingEnd ℂ (e (eval x (discreteDiff z P)))) +
            ((p : ℝ) ^ n : ℂ)⁻¹ * (p ^ n : ℕ) * ((‖target x‖ : ℂ) ^ 2) := by ring
        _ = 1 - target x * starRingEnd ℂ (target x) - target x * starRingEnd ℂ (target x) +
            1 * ((‖target x‖ : ℂ) ^ 2) := by rw [h1, hshift_avg x, hconj_avg]
        _ = 1 - ((‖target x‖ : ℂ) ^ 2) := by rw [← hsqC]; ring
    have hreal_eq :
        ((p : ℝ) ^ n)⁻¹ *
          ∑ z : Fin n → ZMod p, ‖e (eval x (discreteDiff z P)) - target x‖ ^ 2 =
        1 - ‖target x‖ ^ 2 := by
      have hcast :
          ((((p : ℝ) ^ n)⁻¹ *
              ∑ z : Fin n → ZMod p,
                ‖e (eval x (discreteDiff z P)) - target x‖ ^ 2 : ℝ) : ℂ) =
          ((1 - ‖target x‖ ^ 2 : ℝ) : ℂ) := by
        simpa using hsum_val
      exact Complex.ofReal_injective hcast
    rw [hreal_eq]
    nlinarith [norm_nonneg (target x)]
  have hvar_x (x : Fin n → ZMod p) :
      (((p : ℝ) ^ n) ^ m)⁻¹ *
        ∑ y : Fin m → Fin n → ZMod p, ‖Z x y - target x‖ ^ 2 ≤ 1 / m := by
    let W (z : Fin n → ZMod p) : ℂ := e (eval x (discreteDiff z P)) - target x
    have hW_avg : ∑ z : Fin n → ZMod p, W z = 0 := by
      have hcard_ne : ((p : ℝ) ^ n : ℂ) ≠ 0 := by exact_mod_cast hpn_pos.ne'
      have h1 := hshift_avg x
      have h2 : ∑ z : Fin n → ZMod p, e (eval x (discreteDiff z P)) =
          ((p : ℝ) ^ n : ℂ) * target x := by
        rw [← h1, ← mul_assoc, mul_inv_cancel₀ hcard_ne, one_mul]
      simp only [W, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        ZMod.card, Fintype.card_fin, nsmul_eq_mul, h2]
      push_cast
      ring
    have hZ_sub (y : Fin m → Fin n → ZMod p) :
        Z x y - target x = (m : ℂ)⁻¹ * ∑ j : Fin m, W (y j) := by
      have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast hm_pos.ne'
      simp only [Z, W, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_sub]
      rw [← mul_assoc, inv_mul_cancel₀ hm_ne, one_mul]
    have hsum_y_C :
        ∑ y : Fin m → Fin n → ZMod p, ((‖∑ j : Fin m, W (y j)‖ : ℂ) ^ 2) =
          (m : ℂ) * ((p : ℝ) ^ n : ℂ) ^ (m - 1) *
            ∑ z : Fin n → ZMod p, ((‖W z‖ : ℂ) ^ 2) := by
      have hsq (y : Fin m → Fin n → ZMod p) :
          ((‖∑ j : Fin m, W (y j)‖ : ℂ) ^ 2) =
            ∑ j : Fin m, ∑ k : Fin m, W (y j) * starRingEnd ℂ (W (y k)) := by
        rw [hsqC, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum ..
      simp_rw [hsq]
      rw [Finset.sum_comm]
      have hswap :
          (∑ j : Fin m, ∑ y : Fin m → Fin n → ZMod p,
              ∑ k : Fin m, W (y j) * starRingEnd ℂ (W (y k))) =
          ∑ j : Fin m, ∑ k : Fin m,
              ∑ y : Fin m → Fin n → ZMod p, W (y j) * starRingEnd ℂ (W (y k)) :=
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      rw [hswap]
      have hpair (j k : Fin m) :
          (∑ y : Fin m → Fin n → ZMod p, W (y j) * starRingEnd ℂ (W (y k))) =
          if j = k then
            ((p : ℝ) ^ n : ℂ) ^ (m - 1) * ∑ z : Fin n → ZMod p, ((‖W z‖ : ℂ) ^ 2)
          else 0 := by
        by_cases hjk : j = k
        · subst hjk
          simp only [↓reduceIte]
          have h1 : ∀ y : Fin m → Fin n → ZMod p,
              W (y j) * starRingEnd ℂ (W (y j)) = ((‖W (y j)‖ : ℂ) ^ 2) :=
            fun y ↦ (hsqC _).symm
          simp_rw [h1]
          have hfiber :
              (∑ y : Fin m → Fin n → ZMod p, ((‖W (y j)‖ : ℂ) ^ 2)) =
              ∑ z : Fin n → ZMod p,
                ∑ _y ∈ Finset.univ.filter (fun y : Fin m → Fin n → ZMod p ↦ y j = z),
                  ((‖W z‖ : ℂ) ^ 2) := by
            rw [← Finset.sum_fiberwise_of_maps_to
              (g := fun y : Fin m → Fin n → ZMod p ↦ y j)
              (fun _ _ ↦ Finset.mem_univ _)]
            refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y hy ↦ by
              rw [(Finset.mem_filter.mp hy).2]
          rw [hfiber]
          have hcard_fib (z : Fin n → ZMod p) :
              #{y : Fin m → Fin n → ZMod p | y j = z} = (p ^ n) ^ (m - 1) := by
            let e_fib : {y : Fin m → Fin n → ZMod p // y j = z} ≃
                ({i : Fin m // i ≠ j} → Fin n → ZMod p) :=
              { toFun := fun y i ↦ y.1 i.1
                invFun := fun g ↦ ⟨fun i ↦ if h : i = j then z else g ⟨i, h⟩, by simp⟩
                left_inv := fun y ↦ Subtype.ext <| funext fun i ↦ by
                  by_cases h : i = j
                  · subst h; simpa using y.2.symm
                  · simp [h]
                right_inv := fun g ↦ funext fun i ↦ by simp [i.2] }
            rw [← Fintype.card_subtype, Fintype.card_congr e_fib, Fintype.card_fun,
              Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_subtype_compl,
              Fintype.card_fin, Fintype.card_unique]
          simp_rw [Finset.sum_const, hcard_fib, nsmul_eq_mul, ← Finset.mul_sum]
          push_cast
          rfl
        · simp only [hjk, ↓reduceIte]
          let e_split : (Fin m → Fin n → ZMod p) ≃
              (Fin n → ZMod p) × ({i : Fin m // i ≠ j} → Fin n → ZMod p) :=
            { toFun := fun y ↦ (y j, fun i ↦ y i.1)
              invFun := fun q i ↦ if h : i = j then q.1 else q.2 ⟨i, h⟩
              left_inv := fun y ↦ funext fun i ↦ by by_cases h : i = j <;> simp [h]
              right_inv := fun ⟨z, g⟩ ↦ Prod.ext (by simp) (funext fun i ↦ by simp [i.2]) }
          rw [Fintype.sum_equiv e_split _
            (fun q ↦ W q.1 * starRingEnd ℂ (W (q.2 ⟨k, Ne.symm hjk⟩)))
            fun y ↦ by simp [e_split]]
          rw [Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hW_avg, zero_mul]
      simp_rw [hpair]
      simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hsum_y_R :
        ∑ y : Fin m → Fin n → ZMod p, ‖∑ j : Fin m, W (y j)‖ ^ 2 =
          (m : ℝ) * ((p : ℝ) ^ n) ^ (m - 1) * ∑ z : Fin n → ZMod p, ‖W z‖ ^ 2 := by
      have hcast :
          ((∑ y : Fin m → Fin n → ZMod p, ‖∑ j : Fin m, W (y j)‖ ^ 2 : ℝ) : ℂ) =
          (((m : ℝ) * ((p : ℝ) ^ n) ^ (m - 1) *
            ∑ z : Fin n → ZMod p, ‖W z‖ ^ 2 : ℝ) : ℂ) := by
        simpa using hsum_y_C
      exact Complex.ofReal_injective hcast
    have hZ_norm (y : Fin m → Fin n → ZMod p) :
        ‖Z x y - target x‖ ^ 2 = (m : ℝ)⁻¹ ^ 2 * ‖∑ j : Fin m, W (y j)‖ ^ 2 := by
      rw [hZ_sub, norm_mul, mul_pow, norm_inv, Complex.norm_natCast]
    simp_rw [hZ_norm, ← Finset.mul_sum, hsum_y_R]
    have hm1 : 1 ≤ m := by omega
    have hpow_split : ((p : ℝ) ^ n) ^ m = ((p : ℝ) ^ n) ^ (m - 1) * (p : ℝ) ^ n := by
      rw [← pow_succ, Nat.sub_add_cancel hm1]
    have hbound := hterm_var x
    have hcalc :
        (((p : ℝ) ^ n) ^ m)⁻¹ *
          ((m : ℝ)⁻¹ ^ 2 *
            ((m : ℝ) * ((p : ℝ) ^ n) ^ (m - 1) * ∑ z : Fin n → ZMod p, ‖W z‖ ^ 2)) =
        (1 / (m : ℝ)) * (((p : ℝ) ^ n)⁻¹ * ∑ z : Fin n → ZMod p, ‖W z‖ ^ 2) := by
      rw [hpow_split]
      have hne1 : ((p : ℝ) ^ n) ^ (m - 1) ≠ 0 := pow_ne_zero _ hpn_pos.ne'
      have hne2 : (p : ℝ) ^ n ≠ 0 := hpn_pos.ne'
      have hne3 : (m : ℝ) ≠ 0 := hm_pos.ne'
      field_simp [hne1, hne2, hne3]
    rw [hcalc]
    have h1 : (1 / (m : ℝ)) * (((p : ℝ) ^ n)⁻¹ * ∑ z : Fin n → ZMod p, ‖W z‖ ^ 2) ≤
        (1 / (m : ℝ)) * 1 :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    linarith
  have havg_all :
      ∑ y : Fin m → Fin n → ZMod p,
        (((p : ℝ) ^ n)⁻¹ * ∑ x : Fin n → ZMod p, ‖Z x y - target x‖ ^ 2) ≤
      ((p : ℝ) ^ n) ^ m * (1 / m) := by
    have hswap :
        (∑ y : Fin m → Fin n → ZMod p,
          (((p : ℝ) ^ n)⁻¹ * ∑ x : Fin n → ZMod p, ‖Z x y - target x‖ ^ 2)) =
        ((p : ℝ) ^ n)⁻¹ * ∑ x : Fin n → ZMod p,
          ∑ y : Fin m → Fin n → ZMod p, ‖Z x y - target x‖ ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    rw [hswap]
    have hx_le (x : Fin n → ZMod p) :
        ∑ y : Fin m → Fin n → ZMod p, ‖Z x y - target x‖ ^ 2 ≤
          ((p : ℝ) ^ n) ^ m * (1 / m) := by
      have hpos : 0 < ((p : ℝ) ^ n) ^ m := pow_pos hpn_pos m
      have h := mul_le_mul_of_nonneg_left (hvar_x x) hpos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at h
    calc ((p : ℝ) ^ n)⁻¹ * ∑ x : Fin n → ZMod p,
            ∑ y : Fin m → Fin n → ZMod p, ‖Z x y - target x‖ ^ 2
        ≤ ((p : ℝ) ^ n)⁻¹ * ∑ _x : Fin n → ZMod p, (((p : ℝ) ^ n) ^ m * (1 / m)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ hx_le x) (by positivity)
      _ = ((p : ℝ) ^ n)⁻¹ * ((p : ℝ) ^ n * (((p : ℝ) ^ n) ^ m * (1 / m))) := by
          simp [ZMod.card]
      _ = ((p : ℝ) ^ n) ^ m * (1 / m) := by
          rw [← mul_assoc, inv_mul_cancel₀ hpn_pos.ne', one_mul]
  have hex_y : ∃ y : Fin m → Fin n → ZMod p,
      ((p : ℝ) ^ n)⁻¹ * ∑ x : Fin n → ZMod p, ‖Z x y - target x‖ ^ 2 ≤ 1 / m := by
    by_contra hnot
    push Not at hnot
    have hgt :
        ((p : ℝ) ^ n) ^ m * (1 / m) <
          ∑ y : Fin m → Fin n → ZMod p,
            (((p : ℝ) ^ n)⁻¹ * ∑ x : Fin n → ZMod p, ‖Z x y - target x‖ ^ 2) := by
      calc ((p : ℝ) ^ n) ^ m * (1 / m)
          = ∑ _y : Fin m → Fin n → ZMod p, (1 / (m : ℝ)) := by
              simp [ZMod.card]
        _ < ∑ y : Fin m → Fin n → ZMod p,
              (((p : ℝ) ^ n)⁻¹ * ∑ x : Fin n → ZMod p, ‖Z x y - target x‖ ^ 2) :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun y _ ↦ hnot y
    linarith
  obtain ⟨y, hy⟩ := hex_y
  have hex_G (v : Fin m → ZMod p) :
      ∃ a₀ : ZMod p, ∀ b : ZMod p,
        ‖(m : ℂ)⁻¹ * (∑ j : Fin m, e (v j)) - μ * e (-a₀)‖ ≤
          ‖(m : ℂ)⁻¹ * (∑ j : Fin m, e (v j)) - μ * e (-b)‖ := by
    obtain ⟨a₀, _, ha₀⟩ := Finset.exists_min_image Finset.univ
      (fun a : ZMod p ↦ ‖(m : ℂ)⁻¹ * (∑ j : Fin m, e (v j)) - μ * e (-a)‖)
      Finset.univ_nonempty
    exact ⟨a₀, fun b ↦ ha₀ b (Finset.mem_univ b)⟩
  choose G₀ hG₀_min using hex_G
  refine ⟨y, G₀, ?_⟩
  have hbad_lb (x : Fin n → ZMod p)
      (hx : eval x P ≠ G₀ (fun j ↦ eval x (discreteDiff (y j) P))) :
      (ε / (p : ℝ)) ^ 2 ≤ ‖Z x y - target x‖ ^ 2 := by
    let a₀ := G₀ (fun j ↦ eval x (discreteDiff (y j) P))
    have hmin : ‖Z x y - μ * e (-a₀)‖ ≤ ‖Z x y - target x‖ :=
      hG₀_min (fun j ↦ eval x (discreteDiff (y j) P)) (eval x P)
    have htri : ‖μ * e (-eval x P) - μ * e (-a₀)‖ ≤ 2 * ‖Z x y - target x‖ := by
      have hsub : μ * e (-eval x P) - μ * e (-a₀) =
          (Z x y - μ * e (-a₀)) - (Z x y - target x) := by
        dsimp [target]; ring
      rw [hsub]
      exact (norm_sub_le _ _).trans (by linarith)
    have hsep : 2 / (p : ℝ) ≤ ‖e (-eval x P) - e (-a₀)‖ :=
      norm_stdAddChar_sub_ge (neg_inj.ne.mpr hx)
    have hmul_lb : 2 * ε / (p : ℝ) ≤ ‖μ * e (-eval x P) - μ * e (-a₀)‖ := by
      rw [← mul_sub, norm_mul]
      have h1 : ε * (2 / (p : ℝ)) ≤ ‖μ‖ * ‖e (-eval x P) - e (-a₀)‖ :=
        mul_le_mul hbias hsep (by positivity) (norm_nonneg _)
      linarith [show ε * (2 / (p : ℝ)) = 2 * ε / (p : ℝ) by ring]
    have hnorm_lb : ε / (p : ℝ) ≤ ‖Z x y - target x‖ := by
      have h2eq : 2 * (ε / (p : ℝ)) = 2 * ε / (p : ℝ) := by ring
      linarith
    exact pow_le_pow_left₀ (by positivity) hnorm_lb 2
  have hmarkov :
      (#{x : Fin n → ZMod p |
          eval x P ≠ G₀ (fun j ↦ eval x (discreteDiff (y j) P))} : ℝ) *
        (ε / (p : ℝ)) ^ 2 ≤
      ∑ x : Fin n → ZMod p, ‖Z x y - target x‖ ^ 2 := by
    calc (#{x : Fin n → ZMod p |
              eval x P ≠ G₀ (fun j ↦ eval x (discreteDiff (y j) P))} : ℝ) *
          (ε / (p : ℝ)) ^ 2
        = ∑ _x ∈ Finset.univ.filter
              (fun x ↦ eval x P ≠ G₀ (fun j ↦ eval x (discreteDiff (y j) P))),
            (ε / (p : ℝ)) ^ 2 := by simp
      _ ≤ ∑ x ∈ Finset.univ.filter
              (fun x ↦ eval x P ≠ G₀ (fun j ↦ eval x (discreteDiff (y j) P))),
            ‖Z x y - target x‖ ^ 2 :=
          Finset.sum_le_sum fun x hx ↦ hbad_lb x (Finset.mem_filter.mp hx).2
      _ ≤ ∑ x : Fin n → ZMod p, ‖Z x y - target x‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun x ↦ sq_nonneg _
  have hsum_ub : ∑ x : Fin n → ZMod p, ‖Z x y - target x‖ ^ 2 ≤ (p : ℝ) ^ n / m := by
    have h := mul_le_mul_of_nonneg_left hy hpn_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hpn_pos.ne', one_mul] at h
    simpa [div_eq_mul_inv] using h
  have hcomb :
      (#{x : Fin n → ZMod p |
          eval x P ≠ G₀ (fun j ↦ eval x (discreteDiff (y j) P))} : ℝ) *
        (ε / (p : ℝ)) ^ 2 ≤ (p : ℝ) ^ n / m := hmarkov.trans hsum_ub
  have hstep : (p : ℝ) ^ n / m ≤ η * (p : ℝ) ^ n * (ε / (p : ℝ)) ^ 2 := by
    have hηε : 0 < η * ε ^ 2 := by positivity
    have h1 : (p : ℝ) ^ 2 ≤ (m : ℝ) * (η * ε ^ 2) := by
      have h := mul_le_mul_of_nonneg_right hm_ge hηε.le
      rwa [div_mul_cancel₀ _ hηε.ne'] at h
    have h2 : (p : ℝ) ^ n * (p : ℝ) ^ 2 ≤ (p : ℝ) ^ n * ((m : ℝ) * (η * ε ^ 2)) :=
      mul_le_mul_of_nonneg_left h1 hpn_pos.le
    rw [div_le_iff₀ hm_pos]
    have h3 : (p : ℝ) ^ n ≤ η * (p : ℝ) ^ n * (ε / (p : ℝ)) ^ 2 * m := by
      have hp2_pos : 0 < (p : ℝ) ^ 2 := by positivity
      refine le_of_mul_le_mul_right ?_ hp2_pos
      have hrhs : η * (p : ℝ) ^ n * (ε / (p : ℝ)) ^ 2 * m * (p : ℝ) ^ 2 =
          (p : ℝ) ^ n * ((m : ℝ) * (η * ε ^ 2)) := by
        field_simp [hp_pos.ne']
      rw [hrhs]
      exact h2
    exact h3
  exact le_of_mul_le_mul_right (hcomb.trans hstep) (by positivity)

end KaufmanLovettDerivApprox

end PaperLib.Combinatorics.PolynomialRank
