module

public import PaperLib.Dynamics.Polynomial.ProjectiveLine
public import Mathlib.FieldTheory.Finite.Extension

import PaperLib.FieldTheory.Finite.QuadraticSquareRoot
import TauCeti.FieldTheory.Finite.Card
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Rédei Polynomials, Rédei Rational Maps, and Projective Cayley–Möbius Conjugacy

This module develops the algebraic and projective-dynamical foundations of Rédei polynomials and
Rédei rational functions over commutative rings, arbitrary fields of characteristic different from
$2$, and finite fields:

1. **Rédei numerator and denominator polynomials (`PaperLib.Polynomial.redeiNum`,
   `PaperLib.Polynomial.redeiDen`)**:
   defined over any commutative ring $R$ by $(N_0, D_0) = (1, 0)$,
   $N_{m+1}(X, a) = X N_m(X, a) + a D_m(X, a)$, and $D_{m+1}(X, a) = N_m(X, a) + X D_m(X, a)$,
   with base-change compatibility, quadratic `AdjoinRoot` expansion
   $(x + \sqrt{a})^m = N_m(x, a) + D_m(x, a)\sqrt{a}$, explicit binomial-sum formulas, norm
   identity $N_m(X, a)^2 - a D_m(X, a)^2 = (X^2 - a)^m$, and Carlitz's identities.
2. **Rédei rational map on $\mathbb{P}^1(K)$ (`PaperLib.P1.redeiMap`)**:
   sends `P1.finite x` to $[N_m(x, a) : D_m(x, a)]$ and fixes `P1.infty`, with functoriality
   `PaperLib.P1.map_redeiMap` and Carlitz's explicit rational formula when $(2 : K) \neq 0$ and
   $\alpha^2 = a$ ($\alpha \neq 0$).
3. **Global Cayley–Möbius conjugacy and semigroup law (`PaperLib.P1.powMap`,
   `PaperLib.P1.cayleyEquiv`, `PaperLib.P1.cayleyEquiv_redeiMap`, `PaperLib.P1.redeiMap_redeiMap`,
   `PaperLib.P1.redeiMap_iterate`)**:
   over any field $L$ with $(2 : L) \neq 0$ and $\alpha \neq 0$, `PaperLib.P1.cayleyEquiv`
   conjugates `PaperLib.P1.redeiMap m (α ^ 2)` ($m > 0$) to `PaperLib.P1.powMap m`. Embedding $K$
   into `AlgebraicClosure K` descends $R_{m, a} \circ R_{n, a} = R_{m n, a}$ and
   $R_{m, a}^{[r]} = R_{m^r, a}$.
4. **Split and non-split domain equivalences (`PaperLib.P1.redeiDomain`,
   `PaperLib.P1.cayleySplitEquiv`, `PaperLib.FiniteField.normOneSubgroup`,
   `PaperLib.P1.cayleyNonsplitEquiv`, `PaperLib.P1.cayleyNonsplitExtEquiv`)**:
   in the split case $a = \alpha^2$, `PaperLib.P1.cayleySplitEquiv` bijects
   $\mathbb{D}_K(\alpha) = \mathbb{P}^1(K) \setminus \{\pm\alpha\}$ onto $K^\times$ intertwining
   `PaperLib.P1.redeiMap m (α ^ 2)` with $(u \mapsto u^m)$. Over a finite field $F$ with
   nonsquare $a \in F$, `PaperLib.P1.cayleyNonsplitEquiv` and `PaperLib.P1.cayleyNonsplitExtEquiv`
   biject $\mathbb{P}^1(F)$ onto $U_{|F|+1} \le E^\times$ of order $|F| + 1$, intertwining
   `PaperLib.P1.redeiMap m a` with $(u \mapsto u^m)$.
5. **Concrete positive and negative benchmark witnesses on `ZMod 5`**.

## Main declarations

- `PaperLib.Polynomial.redeiPair`, `PaperLib.Polynomial.redeiNum`,
  `PaperLib.Polynomial.redeiDen`, `PaperLib.Polynomial.redeiNum_eq_sum`,
  `PaperLib.Polynomial.redeiDen_eq_sum`, `PaperLib.Polynomial.adjoinRoot_of_add_root_pow`,
  `PaperLib.Polynomial.redeiNum_sq_sub_C_mul_redeiDen_sq`,
  `PaperLib.Polynomial.X_add_C_pow_add_X_sub_C_pow`,
  `PaperLib.Polynomial.X_add_C_pow_sub_X_sub_C_pow`.
- `PaperLib.P1.redeiMap`, `PaperLib.P1.map_redeiMap`,
  `PaperLib.P1.eval_redeiDen_eq_zero_iff_carlitz`,
  `PaperLib.P1.redeiMap_finite_eq_mkHom_carlitz`,
  `PaperLib.P1.redeiMap_finite_eq_of_pow_ne_carlitz`.
- `PaperLib.P1.powMap`, `PaperLib.P1.cayleyEquiv`, `PaperLib.P1.cayleyEquiv_redeiMap`,
  `PaperLib.P1.redeiMap_redeiMap`, `PaperLib.P1.redeiMap_iterate`.
- `PaperLib.P1.redeiDomain`, `PaperLib.P1.redeiMap_finite_self`,
  `PaperLib.P1.redeiMap_finite_neg_self`, `PaperLib.P1.redeiMap_mem_redeiDomain`,
  `PaperLib.P1.cayleySplitEquiv`, `PaperLib.P1.cayleySplitEquiv_redeiMap`.
- `PaperLib.FiniteField.instFactPrimeRingChar`, `PaperLib.FiniteField.normOneSubgroup`,
  `PaperLib.FiniteField.natCard_normOneSubgroup`, `PaperLib.P1.cayleyNonsplitEquiv`,
  `PaperLib.P1.cayleyNonsplitEquiv_redeiMap`, `PaperLib.P1.cayleyNonsplitExtEquiv`,
  `PaperLib.P1.cayleyNonsplitExtEquiv_redeiMap`.

## References

- L. Carlitz, *A note on permutation functions over a finite field*, Duke Mathematical Journal
  (1962), doi:10.1215/s0012-7094-62-02931-9.
- C. Qureshi and D. Panario, *Rédei Actions on Finite Fields and Multiplication Map in Cyclic
  Group*, SIAM Journal on Discrete Mathematics (2015), doi:10.1137/140993338.
- R. Lidl and H. Niederreiter, *Finite Fields*, Cambridge University Press (1996),
  doi:10.1017/cbo9780511525926.
-/

public section

open scoped _root_.Polynomial

namespace PaperLib

/-! ### 1. Rédei Numerator and Denominator Polynomials -/

namespace Polynomial

section CommRing

open _root_.Polynomial

variable {R S : Type*} [CommRing R]

/-- Recursive pair `(N_m(X, a), D_m(X, a))` of Rédei numerator and denominator polynomials over a
commutative ring $R$, defined by $(N_0, D_0) = (1, 0)$ and
$(N_{m+1}, D_{m+1}) = (X N_m + a D_m,\, N_m + X D_m)$. -/
noncomputable def redeiPair : ℕ → R → R[X] × R[X]
  | 0, _ => (1, 0)
  | m + 1, a =>
    (X * (redeiPair m a).1 + C a * (redeiPair m a).2,
      (redeiPair m a).1 + X * (redeiPair m a).2)

/-- Base case `(N_0(X, a), D_0(X, a)) = (1, 0)` of `PaperLib.Polynomial.redeiPair`. -/
@[simp, grind =] lemma redeiPair_zero (a : R) : redeiPair 0 a = (1, 0) := by rfl

/-- Step recurrence of `PaperLib.Polynomial.redeiPair`. -/
@[simp, grind =] lemma redeiPair_succ (m : ℕ) (a : R) :
    redeiPair (m + 1) a =
      (X * (redeiPair m a).1 + C a * (redeiPair m a).2,
        (redeiPair m a).1 + X * (redeiPair m a).2) := by rfl

/-- The $m$-th Rédei numerator polynomial $N_m(X, a) \in R[X]$ over a commutative ring $R$. -/
noncomputable def redeiNum (m : ℕ) (a : R) : R[X] := (redeiPair m a).1

/-- Definitional projection of `PaperLib.Polynomial.redeiNum` from
`PaperLib.Polynomial.redeiPair`. -/
lemma redeiNum_def (m : ℕ) (a : R) : redeiNum m a = (redeiPair m a).1 := by rfl

/-- The $m$-th Rédei denominator polynomial $D_m(X, a) \in R[X]$ over a commutative ring $R$. -/
noncomputable def redeiDen (m : ℕ) (a : R) : R[X] := (redeiPair m a).2

/-- Definitional projection of `PaperLib.Polynomial.redeiDen` from
`PaperLib.Polynomial.redeiPair`. -/
lemma redeiDen_def (m : ℕ) (a : R) : redeiDen m a = (redeiPair m a).2 := by rfl

/-- At $m = 0$, the Rédei numerator polynomial $N_0(X, a)$ equals $1$. -/
@[simp, grind =] lemma redeiNum_zero (a : R) : redeiNum 0 a = 1 := by rfl

/-- At $m = 0$, the Rédei denominator polynomial $D_0(X, a)$ equals $0$. -/
@[simp, grind =] lemma redeiDen_zero (a : R) : redeiDen 0 a = 0 := by rfl

/-- Step recurrence $N_{m+1}(X, a) = X N_m(X, a) + a D_m(X, a)$ for
`PaperLib.Polynomial.redeiNum`. -/
@[simp, grind =] lemma redeiNum_succ (m : ℕ) (a : R) :
    redeiNum (m + 1) a = X * redeiNum m a + C a * redeiDen m a := by rfl

/-- Step recurrence $D_{m+1}(X, a) = N_m(X, a) + X D_m(X, a)$ for
`PaperLib.Polynomial.redeiDen`. -/
@[simp, grind =] lemma redeiDen_succ (m : ℕ) (a : R) :
    redeiDen (m + 1) a = redeiNum m a + X * redeiDen m a := by rfl

/-- At $m = 1$, the Rédei numerator polynomial $N_1(X, a)$ equals $X$. -/
lemma redeiNum_one (a : R) : redeiNum 1 a = X := by simp

/-- At $m = 1$, the Rédei denominator polynomial $D_1(X, a)$ equals $1$. -/
lemma redeiDen_one (a : R) : redeiDen 1 a = 1 := by simp

/-- Evaluation recurrence $N_{m+1}(x, a) = x N_m(x, a) + a D_m(x, a)$. -/
lemma eval_redeiNum_succ (m : ℕ) (a x : R) :
    (redeiNum (m + 1) a).eval x = x * (redeiNum m a).eval x + a * (redeiDen m a).eval x := by
  simp [redeiNum_succ]

/-- Evaluation recurrence $D_{m+1}(x, a) = N_m(x, a) + x D_m(x, a)$. -/
lemma eval_redeiDen_succ (m : ℕ) (a x : R) :
    (redeiDen (m + 1) a).eval x = (redeiNum m a).eval x + x * (redeiDen m a).eval x := by
  simp [redeiDen_succ]

private lemma map_redeiPair [CommRing S] (f : R →+* S) (m : ℕ) (a : R) :
    (redeiNum m a).map f = redeiNum m (f a) ∧ (redeiDen m a).map f = redeiDen m (f a) := by
  induction m with
  | zero => simp
  | succ m ih => simp [redeiNum_succ, redeiDen_succ, ih.1, ih.2]

/-- Base-change compatibility of `PaperLib.Polynomial.redeiNum` along a ring homomorphism
$f : R \to S$. -/
@[simp] theorem map_redeiNum [CommRing S] (f : R →+* S) (m : ℕ) (a : R) :
    (redeiNum m a).map f = redeiNum m (f a) := (map_redeiPair f m a).1

/-- Base-change compatibility of `PaperLib.Polynomial.redeiDen` along a ring homomorphism
$f : R \to S$. -/
@[simp] theorem map_redeiDen [CommRing S] (f : R →+* S) (m : ℕ) (a : R) :
    (redeiDen m a).map f = redeiDen m (f a) := (map_redeiPair f m a).2

/-- Applying a ring homomorphism $f : R \to S$ to $N_m(x, a)$ evaluates $N_m(X, f(a))$ at $f(x)$. -/
theorem map_eval_redeiNum [CommRing S] (f : R →+* S) (m : ℕ) (a x : R) :
    f ((redeiNum m a).eval x) = (redeiNum m (f a)).eval (f x) := by
  rw [← map_redeiNum, eval_map, eval₂_hom]

/-- Applying a ring homomorphism $f : R \to S$ to $D_m(x, a)$ evaluates $D_m(X, f(a))$ at $f(x)$. -/
theorem map_eval_redeiDen [CommRing S] (f : R →+* S) (m : ℕ) (a x : R) :
    f ((redeiDen m a).eval x) = (redeiDen m (f a)).eval (f x) := by
  rw [← map_redeiDen, eval_map, eval₂_hom]

/-- **Quadratic `AdjoinRoot` expansion**: in $R[Y]/(Y^2 - a)$ with adjoined root $\theta$, for every
$m \in \mathbb{N}$ and $x \in R$, $(x + \theta)^m = N_m(x, a) + D_m(x, a)\theta$. -/
theorem adjoinRoot_of_add_root_pow (m : ℕ) (a x : R) :
    (AdjoinRoot.of (X ^ 2 - C a) x + AdjoinRoot.root (X ^ 2 - C a)) ^ m =
      AdjoinRoot.of (X ^ 2 - C a) ((redeiNum m a).eval x) +
        AdjoinRoot.of (X ^ 2 - C a) ((redeiDen m a).eval x) *
          AdjoinRoot.root (X ^ 2 - C a) := by
  have hroot_sq : AdjoinRoot.root (X ^ 2 - C a) ^ 2 = AdjoinRoot.of (X ^ 2 - C a) a := by
    have h0 := AdjoinRoot.eval₂_root (X ^ 2 - C a)
    rwa [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h0
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ _ m, ih, eval_redeiNum_succ, eval_redeiDen_succ]
    simp only [map_add, map_mul]
    linear_combination AdjoinRoot.of (X ^ 2 - C a) ((redeiDen m a).eval x) * hroot_sq

private lemma eval_X_redeiPair_C (m : ℕ) (a : R) :
    (redeiNum m (C a : R[X])).eval (X : R[X]) = redeiNum m a ∧
      (redeiDen m (C a : R[X])).eval (X : R[X]) = redeiDen m a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [eval_redeiNum_succ, eval_redeiDen_succ, ih.1, ih.2, redeiNum_succ, redeiDen_succ]
    exact ⟨rfl, rfl⟩

private lemma sum_range_succ_even_odd {M : Type*} [AddCommMonoid M] (m : ℕ) (g : ℕ → M) :
    ∑ j ∈ Finset.range (m + 1), g j =
      (∑ k ∈ Finset.range (m / 2 + 1), g (2 * k)) +
        ∑ k ∈ Finset.range ((m + 1) / 2), g (2 * k + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
    · rw [show (2 * q + 1) / 2 = q by omega, show (2 * q + 2) / 2 = q + 1 by omega,
        show 2 * q / 2 = q by omega, Finset.sum_range_succ (f := fun k ↦ g (2 * k + 1)), add_assoc]
    · rw [show (2 * q + 1 + 1) / 2 = q + 1 by omega, show (2 * q + 1 + 2) / 2 = q + 1 by omega,
        show (2 * q + 1) / 2 = q by omega, Finset.sum_range_succ _ (q + 1),
        show 2 * q + 1 + 1 = 2 * (q + 1) by omega, add_assoc,
        add_comm (∑ k ∈ Finset.range (q + 1), g (2 * k + 1)), ← add_assoc]

private lemma redeiPair_eq_sum (m : ℕ) (a : R) :
    redeiNum m a =
        ∑ k ∈ Finset.range (m / 2 + 1),
          (m.choose (2 * k) : R[X]) * C a ^ k * X ^ (m - 2 * k) ∧
      redeiDen m a =
        ∑ k ∈ Finset.range ((m + 1) / 2),
          (m.choose (2 * k + 1) : R[X]) * C a ^ k * X ^ (m - (2 * k + 1)) := by
  by_cases hsub : Subsingleton R
  · exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hsub
  let f : R[X][X] := X ^ 2 - C (C a)
  have hf_monic : f.Monic := by
    change (X ^ 2 - C (C a) : R[X][X]).Monic
    rw [sub_eq_add_neg, ← C_neg]
    exact monic_X_pow_add_C _ two_ne_zero
  have hf_deg : f.natDegree = 2 := by
    change (X ^ 2 - C (C a) : R[X][X]).natDegree = 2
    rw [sub_eq_add_neg, ← C_neg]
    exact natDegree_X_pow_add_C (n := 2) (r := -C a)
  have hroot_sq : AdjoinRoot.root f ^ 2 = AdjoinRoot.of f (C a) := by
    have h0 := AdjoinRoot.eval₂_root f
    rwa [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h0
  have hadj := adjoinRoot_of_add_root_pow m (C a : R[X]) (X : R[X])
  rw [(eval_X_redeiPair_C m a).1, (eval_X_redeiPair_C m a).2] at hadj
  have hbinom :
      (AdjoinRoot.of f X + AdjoinRoot.root f) ^ m =
        AdjoinRoot.of f
          (∑ k ∈ Finset.range (m / 2 + 1),
            (m.choose (2 * k) : R[X]) * C a ^ k * X ^ (m - 2 * k)) +
        AdjoinRoot.of f
          (∑ k ∈ Finset.range ((m + 1) / 2),
            (m.choose (2 * k + 1) : R[X]) * C a ^ k * X ^ (m - (2 * k + 1))) *
          AdjoinRoot.root f := by
    rw [add_comm (AdjoinRoot.of f X), add_pow, sum_range_succ_even_odd]
    simp only [map_sum, map_mul, map_pow, map_natCast, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_mul, hroot_sq, ← map_pow]; ring
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ, pow_mul, hroot_sq, ← map_pow]; ring
  rw [← AdjoinRoot.algebraMap_eq] at hadj hbinom
  exact (AdjoinRoot.linear_rep_eq_iff hf_monic hf_deg).mp (hadj.symm.trans hbinom)

/-- **Explicit binomial-sum formula for `PaperLib.Polynomial.redeiNum`**:
$N_m(X, a) = \sum_{k=0}^{\lfloor m / 2 \rfloor} \binom{m}{2k} a^k X^{m - 2k}$. -/
theorem redeiNum_eq_sum (m : ℕ) (a : R) :
    redeiNum m a =
      ∑ k ∈ Finset.range (m / 2 + 1),
        (m.choose (2 * k) : R[X]) * C a ^ k * X ^ (m - 2 * k) :=
  (redeiPair_eq_sum m a).1

/-- **Explicit binomial-sum formula for `PaperLib.Polynomial.redeiDen`**:
$D_m(X, a) = \sum_{k=0}^{\lfloor (m + 1) / 2 \rfloor - 1} \binom{m}{2k + 1} a^k X^{m - (2k + 1)}$
(valid for every $m \in \mathbb{N}$, including $m = 0$). -/
theorem redeiDen_eq_sum (m : ℕ) (a : R) :
    redeiDen m a =
      ∑ k ∈ Finset.range ((m + 1) / 2),
        (m.choose (2 * k + 1) : R[X]) * C a ^ k * X ^ (m - (2 * k + 1)) :=
  (redeiPair_eq_sum m a).2

/-- Explicit binomial-sum formula for `PaperLib.Polynomial.redeiDen` when $m > 0$, indexed up to
$\lfloor (m - 1) / 2 \rfloor$:
$D_m(X, a) = \sum_{k=0}^{\lfloor (m - 1) / 2 \rfloor} \binom{m}{2k + 1} a^k X^{m - 1 - 2k}$. -/
theorem redeiDen_eq_sum_of_pos {m : ℕ} (hm : 0 < m) (a : R) :
    redeiDen m a =
      ∑ k ∈ Finset.range ((m - 1) / 2 + 1),
        (m.choose (2 * k + 1) : R[X]) * C a ^ k * X ^ (m - 1 - 2 * k) := by
  rw [redeiDen_eq_sum, show (m + 1) / 2 = (m - 1) / 2 + 1 by omega]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show m - (2 * k + 1) = m - 1 - 2 * k by omega]

/-- Binomial-sum formula for evaluating $N_m(X, a)$ at $x \in R$. -/
theorem eval_redeiNum_eq_sum (m : ℕ) (a x : R) :
    (redeiNum m a).eval x =
      ∑ k ∈ Finset.range (m / 2 + 1), (m.choose (2 * k) : R) * a ^ k * x ^ (m - 2 * k) := by
  simpa using congrArg (evalRingHom x) (redeiNum_eq_sum m a)

/-- Binomial-sum formula for evaluating $D_m(X, a)$ at $x \in R$. -/
theorem eval_redeiDen_eq_sum (m : ℕ) (a x : R) :
    (redeiDen m a).eval x =
      ∑ k ∈ Finset.range ((m + 1) / 2),
        (m.choose (2 * k + 1) : R) * a ^ k * x ^ (m - (2 * k + 1)) := by
  simpa using congrArg (evalRingHom x) (redeiDen_eq_sum m a)

/-- **Norm identity for Rédei polynomials**: over any commutative ring $R$,
$N_m(X, a)^2 - a D_m(X, a)^2 = (X^2 - a)^m$ in $R[X]$. -/
theorem redeiNum_sq_sub_C_mul_redeiDen_sq (m : ℕ) (a : R) :
    redeiNum m a ^ 2 - C a * redeiDen m a ^ 2 = (X ^ 2 - C a) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : redeiNum (m + 1) a ^ 2 - C a * redeiDen (m + 1) a ^ 2 =
        (X ^ 2 - C a) * (redeiNum m a ^ 2 - C a * redeiDen m a ^ 2) := by
      rw [redeiNum_succ, redeiDen_succ]; ring
    rw [hstep, ih, ← pow_succ' (X ^ 2 - C a) m]

/-- Evaluation form of the Rédei norm identity: $N_m(x, a)^2 - a D_m(x, a)^2 = (x^2 - a)^m$. -/
theorem eval_redeiNum_sq_sub_mul_eval_redeiDen_sq (m : ℕ) (a x : R) :
    (redeiNum m a).eval x ^ 2 - a * (redeiDen m a).eval x ^ 2 = (x ^ 2 - a) ^ m := by
  simpa using congrArg (eval x) (redeiNum_sq_sub_C_mul_redeiDen_sq m a)

private lemma carlitz_poly_pair (m : ℕ) (α : R) :
    (X + C α) ^ m + (X - C α) ^ m = 2 * redeiNum m (α ^ 2) ∧
      (X + C α) ^ m - (X - C α) ^ m = 2 * C α * redeiDen m (α ^ 2) := by
  induction m with
  | zero => simp; ring
  | succ m ih =>
    refine ⟨?_, ?_⟩
    · rw [pow_succ', pow_succ', redeiNum_succ, C_pow]
      linear_combination X * ih.1 + C α * ih.2
    · rw [pow_succ', pow_succ', redeiDen_succ]
      linear_combination X * ih.2 + C α * ih.1

/-- **Carlitz's first polynomial identity**:
$(X + \alpha)^m + (X - \alpha)^m = 2 N_m(X, \alpha^2)$ in $R[X]$. -/
theorem X_add_C_pow_add_X_sub_C_pow (m : ℕ) (α : R) :
    (X + C α) ^ m + (X - C α) ^ m = 2 * redeiNum m (α ^ 2) :=
  (carlitz_poly_pair m α).1

/-- **Carlitz's second polynomial identity**:
$(X + \alpha)^m - (X - \alpha)^m = 2 \alpha D_m(X, \alpha^2)$ in $R[X]$. -/
theorem X_add_C_pow_sub_X_sub_C_pow (m : ℕ) (α : R) :
    (X + C α) ^ m - (X - C α) ^ m = 2 * C α * redeiDen m (α ^ 2) :=
  (carlitz_poly_pair m α).2

/-- Evaluation form of Carlitz's first identity:
$(x + \alpha)^m + (x - \alpha)^m = 2 N_m(x, \alpha^2)$. -/
theorem add_pow_add_sub_pow_eq_two_mul_eval_redeiNum (m : ℕ) (x α : R) :
    (x + α) ^ m + (x - α) ^ m = 2 * (redeiNum m (α ^ 2)).eval x := by
  simpa using congrArg (eval x) (X_add_C_pow_add_X_sub_C_pow m α)

/-- Evaluation form of Carlitz's second identity:
$(x + \alpha)^m - (x - \alpha)^m = 2 \alpha D_m(x, \alpha^2)$. -/
theorem add_pow_sub_sub_pow_eq_two_mul_eval_redeiDen (m : ℕ) (x α : R) :
    (x + α) ^ m - (x - α) ^ m = 2 * α * (redeiDen m (α ^ 2)).eval x := by
  simpa [mul_assoc] using congrArg (eval x) (X_add_C_pow_sub_X_sub_C_pow m α)

end CommRing

end Polynomial

/-! ### 2. Rédei Rational Map on $\mathbb{P}^1(K)$ and Carlitz's Formula -/

namespace P1

section RedeiMap

variable {K L : Type*} [Field K]

private lemma map_mkHom [Field L] (f : K →+* L) (x y : K) :
    _root_.P1.map f (_root_.P1.mkHom x y) = _root_.P1.mkHom (f x) (f y) := by
  by_cases hy : y = 0
  · subst hy; simp
  · have hfy : f y ≠ 0 := (map_ne_zero_iff f f.injective).mpr hy
    rw [_root_.P1.mkHom_of_ne_zero x hy, _root_.P1.mkHom_of_ne_zero (f x) hfy,
      _root_.P1.map_finite, map_div₀]

/-- The **Rédei rational map** $R_{m, a} : \mathbb{P}^1(K) \to \mathbb{P}^1(K)$ over a field $K$,
sending `P1.finite x` to $[N_m(x, a) : D_m(x, a)]$ and fixing `P1.infty`. -/
noncomputable def redeiMap (m : ℕ) (a : K) : _root_.P1 K → _root_.P1 K
  | _root_.P1.finite x =>
      _root_.P1.mkHom ((Polynomial.redeiNum m a).eval x) ((Polynomial.redeiDen m a).eval x)
  | _root_.P1.infty => _root_.P1.infty

/-- Definitional unfolding of `PaperLib.P1.redeiMap`. -/
lemma redeiMap_def (m : ℕ) (a : K) (z : _root_.P1 K) :
    P1.redeiMap m a z =
      match z with
      | _root_.P1.finite x =>
          _root_.P1.mkHom ((Polynomial.redeiNum m a).eval x) ((Polynomial.redeiDen m a).eval x)
      | _root_.P1.infty => _root_.P1.infty := by rfl

/-- `PaperLib.P1.redeiMap` fixes the point at infinity `P1.infty`. -/
@[simp, grind =] lemma redeiMap_infty (m : ℕ) (a : K) :
    P1.redeiMap m a _root_.P1.infty = _root_.P1.infty := by
  rfl

/-- On an affine point `P1.finite x`, `PaperLib.P1.redeiMap m a` equals
$[N_m(x, a) : D_m(x, a)]$. -/
lemma redeiMap_finite (m : ℕ) (a x : K) :
    P1.redeiMap m a (_root_.P1.finite x) =
      _root_.P1.mkHom ((Polynomial.redeiNum m a).eval x) ((Polynomial.redeiDen m a).eval x) := by
  rfl

/-- When $D_m(x, a) \neq 0$, `PaperLib.P1.redeiMap m a (P1.finite x)` equals
`P1.finite (N_m / D_m)`. -/
@[simp] lemma redeiMap_finite_of_eval_ne_zero {m : ℕ} {a x : K}
    (h : (Polynomial.redeiDen m a).eval x ≠ 0) :
    P1.redeiMap m a (_root_.P1.finite x) =
      _root_.P1.finite ((Polynomial.redeiNum m a).eval x / (Polynomial.redeiDen m a).eval x) := by
  rw [redeiMap_finite, _root_.P1.mkHom_of_ne_zero _ h]

/-- When $D_m(x, a) = 0$, `PaperLib.P1.redeiMap m a (P1.finite x)` equals `P1.infty`. -/
@[simp] lemma redeiMap_finite_of_eval_eq_zero {m : ℕ} {a x : K}
    (h : (Polynomial.redeiDen m a).eval x = 0) :
    P1.redeiMap m a (_root_.P1.finite x) = _root_.P1.infty := by
  rw [redeiMap_finite, h, _root_.P1.mkHom_zero_right]

/-- At $m = 0$, `PaperLib.P1.redeiMap 0 a` sends every point of $\mathbb{P}^1(K)$ to
`P1.infty`. -/
@[simp] lemma redeiMap_zero (a : K) (z : _root_.P1 K) :
    P1.redeiMap 0 a z = _root_.P1.infty := by
  cases z with
  | infty => rfl
  | finite x => rw [redeiMap_finite, Polynomial.redeiDen_zero, _root_.Polynomial.eval_zero,
      _root_.P1.mkHom_zero_right]

/-- At $m = 1$, `PaperLib.P1.redeiMap 1 a` is the identity map on $\mathbb{P}^1(K)$. -/
@[simp] lemma redeiMap_one (a : K) (z : _root_.P1 K) : P1.redeiMap 1 a z = z := by
  cases z with
  | infty => rfl
  | finite x => rw [redeiMap_finite, Polynomial.redeiNum_one, Polynomial.redeiDen_one,
      _root_.Polynomial.eval_X, _root_.Polynomial.eval_one, _root_.P1.mkHom_one]

/-- Functoriality of `PaperLib.P1.redeiMap` along a field homomorphism $f : K \to L$. -/
theorem map_redeiMap [Field L] (f : K →+* L) (m : ℕ) (a : K) (z : _root_.P1 K) :
    _root_.P1.map f (P1.redeiMap m a z) = P1.redeiMap m (f a) (_root_.P1.map f z) := by
  cases z with
  | infty => rfl
  | finite x =>
    rw [redeiMap_finite, map_mkHom, Polynomial.map_eval_redeiNum, Polynomial.map_eval_redeiDen,
      _root_.P1.map_finite, redeiMap_finite]

/-- **Carlitz's denominator vanishing criterion**: over a field $K$ with $(2 : K) \neq 0$ and
$\alpha \in K^\times$ satisfying $\alpha^2 = a$, we have $D_m(x, a) = 0$ if and only if
$(x + \alpha)^m = (x - \alpha)^m$. -/
theorem eval_redeiDen_eq_zero_iff_carlitz (h2 : (2 : K) ≠ 0) {a α : K} (hα : α ≠ 0)
    (hsq : α ^ 2 = a) (m : ℕ) (x : K) :
    (Polynomial.redeiDen m a).eval x = 0 ↔ (x + α) ^ m = (x - α) ^ m := by
  subst hsq
  rw [← sub_eq_zero (a := (x + α) ^ m), Polynomial.add_pow_sub_sub_pow_eq_two_mul_eval_redeiDen,
    mul_eq_zero, or_iff_right (mul_ne_zero h2 hα)]

/-- **Carlitz's explicit projective rational formula**: over a field $K$ with $(2 : K) \neq 0$ and
$\alpha \in K^\times$ satisfying $\alpha^2 = a$,
$R_{m, a}(x) = [\alpha((x + \alpha)^m + (x - \alpha)^m) : (x + \alpha)^m - (x - \alpha)^m]$. -/
theorem redeiMap_finite_eq_mkHom_carlitz (h2 : (2 : K) ≠ 0) {a α : K} (hα : α ≠ 0)
    (hsq : α ^ 2 = a) (m : ℕ) (x : K) :
    P1.redeiMap m a (_root_.P1.finite x) =
      _root_.P1.mkHom (α * ((x + α) ^ m + (x - α) ^ m)) ((x + α) ^ m - (x - α) ^ m) := by
  subst hsq
  rw [redeiMap_finite, Polynomial.add_pow_add_sub_pow_eq_two_mul_eval_redeiNum,
    Polynomial.add_pow_sub_sub_pow_eq_two_mul_eval_redeiDen,
    show α * (2 * (Polynomial.redeiNum m (α ^ 2)).eval x) =
      (2 * α) * (Polynomial.redeiNum m (α ^ 2)).eval x by ring,
    _root_.P1.mkHom_mul_left _ _ (mul_ne_zero h2 hα)]

/-- **Carlitz's explicit affine rational formula**: when $(2 : K) \neq 0$, $\alpha \in K^\times$,
$\alpha^2 = a$, and $(x + \alpha)^m \neq (x - \alpha)^m$,
$R_{m, a}(x) = \alpha \frac{(x + \alpha)^m + (x - \alpha)^m}{(x + \alpha)^m - (x - \alpha)^m}$. -/
theorem redeiMap_finite_eq_of_pow_ne_carlitz (h2 : (2 : K) ≠ 0) {a α : K} (hα : α ≠ 0)
    (hsq : α ^ 2 = a) {m : ℕ} {x : K} (hne : (x + α) ^ m ≠ (x - α) ^ m) :
    P1.redeiMap m a (_root_.P1.finite x) =
      _root_.P1.finite (α * ((x + α) ^ m + (x - α) ^ m) / ((x + α) ^ m - (x - α) ^ m)) := by
  rw [redeiMap_finite_eq_mkHom_carlitz h2 hα hsq,
    _root_.P1.mkHom_of_ne_zero _ (sub_ne_zero.mpr hne)]

end RedeiMap

/-! ### 3. Global Cayley–Möbius Conjugacy and Semigroup Law -/

section PowMap

variable {M : Type*} [Monoid M]

/-- The projective $m$-th power map $\pi_m : \mathbb{P}^1(M) \to \mathbb{P}^1(M)$, sending
`P1.finite u` to `P1.finite (u ^ m)` and fixing `P1.infty`. -/
def powMap (m : ℕ) : _root_.P1 M → _root_.P1 M
  | _root_.P1.finite u => _root_.P1.finite (u ^ m)
  | _root_.P1.infty => _root_.P1.infty

/-- Definitional unfolding of `PaperLib.P1.powMap`. -/
lemma powMap_def (m : ℕ) (z : _root_.P1 M) :
    P1.powMap m z =
      match z with
      | _root_.P1.finite u => _root_.P1.finite (u ^ m)
      | _root_.P1.infty => _root_.P1.infty := by rfl

/-- Evaluating `PaperLib.P1.powMap m` at `P1.finite u` yields `P1.finite (u ^ m)`. -/
@[simp, grind =] lemma powMap_finite (m : ℕ) (u : M) :
    P1.powMap m (_root_.P1.finite u) = _root_.P1.finite (u ^ m) := by rfl

/-- Evaluating `PaperLib.P1.powMap m` at `P1.infty` fixes `P1.infty`. -/
@[simp, grind =] lemma powMap_infty (m : ℕ) :
    P1.powMap m (_root_.P1.infty : _root_.P1 M) = _root_.P1.infty := by rfl

/-- At $m = 1$, `PaperLib.P1.powMap 1` is the identity on $\mathbb{P}^1(M)$. -/
@[simp] lemma powMap_one (z : _root_.P1 M) : P1.powMap 1 z = z := by cases z <;> simp

/-- Composition law
`PaperLib.P1.powMap m (PaperLib.P1.powMap n z) = PaperLib.P1.powMap (m * n) z` on
$\mathbb{P}^1(M)$. -/
@[simp, grind =] lemma powMap_powMap (m n : ℕ) (z : _root_.P1 M) :
    P1.powMap m (P1.powMap n z) = P1.powMap (m * n) z := by
  cases z with
  | infty => rfl
  | finite u => simp [← pow_mul, mul_comm]

end PowMap

section CayleyConjugacy

variable {K L : Type*} [Field L]

/-- Over a field $L$ and for $0 < m$, `PaperLib.P1.powMap m` acts coordinatewise on `P1.mkHom`:
`PaperLib.P1.powMap m [x : y] = [x ^ m : y ^ m]`. -/
lemma powMap_mkHom {m : ℕ} (hm : 0 < m) (x y : L) :
    P1.powMap m (_root_.P1.mkHom x y) = _root_.P1.mkHom (x ^ m) (y ^ m) := by
  by_cases hy : y = 0
  · subst hy
    rw [_root_.P1.mkHom_zero_right, powMap_infty, zero_pow hm.ne', _root_.P1.mkHom_zero_right]
  · rw [_root_.P1.mkHom_of_ne_zero x hy, powMap_finite, div_pow,
      _root_.P1.mkHom_of_ne_zero _ (pow_ne_zero m hy)]

private noncomputable def cayleyFun (α : L) : _root_.P1 L → _root_.P1 L
  | _root_.P1.finite x => _root_.P1.mkHom (x + α) (x - α)
  | _root_.P1.infty => _root_.P1.finite 1

private noncomputable def cayleyInvFun (α : L) : _root_.P1 L → _root_.P1 L
  | _root_.P1.finite u => _root_.P1.mkHom (α * (u + 1)) (u - 1)
  | _root_.P1.infty => _root_.P1.finite α

/-- **Global Cayley–Möbius bijection** $\mu_\alpha : \mathbb{P}^1(L) \simeq \mathbb{P}^1(L)$ over a
field $L$ with $\alpha \neq 0$ and $(2 : L) \neq 0$, sending `P1.finite x` to
$[x + \alpha : x - \alpha]$ and `P1.infty` to `P1.finite 1`, with explicit inverse sending
`P1.finite u` to $[\alpha(u + 1) : u - 1]$ and `P1.infty` to `P1.finite α`. -/
noncomputable def cayleyEquiv {α : L} (hα : α ≠ 0) (h2 : (2 : L) ≠ 0) :
    _root_.P1 L ≃ _root_.P1 L where
  toFun := cayleyFun α
  invFun := cayleyInvFun α
  left_inv z := by
    cases z with
    | infty => simp [cayleyFun, cayleyInvFun]
    | finite x =>
      by_cases hx : x = α
      · subst hx; simp [cayleyFun, cayleyInvFun]
      · have hx0 : x - α ≠ 0 := sub_ne_zero.mpr hx
        simp only [cayleyFun, _root_.P1.mkHom_of_ne_zero _ hx0, cayleyInvFun]
        have hnum : α * ((x + α) / (x - α) + 1) = (2 * α / (x - α)) * x := by
          field_simp [hx0]; ring
        have hden : (x + α) / (x - α) - 1 = (2 * α / (x - α)) * 1 := by
          field_simp [hx0]; ring
        rw [hnum, hden, _root_.P1.mkHom_mul_left _ _ (div_ne_zero (mul_ne_zero h2 hα) hx0),
          _root_.P1.mkHom_one]
  right_inv w := by
    cases w with
    | infty => simp [cayleyFun, cayleyInvFun]
    | finite u =>
      by_cases hu : u = 1
      · subst hu; simp [cayleyFun, cayleyInvFun]
      · have hu0 : u - 1 ≠ 0 := sub_ne_zero.mpr hu
        simp only [cayleyInvFun, _root_.P1.mkHom_of_ne_zero _ hu0, cayleyFun]
        have hnum : α * (u + 1) / (u - 1) + α = (2 * α / (u - 1)) * u := by
          field_simp [hu0]; ring
        have hden : α * (u + 1) / (u - 1) - α = (2 * α / (u - 1)) * 1 := by
          field_simp [hu0]; ring
        rw [hnum, hden, _root_.P1.mkHom_mul_left _ _ (div_ne_zero (mul_ne_zero h2 hα) hu0),
          _root_.P1.mkHom_one]

/-- Explicit piecewise formula for `PaperLib.P1.cayleyEquiv`. -/
lemma cayleyEquiv_def {α : L} (hα : α ≠ 0) (h2 : (2 : L) ≠ 0) (z : _root_.P1 L) :
    P1.cayleyEquiv hα h2 z =
      match z with
      | _root_.P1.finite x => _root_.P1.mkHom (x + α) (x - α)
      | _root_.P1.infty => _root_.P1.finite 1 := by rfl

/-- `PaperLib.P1.cayleyEquiv` sends `P1.infty` to `P1.finite 1`. -/
@[simp, grind =] lemma cayleyEquiv_infty {α : L} (hα : α ≠ 0) (h2 : (2 : L) ≠ 0) :
    P1.cayleyEquiv hα h2 _root_.P1.infty = _root_.P1.finite 1 := by rfl

/-- On an affine point `P1.finite x`, `PaperLib.P1.cayleyEquiv` equals
$[x + \alpha : x - \alpha]$. -/
lemma cayleyEquiv_finite {α : L} (hα : α ≠ 0) (h2 : (2 : L) ≠ 0) (x : L) :
    P1.cayleyEquiv hα h2 (_root_.P1.finite x) = _root_.P1.mkHom (x + α) (x - α) := by rfl

/-- `PaperLib.P1.cayleyEquiv` sends `P1.finite α` to `P1.infty`. -/
@[simp] lemma cayleyEquiv_finite_self {α : L} (hα : α ≠ 0) (h2 : (2 : L) ≠ 0) :
    P1.cayleyEquiv hα h2 (_root_.P1.finite α) = _root_.P1.infty := by simp [cayleyEquiv_finite]

/-- `PaperLib.P1.cayleyEquiv` sends `P1.finite (-α)` to `P1.finite 0`. -/
@[simp] lemma cayleyEquiv_finite_neg_self {α : L} (hα : α ≠ 0) (h2 : (2 : L) ≠ 0) :
    P1.cayleyEquiv hα h2 (_root_.P1.finite (-α)) = _root_.P1.finite 0 := by
  have hne : -α - α ≠ 0 := by
    rw [show -α - α = -(2 * α) by ring]
    exact neg_ne_zero.mpr (mul_ne_zero h2 hα)
  rw [cayleyEquiv_finite, neg_add_cancel, _root_.P1.mkHom_of_ne_zero _ hne, zero_div]

/-- For $x \neq \alpha$, `PaperLib.P1.cayleyEquiv` sends `P1.finite x` to
`P1.finite ((x + α) / (x - α))`. -/
@[simp] lemma cayleyEquiv_finite_of_ne {α x : L} (hα : α ≠ 0) (h2 : (2 : L) ≠ 0) (hx : x ≠ α) :
    P1.cayleyEquiv hα h2 (_root_.P1.finite x) = _root_.P1.finite ((x + α) / (x - α)) := by
  rw [cayleyEquiv_finite, _root_.P1.mkHom_of_ne_zero _ (sub_ne_zero.mpr hx)]

/-- `(PaperLib.P1.cayleyEquiv hα h2).symm` sends `P1.infty` to `P1.finite α`. -/
@[simp, grind =] lemma cayleyEquiv_symm_infty {α : L} (hα : α ≠ 0) (h2 : (2 : L) ≠ 0) :
    (P1.cayleyEquiv hα h2).symm _root_.P1.infty = _root_.P1.finite α := by rfl

/-- On an affine point `P1.finite u`, `(PaperLib.P1.cayleyEquiv hα h2).symm` equals
$[\alpha(u + 1) : u - 1]$. -/
lemma cayleyEquiv_symm_finite {α : L} (hα : α ≠ 0) (h2 : (2 : L) ≠ 0) (u : L) :
    (P1.cayleyEquiv hα h2).symm (_root_.P1.finite u) = _root_.P1.mkHom (α * (u + 1)) (u - 1) := by
  rfl

/-- `(PaperLib.P1.cayleyEquiv hα h2).symm` sends `P1.finite 1` to `P1.infty`. -/
@[simp] lemma cayleyEquiv_symm_finite_one {α : L} (hα : α ≠ 0) (h2 : (2 : L) ≠ 0) :
    (P1.cayleyEquiv hα h2).symm (_root_.P1.finite 1) = _root_.P1.infty := by
  simp [cayleyEquiv_symm_finite]

/-- `(PaperLib.P1.cayleyEquiv hα h2).symm` sends `P1.finite 0` to `P1.finite (-α)`. -/
lemma cayleyEquiv_symm_finite_zero {α : L} (hα : α ≠ 0) (h2 : (2 : L) ≠ 0) :
    (P1.cayleyEquiv hα h2).symm (_root_.P1.finite 0) = _root_.P1.finite (-α) := by
  have hne : (0 : L) - 1 ≠ 0 := by simp
  rw [cayleyEquiv_symm_finite, _root_.P1.mkHom_of_ne_zero _ hne]; congr 1; ring

/-- For $u \neq 1$, `(PaperLib.P1.cayleyEquiv hα h2).symm` sends `P1.finite u` to
`P1.finite (α * (u + 1) / (u - 1))`. -/
@[simp] lemma cayleyEquiv_symm_finite_of_ne_one {α u : L} (hα : α ≠ 0) (h2 : (2 : L) ≠ 0)
    (hu : u ≠ 1) :
    (P1.cayleyEquiv hα h2).symm (_root_.P1.finite u) =
      _root_.P1.finite (α * (u + 1) / (u - 1)) := by
  rw [cayleyEquiv_symm_finite, _root_.P1.mkHom_of_ne_zero _ (sub_ne_zero.mpr hu)]

/-- **Global Cayley–Möbius conjugacy**: for every $0 < m$, `PaperLib.P1.cayleyEquiv` conjugates
`PaperLib.P1.redeiMap m (α ^ 2)` on $\mathbb{P}^1(L)$ to the projective $m$-th power map
`PaperLib.P1.powMap m`. -/
theorem cayleyEquiv_redeiMap {α : L} (hα : α ≠ 0) (h2 : (2 : L) ≠ 0) {m : ℕ} (hm : 0 < m)
    (z : _root_.P1 L) :
    P1.cayleyEquiv hα h2 (P1.redeiMap m (α ^ 2) z) =
      P1.powMap m (P1.cayleyEquiv hα h2 z) := by
  cases z with
  | infty => simp
  | finite x =>
    rw [cayleyEquiv_finite, powMap_mkHom hm, redeiMap_finite_eq_mkHom_carlitz h2 hα rfl]
    set A : L := (x + α) ^ m
    set B : L := (x - α) ^ m
    by_cases hAB : A = B
    · have hB0 : B ≠ 0 := by
        intro h0
        have hxm : x - α = 0 := (pow_eq_zero_iff hm.ne').mp h0
        have hxp : x + α = 0 := (pow_eq_zero_iff hm.ne').mp (hAB.trans h0)
        exact mul_ne_zero h2 hα (by linear_combination hxp - hxm)
      rw [hAB, sub_self, _root_.P1.mkHom_zero_right, cayleyEquiv_infty,
        _root_.P1.mkHom_of_ne_zero B hB0, div_self hB0]
    · have hsub : A - B ≠ 0 := sub_ne_zero.mpr hAB
      rw [_root_.P1.mkHom_of_ne_zero _ hsub, cayleyEquiv_finite]
      have hnum : α * (A + B) / (A - B) + α = (2 * α / (A - B)) * A := by
        field_simp [hsub]; ring
      have hden : α * (A + B) / (A - B) - α = (2 * α / (A - B)) * B := by
        field_simp [hsub]; ring
      rw [hnum, hden, _root_.P1.mkHom_mul_left _ _ (div_ne_zero (mul_ne_zero h2 hα) hsub)]

/-- Explicit conjugation representation of `PaperLib.P1.redeiMap m (α ^ 2)` via
`PaperLib.P1.cayleyEquiv`. -/
theorem redeiMap_eq_cayleyEquiv_symm_powMap {α : L} (hα : α ≠ 0) (h2 : (2 : L) ≠ 0) {m : ℕ}
    (hm : 0 < m) (z : _root_.P1 L) :
    P1.redeiMap m (α ^ 2) z =
      (P1.cayleyEquiv hα h2).symm (P1.powMap m (P1.cayleyEquiv hα h2 z)) := by
  rw [← cayleyEquiv_redeiMap hα h2 hm, Equiv.symm_apply_apply]

private lemma redeiMap_redeiMap_of_sq {α : L} (hα : α ≠ 0) (h2 : (2 : L) ≠ 0) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (z : _root_.P1 L) :
    P1.redeiMap m (α ^ 2) (P1.redeiMap n (α ^ 2) z) = P1.redeiMap (m * n) (α ^ 2) z := by
  apply (P1.cayleyEquiv hα h2).injective
  rw [cayleyEquiv_redeiMap hα h2 hm, cayleyEquiv_redeiMap hα h2 hn, powMap_powMap,
    ← cayleyEquiv_redeiMap hα h2 (Nat.mul_pos hm hn)]

/-- **Semigroup composition law for Rédei rational maps**: over any field $K$ with $(2 : K) \neq 0$
and $a \in K^\times$, for all $0 < m$ and $0 < n$,
$R_{m, a}(R_{n, a}(z)) = R_{m n, a}(z)$ for every $z \in \mathbb{P}^1(K)$. -/
theorem redeiMap_redeiMap [Field K] (h2 : (2 : K) ≠ 0) {a : K} (ha : a ≠ 0) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (z : _root_.P1 K) :
    P1.redeiMap m a (P1.redeiMap n a z) = P1.redeiMap (m * n) a z := by
  let Ω := AlgebraicClosure K
  let ι : K →+* Ω := algebraMap K Ω
  have h2Ω : (2 : Ω) ≠ 0 := by
    have h2map : ι 2 ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr h2
    rwa [map_ofNat] at h2map
  have haΩ : ι a ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr ha
  obtain ⟨α, hα_pow⟩ := IsAlgClosed.exists_pow_nat_eq (ι a) (by norm_num : 0 < 2)
  have hα : α ≠ 0 := by
    rintro rfl
    exact haΩ (by simpa using hα_pow.symm)
  apply _root_.P1.map_injective ι.injective
  rw [map_redeiMap, map_redeiMap, ← hα_pow, redeiMap_redeiMap_of_sq hα h2Ω hm hn, hα_pow,
    ← map_redeiMap]

/-- **Iteration law for Rédei rational maps**: over any field $K$ with $(2 : K) \neq 0$ and
$a \in K^\times$, for every $0 < m$, $r \in \mathbb{N}$, and $z \in \mathbb{P}^1(K)$,
$R_{m, a}^{[r]}(z) = R_{m^r, a}(z)$. -/
theorem redeiMap_iterate [Field K] (h2 : (2 : K) ≠ 0) {a : K} (ha : a ≠ 0) {m : ℕ} (hm : 0 < m)
    (r : ℕ) (z : _root_.P1 K) :
    ((P1.redeiMap m a)^[r]) z = P1.redeiMap (m ^ r) a z := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, redeiMap_redeiMap h2 ha hm (pow_pos hm r), pow_succ']

end CayleyConjugacy

/-! ### 4. Split and Non-Split Domain Equivalences -/

section SplitDomain

variable {K : Type*} [Field K]

/-- The punctured split Rédei domain
$\mathbb{D}_K(\alpha) = \{z \in \mathbb{P}^1(K) : z \neq \alpha \wedge z \neq -\alpha\}$. -/
def redeiDomain (α : K) : Set (_root_.P1 K) :=
  {z | z ≠ _root_.P1.finite α ∧ z ≠ _root_.P1.finite (-α)}

/-- Definitional unfolding of `PaperLib.P1.redeiDomain`. -/
lemma redeiDomain_def (α : K) :
    P1.redeiDomain α = {z | z ≠ _root_.P1.finite α ∧ z ≠ _root_.P1.finite (-α)} := by rfl

/-- Membership characterization for `PaperLib.P1.redeiDomain`. -/
@[grind =] lemma mem_redeiDomain_iff {α : K} {z : _root_.P1 K} :
    z ∈ P1.redeiDomain α ↔ z ≠ _root_.P1.finite α ∧ z ≠ _root_.P1.finite (-α) := by rfl

/-- `P1.infty` always belongs to `PaperLib.P1.redeiDomain α`. -/
@[simp] lemma infty_mem_redeiDomain (α : K) : _root_.P1.infty ∈ P1.redeiDomain α := by
  simp [mem_redeiDomain_iff]

/-- An affine point `P1.finite x` lies in `PaperLib.P1.redeiDomain α` iff $x \neq \alpha$ and
$x \neq -\alpha$. -/
lemma finite_mem_redeiDomain_iff {α x : K} :
    _root_.P1.finite x ∈ P1.redeiDomain α ↔ x ≠ α ∧ x ≠ -α := by
  simp [mem_redeiDomain_iff]

/-- For $0 < m$, $\alpha \neq 0$, and $(2 : K) \neq 0$, `PaperLib.P1.redeiMap m (α ^ 2)` fixes
`P1.finite α`. -/
theorem redeiMap_finite_self {α : K} (hα : α ≠ 0) (h2 : (2 : K) ≠ 0) {m : ℕ} (hm : 0 < m) :
    P1.redeiMap m (α ^ 2) (_root_.P1.finite α) = _root_.P1.finite α := by
  apply (P1.cayleyEquiv hα h2).injective
  rw [cayleyEquiv_redeiMap hα h2 hm, cayleyEquiv_finite_self, powMap_infty]

/-- For $0 < m$, $\alpha \neq 0$, and $(2 : K) \neq 0$, `PaperLib.P1.redeiMap m (α ^ 2)` fixes
`P1.finite (-α)`. -/
theorem redeiMap_finite_neg_self {α : K} (hα : α ≠ 0) (h2 : (2 : K) ≠ 0) {m : ℕ} (hm : 0 < m) :
    P1.redeiMap m (α ^ 2) (_root_.P1.finite (-α)) = _root_.P1.finite (-α) := by
  apply (P1.cayleyEquiv hα h2).injective
  rw [cayleyEquiv_redeiMap hα h2 hm, cayleyEquiv_finite_neg_self, powMap_finite, zero_pow hm.ne']

/-- For $0 < m$, $\alpha \neq 0$, and $(2 : K) \neq 0$, `PaperLib.P1.redeiMap m (α ^ 2)` maps
`PaperLib.P1.redeiDomain α` into itself. -/
theorem redeiMap_mem_redeiDomain {α : K} (hα : α ≠ 0) (h2 : (2 : K) ≠ 0) {m : ℕ} (hm : 0 < m)
    {z : _root_.P1 K} (hz : z ∈ P1.redeiDomain α) :
    P1.redeiMap m (α ^ 2) z ∈ P1.redeiDomain α := by
  rw [mem_redeiDomain_iff] at hz ⊢
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hc := congrArg (P1.cayleyEquiv hα h2) h
    rw [cayleyEquiv_redeiMap hα h2 hm, cayleyEquiv_finite_self] at hc
    cases hcz : P1.cayleyEquiv hα h2 z with
    | finite u => rw [hcz] at hc; exact _root_.P1.finite_ne_infty _ hc
    | infty =>
      exact hz.1 ((P1.cayleyEquiv hα h2).injective
        (hcz.trans (cayleyEquiv_finite_self hα h2).symm))
  · have hc := congrArg (P1.cayleyEquiv hα h2) h
    rw [cayleyEquiv_redeiMap hα h2 hm, cayleyEquiv_finite_neg_self] at hc
    cases hcz : P1.cayleyEquiv hα h2 z with
    | infty => rw [hcz] at hc; exact _root_.P1.infty_ne_finite _ hc
    | finite u =>
      rw [hcz, powMap_finite, _root_.P1.finite_inj] at hc
      have hu0 : u = 0 := (pow_eq_zero_iff hm.ne').mp hc
      exact hz.2 ((P1.cayleyEquiv hα h2).injective
        (hcz.trans (hu0 ▸ (cayleyEquiv_finite_neg_self hα h2).symm)))

private def toUnitsOfNe : ∀ w : _root_.P1 K, w ≠ _root_.P1.infty → w ≠ _root_.P1.finite 0 → Kˣ
  | _root_.P1.finite u, _, hu0 => Units.mk0 u (fun h ↦ hu0 (h ▸ rfl))
  | _root_.P1.infty, hinf, _ => absurd rfl hinf

private lemma finite_val_toUnitsOfNe {w : _root_.P1 K} (hw1 : w ≠ _root_.P1.infty)
    (hw0 : w ≠ _root_.P1.finite 0) :
    _root_.P1.finite ((toUnitsOfNe w hw1 hw0 : Kˣ) : K) = w := by
  cases w with
  | finite u => rfl
  | infty => exact absurd rfl hw1

private lemma cayleyEquiv_ne_infty_of_mem_redeiDomain {α : K} (hα : α ≠ 0) (h2 : (2 : K) ≠ 0)
    {z : _root_.P1 K} (hz : z ∈ P1.redeiDomain α) :
    P1.cayleyEquiv hα h2 z ≠ _root_.P1.infty :=
  fun hc ↦ hz.1 ((P1.cayleyEquiv hα h2).injective (hc.trans (cayleyEquiv_finite_self hα h2).symm))

private lemma cayleyEquiv_ne_zero_of_mem_redeiDomain {α : K} (hα : α ≠ 0) (h2 : (2 : K) ≠ 0)
    {z : _root_.P1 K} (hz : z ∈ P1.redeiDomain α) :
    P1.cayleyEquiv hα h2 z ≠ _root_.P1.finite 0 :=
  fun hc ↦ hz.2 ((P1.cayleyEquiv hα h2).injective
    (hc.trans (cayleyEquiv_finite_neg_self hα h2).symm))

private lemma cayleyEquiv_symm_mem_redeiDomain {α : K} (hα : α ≠ 0) (h2 : (2 : K) ≠ 0) (u : Kˣ) :
    (P1.cayleyEquiv hα h2).symm (_root_.P1.finite (u : K)) ∈ P1.redeiDomain α := by
  rw [mem_redeiDomain_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hc := congrArg (P1.cayleyEquiv hα h2) h
    rw [Equiv.apply_symm_apply, cayleyEquiv_finite_self] at hc
    exact _root_.P1.finite_ne_infty _ hc
  · have hc := congrArg (P1.cayleyEquiv hα h2) h
    rw [Equiv.apply_symm_apply, cayleyEquiv_finite_neg_self, _root_.P1.finite_inj] at hc
    exact u.ne_zero hc

/-- **Split Cayley–Möbius equivalence** $\mu_{\alpha, \mathrm{split}} : \mathbb{D}_K(\alpha) \simeq
K^\times$ restricting `PaperLib.P1.cayleyEquiv` to the punctured projective line
$\mathbb{P}^1(K) \setminus \{\alpha, -\alpha\}$. -/
noncomputable def cayleySplitEquiv {α : K} (hα : α ≠ 0) (h2 : (2 : K) ≠ 0) :
    P1.redeiDomain α ≃ Kˣ where
  toFun z := toUnitsOfNe (P1.cayleyEquiv hα h2 z.1)
    (cayleyEquiv_ne_infty_of_mem_redeiDomain hα h2 z.2)
    (cayleyEquiv_ne_zero_of_mem_redeiDomain hα h2 z.2)
  invFun u := ⟨(P1.cayleyEquiv hα h2).symm (_root_.P1.finite (u : K)),
    cayleyEquiv_symm_mem_redeiDomain hα h2 u⟩
  left_inv z := by
    apply Subtype.ext; dsimp only
    rw [finite_val_toUnitsOfNe, Equiv.symm_apply_apply]
  right_inv u := by
    apply Units.ext; apply _root_.P1.finite_injective; dsimp only
    rw [finite_val_toUnitsOfNe, Equiv.apply_symm_apply]

/-- Embedding `(PaperLib.P1.cayleySplitEquiv hα h2 z : K)` into `P1 K` equals
`PaperLib.P1.cayleyEquiv hα h2 z.1`. -/
@[simp] lemma finite_coe_cayleySplitEquiv {α : K} (hα : α ≠ 0) (h2 : (2 : K) ≠ 0)
    (z : P1.redeiDomain α) :
    _root_.P1.finite ((P1.cayleySplitEquiv hα h2 z : Kˣ) : K) = P1.cayleyEquiv hα h2 z.1 := by
  exact finite_val_toUnitsOfNe _ _

/-- `PaperLib.P1.cayleySplitEquiv` sends `P1.infty` to $1 \in K^\times$. -/
@[simp] lemma cayleySplitEquiv_infty {α : K} (hα : α ≠ 0) (h2 : (2 : K) ≠ 0) :
    P1.cayleySplitEquiv hα h2 ⟨_root_.P1.infty, infty_mem_redeiDomain α⟩ = 1 := by
  apply Units.ext; apply _root_.P1.finite_injective
  rw [finite_coe_cayleySplitEquiv, cayleyEquiv_infty, Units.val_one]

/-- On `P1.finite x` in `PaperLib.P1.redeiDomain α`, `PaperLib.P1.cayleySplitEquiv` evaluates to
$(x + \alpha) / (x - \alpha)$. -/
@[simp] lemma coe_cayleySplitEquiv_finite {α x : K} (hα : α ≠ 0) (h2 : (2 : K) ≠ 0)
    (hx : _root_.P1.finite x ∈ P1.redeiDomain α) :
    ((P1.cayleySplitEquiv hα h2 ⟨_root_.P1.finite x, hx⟩ : Kˣ) : K) = (x + α) / (x - α) := by
  apply _root_.P1.finite_injective
  rw [finite_coe_cayleySplitEquiv,
    cayleyEquiv_finite_of_ne hα h2 (finite_mem_redeiDomain_iff.mp hx).1]

/-- Underlying point in `P1 K` of `(PaperLib.P1.cayleySplitEquiv hα h2).symm u`. -/
@[simp] lemma coe_cayleySplitEquiv_symm {α : K} (hα : α ≠ 0) (h2 : (2 : K) ≠ 0) (u : Kˣ) :
    ((P1.cayleySplitEquiv hα h2).symm u : _root_.P1 K) =
      (P1.cayleyEquiv hα h2).symm (_root_.P1.finite (u : K)) := by rfl

/-- **Split Cayley–Möbius conjugacy**: for every $0 < m$, `PaperLib.P1.cayleySplitEquiv`
intertwines the restriction of `PaperLib.P1.redeiMap m (α ^ 2)` to `PaperLib.P1.redeiDomain α`
with the $m$-th power map on $K^\times$. -/
theorem cayleySplitEquiv_redeiMap {α : K} (hα : α ≠ 0) (h2 : (2 : K) ≠ 0) {m : ℕ} (hm : 0 < m)
    (z : P1.redeiDomain α) :
    P1.cayleySplitEquiv hα h2 ⟨P1.redeiMap m (α ^ 2) z.1,
      P1.redeiMap_mem_redeiDomain hα h2 hm z.2⟩ =
      (P1.cayleySplitEquiv hα h2 z) ^ m := by
  apply Units.ext
  apply _root_.P1.finite_injective
  rw [finite_coe_cayleySplitEquiv, cayleyEquiv_redeiMap hα h2 hm, ← finite_coe_cayleySplitEquiv,
    powMap_finite, Units.val_pow_eq_pow_val]

end SplitDomain

end P1

namespace FiniteField

open _root_.FiniteField

/-- For any finite field $F$, its prime characteristic `ringChar F` satisfies
`Fact (ringChar F).Prime`. -/
scoped instance instFactPrimeRingChar (F : Type*) [Field F] [Finite F] :
    Fact (ringChar F).Prime :=
  ⟨CharP.char_is_prime F (ringChar F)⟩

/-- The **norm-one subgroup** $U_{|F|+1} = \ker(u \mapsto u^{|F|+1}) \le E^\times$ of
$(|F| + 1)$-st roots of unity in $E^\times$ relative to a finite field $F$ (intended for
`[Finite F]`; when $F$ is infinite, `Nat.card F = 0` so the kernel collapses to $\bot$). -/
noncomputable def normOneSubgroup (F E : Type*) [Field E] : Subgroup Eˣ :=
  (powMonoidHom (Nat.card F + 1) : Eˣ →* Eˣ).ker

/-- Definitional unfolding of `PaperLib.FiniteField.normOneSubgroup` as the kernel of
`powMonoidHom (Nat.card F + 1)`. -/
lemma normOneSubgroup_def (F E : Type*) [Field E] :
    normOneSubgroup F E = (powMonoidHom (Nat.card F + 1) : Eˣ →* Eˣ).ker := by rfl

/-- Membership characterization for `PaperLib.FiniteField.normOneSubgroup` in $E^\times$. -/
@[simp, grind =] lemma mem_normOneSubgroup_iff {F E : Type*} [Field E]
    {u : Eˣ} : u ∈ normOneSubgroup F E ↔ u ^ (Nat.card F + 1) = 1 := by
  exact MonoidHom.mem_ker

/-- Value-level membership characterization for `PaperLib.FiniteField.normOneSubgroup` in $E$. -/
lemma mem_normOneSubgroup_iff_val_pow {F E : Type*} [Field E] {u : Eˣ} :
    u ∈ normOneSubgroup F E ↔ (u : E) ^ (Nat.card F + 1) = 1 := by
  rw [mem_normOneSubgroup_iff, ← Units.val_eq_one, Units.val_pow_eq_pow_val]

/-- If $F$ and $E$ are finite fields with $|E| = |F|^2$, then the subgroup
`PaperLib.FiniteField.normOneSubgroup F E` has cardinality $|F| + 1$. -/
theorem natCard_normOneSubgroup {F E : Type*} [Field F] [Finite F] [Field E] [Finite E]
    (hcard : Nat.card E = Nat.card F ^ 2) :
    Nat.card (normOneSubgroup F E) = Nat.card F + 1 := by
  let q := Nat.card F
  have hq : 2 ≤ q := Finite.one_lt_card
  have hfac : q ^ 2 - 1 = (q + 1) * (q - 1) := by
    have hsq : (q - 1 + 1) ^ 2 = (q + 1) * (q - 1) + 1 := by
      rw [show q + 1 = (q - 1) + 2 by omega]; ring
    rw [show q - 1 + 1 = q by omega] at hsq
    omega
  rw [normOneSubgroup_def, IsCyclic.card_powMonoidHom_ker, Nat.card_units, hcard, hfac]
  exact Nat.gcd_eq_right (dvd_mul_right (q + 1) (q - 1))

/-- Over the degree-$2$ extension `FiniteField.Extension F p 2` of a finite field $F$ of
characteristic $p$, `PaperLib.FiniteField.normOneSubgroup` has cardinality $|F| + 1$. -/
theorem natCard_normOneSubgroup_extension (F : Type*) [Field F] [Finite F]
    (p : ℕ) [Fact p.Prime] [CharP F p] :
    Nat.card (normOneSubgroup F (Extension F p 2)) = Nat.card F + 1 :=
  natCard_normOneSubgroup (natCard_extension F p 2)

/-- Specialization of `PaperLib.FiniteField.natCard_normOneSubgroup_extension` to
`p = ringChar F`, matching the codomain of `PaperLib.P1.cayleyNonsplitExtEquiv`. -/
theorem natCard_normOneSubgroup_extension_ringChar (F : Type*) [Field F] [Finite F] :
    Nat.card (normOneSubgroup F (Extension F (ringChar F) 2)) = Nat.card F + 1 :=
  natCard_normOneSubgroup (natCard_extension F (ringChar F) 2)

section ZModFiveCardWitness

local instance instFactPrimeFiveCard : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Concrete cardinality witness: $|U_6(\mathbb{F}_5, \mathbb{F}_{25})| = 6$. -/
theorem natCard_normOneSubgroup_zmod_five :
    Nat.card (normOneSubgroup (ZMod 5) (Extension (ZMod 5) 5 2)) = 6 := by
  rw [natCard_normOneSubgroup_extension, Nat.card_zmod]

end ZModFiveCardWitness

end FiniteField

namespace P1

open scoped PaperLib.FiniteField

section NonsplitDomain

variable {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E]

private lemma nonsplit_root_props {a : F} (hnsq : ¬ IsSquare a) {α : E}
    (hα_sq : α ^ 2 = algebraMap F E a) :
    α ≠ 0 ∧ (2 : E) ≠ 0 ∧ α ∉ Set.range (algebraMap F E) ∧ α ^ Nat.card F = -α := by
  have ha0 : a ≠ 0 := by rintro rfl; exact hnsq IsSquare.zero
  have hchar : ringChar F ≠ 2 :=
    TauCeti.FiniteField.ringChar_ne_two_of_odd_card
      (TauCeti.FiniteField.odd_card_of_not_isSquare hnsq)
  have h2F : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  have h2E : (2 : E) ≠ 0 := by
    have h := (map_ne_zero_iff (algebraMap F E) (algebraMap F E).injective).mpr h2F
    rwa [map_ofNat] at h
  have hα0 : α ≠ 0 := by
    rintro rfl
    exact ((map_ne_zero_iff (algebraMap F E) (algebraMap F E).injective).mpr ha0)
      (by simpa using hα_sq.symm)
  have hnot_mem : α ∉ Set.range (algebraMap F E) := by
    rintro ⟨t, ht⟩
    exact hnsq ⟨t, (algebraMap F E).injective (by rw [map_mul, ht, ← sq, hα_sq])⟩
  have hpow : α ^ Nat.card F = -α := by
    let _ := Fintype.ofFinite F
    rw [Nat.card_eq_fintype_card]
    have hno : ¬ ∃ t : F, t ^ 2 + 0 * t + (-a) = 0 := by
      rintro ⟨t, ht⟩; exact hnsq ⟨t, by linear_combination -ht⟩
    have hroot : α ^ 2 + algebraMap F E 0 * α + algebraMap F E (-a) = 0 := by simp [hα_sq]
    simpa using TauCeti.FiniteField.pow_card_eq_neg_sub_of_not_exists_root hno hroot
  exact ⟨hα0, h2E, hnot_mem, hpow⟩

private noncomputable def frobRingHom : E →+* E :=
  let _ := Fintype.ofFinite F
  (_root_.FiniteField.frobeniusAlgHom F E).toRingHom

private lemma pow_natCard_eq_frobRingHom (y : E) :
    y ^ Nat.card F = frobRingHom (F := F) (E := E) y := by
  let _ := Fintype.ofFinite F
  change y ^ Nat.card F = (_root_.FiniteField.frobeniusAlgHom F E) y
  rw [Nat.card_eq_fintype_card, _root_.FiniteField.frobeniusAlgHom_apply]

private lemma frobRingHom_algebraMap (t : F) :
    frobRingHom (F := F) (E := E) (algebraMap F E t) = algebraMap F E t := by
  let _ := Fintype.ofFinite F
  exact (_root_.FiniteField.frobeniusAlgHom F E).commutes t

private noncomputable def nonsplitToNormOne {a : F} (hnsq : ¬ IsSquare a) {α : E}
    (hα_sq : α ^ 2 = algebraMap F E a) : _root_.P1 F → FiniteField.normOneSubgroup F E
  | _root_.P1.infty => 1
  | _root_.P1.finite x => by
    obtain ⟨_, _, hnot_mem, hpow⟩ := nonsplit_root_props hnsq hα_sq
    have hsub : algebraMap F E x - α ≠ 0 := sub_ne_zero.mpr fun h ↦ hnot_mem ⟨x, h⟩
    have hadd : algebraMap F E x + α ≠ 0 := fun h ↦
      hnot_mem ⟨-x, by rw [map_neg]; exact neg_eq_iff_add_eq_zero.mpr h⟩
    refine ⟨Units.mk0 ((algebraMap F E x + α) / (algebraMap F E x - α))
      (div_ne_zero hadd hsub), ?_⟩
    rw [FiniteField.mem_normOneSubgroup_iff_val_pow, Units.val_mk0, pow_succ,
      pow_natCard_eq_frobRingHom, map_div₀, map_add, map_sub, frobRingHom_algebraMap,
      ← pow_natCard_eq_frobRingHom, hpow]
    field_simp [hadd, hsub]; ring

private lemma nonsplit_inv_exists {a : F} (hnsq : ¬ IsSquare a) {α : E}
    (hα_sq : α ^ 2 = algebraMap F E a) {u : FiniteField.normOneSubgroup F E}
    (hu1 : ((u : Eˣ) : E) ≠ 1) :
    ∃ x : F, algebraMap F E x = α * (((u : Eˣ) : E) + 1) / (((u : Eˣ) : E) - 1) := by
  obtain ⟨_, _, _, hpow⟩ := nonsplit_root_props hnsq hα_sq
  rw [← Set.mem_range, ← TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap]
  have hu_ne0 : ((u : Eˣ) : E) ≠ 0 := (u : Eˣ).ne_zero
  have hu_sub0 : ((u : Eˣ) : E) - 1 ≠ 0 := sub_ne_zero.mpr hu1
  have hu_pow : ((u : Eˣ) : E) ^ Nat.card F = ((u : Eˣ) : E)⁻¹ :=
    eq_inv_of_mul_eq_one_left
      (by rw [← pow_succ, ← FiniteField.mem_normOneSubgroup_iff_val_pow]; exact u.2)
  rw [pow_natCard_eq_frobRingHom, map_div₀, map_mul, map_add, map_sub, map_one,
    ← pow_natCard_eq_frobRingHom, ← pow_natCard_eq_frobRingHom, hpow, hu_pow]
  field_simp [hu_ne0, hu_sub0]; ring

private noncomputable def nonsplitFromNormOne {a : F} (hnsq : ¬ IsSquare a) {α : E}
    (hα_sq : α ^ 2 = algebraMap F E a) (u : FiniteField.normOneSubgroup F E) :
    _root_.P1 F := by
  classical
  exact if hu1 : ((u : Eˣ) : E) = 1 then _root_.P1.infty else
    _root_.P1.finite (nonsplit_inv_exists hnsq hα_sq hu1).choose

private lemma finite_coe_nonsplitToNormOne {a : F} (hnsq : ¬ IsSquare a) {α : E}
    (hα_sq : α ^ 2 = algebraMap F E a) (z : _root_.P1 F) :
    _root_.P1.finite
        (((nonsplitToNormOne hnsq hα_sq z : FiniteField.normOneSubgroup F E) : Eˣ) : E) =
      P1.cayleyEquiv (nonsplit_root_props hnsq hα_sq).1 (nonsplit_root_props hnsq hα_sq).2.1
        (_root_.P1.map (algebraMap F E) z) := by
  cases z with
  | infty => rfl
  | finite x =>
    obtain ⟨_, _, hnot_mem, _⟩ := nonsplit_root_props hnsq hα_sq
    have hx : algebraMap F E x ≠ α := fun h ↦ hnot_mem ⟨x, h⟩
    simp [nonsplitToNormOne, P1.cayleyEquiv_finite_of_ne _ _ hx]

private lemma map_nonsplitFromNormOne {a : F} (hnsq : ¬ IsSquare a) {α : E}
    (hα_sq : α ^ 2 = algebraMap F E a) (u : FiniteField.normOneSubgroup F E) :
    _root_.P1.map (algebraMap F E) (nonsplitFromNormOne hnsq hα_sq u) =
      (P1.cayleyEquiv (nonsplit_root_props hnsq hα_sq).1
        (nonsplit_root_props hnsq hα_sq).2.1).symm (_root_.P1.finite ((u : Eˣ) : E)) := by
  classical
  dsimp only [nonsplitFromNormOne]
  split_ifs with hu1
  · rw [hu1, _root_.P1.map_infty, P1.cayleyEquiv_symm_finite_one]
  · rw [_root_.P1.map_finite, P1.cayleyEquiv_symm_finite_of_ne_one _ _ hu1,
      (nonsplit_inv_exists hnsq hα_sq hu1).choose_spec]

/-- **Non-split Cayley–Möbius equivalence**
$\mu_{\alpha, \mathrm{nonsplit}} : \mathbb{P}^1(F) \simeq U_{|F|+1}(F, E)$ over a finite field $F$
with nonsquare $a \in F$ and an extension field $E / F$ containing $\alpha \in E$ with
$\alpha^2 = a$. -/
noncomputable def cayleyNonsplitEquiv {a : F} (hnsq : ¬ IsSquare a) {α : E}
    (hα_sq : α ^ 2 = algebraMap F E a) :
    _root_.P1 F ≃ FiniteField.normOneSubgroup F E where
  toFun := nonsplitToNormOne hnsq hα_sq
  invFun := nonsplitFromNormOne hnsq hα_sq
  left_inv z := by
    apply _root_.P1.map_injective (algebraMap F E).injective
    rw [map_nonsplitFromNormOne, finite_coe_nonsplitToNormOne, Equiv.symm_apply_apply]
  right_inv u := by
    apply Subtype.ext; apply Units.ext; apply _root_.P1.finite_injective
    rw [finite_coe_nonsplitToNormOne, map_nonsplitFromNormOne, Equiv.apply_symm_apply]

/-- `PaperLib.P1.cayleyNonsplitEquiv` sends `P1.infty` to $1 \in U_{|F|+1}(F, E)$. -/
@[simp] lemma cayleyNonsplitEquiv_infty {a : F} (hnsq : ¬ IsSquare a) {α : E}
    (hα_sq : α ^ 2 = algebraMap F E a) :
    P1.cayleyNonsplitEquiv hnsq hα_sq _root_.P1.infty = 1 := by rfl

/-- On `P1.finite x`, `PaperLib.P1.cayleyNonsplitEquiv` evaluates in $E$ to
$(x + \alpha) / (x - \alpha)$. -/
@[simp] lemma coe_cayleyNonsplitEquiv_finite {a : F} (hnsq : ¬ IsSquare a) {α : E}
    (hα_sq : α ^ 2 = algebraMap F E a) (x : F) :
    (((P1.cayleyNonsplitEquiv hnsq hα_sq (_root_.P1.finite x) :
      FiniteField.normOneSubgroup F E) : Eˣ) : E) =
      (algebraMap F E x + α) / (algebraMap F E x - α) := by rfl

/-- `(PaperLib.P1.cayleyNonsplitEquiv hnsq hα_sq).symm` sends $1 \in U_{|F|+1}(F, E)$ to
`P1.infty`. -/
@[simp] lemma cayleyNonsplitEquiv_symm_one {a : F} (hnsq : ¬ IsSquare a) {α : E}
    (hα_sq : α ^ 2 = algebraMap F E a) :
    (P1.cayleyNonsplitEquiv hnsq hα_sq).symm 1 = _root_.P1.infty := by
  apply (P1.cayleyNonsplitEquiv hnsq hα_sq).injective
  rw [Equiv.apply_symm_apply, cayleyNonsplitEquiv_infty]

/-- **Non-split Cayley–Möbius conjugacy**: for every $0 < m$ and $z \in \mathbb{P}^1(F)$,
`PaperLib.P1.cayleyNonsplitEquiv` intertwines `PaperLib.P1.redeiMap m a` on $\mathbb{P}^1(F)$
with $(u \mapsto u^m)$ on `PaperLib.FiniteField.normOneSubgroup F E`. -/
theorem cayleyNonsplitEquiv_redeiMap {a : F} (hnsq : ¬ IsSquare a) {α : E}
    (hα_sq : α ^ 2 = algebraMap F E a) {m : ℕ} (hm : 0 < m) (z : _root_.P1 F) :
    P1.cayleyNonsplitEquiv hnsq hα_sq (P1.redeiMap m a z) =
      (P1.cayleyNonsplitEquiv hnsq hα_sq z) ^ m := by
  apply Subtype.ext; apply Units.ext; apply _root_.P1.finite_injective
  change _root_.P1.finite (((nonsplitToNormOne hnsq hα_sq (P1.redeiMap m a z) :
      FiniteField.normOneSubgroup F E) : Eˣ) : E) =
    _root_.P1.finite ((((nonsplitToNormOne hnsq hα_sq z) ^ m :
      FiniteField.normOneSubgroup F E) : Eˣ) : E)
  rw [finite_coe_nonsplitToNormOne hnsq hα_sq, P1.map_redeiMap, ← hα_sq,
    P1.cayleyEquiv_redeiMap _ _ hm, ← finite_coe_nonsplitToNormOne hnsq hα_sq z, P1.powMap_finite,
    Subgroup.coe_pow, Units.val_pow_eq_pow_val]

/-- Ready-to-use **non-split Cayley–Möbius equivalence** over the canonical quadratic extension
`FiniteField.Extension F (ringChar F) 2` for any nonsquare $a$ in a finite field $F$. -/
noncomputable def cayleyNonsplitExtEquiv {a : F} (hnsq : ¬ IsSquare a) :
    _root_.P1 F ≃
      FiniteField.normOneSubgroup F (_root_.FiniteField.Extension F (ringChar F) 2) :=
  P1.cayleyNonsplitEquiv hnsq
    (_root_.FiniteField.fieldSqrt_sq
      (_root_.FiniteField.isSquare_algebraMap_of_two_dvd_finrank
        (E := _root_.FiniteField.Extension F (ringChar F) 2)
        (by rw [_root_.FiniteField.finrank_extension]) a))

/-- `PaperLib.P1.cayleyNonsplitExtEquiv` sends `P1.infty` to $1$. -/
@[simp] lemma cayleyNonsplitExtEquiv_infty {a : F} (hnsq : ¬ IsSquare a) :
    P1.cayleyNonsplitExtEquiv hnsq _root_.P1.infty = 1 := by rfl

/-- **Non-split Cayley–Möbius conjugacy over `FiniteField.Extension F (ringChar F) 2`**: for every
$0 < m$ and $z \in \mathbb{P}^1(F)$, `PaperLib.P1.cayleyNonsplitExtEquiv` intertwines
`PaperLib.P1.redeiMap m a` with $(u \mapsto u^m)$ on $U_{|F|+1}$. -/
theorem cayleyNonsplitExtEquiv_redeiMap {a : F} (hnsq : ¬ IsSquare a) {m : ℕ} (hm : 0 < m)
    (z : _root_.P1 F) :
    P1.cayleyNonsplitExtEquiv hnsq (P1.redeiMap m a z) =
      (P1.cayleyNonsplitExtEquiv hnsq z) ^ m := by
  exact P1.cayleyNonsplitEquiv_redeiMap hnsq _ hm z

end NonsplitDomain

/-! ### 5. Concrete Positive and Negative Benchmark Witnesses on `ZMod 5` -/

section ZModFiveWitnesses

/-- Local primality witness for $5$ enabling the `Field (ZMod 5)` instance. -/
local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma not_isSquare_two_zmod_five : ¬ IsSquare (2 : ZMod 5) := by
  rintro ⟨x, hx⟩
  fin_cases x <;> revert hx <;> decide

/-- Concrete affine pole witness: $D_3(1, 2) = 0$ in $\mathbb{F}_5$, so
$R_{3, 2}(1) = \infty$ in $\mathbb{P}^1(\mathbb{F}_5)$. -/
theorem redeiMap_three_two_zmod_five_one :
    P1.redeiMap 3 (2 : ZMod 5) (_root_.P1.finite 1) = _root_.P1.infty := by
  have hden : (Polynomial.redeiDen 3 (2 : ZMod 5)).eval 1 = 0 := by
    rw [Polynomial.eval_redeiDen_eq_sum]; decide
  exact P1.redeiMap_finite_of_eval_eq_zero hden

/-- Concrete positive split witness: $R_{3, 1}$ is a bijection on $\mathbb{P}^1(\mathbb{F}_5)$
($\gcd(3, 5 - 1) = 1$). -/
theorem bijective_redeiMap_three_one_zmod_five :
    Function.Bijective (P1.redeiMap 3 (1 : ZMod 5)) := by
  refine Function.Involutive.bijective fun z ↦ ?_
  have h2 : (2 : ZMod 5) ≠ 0 := by decide
  have h1 : (1 : ZMod 5) ≠ 0 := by decide
  rw [P1.redeiMap_redeiMap h2 h1 (by decide) (by decide)]
  cases z with
  | infty => rfl
  | finite x =>
    by_cases hx1 : x = 1
    · subst hx1; simpa using P1.redeiMap_finite_self h1 h2 (m := 9) (by decide)
    by_cases hx4 : x = -1
    · subst hx4; simpa using P1.redeiMap_finite_neg_self h1 h2 (m := 9) (by decide)
    have hz : _root_.P1.finite x ∈ P1.redeiDomain (1 : ZMod 5) :=
      P1.finite_mem_redeiDomain_iff.mpr ⟨hx1, hx4⟩
    have hsplit := P1.cayleySplitEquiv_redeiMap h1 h2 (m := 9) (by decide) ⟨_root_.P1.finite x, hz⟩
    have hu9 : (P1.cayleySplitEquiv h1 h2 ⟨_root_.P1.finite x, hz⟩) ^ 9 =
        P1.cayleySplitEquiv h1 h2 ⟨_root_.P1.finite x, hz⟩ := by
      have hcard4 : Fintype.card (ZMod 5)ˣ = 4 := by decide
      have hu4 : (P1.cayleySplitEquiv h1 h2 ⟨_root_.P1.finite x, hz⟩) ^ 4 = 1 :=
        hcard4 ▸ pow_card_eq_one (x := P1.cayleySplitEquiv h1 h2 ⟨_root_.P1.finite x, hz⟩)
      calc
        (P1.cayleySplitEquiv h1 h2 ⟨_root_.P1.finite x, hz⟩) ^ 9
          = ((P1.cayleySplitEquiv h1 h2 ⟨_root_.P1.finite x, hz⟩) ^ 4) ^ 2 *
              P1.cayleySplitEquiv h1 h2 ⟨_root_.P1.finite x, hz⟩ := by group
        _ = P1.cayleySplitEquiv h1 h2 ⟨_root_.P1.finite x, hz⟩ := by rw [hu4, one_pow, one_mul]
    exact congrArg Subtype.val ((P1.cayleySplitEquiv h1 h2).injective (hsplit.trans hu9))

/-- Concrete negative split witness: $R_{2, 1}$ is not bijective on $\mathbb{P}^1(\mathbb{F}_5)$
($\gcd(2, 5 - 1) = 2 \neq 1$), since both $0$ and $\infty$ map to $\infty$. -/
theorem not_bijective_redeiMap_two_one_zmod_five :
    ¬ Function.Bijective (P1.redeiMap 2 (1 : ZMod 5)) := by
  intro hbij
  have h0 : P1.redeiMap 2 (1 : ZMod 5) (_root_.P1.finite 0) = _root_.P1.infty := by
    refine P1.redeiMap_finite_of_eval_eq_zero ?_
    rw [Polynomial.eval_redeiDen_eq_sum]; decide
  exact _root_.P1.finite_ne_infty (0 : ZMod 5) (hbij.1 (h0.trans (P1.redeiMap_infty 2 1).symm))

/-- Concrete positive non-split witness: $R_{5, 2}$ is a bijection on $\mathbb{P}^1(\mathbb{F}_5)$
($\gcd(5, 5 + 1) = 1$). -/
theorem bijective_redeiMap_five_two_zmod_five :
    Function.Bijective (P1.redeiMap 5 (2 : ZMod 5)) := by
  refine Function.Involutive.bijective fun z ↦ ?_
  have h2 : (2 : ZMod 5) ≠ 0 := by decide
  rw [P1.redeiMap_redeiMap h2 h2 (by decide) (by decide)]
  apply (P1.cayleyNonsplitExtEquiv not_isSquare_two_zmod_five).injective
  rw [P1.cayleyNonsplitExtEquiv_redeiMap not_isSquare_two_zmod_five (by decide)]
  set u := P1.cayleyNonsplitExtEquiv not_isSquare_two_zmod_five z
  have hu6 : u ^ 6 = 1 := by
    apply Subtype.ext
    simpa [Nat.card_zmod] using FiniteField.mem_normOneSubgroup_iff.mp u.2
  calc
    u ^ 25 = (u ^ 6) ^ 4 * u := by group
    _ = u := by rw [hu6, one_pow, one_mul]

/-- Concrete negative non-split witness: $R_{3, 2}$ is not bijective on
$\mathbb{P}^1(\mathbb{F}_5)$ ($\gcd(3, 5 + 1) = 3 \neq 1$), since both $1$ and $\infty$ map to
$\infty$. -/
theorem not_bijective_redeiMap_three_two_zmod_five :
    ¬ Function.Bijective (P1.redeiMap 3 (2 : ZMod 5)) := by
  intro hbij
  exact _root_.P1.finite_ne_infty (1 : ZMod 5)
    (hbij.1 (Eq.trans redeiMap_three_two_zmod_five_one (P1.redeiMap_infty 3 2).symm))

/-- Concrete positive and negative separation witness for `PaperLib.P1.redeiDomain` on
$\mathbb{F}_5$. -/
lemma redeiDomain_zmod_five_separation :
    _root_.P1.finite (0 : ZMod 5) ∈ P1.redeiDomain (1 : ZMod 5) ∧
      _root_.P1.finite (1 : ZMod 5) ∉ P1.redeiDomain (1 : ZMod 5) := by
  simp [finite_mem_redeiDomain_iff]

end ZModFiveWitnesses

end P1

end PaperLib
