/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Polynomial.RationalIterate
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Polynomial.Wronskian

import PaperLib.Dynamics.Polynomial.HomogeneousResultant

/-!
# Iterated Discriminant Formula for Rational Maps on the Projective Line

This module establishes the Jones–Manes discriminant formula for homogenized univariate polynomial
compositions and dehomogenized rational iterates on the projective line $\mathbb{P}^1$ (under
explicit degree, top-coefficient, and projective orbit hypotheses at $\infty$, as well as
unconditionally over algebraically closed extension fields), together with its specialization to the
quadratic rational family $\phi(x) = (x^2 + a)/x^2$ and explicit rational iterates at $a = 1$. All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

* `PaperLib.Dynamics.Polynomial.resultant_eq_sign_mul_leadingCoeff_pow_mul_resultant`,
  `PaperLib.Dynamics.Polynomial.resultant_ne_zero_of_isCoprime`,
  `PaperLib.Dynamics.Polynomial.resultant_wronskian_right_of_splits`,
  `PaperLib.Dynamics.Polynomial.resultant_homComp_chain_rule`: resultant padding, coprimality
  nonvanishing, Wronskian splitting resultant, and homogenized composition resultant chain rule.
* `PaperLib.Dynamics.Polynomial.discr_homComp_of_splits`: the Jones–Manes discriminant formula
  for homogenized univariate compositions $\Phi_{\deg g}(g; p, q)$.
* `PaperLib.Dynamics.Polynomial.discr_iterateP_of_natDegree_eq`,
  `PaperLib.Dynamics.Polynomial.discr_iterateP_of_coeff_ne_zero`,
  `PaperLib.Dynamics.Polynomial.discr_iterateP_of_splits`,
  `PaperLib.Dynamics.Polynomial.discr_iterateP_map_algClosed_of_natDegree_eq`,
  `PaperLib.Dynamics.Polynomial.discr_iterateP_map_algClosed`: iterated discriminant formulas for
  rational map pairs on $\mathbb{P}^1$.
* `PaperLib.Dynamics.Polynomial.eval_zero_homComp_X_sq_add_C_X_sq`,
  `PaperLib.Dynamics.Polynomial.eval_zero_iterateP_X_sq_add_C_X_sq`,
  `PaperLib.Dynamics.Polynomial.wronskian_X_sq_add_C_X_sq`,
  `PaperLib.Dynamics.Polynomial.resultant_X_sq_X_sq_add_C`,
  `PaperLib.Dynamics.Polynomial.discr_iterateP_X_sq_add_C_X_sq`,
  `PaperLib.Dynamics.Polynomial.discr_iterateP_X_sq_add_C_X_sq_leadingCoeff`,
  `PaperLib.Dynamics.Polynomial.iterateP_one_X_sq_add_one_X_sq`,
  `PaperLib.Dynamics.Polynomial.natDegree_iterateP_one_X_sq_add_one_X_sq`,
  `PaperLib.Dynamics.Polynomial.iterateP_two_X_sq_add_one_X_sq`,
  `PaperLib.Dynamics.Polynomial.natDegree_iterateP_two_X_sq_add_one_X_sq`,
  `PaperLib.Dynamics.Polynomial.exists_discr_iterateP_two_X_sq_add_one_X_sq`: quadratic iterated
  discriminant formulas and explicit rational iterates for $\phi(x) = (x^2 + a)/x^2$.

## References

* R. Jones and M. Manes, *Galois theory of quadratic rational functions*, Comment. Math. Helv.
  **89** (2014), no. 1, 173--213.
* J. H. Silverman, *The Arithmetic of Dynamical Systems*, Graduate Texts in Mathematics **241**,
  Springer, New York, 2007, Ch. 2.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Graduate Texts in Mathematics,
  Springer New York, NY, Ch. IV, Sections 6 and 8, doi:10.1007/978-1-4613-0041-0,
  ISBN 978-0-387-95385-4.
* [D. A. Cox, J. Little, and D. O'Shea, *Ideals, varieties, and algorithms*][coxlittleoshea1997]
  (1997), 2nd ed., Undergraduate Texts in Mathematics, Springer, Ch. 3, Section 5,
  ISBN 978-0-387-94680-1.

## Tags

iterated discriminant, resultant, wronskian, homogenized composition, rational map,
projective line, arithmetic dynamics
-/

public section

namespace PaperLib.Dynamics.Polynomial

open _root_.Polynomial

private lemma natDegree_X_sq_add_C_le {R : Type*} [Semiring R] (a : R) :
    (X ^ 2 + C a : R[X]).natDegree ≤ 2 := by
  nontriviality R
  exact natDegree_X_pow_add_C.le

section SemiringEvaluations

variable {R : Type*} [CommSemiring R]

/-- Evaluating $\Phi_M(g; X^2 + a, X^2)$ at $0 \in R$ yields $g_M a^M$. -/
lemma eval_zero_homComp_X_sq_add_C_X_sq (M : ℕ) (g : R[X]) (a : R) :
    (homComp M g (X ^ 2 + C a) (X ^ 2)).eval 0 = g.coeff M * a ^ M := by
  rw [eval_homComp, Finset.sum_eq_single M]
  · simp
  · intro i hi hiM
    have hi_lt : i < M := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hiM
    simp [zero_pow (by omega : M - i ≠ 0)]
  · simp

/-- Evaluating the $n$-th iterate numerator $p_n$ of $\phi(x) = (x^2 + a)/x^2$ at $0 \in R$ for
$n \ge 1$ yields $[p_{n - 1}]_{2^{n - 1}} a^{2^{n - 1}}$. -/
lemma eval_zero_iterateP_X_sq_add_C_X_sq {n : ℕ} (hn : 1 ≤ n) (a : R) :
    (iterateP 2 (X ^ 2 + C a) (X ^ 2) n).eval 0 =
      (iterateP 2 (X ^ 2 + C a) (X ^ 2) (n - 1)).coeff (2 ^ (n - 1)) * a ^ (2 ^ (n - 1)) := by
  have hp_le : (X ^ 2 + C a : R[X]).natDegree ≤ 2 := natDegree_X_sq_add_C_le a
  have hq_le : (X ^ 2 : R[X]).natDegree ≤ 2 := natDegree_X_pow_le 2
  conv_lhs => rw [← Nat.sub_add_cancel hn, iterateP_succ' hp_le hq_le (n - 1)]
  exact eval_zero_homComp_X_sq_add_C_X_sq (2 ^ (n - 1)) _ a

end SemiringEvaluations

section CommRingIdentities

variable {R : Type*} [CommRing R]

/-- When $\deg p \le d$ and $\deg q = d$ over a commutative ring $R$,
$\mathrm{Res}_{d, d}(p, q) = (-1)^{d^2} \ell(q)^{d - \deg p} \mathrm{Res}(q, p)$. -/
lemma resultant_eq_sign_mul_leadingCoeff_pow_mul_resultant {d : ℕ} {p q : R[X]}
    (hp : p.natDegree ≤ d) (hq : q.natDegree = d) :
    resultant p q d d = (-1) ^ (d * d) * q.leadingCoeff ^ (d - p.natDegree) * resultant q p := by
  have hd : d = p.natDegree + (d - p.natDegree) := (Nat.add_sub_of_le hp).symm
  have h1 := resultant_add_right_deg q p d p.natDegree (d - p.natDegree) le_rfl
  rw [← hd, show q.coeff d = q.leadingCoeff by rw [← hq, coeff_natDegree],
    show resultant q p d p.natDegree = resultant q p by rw [← hq]] at h1
  rw [resultant_comm, h1]
  ring

/-- Over a commutative ring $R$, the Wronskian $W(X^2 + a, X^2)$ equals $2 a X$. -/
theorem wronskian_X_sq_add_C_X_sq (a : R) : wronskian (X ^ 2 + C a) (X ^ 2) = C (2 * a) * X := by
  rw [wronskian_add_left, wronskian_self_eq_zero, wronskian_C_left, zero_add, derivative_X_pow]
  simp only [Nat.cast_ofNat, C_mul, C_ofNat]
  ring

/-- Over a commutative ring $R$, the resultant $\mathrm{Res}(X^2, X^2 + a)$ equals $a^2$. -/
lemma resultant_X_sq_X_sq_add_C (a : R) :
    resultant (X ^ 2 : R[X]) (X ^ 2 + C a) = a ^ 2 := by
  nontriviality R
  have hp_deg : (X ^ 2 + C a : R[X]).natDegree = 2 := natDegree_X_pow_add_C
  rw [resultant, natDegree_X_pow 2, hp_deg, ← resultant, resultant_X_pow_left _ 2 2 hp_deg.le]
  simp

end CommRingIdentities

section FieldDiscriminant

variable {K : Type*} [Field K]

/-- Over a field $K$, if $p, q \in K[X]$ are coprime with $\deg p \le d$ and $\deg q = d$, then
$\mathrm{Res}_{d, d}(p, q) \neq 0$. -/
lemma resultant_ne_zero_of_isCoprime {d : ℕ} {p q : K[X]}
    (hp : p.natDegree ≤ d) (hq : q.natDegree = d) (hcop : IsCoprime p q) :
    resultant p q d d ≠ 0 := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  · rw [resultant_eq_sign_mul_leadingCoeff_pow_mul_resultant hp hq]
    have hq0 : q ≠ 0 := by rintro rfl; exact hd0 hq.symm
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hq0))) (resultant_ne_zero q p hcop.symm)

/-- Over a field $K$, if $d \ge 1$, $\deg p \le d$, $\deg q \le d$, and $c = W(p, q)$ splits in
$K[X]$, then $\mathrm{Res}_{\deg F, 2d - 1}(F, c) = (-1)^{\deg F \deg c}
\ell(F)^{2d - 2 - \deg c + 1} \ell(c)^{\deg F} \prod_{\gamma \in \mathcal{Z}(c)} F(\gamma)$. -/
lemma resultant_wronskian_right_of_splits (F : K[X]) {d : ℕ} (hd : 1 ≤ d) {p q : K[X]}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) (hc : (wronskian p q).Splits) :
    resultant F (wronskian p q) F.natDegree (2 * d - 1) =
      (-1) ^ (F.natDegree * (wronskian p q).natDegree) *
        F.leadingCoeff ^ (2 * d - 2 - (wronskian p q).natDegree + 1) *
        (wronskian p q).leadingCoeff ^ F.natDegree *
        ((wronskian p q).roots.map F.eval).prod := by
  set c := wronskian p q
  have hdc : c.natDegree ≤ 2 * d - 2 := natDegree_wronskian_le hd hp hq
  rw [show 2 * d - 1 = c.natDegree + (2 * d - 2 - c.natDegree + 1) by omega,
    resultant_add_right_deg F c F.natDegree c.natDegree _ le_rfl, coeff_natDegree, resultant_comm,
    resultant_eq_prod_eval c F F.natDegree le_rfl hc]
  ring

/-- Over a field $K$, for $F = \Phi_M(g; p, q)$ of degree $M d$ with $M = \deg g \ge 1$,
$d \ge 1$, and $\deg p, \deg q \le d$, $\mathrm{Res}_{M d, d}(F, q)
\mathrm{Res}_{M d, M d - 1}(F, F') = (-1)^{M d} \mathrm{Res}_{M d, 2d - 1}(F, W(p, q))
\mathrm{Res}_{M d, (M - 1) d}(F, \Phi_{M - 1}(g'; p, q))$. -/
lemma resultant_homComp_chain_rule {g p q : K[X]} {d : ℕ} (hg : 1 ≤ g.natDegree)
    (hd : 1 ≤ d) (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
    (hF : (homComp g.natDegree g p q).natDegree = g.natDegree * d) :
    resultant (homComp g.natDegree g p q) q (g.natDegree * d) d *
      resultant (homComp g.natDegree g p q) (derivative (homComp g.natDegree g p q))
        (g.natDegree * d) (g.natDegree * d - 1) =
    (-1) ^ (g.natDegree * d) *
      resultant (homComp g.natDegree g p q) (wronskian p q) (g.natDegree * d) (2 * d - 1) *
      resultant (homComp g.natDegree g p q) (homComp (g.natDegree - 1) (derivative g) p q)
        (g.natDegree * d) ((g.natDegree - 1) * d) := by
  set M := g.natDegree
  set F := homComp M g p q
  set H := homComp (M - 1) (derivative g) p q
  have hchain :
      q * derivative F = C (-1 : K) * (wronskian p q * H) + F * (C (M : K) * derivative q) := by
    rw [map_neg, map_one, neg_one_mul]
    linear_combination mul_derivative_homComp_sub_eq_neg hg g p q
  have hMd : (M - 1) * d + d = M * d := by
    simpa [Nat.sub_add_cancel hg] using (Nat.succ_mul (M - 1) d).symm
  have hF_deriv : (derivative F).natDegree ≤ M * d - 1 := hF ▸ natDegree_derivative_le F
  have hw_le : (wronskian p q).natDegree ≤ 2 * d - 1 :=
    (natDegree_wronskian_le hd hp hq).trans (by omega)
  have hH_le : H.natDegree ≤ (M - 1) * d := natDegree_homComp_le (M - 1) (derivative g) hp hq
  have hq_deriv : (C (M : K) * derivative q).natDegree + M * d ≤ (2 * d - 1) + (M - 1) * d := by
    have hqd : (C (M : K) * derivative q).natDegree ≤ d - 1 :=
      (natDegree_C_mul_le _ _).trans ((natDegree_derivative_le q).trans (by omega))
    omega
  rw [← resultant_mul_right_of_natDegree_le F q (derivative F) hF.le hq hF_deriv,
    show d + (M * d - 1) = (2 * d - 1) + (M - 1) * d by omega, hchain,
    resultant_add_mul_right F (C (-1 : K) * (wronskian p q * H)) (C (M : K) * derivative q)
      (M * d) ((2 * d - 1) + (M - 1) * d) hq_deriv hF.le,
    resultant_C_mul_right,
    resultant_mul_right_of_natDegree_le F (wronskian p q) H hF.le hw_le hH_le, ← mul_assoc]

/-- Jones–Manes discriminant formula for homogenized compositions: over a field $K$, for
$F = \Phi_M(g; p, q)$ of degree $M d$ with $M = \deg g \ge 2$, $\deg q = d \ge 1$, $\deg p \le d$,
$p$ and $q$ coprime, and $c = W(p, q)$ splitting over $K$, there exists $s \in \{1, -1\}$ such that
$\mathrm{Disc}(F) = s \cdot \ell(F)^{2d - 2 - \deg c} \ell(q)^{M(d - \deg p)(M - 2)}
\ell(c)^{M d} \mathrm{Disc}(g)^d \mathrm{Res}(q, p)^{M(M - 2)}
\prod_{\gamma \in \mathcal{Z}(c)} F(\gamma)$. -/
theorem discr_homComp_of_splits {g p q : K[X]} {d : ℕ} (hg : 2 ≤ g.natDegree)
    (hd : 1 ≤ d) (hp : p.natDegree ≤ d) (hq : q.natDegree = d) (hcop : IsCoprime p q)
    (hF : (homComp g.natDegree g p q).natDegree = g.natDegree * d) (hc : (wronskian p q).Splits) :
    ∃ s : K, (s = 1 ∨ s = -1) ∧ (homComp g.natDegree g p q).discr =
      s * (homComp g.natDegree g p q).leadingCoeff ^ (2 * d - 2 - (wronskian p q).natDegree) *
        q.leadingCoeff ^ (g.natDegree * (d - p.natDegree) * (g.natDegree - 2)) *
        (wronskian p q).leadingCoeff ^ (g.natDegree * d) * g.discr ^ d *
        (resultant q p) ^ (g.natDegree * (g.natDegree - 2)) *
        ((wronskian p q).roots.map (homComp g.natDegree g p q).eval).prod := by
  set M := g.natDegree
  set F := homComp M g p q
  set c := wronskian p q
  set Rpq := resultant p q d d
  -- Step 1: Substitute the discriminant, Wronskian, and homogenized resultant formulas.
  have hMd_pos : 0 < M * d := Nat.mul_pos (by omega) (by omega)
  have h1 := resultant_homComp_chain_rule (by omega : 1 ≤ M) hd hp hq.le hF
  have hF_res : resultant F (derivative F) (M * d) (M * d - 1) =
      (-1) ^ (M * d * (M * d - 1) / 2) * F.leadingCoeff * F.discr := by
    simpa [hF] using resultant_deriv (f := F) (natDegree_pos_iff_degree_pos.mp (hF.symm ▸ hMd_pos))
  have hc_res : resultant F c (M * d) (2 * d - 1) =
      (-1) ^ (M * d * c.natDegree) * F.leadingCoeff ^ (2 * d - 2 - c.natDegree + 1) *
        c.leadingCoeff ^ (M * d) * (c.roots.map F.eval).prod := by
    simpa [hF, c] using resultant_wronskian_right_of_splits F hd hp hq.le hc
  rw [resultant_homComp_left g hp hq.le, hF_res, hc_res,
    resultant_homComp_derivative (by omega : 1 ≤ M) hp hq.le] at h1
  -- Step 2: Split `Rpq ^ (M * (M - 1))` and expand `Rpq ^ (M * (M - 2))` via padding.
  have hM_split : M * (M - 1) = M + M * (M - 2) := by
    rw [show M - 1 = 1 + (M - 2) by omega, mul_add, mul_one]
  have hR_split : Rpq ^ (M * (M - 1)) = Rpq ^ M *
      (((-1) ^ (d * d)) ^ (M * (M - 2)) * q.leadingCoeff ^ (M * (d - p.natDegree) * (M - 2)) *
        (resultant q p) ^ (M * (M - 2))) := by
    rw [hM_split, pow_add]
    congr 1
    dsimp [Rpq]
    rw [resultant_eq_sign_mul_leadingCoeff_pow_mul_resultant hp hq, mul_pow, mul_pow,
      ← pow_mul q.leadingCoeff,
      show (d - p.natDegree) * (M * (M - 2)) = M * (d - p.natDegree) * (M - 2) by ring]
  rw [hR_split, pow_succ' F.leadingCoeff (2 * d - 2 - c.natDegree)] at h1
  -- Step 3: Cancel `g.leadingCoeff ^ d * F.leadingCoeff * Rpq ^ M` and gather the sign.
  have hg0 : g ≠ 0 := by rintro rfl; simp [M] at hg
  have hF0 : F ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hF; omega
  have hA_ne : g.leadingCoeff ^ d * F.leadingCoeff * Rpq ^ M ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero d (leadingCoeff_ne_zero.mpr hg0))
      (leadingCoeff_ne_zero.mpr hF0))
      (pow_ne_zero M (resultant_ne_zero_of_isCoprime hp hq hcop))
  let s : K := (-1) ^ (M * d * (M * d - 1) / 2) * (-1) ^ (M * d) * (-1) ^ (M * d * c.natDegree) *
    ((-1) ^ (M * (M - 1) / 2)) ^ d * ((-1) ^ (d * d)) ^ (M * (M - 2))
  have hs : s = 1 ∨ s = -1 := by
    dsimp [s]
    simp only [← pow_mul, ← pow_add]
    exact neg_one_pow_eq_or K _
  refine ⟨s, hs, mul_left_cancel₀ hA_ne ?_⟩
  have hsq :
      ((-1 : K) ^ (M * d * (M * d - 1) / 2)) * ((-1 : K) ^ (M * d * (M * d - 1) / 2)) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  linear_combination (-1 : K) ^ (M * d * (M * d - 1) / 2) * h1 -
    g.leadingCoeff ^ d * F.leadingCoeff * Rpq ^ M * F.discr * hsq

/-- Jones–Manes iterated discriminant formula over a field $K$ under explicit degree hypotheses
$\deg p \le d$, $\deg q = d$, $\deg p_{n - 1} = d^{n - 1}$, $\deg p_n = d^n$, $d \ge 2$, $n \ge 2$,
coprimality of $p$ and $q$, and splitting of $W(p, q)$ in $K[X]$. -/
theorem discr_iterateP_of_natDegree_eq {d n : ℕ} {p q : K[X]} (hp : p.natDegree ≤ d)
    (hq : q.natDegree = d) (hcop : IsCoprime p q) (hd : 2 ≤ d) (hn : 2 ≤ n)
    (hp_prev : (iterateP d p q (n - 1)).natDegree = d ^ (n - 1))
    (hp_curr : (iterateP d p q n).natDegree = d ^ n) (hc : (wronskian p q).Splits) :
    ∃ s : K, (s = 1 ∨ s = -1) ∧ (iterateP d p q n).discr =
      s * (iterateP d p q n).leadingCoeff ^ (2 * d - 2 - (wronskian p q).natDegree) *
        q.leadingCoeff ^ (d ^ (n - 1) * (d - p.natDegree) * (d ^ (n - 1) - 2)) *
        (wronskian p q).leadingCoeff ^ (d ^ n) * (iterateP d p q (n - 1)).discr ^ d *
        (resultant q p) ^ (d ^ (n - 1) * (d ^ (n - 1) - 2)) *
        ((wronskian p q).roots.map (iterateP d p q n).eval).prod := by
  have hdn : d ^ (n - 1) * d = d ^ n := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hhom : homComp (d ^ (n - 1)) (iterateP d p q (n - 1)) p q = iterateP d p q n := by
    rw [← iterateP_succ' hp hq.le (n - 1), Nat.sub_add_cancel (by omega)]
  have h2_le_pow : 2 ≤ (iterateP d p q (n - 1)).natDegree := by
    rw [hp_prev]
    exact (pow_one d ▸ hd).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hF_deg :
      (homComp (iterateP d p q (n - 1)).natDegree (iterateP d p q (n - 1)) p q).natDegree =
        (iterateP d p q (n - 1)).natDegree * d := by rw [hp_prev, hhom, hp_curr, hdn]
  obtain ⟨s, hs, hdiscr⟩ := discr_homComp_of_splits h2_le_pow (by omega) hp hq hcop hF_deg hc
  exact ⟨s, hs, by rw [hp_prev, hhom, hdn] at hdiscr; exact hdiscr⟩

/-- Jones–Manes iterated discriminant formula over a field $K$ for a rational map pair $(p, q)$ of
formal degree $d \ge 2$ and $n \ge 2$ under nonvanishing top-degree coefficient hypotheses
$q_d \neq 0$, $[p_{n - 1}]_{d^{n - 1}} \neq 0$, and $[p_n]_{d^n} \neq 0$, when $W(p, q)$ splits in
$K[X]$. -/
theorem discr_iterateP_of_coeff_ne_zero {d n : ℕ} {p q : K[X]}
    (h : IsRationalMapPair d p q) (hd : 2 ≤ d) (hn : 2 ≤ n) (hqd : q.coeff d ≠ 0)
    (hprev : (iterateP d p q (n - 1)).coeff (d ^ (n - 1)) ≠ 0)
    (hcurr : (iterateP d p q n).coeff (d ^ n) ≠ 0) (hc : (wronskian p q).Splits) :
    ∃ s : K, (s = 1 ∨ s = -1) ∧ (iterateP d p q n).discr =
      s * (iterateP d p q n).leadingCoeff ^ (2 * d - 2 - (wronskian p q).natDegree) *
        q.leadingCoeff ^ (d ^ (n - 1) * (d - p.natDegree) * (d ^ (n - 1) - 2)) *
        (wronskian p q).leadingCoeff ^ (d ^ n) * (iterateP d p q (n - 1)).discr ^ d *
        (resultant q p) ^ (d ^ (n - 1) * (d ^ (n - 1) - 2)) *
        ((wronskian p q).roots.map (iterateP d p q n).eval).prod :=
  discr_iterateP_of_natDegree_eq h.natDegree_left_le
    (h.natDegree_right_eq_of_coeff_ne_zero hqd) h.isCoprime hd hn
    (le_antisymm (natDegree_iterateP_le d p q (n - 1)) (le_natDegree_of_ne_zero hprev))
    (le_antisymm (natDegree_iterateP_le d p q n) (le_natDegree_of_ne_zero hcurr)) hc

/-- Jones–Manes iterated discriminant formula over a field $K$ for a rational map pair $(p, q)$ of
formal degree $d \ge 2$ and $n \ge 2$ with $\phi(\infty) \neq \infty$,
$\phi^{[n - 1]}(\infty) \neq \iota(0)$, $\phi^{[n]}(\infty) \neq \iota(0)$ on $\mathbb{P}^1(K)$, and
$W(p, q)$ splitting in $K[X]$. -/
theorem discr_iterateP_of_splits {d n : ℕ} {p q : K[X]}
    (h : IsRationalMapPair d p q) (hd : 2 ≤ d) (hn : 2 ≤ n)
    (hinf : evalP1 K d p q P1.infty ≠ P1.infty)
    (hn1 : (evalP1 K d p q)^[n - 1] P1.infty ≠ P1.finite 0)
    (hn0 : (evalP1 K d p q)^[n] P1.infty ≠ P1.finite 0) (hc : (wronskian p q).Splits) :
    ∃ s : K, (s = 1 ∨ s = -1) ∧ (iterateP d p q n).discr =
      s * (iterateP d p q n).leadingCoeff ^ (2 * d - 2 - (wronskian p q).natDegree) *
        q.leadingCoeff ^ (d ^ (n - 1) * (d - p.natDegree) * (d ^ (n - 1) - 2)) *
        (wronskian p q).leadingCoeff ^ (d ^ n) * (iterateP d p q (n - 1)).discr ^ d *
        (resultant q p) ^ (d ^ (n - 1) * (d ^ (n - 1) - 2)) *
        ((wronskian p q).roots.map (iterateP d p q n).eval).prod :=
  discr_iterateP_of_natDegree_eq h.natDegree_left_le
    (h.natDegree_right_eq_of_evalP1_infty_ne_infty hinf) h.isCoprime hd hn
    (h.natDegree_iterateP_of_iterate_infty_ne_zero hn1)
    (h.natDegree_iterateP_of_iterate_infty_ne_zero hn0) hc

section AlgClosedExtension

variable {L : Type*} [Field L] [Algebra K L] [IsAlgClosed L]

/-- Jones–Manes iterated discriminant formula over any algebraically closed extension field $L/K$:
for a rational map pair $(p, q)$ of formal degree $d \ge 2$ over $K$ and $n \ge 2$ with
$\deg q = d$, $\deg p_{n - 1} = d^{n - 1}$, and $\deg p_n = d^n$, the base-changed iterate satisfies
the iterated discriminant identity over $L$. -/
theorem discr_iterateP_map_algClosed_of_natDegree_eq {d n : ℕ} {p q : K[X]}
    (h : IsRationalMapPair d p q) (hd : 2 ≤ d) (hn : 2 ≤ n) (hq : q.natDegree = d)
    (hp_prev : (iterateP d p q (n - 1)).natDegree = d ^ (n - 1))
    (hp_curr : (iterateP d p q n).natDegree = d ^ n) :
    ∃ s : L, (s = 1 ∨ s = -1) ∧ ((iterateP d p q n).map (algebraMap K L)).discr =
      s * ((iterateP d p q n).map (algebraMap K L)).leadingCoeff ^
          (2 * d - 2 - (wronskian (p.map (algebraMap K L)) (q.map (algebraMap K L))).natDegree) *
        (q.map (algebraMap K L)).leadingCoeff ^
          (d ^ (n - 1) * (d - (p.map (algebraMap K L)).natDegree) * (d ^ (n - 1) - 2)) *
        (wronskian (p.map (algebraMap K L)) (q.map (algebraMap K L))).leadingCoeff ^ (d ^ n) *
        ((iterateP d p q (n - 1)).map (algebraMap K L)).discr ^ d *
        (resultant (q.map (algebraMap K L)) (p.map (algebraMap K L))) ^
          (d ^ (n - 1) * (d ^ (n - 1) - 2)) *
        ((wronskian (p.map (algebraMap K L)) (q.map (algebraMap K L))).roots.map
          ((iterateP d p q n).map (algebraMap K L)).eval).prod := by
  let φ := algebraMap K L
  have hpL : (p.map φ).natDegree ≤ d := by simpa [natDegree_map] using h.natDegree_left_le
  have hqL : (q.map φ).natDegree = d := by simpa [natDegree_map] using hq
  have hp_prevL : (iterateP d (p.map φ) (q.map φ) (n - 1)).natDegree = d ^ (n - 1) := by
    rwa [← map_iterateP, natDegree_map]
  have hp_currL : (iterateP d (p.map φ) (q.map φ) n).natDegree = d ^ n := by
    rwa [← map_iterateP, natDegree_map]
  simpa [map_iterateP] using discr_iterateP_of_natDegree_eq hpL hqL
    (h.isCoprime.map (mapRingHom φ)) hd hn hp_prevL hp_currL (IsAlgClosed.splits _)

/-- Jones–Manes iterated discriminant formula over any algebraically closed extension field $L/K$
for a rational map pair $(p, q)$ of formal degree $d \ge 2$ over $K$ and $n \ge 2$ satisfying
$\phi(\infty) \neq \infty$, $\phi^{[n - 1]}(\infty) \neq \iota(0)$, and
$\phi^{[n]}(\infty) \neq \iota(0)$ on $\mathbb{P}^1(K)$. -/
theorem discr_iterateP_map_algClosed {d n : ℕ} {p q : K[X]}
    (h : IsRationalMapPair d p q) (hd : 2 ≤ d) (hn : 2 ≤ n)
    (hinf : evalP1 K d p q P1.infty ≠ P1.infty)
    (hn1 : (evalP1 K d p q)^[n - 1] P1.infty ≠ P1.finite 0)
    (hn0 : (evalP1 K d p q)^[n] P1.infty ≠ P1.finite 0) :
    ∃ s : L, (s = 1 ∨ s = -1) ∧ ((iterateP d p q n).map (algebraMap K L)).discr =
      s * ((iterateP d p q n).map (algebraMap K L)).leadingCoeff ^
          (2 * d - 2 - (wronskian (p.map (algebraMap K L)) (q.map (algebraMap K L))).natDegree) *
        (q.map (algebraMap K L)).leadingCoeff ^
          (d ^ (n - 1) * (d - (p.map (algebraMap K L)).natDegree) * (d ^ (n - 1) - 2)) *
        (wronskian (p.map (algebraMap K L)) (q.map (algebraMap K L))).leadingCoeff ^ (d ^ n) *
        ((iterateP d p q (n - 1)).map (algebraMap K L)).discr ^ d *
        (resultant (q.map (algebraMap K L)) (p.map (algebraMap K L))) ^
          (d ^ (n - 1) * (d ^ (n - 1) - 2)) *
        ((wronskian (p.map (algebraMap K L)) (q.map (algebraMap K L))).roots.map
          ((iterateP d p q n).map (algebraMap K L)).eval).prod :=
  discr_iterateP_map_algClosed_of_natDegree_eq h hd hn
    (h.natDegree_right_eq_of_evalP1_infty_ne_infty hinf)
    (h.natDegree_iterateP_of_iterate_infty_ne_zero hn1)
    (h.natDegree_iterateP_of_iterate_infty_ne_zero hn0)

end AlgClosedExtension

/-- First quadratic iterated discriminant formula for $\phi(x) = (x^2 + a)/x^2$: over a field $K$
with $2 \neq 0$, $a \neq 0$, $n \ge 2$, $\deg p_{n - 1} = 2^{n - 1}$, and $\deg p_n = 2^n$, there
exists $s \in \{1, -1\}$ such that $\mathrm{Disc}(p_n) = s \cdot 2^{2^n} a^{2^{2n - 1} - 2^n}
\mathrm{Disc}(p_{n - 1})^2 \ell(p_n) p_n(0)$. -/
theorem discr_iterateP_X_sq_add_C_X_sq {a : K} (h2 : (2 : K) ≠ 0) (ha : a ≠ 0) {n : ℕ}
    (hn : 2 ≤ n) (hp_prev : (iterateP 2 (X ^ 2 + C a) (X ^ 2) (n - 1)).natDegree = 2 ^ (n - 1))
    (hp_curr : (iterateP 2 (X ^ 2 + C a) (X ^ 2) n).natDegree = 2 ^ n) :
    ∃ s : K, (s = 1 ∨ s = -1) ∧ (iterateP 2 (X ^ 2 + C a) (X ^ 2) n).discr =
      s * 2 ^ (2 ^ n) * a ^ (2 ^ (2 * n - 1) - 2 ^ n) *
        (iterateP 2 (X ^ 2 + C a) (X ^ 2) (n - 1)).discr ^ 2 *
        (iterateP 2 (X ^ 2 + C a) (X ^ 2) n).leadingCoeff *
        (iterateP 2 (X ^ 2 + C a) (X ^ 2) n).eval 0 := by
  set p : K[X] := X ^ 2 + C a
  set q : K[X] := X ^ 2
  -- Step 1: Verify coprimality and Wronskian splitting data for `(X ^ 2 + C a, X ^ 2)`.
  have hp_deg : p.natDegree = 2 := natDegree_X_pow_add_C
  have hcop : IsCoprime p q := ⟨C a⁻¹, -C a⁻¹, by
    dsimp [p, q]
    calc C a⁻¹ * (X ^ 2 + C a) + -C a⁻¹ * X ^ 2 = C a⁻¹ * C a := by ring
      _ = 1 := by rw [← C_mul, inv_mul_cancel₀ ha, C_1]⟩
  have h2a : 2 * a ≠ 0 := mul_ne_zero h2 ha
  have hc_deg : (wronskian p q).natDegree = 1 := by
    rw [wronskian_X_sq_add_C_X_sq, natDegree_C_mul h2a, natDegree_X]
  have hc_lead : (wronskian p q).leadingCoeff = 2 * a := by
    rw [wronskian_X_sq_add_C_X_sq, leadingCoeff_C_mul_X]
  have hc_splits : (wronskian p q).Splits := by
    rw [wronskian_X_sq_add_C_X_sq]
    exact Splits.mul (Splits.C _) Splits.X
  have hc_roots : (wronskian p q).roots = {0} := by
    rw [wronskian_X_sq_add_C_X_sq, roots_C_mul _ h2a, roots_X]
  -- Step 2: Specialize the general iterated discriminant theorem at `d = 2`.
  obtain ⟨s, hs, hdiscr⟩ := discr_iterateP_of_natDegree_eq hp_deg.le (natDegree_X_pow 2) hcop
    le_rfl hn hp_prev hp_curr hc_splits
  rw [resultant_X_sq_X_sq_add_C a, hp_deg, hc_deg, hc_lead, hc_roots] at hdiscr
  -- Step 3: Simplify the exponent of `a` to `2 ^ (2 * n - 1) - 2 ^ n`.
  have h2n : 2 ^ (n - 1) * 2 = 2 ^ n := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hexp : 2 ^ n + 2 * (2 ^ (n - 1) * (2 ^ (n - 1) - 2)) = 2 ^ (2 * n - 1) - 2 ^ n := by
    have hle : 2 ≤ 2 ^ (n - 1) := Nat.le_self_pow (by omega) 2
    have hle2 : 2 ^ n ≤ 2 ^ (2 * n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hprod : 2 * (2 ^ (n - 1) * 2 ^ (n - 1)) = 2 ^ (2 * n - 1) := by
      rw [← pow_add, ← pow_succ', show (n - 1) + (n - 1) + 1 = 2 * n - 1 by omega]
    have hmul2 : 2 * (2 ^ (n - 1) * 2) = 2 * 2 ^ n := by rw [h2n]
    zify [hle, hle2] at hprod hmul2 ⊢
    linarith
  refine ⟨s, hs, ?_⟩
  rw [hdiscr, mul_pow 2 a (2 ^ n), ← pow_mul a 2, ← mul_assoc, ← mul_assoc]
  simp only [Nat.sub_self, mul_zero, zero_mul, pow_zero, mul_one, Multiset.map_singleton,
    Multiset.prod_singleton, show 2 * 2 - 2 - 1 = 1 from rfl, pow_one]
  rw [← hexp, pow_add]
  ring

/-- Second quadratic iterated discriminant formula for $\phi(x) = (x^2 + a)/x^2$: over a field $K$
with $2 \neq 0$, $a \neq 0$, $n \ge 2$, $\deg p_{n - 1} = 2^{n - 1}$, and $\deg p_n = 2^n$, there
exists $s \in \{1, -1\}$ such that $\mathrm{Disc}(p_n) = s \cdot 2^{2^n} a^{2^{2n - 1} - 2^{n - 1}}
\mathrm{Disc}(p_{n - 1})^2 \ell(p_n) \ell(p_{n - 1})$. -/
theorem discr_iterateP_X_sq_add_C_X_sq_leadingCoeff {a : K} (h2 : (2 : K) ≠ 0)
    (ha : a ≠ 0) {n : ℕ} (hn : 2 ≤ n)
    (hp_prev : (iterateP 2 (X ^ 2 + C a) (X ^ 2) (n - 1)).natDegree = 2 ^ (n - 1))
    (hp_curr : (iterateP 2 (X ^ 2 + C a) (X ^ 2) n).natDegree = 2 ^ n) :
    ∃ s : K, (s = 1 ∨ s = -1) ∧ (iterateP 2 (X ^ 2 + C a) (X ^ 2) n).discr =
      s * 2 ^ (2 ^ n) * a ^ (2 ^ (2 * n - 1) - 2 ^ (n - 1)) *
        (iterateP 2 (X ^ 2 + C a) (X ^ 2) (n - 1)).discr ^ 2 *
        (iterateP 2 (X ^ 2 + C a) (X ^ 2) n).leadingCoeff *
        (iterateP 2 (X ^ 2 + C a) (X ^ 2) (n - 1)).leadingCoeff := by
  obtain ⟨s, hs, hdiscr⟩ := discr_iterateP_X_sq_add_C_X_sq h2 ha hn hp_prev hp_curr
  refine ⟨s, hs, ?_⟩
  rw [hdiscr, eval_zero_iterateP_X_sq_add_C_X_sq (by omega) a, ← hp_prev, coeff_natDegree, hp_prev]
  have hexp : (2 ^ (2 * n - 1) - 2 ^ n) + 2 ^ (n - 1) = 2 ^ (2 * n - 1) - 2 ^ (n - 1) := by
    have h1 : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ, mul_two]
    have h2_le : 2 ^ n ≤ 2 ^ (2 * n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  rw [← hexp, pow_add]
  ring

end FieldDiscriminant

section RationalConcreteIterates

/-- Over $\mathbb{Q}$, the first iterate numerator $p_1(X)$ of $(X^2 + 1, X^2)$ at formal degree $2$
equals $X^2 + 1$. -/
lemma iterateP_one_X_sq_add_one_X_sq :
    iterateP 2 (X ^ 2 + C (1 : ℚ)) (X ^ 2) 1 = X ^ 2 + 1 := by
  rw [iterateP_one (natDegree_X_sq_add_C_le (1 : ℚ)) _, C_1]

/-- Over $\mathbb{Q}$, the first iterate numerator $p_1(X)$ of $(X^2 + 1, X^2)$ at formal degree $2$
has degree $2$. -/
lemma natDegree_iterateP_one_X_sq_add_one_X_sq :
    (iterateP 2 (X ^ 2 + C (1 : ℚ)) (X ^ 2) 1).natDegree = 2 := by
  rw [iterateP_one_X_sq_add_one_X_sq, ← C_1, natDegree_X_pow_add_C]

/-- Over $\mathbb{Q}$, the second iterate numerator $p_2(X)$ of $(X^2 + 1, X^2)$ at formal degree
$2$ equals $2 X^4 + 2 X^2 + 1$. -/
lemma iterateP_two_X_sq_add_one_X_sq :
    iterateP 2 (X ^ 2 + C (1 : ℚ)) (X ^ 2) 2 = 2 * X ^ 4 + 2 * X ^ 2 + 1 := by
  have hq1 : iterateQ 2 (X ^ 2 + C (1 : ℚ)) (X ^ 2) 1 = X ^ 2 :=
    iterateQ_one _ (natDegree_X_pow_le 2)
  rw [iterateP_succ, iterateP_one_X_sq_add_one_X_sq, hq1, homComp_add, homComp_X_pow le_rfl,
    homComp_C, C_1]
  ring

/-- Over $\mathbb{Q}$, the second iterate numerator $p_2(X)$ of $(X^2 + 1, X^2)$ at formal degree
$2$ has degree $4$. -/
lemma natDegree_iterateP_two_X_sq_add_one_X_sq :
    (iterateP 2 (X ^ 2 + C (1 : ℚ)) (X ^ 2) 2).natDegree = 4 := by
  have h24 : (2 * X ^ 4 : ℚ[X]).natDegree = 4 := by
    rw [← C_ofNat, natDegree_C_mul (by norm_num : (2 : ℚ) ≠ 0), natDegree_X_pow]
  have h22 : (2 * X ^ 2 : ℚ[X]).natDegree = 2 := by
    rw [← C_ofNat, natDegree_C_mul (by norm_num : (2 : ℚ) ≠ 0), natDegree_X_pow]
  have h242 : (2 * X ^ 4 + 2 * X ^ 2 : ℚ[X]).natDegree = 4 := by
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> [exact h24; omega]
  rw [iterateP_two_X_sq_add_one_X_sq, natDegree_add_eq_left_of_natDegree_lt]
  · exact h242
  · rw [natDegree_one, h242]; decide

/-- Over $\mathbb{Q}$, the first two iterate numerators $p_1, p_2$ of $(X^2 + 1, X^2)$ satisfy
$\mathrm{Disc}(p_2) = 16 s \, \mathrm{Disc}(p_1)^2 \ell(p_2) \ell(p_1)$ for some
$s \in \{1, -1\}$. -/
lemma exists_discr_iterateP_two_X_sq_add_one_X_sq :
    ∃ s : ℚ, (s = 1 ∨ s = -1) ∧ (iterateP 2 (X ^ 2 + C (1 : ℚ)) (X ^ 2) 2).discr =
      s * 16 * (iterateP 2 (X ^ 2 + C (1 : ℚ)) (X ^ 2) 1).discr ^ 2 *
        (iterateP 2 (X ^ 2 + C (1 : ℚ)) (X ^ 2) 2).leadingCoeff *
        (iterateP 2 (X ^ 2 + C (1 : ℚ)) (X ^ 2) 1).leadingCoeff := by
  obtain ⟨s, hs, h⟩ := discr_iterateP_X_sq_add_C_X_sq_leadingCoeff (by norm_num : (2 : ℚ) ≠ 0)
    one_ne_zero (le_refl 2) natDegree_iterateP_one_X_sq_add_one_X_sq
    natDegree_iterateP_two_X_sq_add_one_X_sq
  exact ⟨s, hs, by rw [h]; norm_num⟩

end RationalConcreteIterates

end PaperLib.Dynamics.Polynomial
