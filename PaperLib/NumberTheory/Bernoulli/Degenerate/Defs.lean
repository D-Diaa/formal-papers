module

public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import Mathlib.NumberTheory.Bernoulli

/-!
# Degenerate Bernoulli Numbers, Repunit Polynomials, and Generalized Factorial Sums

This module develops the algebraic and formal power-series foundations for Carlitz's degenerate
Bernoulli numbers and polynomials, repunit geometric-sum polynomials, and Young's generalized
factorial power sums under standard Lean axioms:

1. **Repunit geometric-sum polynomials (`PaperLib.Polynomial.repunitPoly`)**: polymorphic
   definition $\Psi_m(X) = \sum_{j=0}^{m-1} X^j \in R[X]$ over any semiring $R$, coefficients,
   evaluations, base-change compatibility, monicity and degree, formal derivative identities,
   cyclotomic factorizations $(X - 1)\Psi_m(X) = X^m - 1$ and $(1 - X)\Psi_m(X) = 1 - X^m$,
   logarithmic derivative relation $X \Psi_m'(X)(X - 1) + X \Psi_m(X) = m X^m$, and the exact
   Euclidean monomial remainder formula $X^j \bmod \Psi_m(X)$ over commutative rings for $m \ge 2$.
2. **Generalized factorial power sums and Young's generating identity**: reciprocal field scaling
   `PaperLib.Ring.pow_mul_degenerateDescFactorial_inv` of `degenerateDescFactorial`, Pochhammer
   reflection `PaperLib.Polynomial.descPochhammer_eval_neg_eq_ascPochhammer`, integer-exponent
   specializations `PaperLib.PowerSeries.degExp_natCast` and
   `PaperLib.PowerSeries.degExp_natCast_mul` of `PowerSeries.degExp`, degenerate and scaled
   factorial power sums `PaperLib.Ring.degFactorialSum` and `PaperLib.Ring.scaledDegFactorialSum`,
   Young's exponential generating identity
   `PaperLib.PowerSeries.degExp_sub_one_mul_mk_degFactorialSum`, and the repunit Taylor expansion
   `PaperLib.PowerSeries.coe_repunitPoly_comp_one_sub_X_pow`.
3. **Carlitz degenerate Bernoulli series, numbers, polynomials, and scaled variant**: the
   invertible divided-difference denominator `PaperLib.PowerSeries.degBernoulliDenom`, its inverse
   `PaperLib.PowerSeries.degBernoulliSeries`, Carlitz's degenerate Bernoulli numbers
   `PaperLib.Ring.degBernoulli` and polynomials `PaperLib.Ring.degBernoulliPoly` over arbitrary
   commutative $\mathbb{Q}$-algebras, the scaled rational numbers
   `PaperLib.Ring.scaledDegBernoulli`, initial and boundary evaluations, and the repunit rational
   generating series identities in $\mathbb{Q}\llbracket X \rrbracket$.

## Main definitions

- `PaperLib.Polynomial.repunitPoly`: the $m$-th repunit geometric-sum polynomial
  $\Psi_m(X) = \sum_{j=0}^{m-1} X^j \in R[X]$ over any semiring $R$.
- `PaperLib.Ring.degFactorialSum`: generalized degenerate factorial power sum
  $\sigma_k(\lambda, a) = \sum_{i=0}^a (i)_{k, \lambda}$.
- `PaperLib.Ring.scaledDegFactorialSum`: scaled falling-factorial power sum
  $\widetilde{\sigma}_k(\lambda, a) = \sum_{i=0}^a (\lambda i)_k$.
- `PaperLib.PowerSeries.degBernoulliDenom`, `PaperLib.PowerSeries.degBernoulliSeries`: the
  divided-difference denominator series $\Delta_\lambda(X)$ and its formal inverse
  $\mathcal{B}_\lambda(X) = \Delta_\lambda(X)^{-1}$.
- `PaperLib.Ring.degBernoulli`, `PaperLib.Ring.degBernoulliPoly`: Carlitz's degenerate Bernoulli
  numbers $\beta_k(\lambda)$ and polynomials $\beta_k(\lambda, x)$ over any commutative
  $\mathbb{Q}$-algebra.
- `PaperLib.Ring.scaledDegBernoulli`: scaled rational degenerate Bernoulli numbers
  $\widetilde{\beta}_k(m) \in \mathbb{Q}$.

## Main results

- `PaperLib.Polynomial.X_sub_one_mul_repunitPoly`,
  `PaperLib.Polynomial.one_sub_X_mul_repunitPoly`,
  `PaperLib.Polynomial.X_mul_derivative_repunitPoly_mul_X_sub_one`,
  `PaperLib.Polynomial.X_pow_modByMonic_repunitPoly`: cyclotomic factorizations, logarithmic
  derivative identity, and exact Euclidean monomial reduction modulo $\Psi_m(X)$.
- `PaperLib.Ring.pow_mul_degenerateDescFactorial_inv`,
  `PaperLib.Polynomial.descPochhammer_eval_neg_eq_ascPochhammer`,
  `PaperLib.PowerSeries.degExp_natCast`, `PaperLib.PowerSeries.degExp_natCast_mul`,
  `PaperLib.Ring.pow_mul_degFactorialSum_inv`,
  `PaperLib.PowerSeries.degExp_sub_one_mul_mk_degFactorialSum`,
  `PaperLib.PowerSeries.coe_repunitPoly_comp_one_sub_X_pow`: reciprocal scaling, Pochhammer
  reflection, Young's exponential generating function identity, and the repunit Taylor expansion.
- `PaperLib.PowerSeries.degExp_sub_one_mul_degBernoulliSeries`,
  `PaperLib.PowerSeries.coeff_degBernoulliSeries`, `PaperLib.Ring.degBernoulliPoly_eq_sum`,
  `PaperLib.PowerSeries.coe_repunitPoly_comp_one_add_X_mul_scaledDegBernoulli`,
  `PaperLib.PowerSeries.coe_repunitPoly_comp_one_sub_X_mul_scaledDegBernoulli`: Carlitz generating
  series equations, Cauchy binomial expansion, and repunit rational generating identities.

## References

- L. Carlitz, *A degenerate Staudt-Clausen theorem*, Archiv der Mathematik 7 (1956), 28–33.
- L. Comtet, *Advanced Combinatorics*, Springer, 1974, `doi:10.1007/978-94-010-2196-8`.
- F. T. Howard, *Explicit formulas for degenerate Bernoulli numbers*, Discrete Mathematics 162
  (1996), 175–185, `doi:10.1016/0012-365x(95)00284-4`.
- R. P. Stanley, *Enumerative Combinatorics*, Cambridge University Press, 1997,
  `doi:10.1017/cbo9780511805967`.
- P. T. Young, *Degenerate Bernoulli polynomials, generalized factorial sums, and their
  applications*, Journal of Number Theory (2007), `doi:10.1016/j.jnt.2007.02.007`.
-/

public section

open Finset _root_.Polynomial
open scoped _root_.PowerSeries

/-! ### Repunit geometric-sum polynomials and monomial reduction -/

namespace PaperLib.Polynomial

section Semiring

variable (R : Type*) [Semiring R]

/-- The $m$-th repunit geometric-sum polynomial $\Psi_m(X) = \sum_{j=0}^{m-1} X^j \in R[X]$ over a
semiring $R$. -/
noncomputable def repunitPoly (m : ℕ) : R[X] :=
  ∑ j ∈ Finset.range m, X ^ j

/-- Definitional expansion of `PaperLib.Polynomial.repunitPoly`. -/
theorem repunitPoly_def (m : ℕ) : repunitPoly R m = ∑ j ∈ Finset.range m, X ^ j := by rfl

@[simp, grind =] theorem repunitPoly_zero : repunitPoly R 0 = 0 := by simp [repunitPoly_def]

@[simp, grind =] theorem repunitPoly_one : repunitPoly R 1 = 1 := by simp [repunitPoly_def]

/-- Step recurrence $\Psi_{m+1}(X) = \Psi_m(X) + X^m$. -/
theorem repunitPoly_succ (m : ℕ) : repunitPoly R (m + 1) = repunitPoly R m + X ^ m :=
  Finset.sum_range_succ (fun j ↦ (X : R[X]) ^ j) m

@[simp, grind =] theorem coeff_repunitPoly (m k : ℕ) :
    (repunitPoly R m).coeff k = if k < m then 1 else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [repunitPoly_succ, coeff_add, ih, coeff_X_pow]
    rcases lt_trichotomy k m with hlt | rfl | hgt
    · rw [ite_eq_left hlt, ite_eq_right (by omega), ite_eq_left (by omega), add_zero]
    · simp
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), add_zero]

/-- Formal derivative $\Psi_m'(X) = \sum_{j=0}^{m-1} j X^{j-1}$ over any semiring $R$. -/
theorem derivative_repunitPoly (m : ℕ) :
    (repunitPoly R m).derivative = ∑ j ∈ Finset.range m, (j : R) • X ^ (j - 1) := by
  rw [repunitPoly_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases j with
  | zero => simp
  | succ j => rw [derivative_X_pow, Nat.add_sub_cancel, _root_.Polynomial.smul_eq_C_mul]

/-- Logarithmic-numerator derivative $X \Psi_m'(X) = \sum_{j=0}^{m-1} j X^j$ over any semiring
$R$. -/
theorem X_mul_derivative_repunitPoly (m : ℕ) :
    X * (repunitPoly R m).derivative = ∑ j ∈ Finset.range m, (j : R) • X ^ j := by
  rw [derivative_repunitPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases j with
  | zero => simp
  | succ j =>
    rw [Nat.add_sub_cancel, _root_.Polynomial.smul_eq_C_mul, _root_.Polynomial.smul_eq_C_mul,
      ← mul_assoc, X_mul_C, mul_assoc, ← pow_succ']

variable {R}

/-- Evaluation of `PaperLib.Polynomial.repunitPoly R m` at $x \in R$ equals
$\sum_{j=0}^{m-1} x^j$. -/
theorem eval_repunitPoly (m : ℕ) (x : R) :
    (repunitPoly R m).eval x = ∑ j ∈ Finset.range m, x ^ j := by
  induction m with
  | zero => simp
  | succ m ih => rw [repunitPoly_succ, eval_add, ih, eval_X_pow, Finset.sum_range_succ]

variable (R) in
@[simp, grind =] theorem eval_repunitPoly_one (m : ℕ) :
    (repunitPoly R m).eval 1 = m := by simp [eval_repunitPoly]

@[simp, grind =] theorem map_repunitPoly {S : Type*} [Semiring S] (f : R →+* S) (m : ℕ) :
    (repunitPoly R m).map f = repunitPoly S m := by
  simp [repunitPoly_def, _root_.Polynomial.map_sum]

/-- Over a nontrivial semiring $R$, $\deg \Psi_m(X) = m - 1$ for every $m \ge 1$. -/
theorem natDegree_repunitPoly [Nontrivial R] {m : ℕ} (hm : 1 ≤ m) :
    (repunitPoly R m).natDegree = m - 1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_repunitPoly, ite_eq_right (by omega)]
  · rw [coeff_repunitPoly, ite_eq_left (by omega)]
    exact one_ne_zero

/-- Over a nontrivial semiring $R$, `(repunitPoly R m).degree = m - 1` for $m \ge 1$. -/
theorem degree_repunitPoly [Nontrivial R] {m : ℕ} (hm : 1 ≤ m) :
    (repunitPoly R m).degree = (m - 1 : ℕ) := by
  have hne : repunitPoly R m ≠ 0 := by
    intro h0
    have hc := congr_arg (fun p : R[X] ↦ p.coeff (m - 1)) h0
    rw [coeff_repunitPoly, ite_eq_left (by omega), coeff_zero] at hc
    exact one_ne_zero hc
  rw [degree_eq_natDegree hne, natDegree_repunitPoly hm]

/-- Over a nontrivial semiring $R$, `repunitPoly R m` is nonzero for $m \ge 1$. -/
theorem repunitPoly_ne_zero [Nontrivial R] {m : ℕ} (hm : 1 ≤ m) :
    repunitPoly R m ≠ 0 := by
  intro h0
  have hc := congr_arg (fun p : R[X] ↦ p.coeff (m - 1)) h0
  rw [coeff_repunitPoly, ite_eq_left (by omega), coeff_zero] at hc
  exact one_ne_zero hc

/-- For every $m \ge 1$, `repunitPoly R m` is monic over any semiring $R$. -/
theorem monic_repunitPoly {m : ℕ} (hm : 1 ≤ m) : (repunitPoly R m).Monic := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact Subsingleton.elim _ _
  · rw [Monic.def, leadingCoeff, natDegree_repunitPoly hm, coeff_repunitPoly,
      ite_eq_left (by omega)]

end Semiring

section Ring

variable (R : Type*) [Ring R]

/-- Left cyclotomic factorization $(X - 1)\Psi_m(X) = X^m - 1$ over any ring $R$. -/
theorem X_sub_one_mul_repunitPoly (m : ℕ) :
    (X - 1) * repunitPoly R m = X ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [repunitPoly_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ', sub_add_sub_cancel']

/-- Right cyclotomic factorization $\Psi_m(X)(X - 1) = X^m - 1$ over any ring $R$. -/
theorem repunitPoly_mul_X_sub_one (m : ℕ) :
    repunitPoly R m * (X - 1) = X ^ m - 1 := by
  rw [repunitPoly_def]
  exact geom_sum_mul X m

/-- Left descending cyclotomic factorization $(1 - X)\Psi_m(X) = 1 - X^m$ over any ring $R$. -/
theorem one_sub_X_mul_repunitPoly (m : ℕ) :
    (1 - X) * repunitPoly R m = 1 - X ^ m := by
  have h : (1 - X : R[X]) = -(X - 1) := by abel
  rw [h, neg_mul, X_sub_one_mul_repunitPoly, neg_sub]

/-- Right descending cyclotomic factorization $\Psi_m(X)(1 - X) = 1 - X^m$ over any ring $R$. -/
theorem repunitPoly_mul_one_sub_X (m : ℕ) :
    repunitPoly R m * (1 - X) = 1 - X ^ m := by
  have h : (1 - X : R[X]) = -(X - 1) := by abel
  rw [h, mul_neg, repunitPoly_mul_X_sub_one, neg_sub]

/-- Logarithmic derivative identity $X \Psi_m'(X)(X - 1) + X \Psi_m(X) = m X^m$ over any ring
$R$. -/
theorem X_mul_derivative_repunitPoly_mul_X_sub_one (m : ℕ) :
    X * (repunitPoly R m).derivative * (X - 1) + X * repunitPoly R m = (m : R) • X ^ m := by
  rw [X_mul_derivative_repunitPoly]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, repunitPoly_succ, add_mul, mul_add, ← pow_succ']
    have hcomm : ((m : R) • (X : R[X]) ^ m) * (X - 1) =
        (m : R) • (X ^ (m + 1) - X ^ m) := by
      rw [_root_.Polynomial.smul_eq_C_mul, _root_.Polynomial.smul_eq_C_mul, mul_assoc, mul_sub,
        ← pow_succ, mul_one]
    have hstep :
        (∑ j ∈ Finset.range m, (j : R) • (X : R[X]) ^ j) * (X - 1) +
            ((m : R) • X ^ m) * (X - 1) + (X * repunitPoly R m + X ^ (m + 1)) =
          ((∑ j ∈ Finset.range m, (j : R) • X ^ j) * (X - 1) + X * repunitPoly R m) +
            ((m : R) • X ^ m) * (X - 1) + X ^ (m + 1) := by abel
    rw [hstep, ih, hcomm, smul_sub, add_sub_cancel, Nat.cast_succ, add_smul, one_smul]

variable {R} in
/-- Reflection identity $(-r)_k = (-1)^k \langle r \rangle_k$ relating evaluations of
`descPochhammer` and `ascPochhammer` over any ring $R$. -/
theorem descPochhammer_eval_neg_eq_ascPochhammer (r : R) (k : ℕ) :
    (descPochhammer R k).eval (-r) = (-1) ^ k * (ascPochhammer R k).eval r := by
  have h1 := ascPochhammer_eval_neg_eq_descPochhammer R (-r) k
  rw [neg_neg] at h1
  have hinv : ∀ n : ℕ, (x : R) → (-1 : R) ^ n * ((-1 : R) ^ n * x) = x := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ihn =>
      intro x
      rw [pow_succ', neg_one_mul, neg_mul, neg_mul, mul_neg, neg_neg, ihn]
  rw [h1, hinv]

end Ring

section ModByMonic

/-- Exact Euclidean monomial remainder modulo $\Psi_m(X)$ over any commutative ring $R$ for
$m \ge 2$: $X^j \bmod \Psi_m(X) = -\sum_{i=0}^{m-2} X^i$ if $j \bmod m = m - 1$, and $X^{j \bmod m}$
otherwise. -/
theorem X_pow_modByMonic_repunitPoly {R : Type*} [CommRing R] {m : ℕ} (hm : 2 ≤ m) (j : ℕ) :
    (X ^ j : R[X]) %ₘ repunitPoly R m =
      if j % m = m - 1 then -∑ i ∈ Finset.range (m - 1), X ^ i else X ^ (j % m) := by
  have hm1 : 1 ≤ m := by omega
  have hm_sub : 1 ≤ m - 1 := by omega
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact Subsingleton.elim _ _
  · have hmon : (repunitPoly R m).Monic := monic_repunitPoly hm1
    have hdeg_psi : (repunitPoly R m).degree = (m - 1 : ℕ) := degree_repunitPoly hm1
    set u := j % m
    have hu_lt : u < m := Nat.mod_lt j (by omega)
    have hdvd_base : repunitPoly R m ∣ (X ^ j - X ^ u : R[X]) := by
      have hj_eq : j = m * (j / m) + u := (Nat.div_add_mod j m).symm
      have hdvd_m : repunitPoly R m ∣ (X ^ m - 1 : R[X]) :=
        ⟨X - 1, (repunitPoly_mul_X_sub_one R m).symm⟩
      have hdvd_pow : (X ^ m - 1 : R[X]) ∣ ((X ^ m) ^ (j / m) - 1 ^ (j / m)) :=
        sub_dvd_pow_sub_pow (X ^ m) 1 (j / m)
      have hdvd_md : repunitPoly R m ∣ (X ^ (m * (j / m)) - 1 : R[X]) := by
        rw [pow_mul, ← one_pow (j / m)]
        exact dvd_trans hdvd_m hdvd_pow
      have hmul : (X ^ j - X ^ u : R[X]) = X ^ u * (X ^ (m * (j / m)) - 1) := by
        conv_lhs => rw [hj_eq]
        rw [pow_add, mul_sub, mul_one, mul_comm]
      rw [hmul]
      exact dvd_mul_of_dvd_right hdvd_md (X ^ u)
    by_cases hu : u = m - 1
    · rw [ite_eq_left hu]
      set r : R[X] := -∑ i ∈ Finset.range (m - 1), X ^ i
      have hr_eq : r = -repunitPoly R (m - 1) := by rw [repunitPoly_def]
      have hlt_sub : m - 1 - 1 < m - 1 := by omega
      have hr_deg : r.degree < (repunitPoly R m).degree := by
        rw [hr_eq, degree_neg, degree_repunitPoly hm_sub, hdeg_psi]
        exact WithBot.coe_lt_coe.mpr hlt_sub
      have hdvd_r : repunitPoly R m ∣ (X ^ j - r) := by
        have hsum : (X ^ u - r : R[X]) = repunitPoly R m := by
          rw [hu, hr_eq, sub_neg_eq_add, add_comm, ← repunitPoly_succ R (m - 1),
            Nat.sub_add_cancel hm1]
        have hsplit : (X ^ j - r : R[X]) = (X ^ j - X ^ u) + (X ^ u - r) := by ring
        rw [hsplit, hsum]
        exact dvd_add hdvd_base dvd_rfl
      obtain ⟨q, hq⟩ := hdvd_r
      have hdecomp : r + repunitPoly R m * q = X ^ j := by linear_combination -hq
      exact (div_modByMonic_unique q r hmon ⟨hdecomp, hr_deg⟩).2
    · rw [ite_eq_right hu]
      have hu_lt' : u < m - 1 := by omega
      have hu_deg : (X ^ u : R[X]).degree < (repunitPoly R m).degree := by
        rw [degree_X_pow, hdeg_psi]
        exact WithBot.coe_lt_coe.mpr hu_lt'
      obtain ⟨q, hq⟩ := hdvd_base
      have hdecomp : (X ^ u : R[X]) + repunitPoly R m * q = X ^ j := by linear_combination -hq
      exact (div_modByMonic_unique q (X ^ u) hmon ⟨hdecomp, hu_deg⟩).2

end ModByMonic

end PaperLib.Polynomial

/-! ### Reciprocal scaling, generalized factorial sums, and Young's EGF identity -/

namespace PaperLib.Ring

/-- Over any field $K$, for $\lambda \ne 0$, reciprocal-parameter scaling identifies
$\lambda^k (r)_{k, \lambda^{-1}}$ with the falling Pochhammer evaluation $(\lambda r)_k$. -/
theorem pow_mul_degenerateDescFactorial_inv {K : Type*} [Field K] {lam : K} (hlam : lam ≠ 0)
    (r : K) (k : ℕ) :
    lam ^ k * degenerateDescFactorial lam⁻¹ r k = (descPochhammer K k).eval (lam * r) := by
  rw [pow_mul_degenerateDescFactorial, mul_inv_cancel₀ hlam, degenerateDescFactorial_one_left]

end PaperLib.Ring

namespace PaperLib.PowerSeries

section DegExpSpecializations

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Self-parameter identity $e_\lambda^\lambda(X) = 1 + \lambda X$ in $R\llbracket X \rrbracket$. -/
theorem degExp_self (lam : R) :
    _root_.PowerSeries.degExp lam lam = 1 + _root_.PowerSeries.C lam * _root_.PowerSeries.X := by
  ext k
  rcases k with _ | _ | k
  · simp
  · simp
  · have hvanish : degenerateDescFactorial lam lam (k + 2) = 0 := by
      rw [degenerateDescFactorial_def]
      refine Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 1 < k + 2)) ?_
      simp
    simp [_root_.PowerSeries.coeff_degExp, hvanish]

/-- Natural-number exponent identity $e_\lambda^m(X) = (e_\lambda^1(X))^m$ in
$R\llbracket X \rrbracket$. -/
theorem degExp_natCast (lam : R) (m : ℕ) :
    _root_.PowerSeries.degExp lam (m : R) = _root_.PowerSeries.degExp lam 1 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, _root_.PowerSeries.degExp_add, ih, pow_succ]

/-- Integer-multiple specialization $e_\lambda^{m\lambda}(X) = (1 + \lambda X)^m$ in
$R\llbracket X \rrbracket$. -/
theorem degExp_natCast_mul (lam : R) (m : ℕ) :
    _root_.PowerSeries.degExp lam ((m : R) * lam) =
      (1 + _root_.PowerSeries.C lam * _root_.PowerSeries.X) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, add_mul, one_mul, _root_.PowerSeries.degExp_add, ih, degExp_self, pow_succ]

end DegExpSpecializations

end PaperLib.PowerSeries

namespace PaperLib.Ring

section FactorialSums

variable {R : Type*} [CommRing R]

/-- Generalized degenerate factorial power sum
$\sigma_k(\lambda, a) = \sum_{i=0}^a (i)_{k, \lambda}$ in a commutative ring $R$. -/
def degFactorialSum (lam : R) (a k : ℕ) : R :=
  ∑ i ∈ Finset.range (a + 1), degenerateDescFactorial lam (i : R) k

/-- Definitional expansion of `PaperLib.Ring.degFactorialSum`. -/
theorem degFactorialSum_def (lam : R) (a k : ℕ) :
    degFactorialSum lam a k =
      ∑ i ∈ Finset.range (a + 1), degenerateDescFactorial lam (i : R) k := by rfl

@[simp, grind =] theorem degFactorialSum_zero_left (lam : R) (k : ℕ) :
    degFactorialSum lam 0 k = if k = 0 then 1 else 0 := by cases k <;> simp [degFactorialSum_def]

@[simp, grind =] theorem degFactorialSum_zero_right (lam : R) (a : ℕ) :
    degFactorialSum lam a 0 = (a : R) + 1 := by simp [degFactorialSum_def]

/-- Step recurrence $\sigma_k(\lambda, a + 1) = \sigma_k(\lambda, a) + (a + 1)_{k, \lambda}$. -/
theorem degFactorialSum_succ_left (lam : R) (a k : ℕ) :
    degFactorialSum lam (a + 1) k =
      degFactorialSum lam a k + degenerateDescFactorial lam ((a : R) + 1) k := by
  rw [degFactorialSum_def, Finset.sum_range_succ, ← degFactorialSum_def, Nat.cast_succ]

@[simp, grind =] theorem map_degFactorialSum {S : Type*} [CommRing S] (f : R →+* S) (lam : R)
    (a k : ℕ) : f (degFactorialSum lam a k) = degFactorialSum (f lam) a k := by
  simp [degFactorialSum_def, map_sum, RingHom.map_degenerateDescFactorial]

/-- Scaled falling-factorial power sum
$\widetilde{\sigma}_k(\lambda, a) = \sum_{i=0}^a (\lambda i)_k$ in a commutative ring $R$. -/
noncomputable def scaledDegFactorialSum (lam : R) (a k : ℕ) : R :=
  ∑ i ∈ Finset.range (a + 1), (descPochhammer R k).eval (lam * (i : R))

/-- Definitional expansion of `PaperLib.Ring.scaledDegFactorialSum`. -/
theorem scaledDegFactorialSum_def (lam : R) (a k : ℕ) :
    scaledDegFactorialSum lam a k =
      ∑ i ∈ Finset.range (a + 1), (descPochhammer R k).eval (lam * (i : R)) := by rfl

@[simp, grind =] theorem scaledDegFactorialSum_zero_left (lam : R) (k : ℕ) :
    scaledDegFactorialSum lam 0 k = if k = 0 then 1 else 0 := by
  cases k <;> simp [scaledDegFactorialSum_def]

@[simp, grind =] theorem scaledDegFactorialSum_zero_right (lam : R) (a : ℕ) :
    scaledDegFactorialSum lam a 0 = (a : R) + 1 := by simp [scaledDegFactorialSum_def]

/-- Step recurrence $\widetilde{\sigma}_k(\lambda, a + 1) = \widetilde{\sigma}_k(\lambda, a) +
(\lambda(a + 1))_k$. -/
theorem scaledDegFactorialSum_succ_left (lam : R) (a k : ℕ) :
    scaledDegFactorialSum lam (a + 1) k =
      scaledDegFactorialSum lam a k + (descPochhammer R k).eval (lam * ((a : R) + 1)) := by
  rw [scaledDegFactorialSum_def, Finset.sum_range_succ, ← scaledDegFactorialSum_def, Nat.cast_succ]

@[simp, grind =] theorem map_scaledDegFactorialSum {S : Type*} [CommRing S] (f : R →+* S)
    (lam : R) (a k : ℕ) :
    f (scaledDegFactorialSum lam a k) = scaledDegFactorialSum (f lam) a k := by
  rw [scaledDegFactorialSum_def, scaledDegFactorialSum_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← _root_.Polynomial.eval_map_apply, descPochhammer_map, map_mul, map_natCast]

@[simp, grind =] theorem scaledDegFactorialSum_one (a k : ℕ) :
    scaledDegFactorialSum (1 : R) a k = degFactorialSum (1 : R) a k := by
  simp [scaledDegFactorialSum_def, degFactorialSum_def]

/-- Over a field $K$, reciprocal scaling gives
$\lambda^k \sigma_k(\lambda^{-1}, a) = \widetilde{\sigma}_k(\lambda, a)$ for $\lambda \ne 0$. -/
theorem pow_mul_degFactorialSum_inv {K : Type*} [Field K] {lam : K} (hlam : lam ≠ 0) (a k : ℕ) :
    lam ^ k * degFactorialSum lam⁻¹ a k = scaledDegFactorialSum lam a k := by
  rw [degFactorialSum_def, scaledDegFactorialSum_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ pow_mul_degenerateDescFactorial_inv hlam (i : K) k

end FactorialSums

end PaperLib.Ring

namespace PaperLib.PowerSeries

private lemma rescale_C_apply {R : Type*} [CommSemiring R] (c a : R) :
    _root_.PowerSeries.rescale c (_root_.PowerSeries.C a) = _root_.PowerSeries.C a := by
  ext n; cases n <;> simp

private lemma coe_sum_range_polynomial {R : Type*} [Semiring R] (m : ℕ) (f : ℕ → R[X]) :
    ((∑ i ∈ Finset.range m, f i : R[X]) : R⟦X⟧) = ∑ i ∈ Finset.range m, (f i : R⟦X⟧) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, _root_.Polynomial.coe_add, ih, Finset.sum_range_succ]

/-- **Young's exponential generating function identity**: over any commutative $\mathbb{Q}$-algebra
$R$, $(e_\lambda^1(X) - 1) \sum_{k=0}^\infty \sigma_k(\lambda, a) \frac{X^k}{k!} =
e_\lambda^{a+1}(X) - 1$. -/
theorem degExp_sub_one_mul_mk_degFactorialSum {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) (a : ℕ) :
    (_root_.PowerSeries.degExp lam 1 - 1) *
        (_root_.PowerSeries.mk fun k ↦
          algebraMap ℚ R ((k.factorial : ℚ)⁻¹) * PaperLib.Ring.degFactorialSum lam a k) =
      _root_.PowerSeries.degExp lam ((a : R) + 1) - 1 := by
  have hsum :
      (_root_.PowerSeries.mk fun k ↦
          algebraMap ℚ R ((k.factorial : ℚ)⁻¹) * PaperLib.Ring.degFactorialSum lam a k) =
        ∑ i ∈ Finset.range (a + 1), _root_.PowerSeries.degExp lam 1 ^ i := by
    ext k
    simp only [_root_.PowerSeries.coeff_mk, PaperLib.Ring.degFactorialSum_def, Finset.mul_sum,
      map_sum, ← degExp_natCast, _root_.PowerSeries.coeff_degExp, Algebra.smul_def]
  rw [hsum, mul_comm, geom_sum_mul, ← degExp_natCast, Nat.cast_succ]

/-- Repunit Taylor expansion in $\mathbb{Q}\llbracket X \rrbracket$: for $n \ge 1$ and $a \ge 1$,
$\Psi_a((1 - X)^n) = \sum_{k=0}^\infty (-1)^k \widetilde{\sigma}_k(n, a - 1) \frac{X^k}{k!}$. -/
theorem coe_repunitPoly_comp_one_sub_X_pow {n a : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a) :
    (((PaperLib.Polynomial.repunitPoly ℚ a).comp ((1 - _root_.Polynomial.X) ^ n) : ℚ[X]) : ℚ⟦X⟧) =
      _root_.PowerSeries.mk fun k ↦
        (-1 : ℚ) ^ k * PaperLib.Ring.scaledDegFactorialSum (n : ℚ) (a - 1) k /
          (k.factorial : ℚ) := by
  have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ha_eq : a - 1 + 1 = a := Nat.sub_add_cancel ha
  have hterm : ∀ i : ℕ,
      ((1 - _root_.PowerSeries.X : ℚ⟦X⟧) ^ n) ^ i =
        _root_.PowerSeries.rescale (-(n : ℚ)) (_root_.PowerSeries.degExp ((n : ℚ)⁻¹) (i : ℚ)) := by
    intro i
    have hi : (i : ℚ) = ((n * i : ℕ) : ℚ) * (n : ℚ)⁻¹ := by
      push_cast
      field_simp [hnq]
    rw [← pow_mul, hi, degExp_natCast_mul, map_pow, map_add, map_one, map_mul, rescale_C_apply,
      _root_.PowerSeries.rescale_X]
    congr 1
    have h1 :
        _root_.PowerSeries.C ((n : ℚ)⁻¹) *
            (_root_.PowerSeries.C (-(n : ℚ)) * _root_.PowerSeries.X) =
          _root_.PowerSeries.C ((n : ℚ)⁻¹ * -(n : ℚ)) * _root_.PowerSeries.X := by
      rw [← mul_assoc, ← map_mul]
    have hinv : (n : ℚ)⁻¹ * -(n : ℚ) = -1 := by field_simp [hnq]
    rw [h1, hinv, map_neg, map_one, neg_one_mul, ← sub_eq_add_neg]
  have hlhs :
      (((PaperLib.Polynomial.repunitPoly ℚ a).comp ((1 - _root_.Polynomial.X) ^ n) : ℚ[X]) :
          ℚ⟦X⟧) =
        ∑ i ∈ Finset.range (a - 1 + 1),
          _root_.PowerSeries.rescale (-(n : ℚ))
            (_root_.PowerSeries.degExp ((n : ℚ)⁻¹) (i : ℚ)) := by
    rw [← ha_eq, PaperLib.Polynomial.repunitPoly_def, _root_.Polynomial.sum_comp,
      coe_sum_range_polynomial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [_root_.Polynomial.X_pow_comp, _root_.Polynomial.coe_pow, _root_.Polynomial.coe_pow,
      _root_.Polynomial.coe_sub, _root_.Polynomial.coe_one, _root_.Polynomial.coe_X]
    exact hterm i
  rw [hlhs]
  ext k
  simp only [map_sum, _root_.PowerSeries.coeff_rescale, _root_.PowerSeries.coeff_degExp,
    Algebra.smul_def, eq_ratCast, Rat.cast_id, _root_.PowerSeries.coeff_mk]
  rw [← PaperLib.Ring.pow_mul_degFactorialSum_inv hnq (a - 1) k, PaperLib.Ring.degFactorialSum_def,
    Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hneg : (-(n : ℚ)) ^ k = (-1 : ℚ) ^ k * (n : ℚ) ^ k := by
    rw [neg_eq_neg_one_mul (n : ℚ), mul_pow]
  rw [hneg]
  ring

end PaperLib.PowerSeries

/-! ### Carlitz degenerate Bernoulli numbers, polynomials, and rational generating series -/

namespace PaperLib.PowerSeries

section DegBernoulliSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The divided-difference denominator series
$\Delta_\lambda(X) = \sum_{k=0}^\infty \frac{(1)_{k+1, \lambda}}{(k+1)!} X^k \in
R\llbracket X \rrbracket$. -/
def degBernoulliDenom (lam : R) : R⟦X⟧ :=
  _root_.PowerSeries.mk fun k ↦
    algebraMap ℚ R (((k + 1).factorial : ℚ)⁻¹) * degenerateDescFactorial lam 1 (k + 1)

/-- Definitional expansion of `PaperLib.PowerSeries.degBernoulliDenom`. -/
theorem degBernoulliDenom_def (lam : R) :
    degBernoulliDenom lam =
      _root_.PowerSeries.mk fun k ↦
        algebraMap ℚ R (((k + 1).factorial : ℚ)⁻¹) * degenerateDescFactorial lam 1 (k + 1) := by
  rfl

@[simp, grind =] theorem coeff_degBernoulliDenom (lam : R) (k : ℕ) :
    _root_.PowerSeries.coeff k (degBernoulliDenom lam) =
      algebraMap ℚ R (((k + 1).factorial : ℚ)⁻¹) * degenerateDescFactorial lam 1 (k + 1) :=
  _root_.PowerSeries.coeff_mk _ _

/-- Fundamental shift relation $X \Delta_\lambda(X) = e_\lambda^1(X) - 1$ in
$R\llbracket X \rrbracket$. -/
theorem X_mul_degBernoulliDenom (lam : R) :
    _root_.PowerSeries.X * degBernoulliDenom lam = _root_.PowerSeries.degExp lam 1 - 1 := by
  ext n; cases n <;> simp [_root_.PowerSeries.coeff_succ_X_mul, Algebra.smul_def]

/-- Right-multiplied shift relation $\Delta_\lambda(X) X = e_\lambda^1(X) - 1$. -/
theorem degBernoulliDenom_mul_X (lam : R) :
    degBernoulliDenom lam * _root_.PowerSeries.X = _root_.PowerSeries.degExp lam 1 - 1 := by
  rw [mul_comm, X_mul_degBernoulliDenom]

@[simp] theorem constantCoeff_degBernoulliDenom (lam : R) :
    _root_.PowerSeries.constantCoeff (degBernoulliDenom lam) = 1 := by
  rw [← _root_.PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_degBernoulliDenom]; simp

@[simp] theorem map_degBernoulliDenom {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (lam : R) : _root_.PowerSeries.map f (degBernoulliDenom lam) = degBernoulliDenom (f lam) := by
  ext k; simp [RingHom.map_rat_algebraMap, RingHom.map_degenerateDescFactorial]

/-- Because its constant coefficient is $1$, `degBernoulliDenom lam` is a unit in
$R\llbracket X \rrbracket$. -/
theorem degBernoulliDenom_isUnit (lam : R) : IsUnit (degBernoulliDenom lam) :=
  _root_.PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)

/-- Carlitz's degenerate Bernoulli exponential generating series
$\mathcal{B}_\lambda(X) = \Delta_\lambda(X)^{-1} \in R\llbracket X \rrbracket$. -/
noncomputable def degBernoulliSeries (lam : R) : R⟦X⟧ := ↑(degBernoulliDenom_isUnit lam).unit⁻¹

/-- Definitional unfolding of `PaperLib.PowerSeries.degBernoulliSeries`. -/
theorem degBernoulliSeries_def (lam : R) :
    degBernoulliSeries lam = ↑(degBernoulliDenom_isUnit lam).unit⁻¹ := by rfl

@[simp] theorem degBernoulliDenom_mul_degBernoulliSeries (lam : R) :
    degBernoulliDenom lam * degBernoulliSeries lam = 1 :=
  (degBernoulliDenom_isUnit lam).mul_val_inv

@[simp] theorem degBernoulliSeries_mul_degBernoulliDenom (lam : R) :
    degBernoulliSeries lam * degBernoulliDenom lam = 1 :=
  (degBernoulliDenom_isUnit lam).val_inv_mul

@[simp] theorem constantCoeff_degBernoulliSeries (lam : R) :
    _root_.PowerSeries.constantCoeff (degBernoulliSeries lam) = 1 := by
  have h := congr_arg (_root_.PowerSeries.constantCoeff (R := R))
    (degBernoulliDenom_mul_degBernoulliSeries lam)
  rw [map_mul, constantCoeff_degBernoulliDenom, one_mul, map_one] at h
  exact h

/-- Generating equation $(e_\lambda^1(X) - 1) \mathcal{B}_\lambda(X) = X$ in
$R\llbracket X \rrbracket$. -/
theorem degExp_sub_one_mul_degBernoulliSeries (lam : R) :
    (_root_.PowerSeries.degExp lam 1 - 1) * degBernoulliSeries lam = _root_.PowerSeries.X := by
  rw [← X_mul_degBernoulliDenom, mul_assoc, degBernoulliDenom_mul_degBernoulliSeries, mul_one]

/-- Commuted generating equation $\mathcal{B}_\lambda(X) (e_\lambda^1(X) - 1) = X$ in
$R\llbracket X \rrbracket$. -/
theorem degBernoulliSeries_mul_degExp_sub_one (lam : R) :
    degBernoulliSeries lam * (_root_.PowerSeries.degExp lam 1 - 1) = _root_.PowerSeries.X := by
  rw [mul_comm, degExp_sub_one_mul_degBernoulliSeries]

@[simp] theorem map_degBernoulliSeries {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (lam : R) :
    _root_.PowerSeries.map f (degBernoulliSeries lam) = degBernoulliSeries (f lam) := by
  have hmul : degBernoulliDenom (f lam) * _root_.PowerSeries.map f (degBernoulliSeries lam) =
    1 := by
    rw [← map_degBernoulliDenom, ← map_mul, degBernoulliDenom_mul_degBernoulliSeries, map_one]
  calc
    _root_.PowerSeries.map f (degBernoulliSeries lam)
        = degBernoulliSeries (f lam) *
            (degBernoulliDenom (f lam) * _root_.PowerSeries.map f (degBernoulliSeries lam)) := by
          rw [← mul_assoc, degBernoulliSeries_mul_degBernoulliDenom, one_mul]
    _ = degBernoulliSeries (f lam) := by rw [hmul, mul_one]

@[simp] theorem degBernoulliDenom_one : degBernoulliDenom (1 : R) = 1 := by
  ext k
  cases k with
  | zero => simp
  | succ k =>
    have h0 : degenerateDescFactorial (1 : R) 1 (k + 2) = 0 := by
      rw [degenerateDescFactorial_one_left]
      exact_mod_cast descPochhammer_eval_natCast_of_lt (R := R) (by omega : 1 < k + 2)
    simp [coeff_degBernoulliDenom, h0]

@[simp] theorem degBernoulliSeries_one : degBernoulliSeries (1 : R) = 1 := by
  calc
    degBernoulliSeries (1 : R) = degBernoulliDenom (1 : R) * degBernoulliSeries (1 : R) := by
      rw [degBernoulliDenom_one, one_mul]
    _ = 1 := degBernoulliDenom_mul_degBernoulliSeries (1 : R)

end DegBernoulliSeries

end PaperLib.PowerSeries

namespace PaperLib.Ring

section DegBernoulliNumbers

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Carlitz's $k$-th degenerate Bernoulli number
$\beta_k(\lambda) = k!\,[X^k]\mathcal{B}_\lambda(X)$ in a commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def degBernoulli (lam : R) (k : ℕ) : R :=
  algebraMap ℚ R (k.factorial : ℚ) *
    _root_.PowerSeries.coeff k (PaperLib.PowerSeries.degBernoulliSeries lam)

/-- Definitional formula for `PaperLib.Ring.degBernoulli`. -/
theorem degBernoulli_def (lam : R) (k : ℕ) :
    degBernoulli lam k =
      algebraMap ℚ R (k.factorial : ℚ) *
        _root_.PowerSeries.coeff k (PaperLib.PowerSeries.degBernoulliSeries lam) := by rfl

end DegBernoulliNumbers

end PaperLib.Ring

namespace PaperLib.PowerSeries

/-- Coefficient recovery $[X^k]\mathcal{B}_\lambda(X) = \frac{1}{k!} \beta_k(\lambda)$. -/
theorem coeff_degBernoulliSeries {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) (k : ℕ) :
    _root_.PowerSeries.coeff k (degBernoulliSeries lam) =
      algebraMap ℚ R ((k.factorial : ℚ)⁻¹) * PaperLib.Ring.degBernoulli lam k := by
  rw [PaperLib.Ring.degBernoulli_def, ← mul_assoc, ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), map_one, one_mul]

end PaperLib.PowerSeries

namespace PaperLib.Ring

section DegBernoulliNumbersAPI

variable {R : Type*} [CommRing R] [Algebra ℚ R]

@[simp, grind =] theorem map_degBernoulli {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (lam : R) (k : ℕ) : f (degBernoulli lam k) = degBernoulli (f lam) k := by
  rw [degBernoulli_def, degBernoulli_def, map_mul, RingHom.map_rat_algebraMap,
    ← _root_.PowerSeries.coeff_map, PaperLib.PowerSeries.map_degBernoulliSeries]

/-- Compatibility of `PaperLib.Ring.degBernoulli` with `algebraMap` between commutative
$\mathbb{Q}$-algebras. -/
theorem algebraMap_degBernoulli (S : Type*) [CommRing S] [Algebra ℚ S] [Algebra R S]
    (lam : R) (k : ℕ) :
    algebraMap R S (degBernoulli lam k) = degBernoulli (algebraMap R S lam) k :=
  map_degBernoulli (algebraMap R S) lam k

@[simp, grind =] theorem degBernoulli_zero (lam : R) : degBernoulli lam 0 = 1 := by
  rw [degBernoulli_def, _root_.PowerSeries.coeff_zero_eq_constantCoeff]; simp

/-- Degree-1 evaluation $\beta_1(\lambda) = \frac{1}{2}(\lambda - 1)$ over any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem degBernoulli_one (lam : R) :
    degBernoulli lam 1 = algebraMap ℚ R (1 / 2) * (lam - 1) := by
  have h1 := congr_arg (_root_.PowerSeries.coeff 1)
    (PaperLib.PowerSeries.degBernoulliDenom_mul_degBernoulliSeries lam)
  rw [_root_.PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_one] at h1
  simp only [Nat.sub_zero, Nat.sub_self, _root_.PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PaperLib.PowerSeries.constantCoeff_degBernoulliSeries,
    PaperLib.PowerSeries.coeff_degBernoulliDenom,
    mul_one, _root_.PowerSeries.coeff_one, one_ne_zero, ↓reduceIte] at h1
  have h1' :
      _root_.PowerSeries.coeff 1 (PaperLib.PowerSeries.degBernoulliSeries lam) +
          algebraMap ℚ R (1 / 2) * (1 - lam) = 0 := by
    have hd1 : degenerateDescFactorial lam 1 1 = 1 := degenerateDescFactorial_one lam 1
    have hd2 : degenerateDescFactorial lam 1 2 = 1 - lam := by
      rw [degenerateDescFactorial_two, one_mul]
    have hf1 : ((0 + 1).factorial : ℚ)⁻¹ = 1 := by norm_num
    have hf2 : ((1 + 1).factorial : ℚ)⁻¹ = 1 / 2 := by norm_num
    rw [hd1, hd2, hf1, hf2, map_one, mul_one, one_mul] at h1
    exact h1
  rw [degBernoulli_def, Nat.factorial_one, Nat.cast_one, map_one, one_mul]
  linear_combination h1'

/-- Field division form $\beta_1(\lambda) = (\lambda - 1) / 2$ over any characteristic-zero field
$K$. -/
theorem degBernoulli_one_div {K : Type*} [Field K] [CharZero K] (lam : K) :
    degBernoulli lam 1 = (lam - 1) / 2 := by
  rw [degBernoulli_one, eq_ratCast]; push_cast; ring

/-- Boundary vanishing $\beta_k(1) = 0$ for all $k \ge 1$. -/
theorem degBernoulli_one_left {k : ℕ} (hk : 1 ≤ k) : degBernoulli (1 : R) k = 0 := by
  rw [degBernoulli_def, PaperLib.PowerSeries.degBernoulliSeries_one, _root_.PowerSeries.coeff_one,
    ite_eq_right (by omega), mul_zero]

/-- Carlitz's $k$-th degenerate Bernoulli polynomial evaluation
$\beta_k(\lambda, x) = k!\,[X^k]\bigl(\mathcal{B}_\lambda(X)\, e_\lambda^x(X)\bigr)$ in a
commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def degBernoulliPoly (lam x : R) (k : ℕ) : R :=
  algebraMap ℚ R (k.factorial : ℚ) *
    _root_.PowerSeries.coeff k
      (PaperLib.PowerSeries.degBernoulliSeries lam * _root_.PowerSeries.degExp lam x)

/-- Definitional formula for `PaperLib.Ring.degBernoulliPoly`. -/
theorem degBernoulliPoly_def (lam x : R) (k : ℕ) :
    degBernoulliPoly lam x k =
      algebraMap ℚ R (k.factorial : ℚ) *
        _root_.PowerSeries.coeff k
          (PaperLib.PowerSeries.degBernoulliSeries lam * _root_.PowerSeries.degExp lam x) := by rfl

@[simp, grind =] theorem degBernoulliPoly_zero_right (lam : R) (k : ℕ) :
    degBernoulliPoly lam 0 k = degBernoulli lam k := by
  simp [degBernoulliPoly_def, degBernoulli_def]

@[simp, grind =] theorem degBernoulliPoly_zero (lam x : R) : degBernoulliPoly lam x 0 = 1 := by
  rw [degBernoulliPoly_def, _root_.PowerSeries.coeff_zero_eq_constantCoeff]; simp

@[simp, grind =] theorem map_degBernoulliPoly {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (lam x : R) (k : ℕ) :
    f (degBernoulliPoly lam x k) = degBernoulliPoly (f lam) (f x) k := by
  rw [degBernoulliPoly_def, degBernoulliPoly_def, map_mul, RingHom.map_rat_algebraMap,
    ← _root_.PowerSeries.coeff_map, map_mul, PaperLib.PowerSeries.map_degBernoulliSeries,
    _root_.PowerSeries.map_degExp]

/-- Cauchy binomial expansion $\beta_k(\lambda, x) = \sum_{j=0}^k \binom{k}{j} \beta_j(\lambda)
(x)_{k - j, \lambda}$. -/
theorem degBernoulliPoly_eq_sum (lam x : R) (k : ℕ) :
    degBernoulliPoly lam x k =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : R) * degBernoulli lam j * degenerateDescFactorial lam x (k - j) := by
  rw [degBernoulliPoly_def, _root_.PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [PaperLib.PowerSeries.coeff_degBernoulliSeries, _root_.PowerSeries.coeff_degExp,
    Algebra.smul_def]
  have hchoose :
      algebraMap ℚ R (k.factorial : ℚ) *
          (algebraMap ℚ R ((j.factorial : ℚ)⁻¹) * algebraMap ℚ R (((k - j).factorial : ℚ)⁻¹)) =
        (k.choose j : R) := by
    rw [← map_mul, ← map_mul, ← map_natCast (algebraMap ℚ R) (k.choose j)]
    congr 1
    have hfac : (k.choose j : ℚ) * (j.factorial : ℚ) * ((k - j).factorial : ℚ) =
        (k.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
    have hj0 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hkj0 : ((k - j).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - j))
    field_simp [hj0, hkj0]
    linarith
  linear_combination degBernoulli lam j * degenerateDescFactorial lam x (k - j) * hchoose

end DegBernoulliNumbersAPI

/-- Scaled rational degenerate Bernoulli numbers $\widetilde{\beta}_k(m) \in \mathbb{Q}$, equal to
$B_k$ at $m = 0$ and to $m^k \beta_k(m^{-1})$ for $m \ne 0$. -/
noncomputable def scaledDegBernoulli (m : ℤ) (k : ℕ) : ℚ :=
  if m = 0 then bernoulli k else (m : ℚ) ^ k * degBernoulli ((m : ℚ)⁻¹) k

/-- Definitional unfolding of `PaperLib.Ring.scaledDegBernoulli`. -/
theorem scaledDegBernoulli_def (m : ℤ) (k : ℕ) :
    scaledDegBernoulli m k =
      if m = 0 then bernoulli k else (m : ℚ) ^ k * degBernoulli ((m : ℚ)⁻¹) k := by rfl

@[simp, grind =] theorem scaledDegBernoulli_zero_left (k : ℕ) :
    scaledDegBernoulli 0 k = bernoulli k := by simp [scaledDegBernoulli_def]

/-- Nonzero-parameter formula $\widetilde{\beta}_k(m) = m^k \beta_k(m^{-1})$ for $m \ne 0$. -/
theorem scaledDegBernoulli_of_ne_zero {m : ℤ} (hm : m ≠ 0) (k : ℕ) :
    scaledDegBernoulli m k = (m : ℚ) ^ k * degBernoulli ((m : ℚ)⁻¹) k := by
  simp [scaledDegBernoulli_def, hm]

@[simp, grind =] theorem scaledDegBernoulli_zero (m : ℤ) : scaledDegBernoulli m 0 = 1 := by
  by_cases hm : m = 0 <;> simp [scaledDegBernoulli_def, hm]

/-- Degree-1 evaluation $\widetilde{\beta}_1(m) = \frac{1 - m}{2}$ for $m \ne 0$. -/
theorem scaledDegBernoulli_one {m : ℤ} (hm : m ≠ 0) :
    scaledDegBernoulli m 1 = (1 - (m : ℚ)) / 2 := by
  have hmq : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm
  rw [scaledDegBernoulli_of_ne_zero hm, pow_one, degBernoulli_one_div]
  field_simp [hmq]

/-- Unit-parameter vanishing $\widetilde{\beta}_k(1) = 0$ for all $k \ge 1$. -/
theorem scaledDegBernoulli_one_left {k : ℕ} (hk : 1 ≤ k) : scaledDegBernoulli 1 k = 0 := by
  rw [scaledDegBernoulli_of_ne_zero one_ne_zero, Int.cast_one, inv_one, one_pow, one_mul,
    degBernoulli_one_left hk]

end PaperLib.Ring

namespace PaperLib.PowerSeries

private lemma X_mul_cancel_left {R : Type*} [Semiring R] {f g : R⟦X⟧}
    (h : _root_.PowerSeries.X * f = _root_.PowerSeries.X * g) : f = g := by
  ext k
  simpa [_root_.PowerSeries.coeff_succ_X_mul] using
    congr_arg (_root_.PowerSeries.coeff (k + 1)) h

private lemma rescale_coe_polynomial {R : Type*} [CommRing R] (c : R) (P : R[X]) :
    _root_.PowerSeries.rescale c (P : R⟦X⟧) =
      ((P.comp (_root_.Polynomial.C c * _root_.Polynomial.X) : R[X]) : R⟦X⟧) := by
  induction P using _root_.Polynomial.induction_on' with
  | add p q ihp ihq => simp [add_comp, ihp, ihq]
  | monomial k a =>
    rw [monomial_comp, ← _root_.Polynomial.C_mul_X_pow_eq_monomial, _root_.Polynomial.coe_mul,
      _root_.Polynomial.coe_C, _root_.Polynomial.coe_pow, _root_.Polynomial.coe_X, map_mul,
      rescale_C_apply, map_pow, _root_.PowerSeries.rescale_X]
    simp [mul_pow]

/-- Positive-sign repunit rational generating series identity in
$\mathbb{Q}\llbracket X \rrbracket$: for $m \ge 1$,
$\Psi_m(1 + X) \sum_{k=0}^\infty \widetilde{\beta}_k(m) \frac{X^k}{k!} = m$. -/
theorem coe_repunitPoly_comp_one_add_X_mul_scaledDegBernoulli {m : ℕ} (hm : 1 ≤ m) :
    (((PaperLib.Polynomial.repunitPoly ℚ m).comp (1 + _root_.Polynomial.X) : ℚ[X]) : ℚ⟦X⟧) *
        (_root_.PowerSeries.mk fun k ↦
          PaperLib.Ring.scaledDegBernoulli (m : ℤ) k / (k.factorial : ℚ)) =
      _root_.PowerSeries.C (m : ℚ) := by
  have hmz : (m : ℤ) ≠ 0 := by omega
  have hmq : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp :
      _root_.PowerSeries.degExp ((m : ℚ)⁻¹) (1 : ℚ) =
        (1 + _root_.PowerSeries.C ((m : ℚ)⁻¹) * _root_.PowerSeries.X) ^ m := by
    have h1 : (1 : ℚ) = (m : ℚ) * (m : ℚ)⁻¹ := (mul_inv_cancel₀ hmq).symm
    conv_lhs => rw [h1]
    exact degExp_natCast_mul ((m : ℚ)⁻¹) m
  have hres_series :
      _root_.PowerSeries.rescale (m : ℚ) (degBernoulliSeries ((m : ℚ)⁻¹)) =
        _root_.PowerSeries.mk fun k ↦
          PaperLib.Ring.scaledDegBernoulli (m : ℤ) k / (k.factorial : ℚ) := by
    ext k
    rw [_root_.PowerSeries.coeff_rescale, coeff_degBernoulliSeries, _root_.PowerSeries.coeff_mk,
      PaperLib.Ring.scaledDegBernoulli_of_ne_zero hmz k]
    simp [div_eq_mul_inv, mul_left_comm, mul_comm]
  have hres_eq := congr_arg (_root_.PowerSeries.rescale (m : ℚ))
    (degExp_sub_one_mul_degBernoulliSeries ((m : ℚ)⁻¹))
  rw [hexp, map_mul, map_sub, map_pow, map_add, map_one, map_mul, rescale_C_apply,
    _root_.PowerSeries.rescale_X, ← mul_assoc (_root_.PowerSeries.C ((m : ℚ)⁻¹)), ← map_mul,
    inv_mul_cancel₀ hmq, map_one, one_mul, hres_series] at hres_eq
  have hpoly :
      _root_.Polynomial.X *
          ((PaperLib.Polynomial.repunitPoly ℚ m).comp (1 + _root_.Polynomial.X)) =
        (1 + _root_.Polynomial.X : ℚ[X]) ^ m - 1 := by
    have hcomp := congr_arg (fun P : ℚ[X] ↦ P.comp (1 + _root_.Polynomial.X))
      (PaperLib.Polynomial.X_sub_one_mul_repunitPoly ℚ m)
    simpa [mul_comp, sub_comp, pow_comp] using hcomp
  have hcoe :
      _root_.PowerSeries.X *
          (((PaperLib.Polynomial.repunitPoly ℚ m).comp (1 + _root_.Polynomial.X) : ℚ[X]) : ℚ⟦X⟧) =
        (1 + _root_.PowerSeries.X) ^ m - 1 := by
    have hc := congr_arg (fun P : ℚ[X] ↦ (P : ℚ⟦X⟧)) hpoly
    simpa using hc
  apply X_mul_cancel_left
  rw [← mul_assoc, hcoe, hres_eq, mul_comm]

/-- Alternating repunit rational generating series identity in $\mathbb{Q}\llbracket X \rrbracket$:
for $m \ge 1$, $\Psi_m(1 - X) \sum_{k=0}^\infty (-1)^k \widetilde{\beta}_k(m) \frac{X^k}{k!} =
m$. -/
theorem coe_repunitPoly_comp_one_sub_X_mul_scaledDegBernoulli {m : ℕ} (hm : 1 ≤ m) :
    (((PaperLib.Polynomial.repunitPoly ℚ m).comp (1 - _root_.Polynomial.X) : ℚ[X]) : ℚ⟦X⟧) *
        (_root_.PowerSeries.mk fun k ↦
          (-1 : ℚ) ^ k * PaperLib.Ring.scaledDegBernoulli (m : ℤ) k / (k.factorial : ℚ)) =
      _root_.PowerSeries.C (m : ℚ) := by
  have hplus := congr_arg (_root_.PowerSeries.rescale (-1 : ℚ))
    (coe_repunitPoly_comp_one_add_X_mul_scaledDegBernoulli hm)
  rw [map_mul, rescale_C_apply, rescale_coe_polynomial, comp_assoc] at hplus
  have hcomp :
      (1 + _root_.Polynomial.X : ℚ[X]).comp (_root_.Polynomial.C (-1 : ℚ) * _root_.Polynomial.X) =
        1 - _root_.Polynomial.X := by
    simp [add_comp, sub_eq_add_neg]
  have hmk :
      _root_.PowerSeries.rescale (-1 : ℚ)
          (_root_.PowerSeries.mk fun k ↦
            PaperLib.Ring.scaledDegBernoulli (m : ℤ) k / (k.factorial : ℚ)) =
        _root_.PowerSeries.mk fun k ↦
          (-1 : ℚ) ^ k * PaperLib.Ring.scaledDegBernoulli (m : ℤ) k / (k.factorial : ℚ) := by
    ext k
    simp [mul_div_assoc]
  rwa [hcomp, hmk] at hplus

end PaperLib.PowerSeries
