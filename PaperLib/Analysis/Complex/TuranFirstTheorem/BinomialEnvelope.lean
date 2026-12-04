module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Nat.Choose.Sum

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wiener Coefficient Norms, Hockey-Stick Envelopes, and Turán's First Main Theorem Constants

This module develops the polynomial $\ell^1$ (Wiener) coefficient-norm calculus, reciprocal linear
factor bounds, negative-binomial hockey-stick majorants, and the three-tier hierarchy of explicit
constants governing Turán's First Main Theorem on localized lower bounds for generalized complex
power sums. Following P. Turán (1984), *On a New Method of Analysis and Its Applications*,
Wiley-Interscience, Chapter 6, and H. L. Montgomery (1994), *Ten Lectures on the Interface Between
Analytic Number Theory and Harmonic Analysis*, CBMS Regional Conference Series in Mathematics,
Vol. 84, American Mathematical Society, Chapter 5, the analytic core of Turán's first power-sum
inequality constructs a polynomial filter from a reciprocal root product
$$
  A(X) = \prod_{j=1}^n (1 - u_j X), \qquad |u_j| \le 1,
$$
and a degree-$m$ Taylor truncation $B(X) = \sum_{r=0}^m d_r X^r$ whose coefficients satisfy the
negative-binomial majorant $|d_r| \le \binom{r+n-1}{n-1}$. Controlling the $\ell^1$ coefficient
norm of $1 - A(X) B(X)$ simultaneously bounds uniform evaluations on the closed unit disk and
isolates constant-term cancellation at the origin.

## Main declarations

* `TuranFirst.polyL1Norm`: the Wiener ($\ell^1$) coefficient norm
  $\|P\|_1 = \sum_{k \in \mathrm{supp}(P)} |P_k|$ on `Polynomial ℂ`
  (`\ref{def:turan-env-poly-l1-norm}`).
* `TuranFirst.polyL1Norm_zero`, `TuranFirst.polyL1Norm_one`, `TuranFirst.polyL1Norm_C`,
  `TuranFirst.polyL1Norm_X`, `TuranFirst.polyL1Norm_X_pow`, `TuranFirst.polyL1Norm_monomial`:
  exact values on constants, powers of $X$, and monomials
  (`\ref{lem:turan-env-poly-l1-basic}`).
* `TuranFirst.polyL1Norm_nonneg`, `TuranFirst.polyL1Norm_eq_zero_iff`,
  `TuranFirst.polyL1Norm_eq_sum_range`: positivity, definiteness, and finite-range representations
  (`\ref{prop:turan-env-poly-l1-norm-axioms}`).
* `TuranFirst.polyL1Norm_neg`, `TuranFirst.polyL1Norm_smul`, `TuranFirst.polyL1Norm_add_le`,
  `TuranFirst.polyL1Norm_sub_le`, `TuranFirst.polyL1Norm_sum_le`: vector-space norm inequalities
  and unimodular rotation invariance (`\ref{lem:turan-env-poly-l1-linear-ops}`).
* `TuranFirst.polyL1Norm_mul_le`, `TuranFirst.polyL1Norm_pow_le`, `TuranFirst.polyL1Norm_prod_le`:
  Banach-algebra submultiplicativity under polynomial multiplication
  (`\ref{thm:turan-env-poly-l1-submult}`).
* `TuranFirst.norm_eval_le_polyL1Norm`, `TuranFirst.polyL1Norm_one_sub_eq`: closed-unit-disk
  evaluation dominance $|P(w)| \le \|P\|_1$ for $|w| \le 1$ and exact constant-term cancellation
  $\|1 - P\|_1 = \|P\|_1 - 1$ when $P(0) = 1$
  (`\ref{prop:turan-env-eval-and-const-cancel}`).
* `TuranFirst.polyL1Norm_one_sub_C_mul_X_le`, `TuranFirst.polyL1Norm_recip_prod_le`,
  `TuranFirst.coeff_zero_recip_prod`: linear factor norm bound $\|1 - u X\|_1 \le 2$ and reciprocal
  product bound $\|\prod_{j < n} (1 - u_j X)\|_1 \le 2^n$ for $|u_j| \le 1$
  (`\ref{lem:turan-env-recip-prod-bound}`).
* `TuranFirst.sum_choose_hockey_stick`, `TuranFirst.sum_choose_hockey_stick_real`,
  `TuranFirst.polyL1Norm_sum_range_C_mul_X_pow`, `TuranFirst.polyL1Norm_trunc_le_choose`:
  Zhu Shijie's hockey-stick identity $\sum_{r=0}^m \binom{r+n-1}{n-1} = \binom{m+n}{n}$ and the
  resulting binomial envelope for truncated reciprocal series
  (`\ref{prop:turan-env-hockey-stick-trunc}`).
* `TuranFirst.polyL1Norm_one_sub_mul_le`, `TuranFirst.polyL1Norm_one_sub_recip_mul_trunc_le`:
  combined polynomial filter bound $\|1 - A B\|_1 \le M_A M_B - 1$ when $A(0) = B(0) = 1$
  (`\ref{thm:turan-env-combined-filter-bound}`).
* `TuranFirst.turanFirstSharpConst`, `TuranFirst.turanFirstBinomConst`,
  `TuranFirst.turanFirstExpConst`: the sharp constant $(2^n \binom{m+n}{n} - 1)^{-1}$, unshifted
  binomial constant $(2^n \binom{m+n}{n})^{-1}$, and elementary exponential constant
  $\bigl(\frac{n}{2 e (m + n)}\bigr)^n$ (`\ref{def:turan-env-constants}`).
* `TuranFirst.one_le_choose_add`, `TuranFirst.one_le_two_pow_mul_choose`,
  `TuranFirst.one_le_two_pow_mul_choose_sub_one`, `TuranFirst.choose_mul_factorial_le_pow`,
  `TuranFirst.choose_mul_pow_le_pow_div_factorial`, `TuranFirst.pow_div_factorial_le_exp_one_pow`,
  `TuranFirst.choose_mul_pow_le_exp_pow`, `TuranFirst.two_pow_mul_choose_le_inv_expConst`:
  elementary factorial-to-exponential upper bounds on $\binom{m+n}{n}$
  (`\ref{lem:turan-env-choose-exp-bound}`).
* `TuranFirst.turanFirstExpConst_pos`, `TuranFirst.turanFirstExpConst_le_binomConst`,
  `TuranFirst.turanFirstBinomConst_le_sharpConst`, `TuranFirst.turanFirstExpConst_le_sharpConst`:
  strict positivity and the three-tier comparison chain
  `turanFirstExpConst m n ≤ turanFirstBinomConst m n ≤ turanFirstSharpConst m n` for $n \ge 1$
  (`\ref{thm:turan-env-constant-hierarchy}`).
* `TuranFirst.turanFirstSharpConst_anti_left`, `TuranFirst.turanFirstExpConst_anti_left`,
  `TuranFirst.turanFirstSharpConst_zero_one`: antitonicity in the gap shift $m$ and exact closed
  forms (`\ref{prop:turan-env-monotonicity}`).
* `TuranFirst.polyL1Norm_one_add_X_pow`, `TuranFirst.polyL1Norm_recip_prod_neg_one`,
  `TuranFirst.polyL1Norm_one_sub_extremal_filter_eq`: extremal witnesses demonstrating simultaneous
  equality in the factor-product, hockey-stick truncation, and combined filter bounds
  (`\ref{ex:turan-env-sharpness}`).
-/

public section

namespace TuranFirst

/-! ### 1. The Wiener / $\ell^1$ Coefficient Norm on Complex Polynomials -/

/-- The Wiener ($\ell^1$) coefficient norm of a complex polynomial $P \in \mathbb{C}[X]$, defined
as the finite sum $\sum_{k \in \mathrm{supp}(P)} \|P_k\|$ of the moduli of its nonzero
coefficients (`\ref{def:turan-env-poly-l1-norm}`). -/
@[expose] noncomputable def polyL1Norm (P : Polynomial ℂ) : ℝ :=
  ∑ k ∈ P.support, ‖P.coeff k‖

/-- Explicit unfolding equation for `polyL1Norm` (`\ref{def:turan-env-poly-l1-norm}`). -/
theorem polyL1Norm_def (P : Polynomial ℂ) :
    polyL1Norm P = ∑ k ∈ P.support, ‖P.coeff k‖ :=
  rfl

/-- Expresses `polyL1Norm P` via `Polynomial.sum` (`\ref{def:turan-env-poly-l1-norm}`). -/
private lemma polyL1Norm_eq_polynomial_sum (P : Polynomial ℂ) :
    polyL1Norm P = P.sum (fun _ c ↦ ‖c‖) :=
  rfl

/-- The $\ell^1$ coefficient norm of the zero polynomial is $0$
(`\ref{lem:turan-env-poly-l1-basic}`). -/
@[simp]
theorem polyL1Norm_zero : polyL1Norm 0 = 0 := by
  rw [polyL1Norm_def, Polynomial.support_zero, Finset.sum_empty]

/-- The $\ell^1$ coefficient norm of a monomial $c X^k$ equals $\|c\|$
(`\ref{lem:turan-env-poly-l1-basic}`). -/
theorem polyL1Norm_monomial (k : ℕ) (c : ℂ) :
    polyL1Norm (Polynomial.monomial k c) = ‖c‖ := by
  by_cases hc : c = 0
  · rw [hc, Polynomial.monomial_zero_right, polyL1Norm_zero, norm_zero]
  · rw [polyL1Norm_def, Polynomial.support_monomial k hc, Finset.sum_singleton,
      Polynomial.coeff_monomial_same]

/-- The $\ell^1$ coefficient norm of a constant polynomial $C(c)$ equals $\|c\|$
(`\ref{lem:turan-env-poly-l1-basic}`). -/
theorem polyL1Norm_C (c : ℂ) :
    polyL1Norm (Polynomial.C c) = ‖c‖ := by
  rw [← Polynomial.monomial_zero_left, polyL1Norm_monomial]

/-- The $\ell^1$ coefficient norm of the constant polynomial $1$ is $1$
(`\ref{lem:turan-env-poly-l1-basic}`). -/
@[simp]
theorem polyL1Norm_one : polyL1Norm 1 = 1 := by
  rw [← Polynomial.C_1, polyL1Norm_C, norm_one]

/-- The $\ell^1$ coefficient norm of a natural-number constant polynomial $n$ equals $n$
(`\ref{lem:turan-env-poly-l1-basic}`). -/
theorem polyL1Norm_natCast (n : ℕ) :
    polyL1Norm (n : Polynomial ℂ) = (n : ℝ) := by
  rw [← Polynomial.C_eq_natCast, polyL1Norm_C, Complex.norm_natCast]

/-- The $\ell^1$ coefficient norm of the indeterminate $X$ is $1$
(`\ref{lem:turan-env-poly-l1-basic}`). -/
@[simp]
theorem polyL1Norm_X : polyL1Norm Polynomial.X = 1 := by
  rw [← Polynomial.monomial_one_one_eq_X, polyL1Norm_monomial, norm_one]

/-- The $\ell^1$ coefficient norm of any pure power $X^k$ is $1$
(`\ref{lem:turan-env-poly-l1-basic}`). -/
theorem polyL1Norm_X_pow (k : ℕ) :
    polyL1Norm (Polynomial.X ^ k) = 1 := by
  rw [Polynomial.X_pow_eq_monomial, polyL1Norm_monomial, norm_one]

/-- The $\ell^1$ coefficient norm of $C(c) X^k$ equals $\|c\|$
(`\ref{lem:turan-env-poly-l1-basic}`). -/
theorem polyL1Norm_C_mul_X_pow (c : ℂ) (k : ℕ) :
    polyL1Norm (Polynomial.C c * Polynomial.X ^ k) = ‖c‖ := by
  rw [Polynomial.C_mul_X_pow_eq_monomial, polyL1Norm_monomial]

/-- The $\ell^1$ coefficient norm of $C(c) X$ equals $\|c\|$
(`\ref{lem:turan-env-poly-l1-basic}`). -/
theorem polyL1Norm_C_mul_X (c : ℂ) :
    polyL1Norm (Polynomial.C c * Polynomial.X) = ‖c‖ := by
  rw [Polynomial.C_mul_X_eq_monomial, polyL1Norm_monomial]

/-- Every individual coefficient of $P$ is bounded in modulus by `polyL1Norm P`
(`\ref{prop:turan-env-poly-l1-norm-axioms}`). -/
theorem norm_coeff_le_polyL1Norm (P : Polynomial ℂ) (k : ℕ) :
    ‖P.coeff k‖ ≤ polyL1Norm P := by
  by_cases hk : k ∈ P.support
  · rw [polyL1Norm_def]
    exact Finset.single_le_sum (fun i _ ↦ norm_nonneg (P.coeff i)) hk
  · have hcoeff : P.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
    rw [hcoeff, norm_zero, polyL1Norm_def]
    exact Finset.sum_nonneg (fun i _ ↦ norm_nonneg (P.coeff i))

/-- The $\ell^1$ coefficient norm is nonnegative on all complex polynomials
(`\ref{prop:turan-env-poly-l1-norm-axioms}`). -/
theorem polyL1Norm_nonneg (P : Polynomial ℂ) :
    0 ≤ polyL1Norm P := by
  rw [polyL1Norm_def]
  exact Finset.sum_nonneg (fun k _ ↦ norm_nonneg (P.coeff k))

/-- Definiteness of `polyL1Norm`: the $\ell^1$ coefficient norm vanishes if and only if $P = 0$
(`\ref{prop:turan-env-poly-l1-norm-axioms}`). -/
theorem polyL1Norm_eq_zero_iff (P : Polynomial ℂ) :
    polyL1Norm P = 0 ↔ P = 0 := by
  constructor
  · intro hzero
    ext k
    rw [Polynomial.coeff_zero]
    have hle : ‖P.coeff k‖ ≤ 0 := by
      rw [← hzero]
      exact norm_coeff_le_polyL1Norm P k
    have hnorm : ‖P.coeff k‖ = 0 := le_antisymm hle (norm_nonneg (P.coeff k))
    exact norm_eq_zero.mp hnorm
  · rintro rfl
    exact polyL1Norm_zero

/-- Strict positivity of `polyL1Norm` characterizes nonzero polynomials
(`\ref{prop:turan-env-poly-l1-norm-axioms}`). -/
theorem polyL1Norm_pos_iff (P : Polynomial ℂ) :
    0 < polyL1Norm P ↔ P ≠ 0 := by
  constructor
  · intro hpos hP
    rw [hP, polyL1Norm_zero] at hpos
    exact lt_irrefl 0 hpos
  · intro hP
    have hne : polyL1Norm P ≠ 0 :=
      fun h0 ↦ hP ((polyL1Norm_eq_zero_iff P).mp h0)
    exact lt_of_le_of_ne (polyL1Norm_nonneg P) hne.symm

/-- Extending the summation index set from `P.support` to any superset `s` leaves `polyL1Norm P`
unchanged because vanishing coefficients contribute zero norm
(`\ref{prop:turan-env-poly-l1-norm-axioms}`). -/
theorem polyL1Norm_eq_sum_of_support_subset (P : Polynomial ℂ) (s : Finset ℕ)
    (hs : P.support ⊆ s) :
    polyL1Norm P = ∑ k ∈ s, ‖P.coeff k‖ := by
  rw [polyL1Norm_eq_polynomial_sum]
  exact Polynomial.sum_eq_of_subset (fun _ c ↦ ‖c‖) (fun _ ↦ norm_zero) hs

/-- Finite-range representation of `polyL1Norm P` over `Finset.range N` whenever either
`P.natDegree < N` or `P = 0` (`\ref{prop:turan-env-poly-l1-norm-axioms}`). -/
theorem polyL1Norm_eq_sum_range (P : Polynomial ℂ) (N : ℕ)
    (hN : P.natDegree < N ∨ P = 0) :
    polyL1Norm P = ∑ k ∈ Finset.range N, ‖P.coeff k‖ := by
  apply polyL1Norm_eq_sum_of_support_subset
  rcases hN with hdeg | rfl
  · exact Polynomial.supp_subset_range hdeg
  · rw [Polynomial.support_zero]
    exact Finset.empty_subset (Finset.range N)

/-- Finite-range representation of `polyL1Norm P` when `P.natDegree < N`
(`\ref{prop:turan-env-poly-l1-norm-axioms}`). -/
theorem polyL1Norm_eq_sum_range_of_natDegree_lt (P : Polynomial ℂ) {N : ℕ}
    (hN : P.natDegree < N) :
    polyL1Norm P = ∑ k ∈ Finset.range N, ‖P.coeff k‖ :=
  polyL1Norm_eq_sum_range P N (Or.inl hN)

/-- Canonical degree-truncated sum representation of `polyL1Norm P` over
`Finset.range (P.natDegree + 1)` (`\ref{prop:turan-env-poly-l1-norm-axioms}`). -/
theorem polyL1Norm_eq_sum_range_natDegree_succ (P : Polynomial ℂ) :
    polyL1Norm P = ∑ k ∈ Finset.range (P.natDegree + 1), ‖P.coeff k‖ :=
  polyL1Norm_eq_sum_range P (P.natDegree + 1) (Or.inl (Nat.lt_succ_self P.natDegree))

/-- Negating a polynomial preserves `polyL1Norm` (`\ref{lem:turan-env-poly-l1-linear-ops}`). -/
@[simp]
theorem polyL1Norm_neg (P : Polynomial ℂ) :
    polyL1Norm (-P) = polyL1Norm P := by
  rw [polyL1Norm_def, Polynomial.support_neg, polyL1Norm_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.coeff_neg, norm_neg]

/-- Complex scalar homogeneity of `polyL1Norm` (`\ref{lem:turan-env-poly-l1-linear-ops}`). -/
theorem polyL1Norm_smul (c : ℂ) (P : Polynomial ℂ) :
    polyL1Norm (c • P) = ‖c‖ * polyL1Norm P := by
  rw [polyL1Norm_eq_sum_of_support_subset (c • P) P.support (Polynomial.support_smul c P)]
  rw [polyL1Norm_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, norm_mul]

/-- Left multiplication by a constant polynomial scales `polyL1Norm` by `‖c‖`
(`\ref{lem:turan-env-poly-l1-linear-ops}`). -/
theorem polyL1Norm_C_mul (c : ℂ) (P : Polynomial ℂ) :
    polyL1Norm (Polynomial.C c * P) = ‖c‖ * polyL1Norm P := by
  rw [← Polynomial.smul_eq_C_mul, polyL1Norm_smul]

/-- Right multiplication by a constant polynomial scales `polyL1Norm` by `‖c‖`
(`\ref{lem:turan-env-poly-l1-linear-ops}`). -/
theorem polyL1Norm_mul_C (P : Polynomial ℂ) (c : ℂ) :
    polyL1Norm (P * Polynomial.C c) = polyL1Norm P * ‖c‖ := by
  rw [mul_comm P (Polynomial.C c), polyL1Norm_C_mul, mul_comm]

/-- Multiplying on the right by $X^k$ shifts coefficient indices injectively and therefore
preserves `polyL1Norm` (`\ref{lem:turan-env-poly-l1-linear-ops}`). -/
theorem polyL1Norm_mul_X_pow (P : Polynomial ℂ) (k : ℕ) :
    polyL1Norm (P * Polynomial.X ^ k) = polyL1Norm P := by
  have hsupp : (P * Polynomial.X ^ k).support = P.support.map (addRightEmbedding k) := by
    ext m
    simp only [Polynomial.mem_support_iff, Finset.mem_map, addRightEmbedding_apply]
    constructor
    · intro hm
      rw [Polynomial.coeff_mul_X_pow'] at hm
      by_cases hkm : k ≤ m
      · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hkm hnot)] at hm
        exact ⟨m - k, hm, Nat.sub_add_cancel hkm⟩
      · rw [ite_eq_right_iff.mpr (fun hle ↦ absurd hle hkm)] at hm
        exact absurd rfl hm
    · rintro ⟨d, hd, rfl⟩
      rwa [Polynomial.coeff_mul_X_pow]
  rw [polyL1Norm_def, hsupp, Finset.sum_map, polyL1Norm_def]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [addRightEmbedding_apply, Polynomial.coeff_mul_X_pow]

/-- Multiplying on the left by $X^k$ preserves `polyL1Norm`
(`\ref{lem:turan-env-poly-l1-linear-ops}`). -/
theorem polyL1Norm_X_pow_mul (k : ℕ) (P : Polynomial ℂ) :
    polyL1Norm (Polynomial.X ^ k * P) = polyL1Norm P := by
  rw [Polynomial.X_pow_mul, polyL1Norm_mul_X_pow]

/-- Coefficient formula for dilating the indeterminate $X \mapsto \zeta X$ by a scalar $\zeta \in
\mathbb{C}$. -/
private lemma coeff_comp_C_mul_X (P : Polynomial ℂ) (ζ : ℂ) (k : ℕ) :
    (P.comp (Polynomial.C ζ * Polynomial.X)).coeff k = P.coeff k * ζ ^ k := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  have hterm :
      ∀ e ∈ P.support,
        (Polynomial.C (P.coeff e) * (Polynomial.C ζ * Polynomial.X) ^ e).coeff k =
          if k = e then P.coeff e * ζ ^ e else 0 := by
    intro e _
    rw [mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_congr rfl hterm]
  by_cases hk : k ∈ P.support
  · rw [Finset.sum_ite_eq P.support k (fun e ↦ P.coeff e * ζ ^ e)]
    simp [hk]
  · have hzero : P.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
    rw [Finset.sum_ite_eq P.support k (fun e ↦ P.coeff e * ζ ^ e)]
    simp [hk, hzero]

/-- Unimodular rotation invariance: substituting $X \mapsto \zeta X$ with $\|\zeta\| = 1$ rotates
each $k$-th coefficient by $\zeta^k$ and leaves `polyL1Norm` unchanged
(`\ref{lem:turan-env-poly-l1-linear-ops}`). -/
theorem polyL1Norm_comp_C_mul_X_of_norm_eq_one (P : Polynomial ℂ) (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    polyL1Norm (P.comp (Polynomial.C ζ * Polynomial.X)) = polyL1Norm P := by
  have hζ_ne : ζ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hζ
    exact zero_ne_one hζ
  have hsupp : (P.comp (Polynomial.C ζ * Polynomial.X)).support = P.support := by
    ext k
    rw [Polynomial.mem_support_iff, Polynomial.mem_support_iff, coeff_comp_C_mul_X]
    exact mul_ne_zero_iff_right (pow_ne_zero k hζ_ne)
  rw [polyL1Norm_def, hsupp, polyL1Norm_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_comp_C_mul_X, norm_mul, norm_pow, hζ, one_pow, mul_one]

/-- Triangle inequality (subadditivity) for `polyL1Norm`
(`\ref{lem:turan-env-poly-l1-linear-ops}`). -/
theorem polyL1Norm_add_le (P Q : Polynomial ℂ) :
    polyL1Norm (P + Q) ≤ polyL1Norm P + polyL1Norm Q := by
  let s : Finset ℕ := P.support ∪ Q.support
  rw [polyL1Norm_eq_sum_of_support_subset (P + Q) s Polynomial.support_add]
  rw [polyL1Norm_eq_sum_of_support_subset P s Finset.subset_union_left]
  rw [polyL1Norm_eq_sum_of_support_subset Q s Finset.subset_union_right]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [Polynomial.coeff_add]
  exact norm_add_le (P.coeff k) (Q.coeff k)

/-- Exact additivity of `polyL1Norm` when two polynomials have disjoint coefficient supports
(`\ref{lem:turan-env-poly-l1-linear-ops}`). -/
theorem polyL1Norm_add_eq_of_disjoint_support (P Q : Polynomial ℂ)
    (hdisj : Disjoint P.support Q.support) :
    polyL1Norm (P + Q) = polyL1Norm P + polyL1Norm Q := by
  let s : Finset ℕ := P.support ∪ Q.support
  rw [polyL1Norm_eq_sum_of_support_subset (P + Q) s Polynomial.support_add]
  rw [Finset.sum_union hdisj]
  congr 1
  · rw [polyL1Norm_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkQ : k ∉ Q.support := Finset.disjoint_left.mp hdisj hk
    rw [Polynomial.coeff_add, Polynomial.notMem_support_iff.mp hkQ, add_zero]
  · rw [polyL1Norm_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkP : k ∉ P.support := Finset.disjoint_right.mp hdisj hk
    rw [Polynomial.coeff_add, Polynomial.notMem_support_iff.mp hkP, zero_add]

/-- Difference triangle inequality for `polyL1Norm`
(`\ref{lem:turan-env-poly-l1-linear-ops}`). -/
theorem polyL1Norm_sub_le (P Q : Polynomial ℂ) :
    polyL1Norm (P - Q) ≤ polyL1Norm P + polyL1Norm Q := by
  rw [sub_eq_add_neg, ← polyL1Norm_neg Q]
  exact polyL1Norm_add_le P (-Q)

/-- Reverse triangle inequality for `polyL1Norm` (`\ref{lem:turan-env-poly-l1-linear-ops}`). -/
theorem abs_polyL1Norm_sub_polyL1Norm_le (P Q : Polynomial ℂ) :
    |polyL1Norm P - polyL1Norm Q| ≤ polyL1Norm (P - Q) := by
  rw [abs_sub_le_iff]
  constructor
  · have hP : polyL1Norm P ≤ polyL1Norm (P - Q) + polyL1Norm Q := by
      calc polyL1Norm P
          = polyL1Norm ((P - Q) + Q) := by rw [sub_add_cancel]
        _ ≤ polyL1Norm (P - Q) + polyL1Norm Q := polyL1Norm_add_le (P - Q) Q
    linarith
  · have hQ : polyL1Norm Q ≤ polyL1Norm (P - Q) + polyL1Norm P := by
      calc polyL1Norm Q
          = polyL1Norm (-(P - Q) + P) := by rw [neg_sub, sub_add_cancel]
        _ ≤ polyL1Norm (-(P - Q)) + polyL1Norm P := polyL1Norm_add_le (-(P - Q)) P
        _ = polyL1Norm (P - Q) + polyL1Norm P := by rw [polyL1Norm_neg]
    linarith

/-- Finite-sum triangle inequality for `polyL1Norm` over an arbitrary `Finset`
(`\ref{lem:turan-env-poly-l1-linear-ops}`). -/
theorem polyL1Norm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) :
    polyL1Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polyL1Norm (f i) := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, polyL1Norm_zero]
  | cons a t ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    calc polyL1Norm (f a + ∑ i ∈ t, f i)
        ≤ polyL1Norm (f a) + polyL1Norm (∑ i ∈ t, f i) := polyL1Norm_add_le _ _
      _ ≤ polyL1Norm (f a) + ∑ i ∈ t, polyL1Norm (f i) := by linarith

/-- **Banach-Algebra Submultiplicativity of `polyL1Norm`:** for any $P, Q \in \mathbb{C}[X]$,
$\|P Q\|_1 \le \|P\|_1 \|Q\|_1$ (`\ref{thm:turan-env-poly-l1-submult}`). -/
theorem polyL1Norm_mul_le (P Q : Polynomial ℂ) :
    polyL1Norm (P * Q) ≤ polyL1Norm P * polyL1Norm Q := by
  have hmul :
      P * Q =
        ∑ i ∈ P.support, ∑ j ∈ Q.support,
          Polynomial.monomial (i + j) (P.coeff i * Q.coeff j) := by
    rw [Polynomial.mul_eq_sum_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.sum_def]
  calc polyL1Norm (P * Q)
      = polyL1Norm
          (∑ i ∈ P.support, ∑ j ∈ Q.support,
            Polynomial.monomial (i + j) (P.coeff i * Q.coeff j)) := by
        rw [← hmul]
    _ ≤ ∑ i ∈ P.support,
          polyL1Norm
            (∑ j ∈ Q.support, Polynomial.monomial (i + j) (P.coeff i * Q.coeff j)) :=
        polyL1Norm_sum_le P.support _
    _ ≤ ∑ i ∈ P.support, ∑ j ∈ Q.support,
          polyL1Norm (Polynomial.monomial (i + j) (P.coeff i * Q.coeff j)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact polyL1Norm_sum_le Q.support _
    _ = ∑ i ∈ P.support, ∑ j ∈ Q.support, ‖P.coeff i‖ * ‖Q.coeff j‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [polyL1Norm_monomial, norm_mul]
    _ = polyL1Norm P * polyL1Norm Q := by
        rw [polyL1Norm_def, polyL1Norm_def, Finset.sum_mul_sum]

/-- Power inequality for `polyL1Norm`: $\|P^n\|_1 \le \|P\|_1^n$ for all $n \in \mathbb{N}$
(`\ref{thm:turan-env-poly-l1-submult}`). -/
theorem polyL1Norm_pow_le (P : Polynomial ℂ) (n : ℕ) :
    polyL1Norm (P ^ n) ≤ polyL1Norm P ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, polyL1Norm_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    calc polyL1Norm (P ^ k * P)
        ≤ polyL1Norm (P ^ k) * polyL1Norm P := polyL1Norm_mul_le (P ^ k) P
      _ ≤ polyL1Norm P ^ k * polyL1Norm P :=
          mul_le_mul_of_nonneg_right ih (polyL1Norm_nonneg P)

/-- Finite-product submultiplicativity for `polyL1Norm` over an arbitrary `Finset`
(`\ref{thm:turan-env-poly-l1-submult}`). -/
theorem polyL1Norm_prod_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) :
    polyL1Norm (∏ i ∈ s, f i) ≤ ∏ i ∈ s, polyL1Norm (f i) := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, polyL1Norm_one]
  | cons a t ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    calc polyL1Norm (f a * ∏ i ∈ t, f i)
        ≤ polyL1Norm (f a) * polyL1Norm (∏ i ∈ t, f i) := polyL1Norm_mul_le _ _
      _ ≤ polyL1Norm (f a) * ∏ i ∈ t, polyL1Norm (f i) :=
          mul_le_mul_of_nonneg_left ih (polyL1Norm_nonneg (f a))

/-- Pointwise triangle-inequality majorant for evaluating $P(z)$ at any $z \in \mathbb{C}$
(`\ref{prop:turan-env-eval-and-const-cancel}`). -/
theorem norm_eval_le_sum_norm_coeff_mul_pow (P : Polynomial ℂ) (z : ℂ) :
    ‖P.eval z‖ ≤ ∑ k ∈ P.support, ‖P.coeff k‖ * ‖z‖ ^ k := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  calc ‖∑ k ∈ P.support, P.coeff k * z ^ k‖
      ≤ ∑ k ∈ P.support, ‖P.coeff k * z ^ k‖ := norm_sum_le P.support _
    _ = ∑ k ∈ P.support, ‖P.coeff k‖ * ‖z‖ ^ k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [norm_mul, norm_pow]

/-- **Unit-Disk Evaluation Bound:** for every polynomial $P \in \mathbb{C}[X]$ and every point $w$
in the closed unit disk $\|w\| \le 1$, $\|P(w)\| \le \|P\|_1$
(`\ref{prop:turan-env-eval-and-const-cancel}`). -/
theorem norm_eval_le_polyL1Norm (P : Polynomial ℂ) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    ‖P.eval w‖ ≤ polyL1Norm P := by
  calc ‖P.eval w‖
      ≤ ∑ k ∈ P.support, ‖P.coeff k‖ * ‖w‖ ^ k := norm_eval_le_sum_norm_coeff_mul_pow P w
    _ ≤ ∑ k ∈ P.support, ‖P.coeff k‖ * 1 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg w) hw) (norm_nonneg (P.coeff k))
    _ = polyL1Norm P := by
        rw [polyL1Norm_def]
        refine Finset.sum_congr rfl fun k _ ↦ mul_one _

/-- Erasing the constant term of $P$ subtracts exactly $\|P_0\|$ from `polyL1Norm P`
(`\ref{prop:turan-env-eval-and-const-cancel}`). -/
theorem polyL1Norm_erase_zero_eq_sub (P : Polynomial ℂ) :
    polyL1Norm (P.erase 0) = polyL1Norm P - ‖P.coeff 0‖ := by
  rw [polyL1Norm_def, Polynomial.support_erase]
  by_cases h0 : 0 ∈ P.support
  · have hsum :
        ‖P.coeff 0‖ + ∑ k ∈ P.support.erase 0, ‖P.coeff k‖ = polyL1Norm P := by
      rw [polyL1Norm_def]
      exact Finset.add_sum_erase P.support (fun k ↦ ‖P.coeff k‖) h0
    have heq :
        ∑ k ∈ P.support.erase 0, ‖(P.erase 0).coeff k‖ =
          ∑ k ∈ P.support.erase 0, ‖P.coeff k‖ := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [Finset.ne_of_mem_erase hk]
    rw [heq]
    linarith
  · have hcoeff0 : P.coeff 0 = 0 := Polynomial.notMem_support_iff.mp h0
    rw [Finset.erase_eq_of_notMem h0, hcoeff0, norm_zero, sub_zero, polyL1Norm_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkne : k ≠ 0 := fun heq ↦ h0 (heq ▸ hk)
    simp [hkne]

/-- When $P_0 = 1$, subtracting $P$ from $1$ cancels the constant term and preserves the support of
all positive-degree coefficients (`\ref{prop:turan-env-eval-and-const-cancel}`). -/
theorem support_one_sub_of_coeff_zero_eq_one (P : Polynomial ℂ) (h0 : P.coeff 0 = 1) :
    (1 - P).support = P.support.erase 0 := by
  ext k
  rw [Polynomial.mem_support_iff, Finset.mem_erase, Polynomial.mem_support_iff,
    Polynomial.coeff_sub, Polynomial.coeff_one]
  by_cases hk : k = 0
  · subst hk
    simp [h0]
  · simp [hk]

/-- **Exact Constant-Term Cancellation Identity:** if $P \in \mathbb{C}[X]$ has constant coefficient
$P_0 = 1$, then $\|1 - P\|_1 = \|P\|_1 - 1$ (`\ref{prop:turan-env-eval-and-const-cancel}`). -/
theorem polyL1Norm_one_sub_eq (P : Polynomial ℂ) (h0 : P.coeff 0 = 1) :
    polyL1Norm (1 - P) = polyL1Norm P - 1 := by
  have h0_mem : 0 ∈ P.support := by
    rw [Polynomial.mem_support_iff, h0]
    exact one_ne_zero
  have hsplit :
      ‖P.coeff 0‖ + ∑ k ∈ P.support.erase 0, ‖P.coeff k‖ = polyL1Norm P := by
    rw [polyL1Norm_def]
    exact Finset.add_sum_erase P.support (fun k ↦ ‖P.coeff k‖) h0_mem
  rw [h0, norm_one] at hsplit
  rw [polyL1Norm_def, support_one_sub_of_coeff_zero_eq_one P h0]
  have hsum :
      ∑ k ∈ P.support.erase 0, ‖(1 - P).coeff k‖ =
        ∑ k ∈ P.support.erase 0, ‖P.coeff k‖ := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkne : k ≠ 0 := Finset.ne_of_mem_erase hk
    rw [Polynomial.coeff_sub, Polynomial.coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h hkne),
      zero_sub, norm_neg]
  rw [hsum]
  linarith

/-- Symmetric constant-term cancellation form $\|P - 1\|_1 = \|P\|_1 - 1$ when $P_0 = 1$
(`\ref{prop:turan-env-eval-and-const-cancel}`). -/
theorem polyL1Norm_sub_one_eq (P : Polynomial ℂ) (h0 : P.coeff 0 = 1) :
    polyL1Norm (P - 1) = polyL1Norm P - 1 := by
  rw [← polyL1Norm_neg (P - 1), neg_sub, polyL1Norm_one_sub_eq P h0]

/-! ### 2. Reciprocal Factor Products, Hockey-Stick Sums, and Filter Envelopes -/

/-- Exact $\ell^1$ coefficient norm of an affine binomial $1 + u X$:
$\|1 + u X\|_1 = 1 + \|u\|$ (`\ref{lem:turan-env-recip-prod-bound}`). -/
theorem polyL1Norm_one_add_C_mul_X (u : ℂ) :
    polyL1Norm (1 + Polynomial.C u * Polynomial.X) = 1 + ‖u‖ := by
  have hdisj : Disjoint (1 : Polynomial ℂ).support (Polynomial.C u * Polynomial.X).support := by
    rw [Finset.disjoint_left]
    intro k hk1 hkX
    have hk0 : k = 0 := by
      have hsub := Polynomial.support_C_subset (1 : ℂ)
      rw [Polynomial.C_1] at hsub
      exact Finset.mem_singleton.mp (hsub hk1)
    have hk1' : k = 1 :=
      Finset.mem_singleton.mp (Polynomial.support_C_mul_X_subset u hkX)
    omega
  rw [polyL1Norm_add_eq_of_disjoint_support 1 (Polynomial.C u * Polynomial.X) hdisj]
  rw [polyL1Norm_one, polyL1Norm_C_mul_X]

/-- Exact $\ell^1$ coefficient norm of a reciprocal linear factor $1 - u X$:
$\|1 - u X\|_1 = 1 + \|u\|$ (`\ref{lem:turan-env-recip-prod-bound}`). -/
theorem polyL1Norm_one_sub_C_mul_X (u : ℂ) :
    polyL1Norm (1 - Polynomial.C u * Polynomial.X) = 1 + ‖u‖ := by
  have hrewrite :
      (1 : Polynomial ℂ) - Polynomial.C u * Polynomial.X =
        1 + Polynomial.C (-u) * Polynomial.X := by
    rw [map_neg, neg_mul, sub_eq_add_neg]
  rw [hrewrite, polyL1Norm_one_add_C_mul_X, norm_neg]

/-- For every $u \in \mathbb{C}$ in the closed unit disk $\|u\| \le 1$, the reciprocal linear
factor $1 - u X$ satisfies $\|1 - u X\|_1 \le 2$ (`\ref{lem:turan-env-recip-prod-bound}`). -/
theorem polyL1Norm_one_sub_C_mul_X_le (u : ℂ) (hu : ‖u‖ ≤ 1) :
    polyL1Norm (1 - Polynomial.C u * Polynomial.X) ≤ 2 := by
  rw [polyL1Norm_one_sub_C_mul_X]
  linarith

/-- Equality $\|1 - u X\|_1 = 2$ holds if and only if $u$ lies on the unit circle $\|u\| = 1$
(`\ref{lem:turan-env-recip-prod-bound}`). -/
theorem polyL1Norm_one_sub_C_mul_X_eq_two_iff (u : ℂ) :
    polyL1Norm (1 - Polynomial.C u * Polynomial.X) = 2 ↔ ‖u‖ = 1 := by
  rw [polyL1Norm_one_sub_C_mul_X]
  constructor
  · intro h
    linarith
  · intro h
    linarith

/-- General `Finset` reciprocal linear factor product bound: if $\|u_i\| \le 1$ for all $i \in s$,
then $\|\prod_{i \in s} (1 - u_i X)\|_1 \le 2^{|s|}$ (`\ref{lem:turan-env-recip-prod-bound}`). -/
theorem polyL1Norm_recip_prod_finset_le {ι : Type*} (s : Finset ι) (u : ι → ℂ)
    (hu : ∀ i ∈ s, ‖u i‖ ≤ 1) :
    polyL1Norm (∏ i ∈ s, (1 - Polynomial.C (u i) * Polynomial.X)) ≤ (2 : ℝ) ^ s.card := by
  calc polyL1Norm (∏ i ∈ s, (1 - Polynomial.C (u i) * Polynomial.X))
      ≤ ∏ i ∈ s, polyL1Norm (1 - Polynomial.C (u i) * Polynomial.X) :=
        polyL1Norm_prod_le s _
    _ ≤ ∏ _i ∈ s, (2 : ℝ) := by
        refine Finset.prod_le_prod₀ ?_ ?_
        · intro i _
          exact polyL1Norm_nonneg _
        · intro i hi
          exact polyL1Norm_one_sub_C_mul_X_le (u i) (hu i hi)
    _ = (2 : ℝ) ^ s.card := Finset.prod_const (2 : ℝ)

/-- **Reciprocal Factor Product Bound:** for $n$ unit-disk parameters $u : \mathrm{Fin}\,n \to
\mathbb{C}$ with $\|u_j\| \le 1$, the annihilating polynomial $\prod_{j < n} (1 - u_j X)$ has
$\ell^1$ coefficient norm at most $2^n$ (`\ref{lem:turan-env-recip-prod-bound}`). -/
theorem polyL1Norm_recip_prod_le {n : ℕ} (u : Fin n → ℂ) (hu : ∀ j : Fin n, ‖u j‖ ≤ 1) :
    polyL1Norm (∏ j : Fin n, (1 - Polynomial.C (u j) * Polynomial.X)) ≤ (2 : ℝ) ^ n := by
  have h := polyL1Norm_recip_prod_finset_le Finset.univ u (fun j _ ↦ hu j)
  rwa [Finset.card_fin] at h

/-- Every finite product of normalized linear factors $1 - u_i X$ has constant coefficient $1$
(`\ref{lem:turan-env-recip-prod-bound}`). -/
theorem coeff_zero_recip_prod {ι : Type*} (s : Finset ι) (u : ι → ℂ) :
    (∏ i ∈ s, (1 - Polynomial.C (u i) * Polynomial.X)).coeff 0 = 1 := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.prod_empty, AddMonoidAlgebra.coeff_one_zero]
  | cons a t ha ih =>
    rw [Finset.prod_cons, Polynomial.mul_coeff_zero, ih, mul_one, Polynomial.coeff_sub,
      AddMonoidAlgebra.coeff_one_zero, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero,
      sub_zero]

/-- **Hockey-Stick Identity (Zhu Shijie's Identity):** for every $n \ge 1$ and $m \in \mathbb{N}$,
the negative-binomial coefficients $(1 - X)^{-n} = \sum_{r \ge 0} \binom{r+n-1}{n-1} X^r$ satisfy
$\sum_{r=0}^m \binom{r+n-1}{n-1} = \binom{m+n}{n}$
(`\ref{prop:turan-env-hockey-stick-trunc}`). -/
theorem sum_choose_hockey_stick (n m : ℕ) (hn : 0 < n) :
    ∑ r ∈ Finset.range (m + 1), Nat.choose (r + n - 1) (n - 1) = Nat.choose (m + n) n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hterms :
      ∀ r ∈ Finset.range (m + 1),
        Nat.choose (r + (k + 1) - 1) (k + 1 - 1) = Nat.choose (r + k) k := by
    intro r _
    rw [Nat.add_succ_sub_one, Nat.add_sub_cancel]
  rw [Finset.sum_congr rfl hterms]
  have hsum := Nat.sum_range_add_choose m k
  rwa [Nat.add_assoc m k 1] at hsum

/-- Real-cast form of the hockey-stick identity (`\ref{prop:turan-env-hockey-stick-trunc}`). -/
theorem sum_choose_hockey_stick_real (n m : ℕ) (hn : 0 < n) :
    ∑ r ∈ Finset.range (m + 1), (Nat.choose (r + n - 1) (n - 1) : ℝ) =
      (Nat.choose (m + n) n : ℝ) := by
  have h := congrArg (Nat.cast (R := ℝ)) (sum_choose_hockey_stick n m hn)
  simpa [Nat.cast_sum] using h

/-- Coefficient extraction for a finite Taylor polynomial $\sum_{r < N} d_r X^r$. -/
private lemma coeff_sum_range_C_mul_X_pow (N : ℕ) (d : ℕ → ℂ) (k : ℕ) :
    (∑ r ∈ Finset.range N, Polynomial.C (d r) * Polynomial.X ^ r).coeff k =
      if k < N then d k else 0 := by
  rw [Polynomial.finsetSum_coeff]
  have hterm :
      ∀ r ∈ Finset.range N,
        (Polynomial.C (d r) * Polynomial.X ^ r).coeff k = if k = r then d r else 0 := by
    intro r _
    exact Polynomial.coeff_C_mul_X_pow (d r) r k
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq (Finset.range N) k d]
  simp [Finset.mem_range]

/-- Exact $\ell^1$ coefficient norm of a finite monomial sum $\sum_{r < N} d_r X^r$: because the
powers $X^r$ have pairwise distinct degrees, there is no inter-term cancellation and
$\|\sum_{r < N} d_r X^r\|_1 = \sum_{r < N} \|d_r\|$
(`\ref{prop:turan-env-hockey-stick-trunc}`). -/
theorem polyL1Norm_sum_range_C_mul_X_pow (N : ℕ) (d : ℕ → ℂ) :
    polyL1Norm (∑ r ∈ Finset.range N, Polynomial.C (d r) * Polynomial.X ^ r) =
      ∑ r ∈ Finset.range N, ‖d r‖ := by
  let Q : Polynomial ℂ := ∑ r ∈ Finset.range N, Polynomial.C (d r) * Polynomial.X ^ r
  have hsupp : Q.support ⊆ Finset.range N := by
    intro k hk
    rw [Polynomial.mem_support_iff, coeff_sum_range_C_mul_X_pow] at hk
    rw [Finset.mem_range]
    by_contra hnot
    rw [ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt hnot)] at hk
    exact hk rfl
  rw [polyL1Norm_eq_sum_of_support_subset Q (Finset.range N) hsupp]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_lt : r < N := Finset.mem_range.mp hr
  dsimp only [Q]
  rw [coeff_sum_range_C_mul_X_pow, ite_eq_left_iff.mpr (fun hnot ↦ absurd hr_lt hnot)]

/-- **Truncated Reciprocal Series Binomial Bound:** if $n \ge 1$ and the Taylor coefficients
$d_0, \dots, d_m \in \mathbb{C}$ satisfy $\|d_r\| \le \binom{r+n-1}{n-1}$ for all $0 \le r \le m$,
then $\|\sum_{r=0}^m d_r X^r\|_1 \le \binom{m+n}{n}$
(`\ref{prop:turan-env-hockey-stick-trunc}`). -/
theorem polyL1Norm_trunc_le_choose {n : ℕ} (hn : 0 < n) (m : ℕ) (d : ℕ → ℂ)
    (hd : ∀ r ≤ m, ‖d r‖ ≤ (Nat.choose (r + n - 1) (n - 1) : ℝ)) :
    polyL1Norm (∑ r ∈ Finset.range (m + 1), Polynomial.C (d r) * Polynomial.X ^ r) ≤
      (Nat.choose (m + n) n : ℝ) := by
  rw [polyL1Norm_sum_range_C_mul_X_pow]
  calc ∑ r ∈ Finset.range (m + 1), ‖d r‖
      ≤ ∑ r ∈ Finset.range (m + 1), (Nat.choose (r + n - 1) (n - 1) : ℝ) := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        exact hd r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
    _ = (Nat.choose (m + n) n : ℝ) := sum_choose_hockey_stick_real n m hn

/-- **Combined Filter Norm Bound:** if $A, B \in \mathbb{C}[X]$ both have constant coefficient $1$
and satisfy $\|A\|_1 \le M_A$ and $\|B\|_1 \le M_B$ with $M_A \ge 0$, then
$\|1 - A B\|_1 \le M_A M_B - 1$ (`\ref{thm:turan-env-combined-filter-bound}`). -/
theorem polyL1Norm_one_sub_mul_le (A B : Polynomial ℂ) (hA0 : A.coeff 0 = 1)
    (hB0 : B.coeff 0 = 1) (MA MB : ℝ) (hMA : polyL1Norm A ≤ MA) (hMB : polyL1Norm B ≤ MB)
    (hA_nn : 0 ≤ MA) :
    polyL1Norm (1 - A * B) ≤ MA * MB - 1 := by
  have hAB0 : (A * B).coeff 0 = 1 := by
    rw [Polynomial.mul_coeff_zero, hA0, hB0, mul_one]
  rw [polyL1Norm_one_sub_eq (A * B) hAB0]
  have hprod : polyL1Norm (A * B) ≤ MA * MB := by
    calc polyL1Norm (A * B)
        ≤ polyL1Norm A * polyL1Norm B := polyL1Norm_mul_le A B
      _ ≤ MA * MB := mul_le_mul hMA hMB (polyL1Norm_nonneg B) hA_nn
  linarith

/-- Specialization of `polyL1Norm_one_sub_mul_le` to the reciprocal linear product
$A(X) = \prod_{j < n} (1 - u_j X)$ ($|u_j| \le 1$) and a normalized degree-$m$ series truncation
$B(X) = \sum_{r=0}^m d_r X^r$ with $d_0 = 1$ and $|d_r| \le \binom{r+n-1}{n-1}$, yielding the sharp
Turán denominator $2^n \binom{m+n}{n} - 1$ (`\ref{thm:turan-env-combined-filter-bound}`). -/
theorem polyL1Norm_one_sub_recip_mul_trunc_le {n : ℕ} (hn : 0 < n) (m : ℕ)
    (u : Fin n → ℂ) (hu : ∀ j : Fin n, ‖u j‖ ≤ 1) (d : ℕ → ℂ) (hd0 : d 0 = 1)
    (hd : ∀ r ≤ m, ‖d r‖ ≤ (Nat.choose (r + n - 1) (n - 1) : ℝ)) :
    polyL1Norm
        (1 - (∏ j : Fin n, (1 - Polynomial.C (u j) * Polynomial.X)) *
          (∑ r ∈ Finset.range (m + 1), Polynomial.C (d r) * Polynomial.X ^ r)) ≤
      (2 : ℝ) ^ n * (Nat.choose (m + n) n : ℝ) - 1 := by
  have hA0 : (∏ j : Fin n, (1 - Polynomial.C (u j) * Polynomial.X)).coeff 0 = 1 :=
    coeff_zero_recip_prod Finset.univ u
  have hB0 : (∑ r ∈ Finset.range (m + 1), Polynomial.C (d r) * Polynomial.X ^ r).coeff 0 = 1 := by
    rw [coeff_sum_range_C_mul_X_pow, ite_eq_left_iff.mpr (fun hnot ↦ absurd (Nat.succ_pos m) hnot),
      hd0]
  have hMA : polyL1Norm (∏ j : Fin n, (1 - Polynomial.C (u j) * Polynomial.X)) ≤ (2 : ℝ) ^ n :=
    polyL1Norm_recip_prod_le u hu
  have hMB :
      polyL1Norm (∑ r ∈ Finset.range (m + 1), Polynomial.C (d r) * Polynomial.X ^ r) ≤
        (Nat.choose (m + n) n : ℝ) :=
    polyL1Norm_trunc_le_choose hn m d hd
  exact polyL1Norm_one_sub_mul_le _ _ hA0 hB0 ((2 : ℝ) ^ n) (Nat.choose (m + n) n : ℝ) hMA hMB
    (by positivity)

/-! ### 3. Turán's First Main Theorem Constants and Elementary Exponential Comparison -/

/-- The sharp Turán First Main Theorem lower-bound constant
$\bigl(2^n \binom{m+n}{n} - 1\bigr)^{-1}$ arising from constant-term cancellation in the reciprocal
filter polynomial (`\ref{def:turan-env-constants}`; Turán 1984, Ch. 6). -/
@[expose] noncomputable def turanFirstSharpConst (m n : ℕ) : ℝ :=
  ((2 : ℝ) ^ n * (Nat.choose (m + n) n : ℝ) - 1)⁻¹

/-- The unshifted binomial Turán constant $\bigl(2^n \binom{m+n}{n}\bigr)^{-1}$
(`\ref{def:turan-env-constants}`; Montgomery 1994, Ch. 5). -/
@[expose] noncomputable def turanFirstBinomConst (m n : ℕ) : ℝ :=
  ((2 : ℝ) ^ n * (Nat.choose (m + n) n : ℝ))⁻¹

/-- The elementary exponential Turán constant $\bigl(\frac{n}{2 e (m + n)}\bigr)^n$
(`\ref{def:turan-env-constants}`; Turán 1984, Ch. 6; Montgomery 1994, Ch. 5). -/
@[expose] noncomputable def turanFirstExpConst (m n : ℕ) : ℝ :=
  ((n : ℝ) / (2 * Real.exp 1 * ((m + n : ℕ) : ℝ))) ^ n

/-- Explicit defining formula for `turanFirstSharpConst` (`\ref{def:turan-env-constants}`). -/
theorem turanFirstSharpConst_eq (m n : ℕ) :
    turanFirstSharpConst m n = ((2 : ℝ) ^ n * (Nat.choose (m + n) n : ℝ) - 1)⁻¹ :=
  rfl

/-- Explicit defining formula for `turanFirstBinomConst` (`\ref{def:turan-env-constants}`). -/
theorem turanFirstBinomConst_eq (m n : ℕ) :
    turanFirstBinomConst m n = ((2 : ℝ) ^ n * (Nat.choose (m + n) n : ℝ))⁻¹ :=
  rfl

/-- Explicit defining formula for `turanFirstExpConst` (`\ref{def:turan-env-constants}`). -/
theorem turanFirstExpConst_eq (m n : ℕ) :
    turanFirstExpConst m n = ((n : ℝ) / (2 * Real.exp 1 * ((m + n : ℕ) : ℝ))) ^ n :=
  rfl

/-- Every binomial coefficient $\binom{m+n}{n}$ is at least $1$
(`\ref{lem:turan-env-choose-exp-bound}`). -/
theorem one_le_choose_add (m n : ℕ) :
    1 ≤ Nat.choose (m + n) n :=
  Nat.choose_pos (Nat.le_add_left n m)

/-- For all $m \in \mathbb{N}$ and $n \ge 1$, $2 \le 2^n \binom{m+n}{n}$
(`\ref{lem:turan-env-choose-exp-bound}`). -/
theorem one_le_two_pow_mul_choose (m n : ℕ) (hn : 0 < n) :
    (2 : ℝ) ≤ (2 : ℝ) ^ n * (Nat.choose (m + n) n : ℝ) := by
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    calc (2 : ℝ)
        = (2 : ℝ) ^ 1 := (pow_one (2 : ℝ)).symm
      _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hchoose : (1 : ℝ) ≤ (Nat.choose (m + n) n : ℝ) := by
    exact_mod_cast one_le_choose_add m n
  calc (2 : ℝ)
      = (2 : ℝ) * 1 := (mul_one (2 : ℝ)).symm
    _ ≤ (2 : ℝ) ^ n * (Nat.choose (m + n) n : ℝ) :=
        mul_le_mul hpow hchoose zero_le_one (by positivity)

/-- For all $m \in \mathbb{N}$ and $n \ge 1$, the sharp Turán denominator satisfies
$1 \le 2^n \binom{m+n}{n} - 1$ (`\ref{lem:turan-env-choose-exp-bound}`). -/
theorem one_le_two_pow_mul_choose_sub_one (m n : ℕ) (hn : 0 < n) :
    (1 : ℝ) ≤ (2 : ℝ) ^ n * (Nat.choose (m + n) n : ℝ) - 1 := by
  have h := one_le_two_pow_mul_choose m n hn
  linarith

/-- Falling-factorial upper bound $\binom{m+n}{n} n! \le (m + n)^n$
(`\ref{lem:turan-env-choose-exp-bound}`). -/
theorem choose_mul_factorial_le_pow (m n : ℕ) :
    Nat.choose (m + n) n * Nat.factorial n ≤ (m + n) ^ n := by
  calc Nat.choose (m + n) n * Nat.factorial n
      = Nat.factorial n * Nat.choose (m + n) n := Nat.mul_comm _ _
    _ = Nat.descFactorial (m + n) n := (Nat.descFactorial_eq_factorial_mul_choose (m + n) n).symm
    _ ≤ (m + n) ^ n := Nat.descFactorial_le_pow (m + n) n

/-- Rescaled binomial-factorial bound: for $n \ge 1$,
$\binom{m+n}{n} \bigl(\frac{n}{m+n}\bigr)^n \le \frac{n^n}{n!}$
(`\ref{lem:turan-env-choose-exp-bound}`). -/
theorem choose_mul_pow_le_pow_div_factorial (m n : ℕ) (hn : 0 < n) :
    (Nat.choose (m + n) n : ℝ) * ((n : ℝ) / ((m + n : ℕ) : ℝ)) ^ n ≤
      (n : ℝ) ^ n / (Nat.factorial n : ℝ) := by
  have hmn_pos : (0 : ℝ) < ((m + n : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_pos_right m hn
  have hmn_pow_pos : (0 : ℝ) < ((m + n : ℕ) : ℝ) ^ n := pow_pos hmn_pos n
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by
    exact_mod_cast Nat.factorial_pos n
  have hnat :
      (Nat.choose (m + n) n : ℝ) * (Nat.factorial n : ℝ) ≤ ((m + n : ℕ) : ℝ) ^ n := by
    exact_mod_cast choose_mul_factorial_le_pow m n
  rw [div_pow, ← mul_div_assoc]
  rw [div_le_div_iff₀ hmn_pow_pos hfac_pos]
  calc (Nat.choose (m + n) n : ℝ) * (n : ℝ) ^ n * (Nat.factorial n : ℝ)
      = ((Nat.choose (m + n) n : ℝ) * (Nat.factorial n : ℝ)) * (n : ℝ) ^ n := by ring
    _ ≤ ((m + n : ℕ) : ℝ) ^ n * (n : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right hnat (by positivity)
    _ = (n : ℝ) ^ n * ((m + n : ℕ) : ℝ) ^ n := mul_comm _ _

/-- Elementary Taylor-term bound $\frac{n^n}{n!} \le e^n$ obtained from the single degree-$n$ term
of $\exp(n) = \sum_{k \ge 0} n^k / k!$ (`\ref{lem:turan-env-choose-exp-bound}`). -/
theorem pow_div_factorial_le_exp_one_pow (n : ℕ) :
    (n : ℝ) ^ n / (Nat.factorial n : ℝ) ≤ Real.exp 1 ^ n := by
  calc (n : ℝ) ^ n / (Nat.factorial n : ℝ)
      ≤ Real.exp (n : ℝ) := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
    _ = Real.exp ((n : ℝ) * 1) := by rw [mul_one]
    _ = Real.exp 1 ^ n := Real.exp_nat_mul 1 n

/-- **Elementary Binomial-to-Exponential Bound:** for all $m \in \mathbb{N}$ and $n \ge 1$,
$\binom{m+n}{n} \bigl(\frac{n}{m+n}\bigr)^n \le e^n$
(`\ref{lem:turan-env-choose-exp-bound}`). -/
theorem choose_mul_pow_le_exp_pow (m n : ℕ) (hn : 0 < n) :
    (Nat.choose (m + n) n : ℝ) * ((n : ℝ) / ((m + n : ℕ) : ℝ)) ^ n ≤ Real.exp 1 ^ n :=
  (choose_mul_pow_le_pow_div_factorial m n hn).trans (pow_div_factorial_le_exp_one_pow n)

/-- Upper bound $2^n \binom{m+n}{n} \le \bigl(\frac{2 e (m + n)}{n}\bigr)^n$ on the inverse of
`turanFirstBinomConst` (`\ref{lem:turan-env-choose-exp-bound}`). -/
theorem two_pow_mul_choose_le_inv_expConst (m n : ℕ) (hn : 0 < n) :
    (2 : ℝ) ^ n * (Nat.choose (m + n) n : ℝ) ≤
      ((2 * Real.exp 1 * ((m + n : ℕ) : ℝ)) / (n : ℝ)) ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmn_pos : (0 : ℝ) < ((m + n : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_pos_right m hn
  have hexp := choose_mul_pow_le_exp_pow m n hn
  have hscaled :
      (2 : ℝ) ^ n * ((Nat.choose (m + n) n : ℝ) * ((n : ℝ) / ((m + n : ℕ) : ℝ)) ^ n) ≤
        (2 : ℝ) ^ n * Real.exp 1 ^ n :=
    mul_le_mul_of_nonneg_left hexp (by positivity)
  have hcancel :
      ((n : ℝ) / ((m + n : ℕ) : ℝ)) ^ n * (((m + n : ℕ) : ℝ) / (n : ℝ)) ^ n = 1 := by
    rw [← mul_pow]
    have hinner : ((n : ℝ) / ((m + n : ℕ) : ℝ)) * (((m + n : ℕ) : ℝ) / (n : ℝ)) = 1 := by
      field_simp [hn_pos.ne', hmn_pos.ne']
    rw [hinner, one_pow]
  calc (2 : ℝ) ^ n * (Nat.choose (m + n) n : ℝ)
      = (2 : ℝ) ^ n * (Nat.choose (m + n) n : ℝ) * 1 := (mul_one _).symm
    _ = (2 : ℝ) ^ n * (Nat.choose (m + n) n : ℝ) *
          (((n : ℝ) / ((m + n : ℕ) : ℝ)) ^ n * (((m + n : ℕ) : ℝ) / (n : ℝ)) ^ n) := by
        rw [hcancel]
    _ = ((2 : ℝ) ^ n * ((Nat.choose (m + n) n : ℝ) * ((n : ℝ) / ((m + n : ℕ) : ℝ)) ^ n)) *
          (((m + n : ℕ) : ℝ) / (n : ℝ)) ^ n := by ring
    _ ≤ ((2 : ℝ) ^ n * Real.exp 1 ^ n) * (((m + n : ℕ) : ℝ) / (n : ℝ)) ^ n :=
        mul_le_mul_of_nonneg_right hscaled (by positivity)
    _ = ((2 * Real.exp 1 * ((m + n : ℕ) : ℝ)) / (n : ℝ)) ^ n := by
        rw [← mul_pow, ← mul_pow]
        congr 1
        ring

/-- Strict positivity of `turanFirstExpConst m n` for $n \ge 1$
(`\ref{thm:turan-env-constant-hierarchy}`). -/
theorem turanFirstExpConst_pos (m n : ℕ) (hn : 0 < n) :
    0 < turanFirstExpConst m n := by
  rw [turanFirstExpConst_eq]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmn_pos : (0 : ℝ) < ((m + n : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_pos_right m hn
  have hden_pos : 0 < 2 * Real.exp 1 * ((m + n : ℕ) : ℝ) :=
    mul_pos (mul_pos zero_lt_two (Real.exp_pos 1)) hmn_pos
  exact pow_pos (div_pos hn_pos hden_pos) n

/-- Strict positivity of `turanFirstBinomConst m n` for $n \ge 1$
(`\ref{thm:turan-env-constant-hierarchy}`). -/
theorem turanFirstBinomConst_pos (m n : ℕ) (hn : 0 < n) :
    0 < turanFirstBinomConst m n := by
  rw [turanFirstBinomConst_eq, inv_pos]
  have h2 := one_le_two_pow_mul_choose m n hn
  linarith

/-- Strict positivity of `turanFirstSharpConst m n` for $n \ge 1$
(`\ref{thm:turan-env-constant-hierarchy}`). -/
theorem turanFirstSharpConst_pos (m n : ℕ) (hn : 0 < n) :
    0 < turanFirstSharpConst m n := by
  rw [turanFirstSharpConst_eq, inv_pos]
  have h1 := one_le_two_pow_mul_choose_sub_one m n hn
  linarith

/-- **Exponential-to-Binomial Constant Comparison:** for all $m \in \mathbb{N}$ and $n \ge 1$,
`turanFirstExpConst m n ≤ turanFirstBinomConst m n`
(`\ref{thm:turan-env-constant-hierarchy}`). -/
theorem turanFirstExpConst_le_binomConst (m n : ℕ) (hn : 0 < n) :
    turanFirstExpConst m n ≤ turanFirstBinomConst m n := by
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ n * (Nat.choose (m + n) n : ℝ) := by
    have h2 := one_le_two_pow_mul_choose m n hn
    linarith
  have hinv := inv_anti₀ hden_pos (two_pow_mul_choose_le_inv_expConst m n hn)
  have hexp_eq :
      (((2 * Real.exp 1 * ((m + n : ℕ) : ℝ)) / (n : ℝ)) ^ n)⁻¹ = turanFirstExpConst m n := by
    rw [turanFirstExpConst_eq, ← inv_pow, inv_div]
  rwa [hexp_eq, ← turanFirstBinomConst_eq] at hinv

/-- **Binomial-to-Sharp Constant Comparison:** for all $m \in \mathbb{N}$ and $n \ge 1$,
`turanFirstBinomConst m n ≤ turanFirstSharpConst m n`
(`\ref{thm:turan-env-constant-hierarchy}`). -/
theorem turanFirstBinomConst_le_sharpConst (m n : ℕ) (hn : 0 < n) :
    turanFirstBinomConst m n ≤ turanFirstSharpConst m n := by
  rw [turanFirstBinomConst_eq, turanFirstSharpConst_eq]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n * (Nat.choose (m + n) n : ℝ) - 1 := by
    have h1 := one_le_two_pow_mul_choose_sub_one m n hn
    linarith
  have hle :
      (2 : ℝ) ^ n * (Nat.choose (m + n) n : ℝ) - 1 ≤
        (2 : ℝ) ^ n * (Nat.choose (m + n) n : ℝ) := by
    linarith
  exact inv_anti₀ hpos hle

/-- Strict separation `turanFirstBinomConst m n < turanFirstSharpConst m n` for $n \ge 1$
(`\ref{thm:turan-env-constant-hierarchy}`). -/
theorem turanFirstBinomConst_lt_sharpConst (m n : ℕ) (hn : 0 < n) :
    turanFirstBinomConst m n < turanFirstSharpConst m n := by
  rw [turanFirstBinomConst_eq, turanFirstSharpConst_eq]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n * (Nat.choose (m + n) n : ℝ) - 1 := by
    have h1 := one_le_two_pow_mul_choose_sub_one m n hn
    linarith
  have hlt :
      (2 : ℝ) ^ n * (Nat.choose (m + n) n : ℝ) - 1 <
        (2 : ℝ) ^ n * (Nat.choose (m + n) n : ℝ) := by
    linarith
  exact inv_strictAnti₀ hpos hlt

/-- **Exponential-to-Sharp Constant Comparison:** for all $m \in \mathbb{N}$ and $n \ge 1$,
`turanFirstExpConst m n ≤ turanFirstSharpConst m n`
(`\ref{thm:turan-env-constant-hierarchy}`). -/
theorem turanFirstExpConst_le_sharpConst (m n : ℕ) (hn : 0 < n) :
    turanFirstExpConst m n ≤ turanFirstSharpConst m n :=
  (turanFirstExpConst_le_binomConst m n hn).trans (turanFirstBinomConst_le_sharpConst m n hn)

/-- Strict inequality `turanFirstExpConst m n < turanFirstSharpConst m n` for $n \ge 1$
(`\ref{thm:turan-env-constant-hierarchy}`). -/
theorem turanFirstExpConst_lt_sharpConst (m n : ℕ) (hn : 0 < n) :
    turanFirstExpConst m n < turanFirstSharpConst m n :=
  (turanFirstExpConst_le_binomConst m n hn).trans_lt (turanFirstBinomConst_lt_sharpConst m n hn)

/-- For all $m \in \mathbb{N}$ and $n \ge 1$, `turanFirstSharpConst m n ≤ 1`
(`\ref{thm:turan-env-constant-hierarchy}`). -/
theorem turanFirstSharpConst_le_one (m n : ℕ) (hn : 0 < n) :
    turanFirstSharpConst m n ≤ 1 := by
  rw [turanFirstSharpConst_eq]
  exact inv_le_one_of_one_le₀ (one_le_two_pow_mul_choose_sub_one m n hn)

/-- For all $m \in \mathbb{N}$ and $n \ge 1$, `turanFirstBinomConst m n ≤ 1`
(`\ref{thm:turan-env-constant-hierarchy}`). -/
theorem turanFirstBinomConst_le_one (m n : ℕ) (hn : 0 < n) :
    turanFirstBinomConst m n ≤ 1 :=
  (turanFirstBinomConst_le_sharpConst m n hn).trans (turanFirstSharpConst_le_one m n hn)

/-- For all $m \in \mathbb{N}$ and $n \ge 1$, `turanFirstExpConst m n ≤ 1`
(`\ref{thm:turan-env-constant-hierarchy}`). -/
theorem turanFirstExpConst_le_one (m n : ℕ) (hn : 0 < n) :
    turanFirstExpConst m n ≤ 1 :=
  (turanFirstExpConst_le_sharpConst m n hn).trans (turanFirstSharpConst_le_one m n hn)

/-! ### 4. Monotonicity in the Gap Shift, Closed Forms, and Sharpness Witnesses -/

/-- Helper monotonicity of $\binom{m+n}{n}$ in the left argument $m$. -/
private lemma choose_add_mono_left {m₁ m₂ : ℕ} (n : ℕ) (hm : m₁ ≤ m₂) :
    Nat.choose (m₁ + n) n ≤ Nat.choose (m₂ + n) n :=
  Nat.choose_le_choose n (Nat.add_le_add_right hm n)

/-- Strict monotonicity of $\binom{m+n}{n}$ in $m$ when $n \ge 1$. -/
private lemma choose_add_strictMono_left {m₁ m₂ : ℕ} {n : ℕ} (hn : 0 < n) (hm : m₁ < m₂) :
    Nat.choose (m₁ + n) n < Nat.choose (m₂ + n) n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hstep : Nat.choose (m₁ + (k + 1)) (k + 1) < Nat.choose (m₁ + 1 + (k + 1)) (k + 1) := by
    have hsucc : m₁ + 1 + (k + 1) = (m₁ + (k + 1)) + 1 := by omega
    rw [hsucc, Nat.choose_succ_succ' (m₁ + (k + 1)) k]
    have hpos : 0 < Nat.choose (m₁ + (k + 1)) k := by
      apply Nat.choose_pos
      omega
    omega
  have hrest :
      Nat.choose (m₁ + 1 + (k + 1)) (k + 1) ≤ Nat.choose (m₂ + (k + 1)) (k + 1) :=
    choose_add_mono_left (k + 1) hm
  exact lt_of_lt_of_le hstep hrest

/-- Antitonicity of `turanFirstSharpConst m n` with respect to the shift parameter $m$:
$m_1 \le m_2 \implies \mathrm{turanFirstSharpConst}(m_2, n) \le
\mathrm{turanFirstSharpConst}(m_1, n)$ (`\ref{prop:turan-env-monotonicity}`). -/
theorem turanFirstSharpConst_anti_left {m₁ m₂ : ℕ} (n : ℕ) (hm : m₁ ≤ m₂) :
    turanFirstSharpConst m₂ n ≤ turanFirstSharpConst m₁ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [turanFirstSharpConst_eq]
  · rw [turanFirstSharpConst_eq, turanFirstSharpConst_eq]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n * (Nat.choose (m₁ + n) n : ℝ) - 1 := by
      have h1 := one_le_two_pow_mul_choose_sub_one m₁ n hn
      linarith
    have hchoose : (Nat.choose (m₁ + n) n : ℝ) ≤ (Nat.choose (m₂ + n) n : ℝ) := by
      exact_mod_cast choose_add_mono_left n hm
    have hmul :
        (2 : ℝ) ^ n * (Nat.choose (m₁ + n) n : ℝ) - 1 ≤
          (2 : ℝ) ^ n * (Nat.choose (m₂ + n) n : ℝ) - 1 := by
      have h := mul_le_mul_of_nonneg_left hchoose (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
      linarith
    exact inv_anti₀ hpos hmul

/-- Antitonicity of `turanFirstBinomConst m n` in the shift parameter $m$
(`\ref{prop:turan-env-monotonicity}`). -/
theorem turanFirstBinomConst_anti_left {m₁ m₂ : ℕ} (n : ℕ) (hm : m₁ ≤ m₂) :
    turanFirstBinomConst m₂ n ≤ turanFirstBinomConst m₁ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [turanFirstBinomConst_eq]
  · rw [turanFirstBinomConst_eq, turanFirstBinomConst_eq]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n * (Nat.choose (m₁ + n) n : ℝ) := by
      have h2 := one_le_two_pow_mul_choose m₁ n hn
      linarith
    have hchoose : (Nat.choose (m₁ + n) n : ℝ) ≤ (Nat.choose (m₂ + n) n : ℝ) := by
      exact_mod_cast choose_add_mono_left n hm
    have hmul :
        (2 : ℝ) ^ n * (Nat.choose (m₁ + n) n : ℝ) ≤
          (2 : ℝ) ^ n * (Nat.choose (m₂ + n) n : ℝ) :=
      mul_le_mul_of_nonneg_left hchoose (by positivity)
    exact inv_anti₀ hpos hmul

/-- Antitonicity of `turanFirstExpConst m n` in the shift parameter $m$:
$m_1 \le m_2 \implies \mathrm{turanFirstExpConst}(m_2, n) \le
\mathrm{turanFirstExpConst}(m_1, n)$ (`\ref{prop:turan-env-monotonicity}`). -/
theorem turanFirstExpConst_anti_left {m₁ m₂ : ℕ} (n : ℕ) (hm : m₁ ≤ m₂) :
    turanFirstExpConst m₂ n ≤ turanFirstExpConst m₁ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [turanFirstExpConst_eq]
  · rw [turanFirstExpConst_eq, turanFirstExpConst_eq]
    have hm1_pos : (0 : ℝ) < ((m₁ + n : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_pos_right m₁ hn
    have hden1_pos : 0 < 2 * Real.exp 1 * ((m₁ + n : ℕ) : ℝ) :=
      mul_pos (mul_pos zero_lt_two (Real.exp_pos 1)) hm1_pos
    have hm_le : ((m₁ + n : ℕ) : ℝ) ≤ ((m₂ + n : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right hm n
    have hden_le :
        2 * Real.exp 1 * ((m₁ + n : ℕ) : ℝ) ≤ 2 * Real.exp 1 * ((m₂ + n : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hm_le (mul_nonneg zero_le_two (Real.exp_nonneg 1))
    have hbase_nn : 0 ≤ (n : ℝ) / (2 * Real.exp 1 * ((m₂ + n : ℕ) : ℝ)) := by
      have hden2_pos : 0 < 2 * Real.exp 1 * ((m₂ + n : ℕ) : ℝ) := lt_of_lt_of_le hden1_pos hden_le
      exact div_nonneg (Nat.cast_nonneg n) hden2_pos.le
    have hbase_le :
        (n : ℝ) / (2 * Real.exp 1 * ((m₂ + n : ℕ) : ℝ)) ≤
          (n : ℝ) / (2 * Real.exp 1 * ((m₁ + n : ℕ) : ℝ)) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg n) hden1_pos hden_le
    exact pow_le_pow_left₀ hbase_nn hbase_le n

/-- Strict antitonicity of `turanFirstSharpConst m n` in $m$ when $n \ge 1$
(`\ref{prop:turan-env-monotonicity}`). -/
theorem turanFirstSharpConst_strictAnti_left {m₁ m₂ n : ℕ} (hn : 0 < n) (hm : m₁ < m₂) :
    turanFirstSharpConst m₂ n < turanFirstSharpConst m₁ n := by
  rw [turanFirstSharpConst_eq, turanFirstSharpConst_eq]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n * (Nat.choose (m₁ + n) n : ℝ) - 1 := by
    have h1 := one_le_two_pow_mul_choose_sub_one m₁ n hn
    linarith
  have hchoose : (Nat.choose (m₁ + n) n : ℝ) < (Nat.choose (m₂ + n) n : ℝ) := by
    exact_mod_cast choose_add_strictMono_left hn hm
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hmul :
      (2 : ℝ) ^ n * (Nat.choose (m₁ + n) n : ℝ) - 1 <
        (2 : ℝ) ^ n * (Nat.choose (m₂ + n) n : ℝ) - 1 := by
    have h := mul_lt_mul_of_pos_left hchoose hpow_pos
    linarith
  exact inv_strictAnti₀ hpos hmul

/-- Strict antitonicity of `turanFirstBinomConst m n` in $m$ when $n \ge 1$
(`\ref{prop:turan-env-monotonicity}`). -/
theorem turanFirstBinomConst_strictAnti_left {m₁ m₂ n : ℕ} (hn : 0 < n) (hm : m₁ < m₂) :
    turanFirstBinomConst m₂ n < turanFirstBinomConst m₁ n := by
  rw [turanFirstBinomConst_eq, turanFirstBinomConst_eq]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n * (Nat.choose (m₁ + n) n : ℝ) := by
    have h2 := one_le_two_pow_mul_choose m₁ n hn
    linarith
  have hchoose : (Nat.choose (m₁ + n) n : ℝ) < (Nat.choose (m₂ + n) n : ℝ) := by
    exact_mod_cast choose_add_strictMono_left hn hm
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  exact inv_strictAnti₀ hpos (mul_lt_mul_of_pos_left hchoose hpow_pos)

/-- Strict antitonicity of `turanFirstExpConst m n` in $m$ when $n \ge 1$
(`\ref{prop:turan-env-monotonicity}`). -/
theorem turanFirstExpConst_strictAnti_left {m₁ m₂ n : ℕ} (hn : 0 < n) (hm : m₁ < m₂) :
    turanFirstExpConst m₂ n < turanFirstExpConst m₁ n := by
  rw [turanFirstExpConst_eq, turanFirstExpConst_eq]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm1_pos : (0 : ℝ) < ((m₁ + n : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_pos_right m₁ hn
  have h2e_pos : 0 < 2 * Real.exp 1 := mul_pos zero_lt_two (Real.exp_pos 1)
  have hden1_pos : 0 < 2 * Real.exp 1 * ((m₁ + n : ℕ) : ℝ) := mul_pos h2e_pos hm1_pos
  have hm_lt : ((m₁ + n : ℕ) : ℝ) < ((m₂ + n : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_lt_add_right hm n
  have hden_lt :
      2 * Real.exp 1 * ((m₁ + n : ℕ) : ℝ) < 2 * Real.exp 1 * ((m₂ + n : ℕ) : ℝ) :=
    mul_lt_mul_of_pos_left hm_lt h2e_pos
  have hden2_pos : 0 < 2 * Real.exp 1 * ((m₂ + n : ℕ) : ℝ) := lt_trans hden1_pos hden_lt
  have hbase_nn : 0 ≤ (n : ℝ) / (2 * Real.exp 1 * ((m₂ + n : ℕ) : ℝ)) :=
    (div_pos hn_pos hden2_pos).le
  have hbase_lt :
      (n : ℝ) / (2 * Real.exp 1 * ((m₂ + n : ℕ) : ℝ)) <
        (n : ℝ) / (2 * Real.exp 1 * ((m₁ + n : ℕ) : ℝ)) :=
    div_lt_div_of_pos_left hn_pos hden1_pos hden_lt
  exact pow_lt_pow_left₀ hbase_lt hbase_nn hn.ne'

/-- Closed form at $m = 0$: $\mathrm{turanFirstSharpConst}(0, n) = (2^n - 1)^{-1}$
(`\ref{prop:turan-env-monotonicity}`). -/
theorem turanFirstSharpConst_zero_left (n : ℕ) :
    turanFirstSharpConst 0 n = ((2 : ℝ) ^ n - 1)⁻¹ := by
  rw [turanFirstSharpConst_eq, Nat.zero_add, Nat.choose_self, Nat.cast_one, mul_one]

/-- Closed form for a single term $n = 1$: $\mathrm{turanFirstSharpConst}(m, 1) = (2m + 1)^{-1}$
(`\ref{prop:turan-env-monotonicity}`). -/
theorem turanFirstSharpConst_one_right (m : ℕ) :
    turanFirstSharpConst m 1 = (2 * (m : ℝ) + 1)⁻¹ := by
  rw [turanFirstSharpConst_eq, pow_one, Nat.choose_one_right, Nat.cast_add, Nat.cast_one]
  ring_nf

/-- Exact base value `turanFirstSharpConst 0 1 = 1`: for $n = 1$ and $m = 0$, the first power sum
has a single term $b_1 z_1^1$ of exact modulus $|b_1| |z_1|$, attaining constant $1$
(`\ref{prop:turan-env-monotonicity}`). -/
@[simp]
theorem turanFirstSharpConst_zero_one :
    turanFirstSharpConst 0 1 = 1 := by
  rw [turanFirstSharpConst_one_right, Nat.cast_zero]
  norm_num

/-- Exact value `turanFirstBinomConst 0 1 = 2⁻¹` (`\ref{prop:turan-env-monotonicity}`). -/
@[simp]
theorem turanFirstBinomConst_zero_one :
    turanFirstBinomConst 0 1 = 2⁻¹ := by
  rw [turanFirstBinomConst_eq, Nat.zero_add, Nat.choose_self, pow_one, Nat.cast_one, mul_one]

/-- Exact value `turanFirstExpConst 0 1 = (2 * Real.exp 1)⁻¹`
(`\ref{prop:turan-env-monotonicity}`). -/
theorem turanFirstExpConst_zero_one :
    turanFirstExpConst 0 1 = (2 * Real.exp 1)⁻¹ := by
  rw [turanFirstExpConst_eq, pow_one, Nat.zero_add, Nat.cast_one, mul_one, one_div]

/-- **Binomial Power Norm Identity:** $\|(1 + X)^n\|_1 = 2^n$ for all $n \in \mathbb{N}$
(`\ref{ex:turan-env-sharpness}`). -/
theorem polyL1Norm_one_add_X_pow (n : ℕ) :
    polyL1Norm ((1 + Polynomial.X) ^ n) = (2 : ℝ) ^ n := by
  let P : Polynomial ℂ := (1 + Polynomial.X) ^ n
  have hsupp : P.support ⊆ Finset.range (n + 1) := by
    intro k hk
    rw [Finset.mem_range, Nat.lt_succ_iff]
    rw [Polynomial.mem_support_iff] at hk
    dsimp only [P] at hk
    rw [Polynomial.coeff_one_add_X_pow ℂ n k] at hk
    by_contra hgt
    have hlt : n < k := Nat.lt_of_not_ge hgt
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero] at hk
    exact hk rfl
  rw [polyL1Norm_eq_sum_of_support_subset P (Finset.range (n + 1)) hsupp]
  have hterms :
      ∀ k ∈ Finset.range (n + 1), ‖P.coeff k‖ = (Nat.choose n k : ℝ) := by
    intro k _
    dsimp only [P]
    rw [Polynomial.coeff_one_add_X_pow ℂ n k, Complex.norm_natCast]
  rw [Finset.sum_congr rfl hterms]
  have hsum :
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) = ((2 ^ n : ℕ) : ℝ) := by
    rw [← Nat.cast_sum, Nat.sum_range_choose n]
  rw [hsum, Nat.cast_pow, Nat.cast_ofNat]

/-- Unimodular binomial power identity $\|(1 - u X)^n\|_1 = 2^n$ for every $u \in \mathbb{C}$ on
the unit circle $\|u\| = 1$ (`\ref{ex:turan-env-sharpness}`). -/
theorem polyL1Norm_one_sub_C_mul_X_pow_of_norm_eq_one (u : ℂ) (hu : ‖u‖ = 1) (n : ℕ) :
    polyL1Norm ((1 - Polynomial.C u * Polynomial.X) ^ n) = (2 : ℝ) ^ n := by
  have hneg : ‖-u‖ = 1 := by rw [norm_neg, hu]
  have hcomp :
      ((1 + Polynomial.X : Polynomial ℂ) ^ n).comp (Polynomial.C (-u) * Polynomial.X) =
        (1 - Polynomial.C u * Polynomial.X) ^ n := by
    rw [Polynomial.pow_comp, Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp,
      map_neg, neg_mul, sub_eq_add_neg]
  rw [← hcomp, polyL1Norm_comp_C_mul_X_of_norm_eq_one _ (-u) hneg, polyL1Norm_one_add_X_pow]

/-- Alternating binomial power norm identity $\|(1 - X)^n\|_1 = 2^n$
(`\ref{ex:turan-env-sharpness}`). -/
theorem polyL1Norm_one_sub_X_pow (n : ℕ) :
    polyL1Norm ((1 - Polynomial.X) ^ n) = (2 : ℝ) ^ n := by
  have h := polyL1Norm_one_sub_C_mul_X_pow_of_norm_eq_one 1 norm_one n
  simpa using h

/-- **Sharpness of `polyL1Norm_recip_prod_le`:** setting $u_j = -1$ (so $\|u_j\| = 1 \le 1$) for
every $j \in \mathrm{Fin}\,n$ attains the upper bound $2^n$ with equality
(`\ref{ex:turan-env-sharpness}`). -/
theorem polyL1Norm_recip_prod_neg_one (n : ℕ) :
    polyL1Norm (∏ _j : Fin n, (1 - Polynomial.C (-1 : ℂ) * Polynomial.X)) = (2 : ℝ) ^ n := by
  have hprod :
      (∏ _j : Fin n, (1 - Polynomial.C (-1 : ℂ) * Polynomial.X)) =
        (1 + Polynomial.X : Polynomial ℂ) ^ n := by
    rw [Finset.prod_const, Finset.card_fin, map_neg, map_one, neg_mul, one_mul, sub_neg_eq_add]
  rw [hprod, polyL1Norm_one_add_X_pow]

/-- **Sharpness of `norm_eval_le_polyL1Norm`:** evaluating $(1 + X)^n$ at $w = 1$ on the unit
circle achieves $\|(1 + 1)^n\| = 2^n = \|(1 + X)^n\|_1$ (`\ref{ex:turan-env-sharpness}`). -/
theorem norm_eval_one_add_X_pow_one (n : ℕ) :
    ‖((1 + Polynomial.X : Polynomial ℂ) ^ n).eval 1‖ =
      polyL1Norm ((1 + Polynomial.X) ^ n) := by
  rw [polyL1Norm_one_add_X_pow]
  rw [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]
  have htwo : (1 : ℂ) + 1 = 2 := by norm_num
  rw [htwo, norm_pow, Complex.norm_ofNat]

/-- **Sharpness of `polyL1Norm_trunc_le_choose`:** the exact negative-binomial Taylor truncation
$\sum_{r=0}^m \binom{r+n-1}{n-1} X^r$ of $(1 - X)^{-n}$ attains $\ell^1$ norm $\binom{m+n}{n}$
with equality (`\ref{ex:turan-env-sharpness}`). -/
theorem polyL1Norm_trunc_choose_eq {n : ℕ} (hn : 0 < n) (m : ℕ) :
    polyL1Norm
        (∑ r ∈ Finset.range (m + 1),
          Polynomial.C (Nat.choose (r + n - 1) (n - 1) : ℂ) * Polynomial.X ^ r) =
      (Nat.choose (m + n) n : ℝ) := by
  rw [polyL1Norm_sum_range_C_mul_X_pow]
  have hnorm :
      ∀ r ∈ Finset.range (m + 1),
        ‖(Nat.choose (r + n - 1) (n - 1) : ℂ)‖ =
          (Nat.choose (r + n - 1) (n - 1) : ℝ) := by
    intro r _
    exact Complex.norm_natCast _
  rw [Finset.sum_congr rfl hnorm, sum_choose_hockey_stick_real n m hn]

/-- **Simultaneous Sharpness of `polyL1Norm_one_sub_mul_le` and `turanFirstSharpConst`:** for every
$m \in \mathbb{N}$ and $n \ge 1$, pairing the extremal factor product $A_n(X) = (1 + X)^n$ with the
positive-coefficient negative-binomial truncation
$B_{m,n}(X) = \sum_{r=0}^m \binom{r+n-1}{n-1} X^r$ yields exact equality
$\|1 - A_n B_{m,n}\|_1 = 2^n \binom{m+n}{n} - 1 = (\mathrm{turanFirstSharpConst}(m, n))^{-1}$
(`\ref{ex:turan-env-sharpness}`). -/
theorem polyL1Norm_one_sub_extremal_filter_eq {n : ℕ} (hn : 0 < n) (m : ℕ) :
    polyL1Norm
        (1 - ((1 + Polynomial.X : Polynomial ℂ) ^ n) *
          (∑ r ∈ Finset.range (m + 1),
            Polynomial.C (Nat.choose (r + n - 1) (n - 1) : ℂ) * Polynomial.X ^ r)) =
      (turanFirstSharpConst m n)⁻¹ := by
  let A : Polynomial ℂ := (1 + Polynomial.X) ^ n
  let B : Polynomial ℂ :=
    ∑ r ∈ Finset.range (m + 1),
      Polynomial.C (Nat.choose (r + n - 1) (n - 1) : ℂ) * Polynomial.X ^ r
  have hA0 : A.coeff 0 = 1 := by
    dsimp only [A]
    rw [Polynomial.coeff_one_add_X_pow ℂ n 0, Nat.choose_zero_right, Nat.cast_one]
  have hB0 : B.coeff 0 = 1 := by
    dsimp only [B]
    rw [coeff_sum_range_C_mul_X_pow,
      ite_eq_left_iff.mpr (fun hnot ↦ absurd (Nat.succ_pos m) hnot),
      Nat.zero_add, Nat.choose_self, Nat.cast_one]
  have hupper :
      polyL1Norm (1 - A * B) ≤ (2 : ℝ) ^ n * (Nat.choose (m + n) n : ℝ) - 1 :=
    polyL1Norm_one_sub_mul_le A B hA0 hB0 ((2 : ℝ) ^ n) (Nat.choose (m + n) n : ℝ)
      (le_of_eq (polyL1Norm_one_add_X_pow n)) (le_of_eq (polyL1Norm_trunc_choose_eq hn m))
      (by positivity)
  have hevalA : A.eval 1 = (2 : ℂ) ^ n := by
    dsimp only [A]
    rw [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]
    norm_num
  have hevalB : B.eval 1 = (Nat.choose (m + n) n : ℂ) := by
    dsimp only [B]
    rw [Polynomial.eval_finsetSum]
    have hterm :
        ∀ r ∈ Finset.range (m + 1),
          (Polynomial.C (Nat.choose (r + n - 1) (n - 1) : ℂ) * Polynomial.X ^ r).eval 1 =
            (Nat.choose (r + n - 1) (n - 1) : ℂ) := by
      intro r _
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        one_pow, mul_one]
    rw [Finset.sum_congr rfl hterm, ← Nat.cast_sum, sum_choose_hockey_stick n m hn]
  have hevalAB :
      (2 : ℝ) ^ n * (Nat.choose (m + n) n : ℝ) ≤ polyL1Norm (A * B) := by
    have hw : ‖(1 : ℂ)‖ ≤ 1 := by rw [norm_one]
    have hbd := norm_eval_le_polyL1Norm (A * B) 1 hw
    rw [Polynomial.eval_mul, hevalA, hevalB, norm_mul, norm_pow, Complex.norm_ofNat,
      Complex.norm_natCast] at hbd
    exact hbd
  have hAB0 : (A * B).coeff 0 = 1 := by
    rw [Polynomial.mul_coeff_zero, hA0, hB0, mul_one]
  have hlower :
      (2 : ℝ) ^ n * (Nat.choose (m + n) n : ℝ) - 1 ≤ polyL1Norm (1 - A * B) := by
    rw [polyL1Norm_one_sub_eq (A * B) hAB0]
    linarith
  have heq : polyL1Norm (1 - A * B) = (2 : ℝ) ^ n * (Nat.choose (m + n) n : ℝ) - 1 :=
    le_antisymm hupper hlower
  rw [turanFirstSharpConst_eq, inv_inv]
  exact heq

end TuranFirst
