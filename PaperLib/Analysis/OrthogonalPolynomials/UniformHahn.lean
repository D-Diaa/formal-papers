module

public import PaperLib.Analysis.OrthogonalPolynomials.Hahn
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Uniform Hahn Polynomials and Discrete Orthonormal Basis

This module develops the uniform Hahn polynomials $Q_r^{(n)}(x) = H_r(x; 0, 0, n)$ on the
discrete uniform grid $\{0, 1, \dots, n\}$ as the $\alpha = \beta = 0$ specialization of
`Polynomial.hahnPoly`, establishing their falling-factorial polynomial form, terminating
${}_3F_2(1)$ hypergeometric representation, exact degree and leading coefficient, discrete
orthogonality and squared norms $h_{n,r}$ and $H_{n,r}$ via
`PaperLib.Analysis.OrthogonalPolynomials.Hahn`, and the resulting orthonormal basis
$\{\phi_r^{(n)}\}_{0 \le r \le n}$ for real functions on $\{0, \dots, n\}$.

## Main declarations

* `Polynomial.uniformHahn`, `Polynomial.uniformHahn_eq_hahnPoly`, `Polynomial.uniformHahn_def`,
  `Polynomial.uniformHahn_zero`, `Polynomial.eval_uniformHahn`,
  `Polynomial.eval_natCast_uniformHahn`, `Polynomial.eval_zero_uniformHahn`.
* `Polynomial.eval_uniformHahn_eq_terminatingGeneralized`,
  `Polynomial.eval_uniformHahn_eq_generalized`, `Polynomial.degree_uniformHahn_le`,
  `Polynomial.natDegree_uniformHahn_le`, `Polynomial.coeff_uniformHahn_self`,
  `Polynomial.degree_uniformHahn`, `Polynomial.natDegree_uniformHahn`,
  `Polynomial.leadingCoeff_uniformHahn`.
* `Polynomial.uniformHahnNormSq`, `Polynomial.uniformHahnNormSq_def`,
  `Polynomial.uniformHahnNormSq_pos`, `Polynomial.uniformHahnNormSq_eq_hahnNormSq`,
  `Polynomial.sum_uniformHahn_mul_eval_eq_zero_of_degree_lt`,
  `Polynomial.sum_uniformHahn_mul_eq_zero`, `Polynomial.sum_uniformHahn_sq`,
  `Polynomial.sum_uniformHahn_mul_eq`, `Polynomial.uniformHahnMeanNormSq`,
  `Polynomial.uniformHahnMeanNormSq_def`, `Polynomial.uniformHahnMeanNormSq_eq_prod`,
  `Polynomial.uniformHahnMeanNormSq_pos`, `Polynomial.uniformHahnMeanNormSq_self`,
  `Polynomial.uniformHahn_witness_rat`.
* `Polynomial.uniformInner`, `Polynomial.uniformInner_def`, `Polynomial.uniformMeanSqNorm`,
  `Polynomial.uniformMeanSqNorm_def`, `Polynomial.uniformMeanSqNorm_sq`,
  `Polynomial.norm_le_sqrt_succ_mul_uniformMeanSqNorm`, `Polynomial.uniformHahnOrthonormal`,
  `Polynomial.uniformHahnOrthonormal_def`, `Polynomial.uniformInner_uniformHahnOrthonormal`,
  `Polynomial.uniformHahnBasis`, `Polynomial.uniformHahnBasis_apply`,
  `Polynomial.uniformHahn_expansion`, `Polynomial.sum_sq_uniformInner_uniformHahnOrthonormal`.
-/

public section

open Finset
open scoped Nat

namespace Polynomial

/-! ### Private Combinatorial and Pochhammer Helpers -/

private lemma natCast_factorial_ne_zero (K : Type*) [Field K] [CharZero K] (m : ℕ) :
    (m ! : K) ≠ 0 :=
  Nat.cast_ne_zero.mpr m.factorial_ne_zero

private lemma ascPochhammer_eval_succ_natCast {K : Type*} [Field K] [CharZero K]
    (r l : ℕ) :
    (ascPochhammer K l).eval ((r : K) + 1) = ((r + l).choose l : K) * (l ! : K) := by
  have h1 : (r ! : K) * (ascPochhammer K l).eval ((r : K) + 1) = ((r + l)! : K) := by
    simpa using factorial_mul_ascPochhammer K r l
  have h2 : ((r + l).choose l : K) * (l ! : K) * (r ! : K) = ((r + l)! : K) := by
    have hnat : (r + l).choose l * r ! * l ! = (r + l)! := by
      simpa [add_comm r l] using Nat.add_choose_mul_factorial_mul_factorial r l
    exact_mod_cast (by linear_combination hnat : (r + l).choose l * l ! * r ! = (r + l)!)
  exact mul_right_cancel₀ (natCast_factorial_ne_zero K r) (by rw [mul_comm, h1, ← h2])

private lemma ascPochhammer_eval_zero_add_one_ne_zero (K : Type*) [Field K] [CharZero K]
    (r : ℕ) : (ascPochhammer K r).eval (0 + 1 : K) ≠ 0 := by
  rw [zero_add, ascPochhammer_eval_one]; exact natCast_factorial_ne_zero K r

private lemma ascPochhammer_eval_self_add_one_ne_zero (K : Type*) [Field K] [CharZero K]
    (r : ℕ) : (ascPochhammer K r).eval ((r : K) + 0 + 0 + 1) ≠ 0 := by
  rw [add_zero, add_zero, ascPochhammer_eval_succ_natCast]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
    (natCast_factorial_ne_zero K r)

private lemma ascPochhammer_comp_neg_X {K : Type*} [Field K] (l : ℕ) :
    (ascPochhammer K l).comp (-X) = C ((-1 : K) ^ l) * descPochhammer K l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [ascPochhammer_succ_right, mul_comp, ih, add_comp, X_comp, natCast_comp,
      descPochhammer_succ_right, pow_succ, map_mul, map_neg, map_one]; ring

private lemma descFactorial_mul_sub_factorial (a b : ℕ) (hba : b ≤ a) :
    a.descFactorial b * (a - b)! = a ! := by
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  linear_combination Nat.choose_mul_factorial_mul_factorial hba

/-! ### Section 1: Definition and Basic Evaluations of Uniform Hahn Polynomials -/

section Definition

/-- The uniform Hahn polynomial $Q_r^{(n)}(X) = H_r(X; 0, 0, n) \in K[X]$ on $\{0, \dots, n\}$,
defined as the $\alpha = \beta = 0$ specialization of `Polynomial.hahnPoly`. -/
noncomputable def uniformHahn (K : Type*) [Field K] (n r : ℕ) : K[X] :=
  hahnPoly (0 : K) 0 n r

/-- Identification of `Polynomial.uniformHahn` with `Polynomial.hahnPoly (0 : K) 0`. -/
theorem uniformHahn_eq_hahnPoly (K : Type*) [Field K] (n r : ℕ) :
    uniformHahn K n r = hahnPoly (0 : K) 0 n r := by rw [uniformHahn]

/-- The degree-`0` uniform Hahn polynomial is `1`. -/
@[simp, grind =]
theorem uniformHahn_zero (K : Type*) [Field K] (n : ℕ) : uniformHahn K n 0 = 1 := by
  rw [uniformHahn_eq_hahnPoly, hahnPoly_zero]

/-- Origin normalization: `(uniformHahn K n r).eval 0 = 1`. -/
@[simp, grind =]
theorem eval_zero_uniformHahn (K : Type*) [Field K] (n r : ℕ) :
    (uniformHahn K n r).eval 0 = 1 := by
  rw [uniformHahn_eq_hahnPoly, eval_zero_hahnPoly]

/-- Falling-factorial expansion of `Polynomial.uniformHahn` over a characteristic-zero field. -/
theorem uniformHahn_def {K : Type*} [Field K] [CharZero K] (n r : ℕ) :
    uniformHahn K n r =
      ∑ l ∈ range (r + 1),
        C ((-1 : K) ^ l *
          ((r.choose l : K) * ((r + l).choose l : K) / (n.descFactorial l : K))) *
          descPochhammer K l := by
  rw [uniformHahn_eq_hahnPoly, hahnPoly_def]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [ascPochhammer_comp_neg_X, ← mul_assoc, ← map_mul]; congr 2
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc, add_zero, add_zero,
    ascPochhammer_eval_succ_natCast, ascPochhammer_eval_neg_eq_descPochhammer,
    descPochhammer_eval_eq_descFactorial, zero_add, ascPochhammer_eval_one]
  by_cases hnd : (n.descFactorial l : K) = 0
  · simp [hnd]
  · have hlf : (l ! : K) ≠ 0 := natCast_factorial_ne_zero K l
    have hpow : (-1 : K) ^ l ≠ 0 := pow_ne_zero l (by norm_num)
    field_simp [hlf, hnd, hpow]

/-- Pointwise evaluation formula for `Polynomial.uniformHahn` over a characteristic-zero field. -/
theorem eval_uniformHahn {K : Type*} [Field K] [CharZero K] (n r : ℕ) (x : K) :
    (uniformHahn K n r).eval x =
      ∑ l ∈ range (r + 1),
        (-1 : K) ^ l * ((r.choose l : K) * ((r + l).choose l : K) / (n.descFactorial l : K)) *
          (descPochhammer K l).eval x := by
  rw [uniformHahn_def, ← coe_evalRingHom, map_sum]
  exact sum_congr rfl fun l _ ↦ by rw [coe_evalRingHom, eval_mul, eval_C]

/-- Evaluation of `Polynomial.uniformHahn K n r` at a natural number `k : ℕ`. -/
theorem eval_natCast_uniformHahn {K : Type*} [Field K] [CharZero K] (n r k : ℕ) :
    (uniformHahn K n r).eval (k : K) =
      ∑ l ∈ range (r + 1),
        (-1 : K) ^ l * ((r.choose l : K) * ((r + l).choose l : K)) *
          ((k.descFactorial l : K) / (n.descFactorial l : K)) := by
  rw [eval_uniformHahn]
  exact sum_congr rfl fun l _ ↦ by rw [descPochhammer_eval_eq_descFactorial]; ring

end Definition

/-! ### Section 2: Hypergeometric Representation and Degree Properties -/

section HypergeometricAndDegree

/-- Over any field, `uniformHahn K n r` evaluated at `x` equals the terminating
${}_3F_2(-r, r+1, -x; 1, -n; 1)$ hypergeometric sum. -/
theorem eval_uniformHahn_eq_terminatingGeneralized {K : Type*} [Field K]
    (n r : ℕ) (x : K) :
    (uniformHahn K n r).eval x =
      Hypergeometric.terminatingGeneralized r
        ![-(r : K), (r : K) + 1, -x] ![1, -(n : K)] 1 := by
  rw [uniformHahn_eq_hahnPoly, eval_hahnPoly_eq_terminatingGeneralized]
  simp only [add_zero, zero_add]

/-- Over any topological field, `uniformHahn K n r` evaluated at `x` equals the full
${}_3F_2(-r, r+1, -x; 1, -n; 1)$ hypergeometric series. -/
theorem eval_uniformHahn_eq_generalized {K : Type*} [Field K]
    [TopologicalSpace K] (n r : ℕ) (x : K) :
    (uniformHahn K n r).eval x =
      Hypergeometric.generalized ![-(r : K), (r : K) + 1, -x] ![1, -(n : K)] 1 := by
  rw [uniformHahn_eq_hahnPoly, eval_hahnPoly_eq_generalized]
  simp only [add_zero, zero_add]

/-- The degree of `uniformHahn K n r` is at most `r`. -/
theorem degree_uniformHahn_le (K : Type*) [Field K] (n r : ℕ) :
    (uniformHahn K n r).degree ≤ r := by
  rw [uniformHahn_eq_hahnPoly]; exact hahnPoly_degree_le 0 0 n r

/-- The `natDegree` of `uniformHahn K n r` is at most `r`. -/
theorem natDegree_uniformHahn_le (K : Type*) [Field K] (n r : ℕ) :
    (uniformHahn K n r).natDegree ≤ r := by
  rw [uniformHahn_eq_hahnPoly]; exact hahnPoly_natDegree_le 0 0 n r

/-- The `X ^ r`-coefficient of `uniformHahn K n r` over a characteristic-zero field. -/
theorem coeff_uniformHahn_self (K : Type*) [Field K] [CharZero K] (n r : ℕ) :
    (uniformHahn K n r).coeff r =
      (-1 : K) ^ r * (((2 * r).choose r : K) / (n.descFactorial r : K)) := by
  rw [uniformHahn_eq_hahnPoly, coeff_hahnPoly_self, add_zero, add_zero, zero_add,
    ascPochhammer_eval_one, ascPochhammer_eval_succ_natCast,
    ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    show r + r = 2 * r by omega]
  by_cases hnd : (n.descFactorial r : K) = 0
  · simp [hnd]
  · have hrf : (r ! : K) ≠ 0 := natCast_factorial_ne_zero K r
    have hpow : (-1 : K) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
    field_simp [hrf, hnd, hpow]
    rw [← pow_mul, mul_comm r 2, pow_mul]; norm_num

/-- Over a characteristic-zero field, for `r ≤ n`, `uniformHahn K n r` has exact degree `r`. -/
theorem degree_uniformHahn {K : Type*} [Field K] [CharZero K] {n r : ℕ} (hrn : r ≤ n) :
    (uniformHahn K n r).degree = r := by
  rw [uniformHahn_eq_hahnPoly]
  exact hahnPoly_degree 0 0 hrn (ascPochhammer_eval_zero_add_one_ne_zero K r)
    (ascPochhammer_eval_self_add_one_ne_zero K r)

/-- Over a characteristic-zero field, for `r ≤ n`, `uniformHahn K n r` has `natDegree = r`. -/
theorem natDegree_uniformHahn {K : Type*} [Field K] [CharZero K] {n r : ℕ} (hrn : r ≤ n) :
    (uniformHahn K n r).natDegree = r := by
  rw [uniformHahn_eq_hahnPoly]
  exact hahnPoly_natDegree 0 0 hrn (ascPochhammer_eval_zero_add_one_ne_zero K r)
    (ascPochhammer_eval_self_add_one_ne_zero K r)

/-- Leading coefficient of `uniformHahn K n r` for `r ≤ n` over a characteristic-zero field. -/
theorem leadingCoeff_uniformHahn {K : Type*} [Field K] [CharZero K] {n r : ℕ} (hrn : r ≤ n) :
    (uniformHahn K n r).leadingCoeff =
      (-1 : K) ^ r * (((2 * r).choose r : K) / (n.descFactorial r : K)) := by
  rw [leadingCoeff, natDegree_uniformHahn hrn, coeff_uniformHahn_self]

end HypergeometricAndDegree

/-! ### Section 3: Discrete Orthogonality and Squared Norms $h_{n,r}$ and $H_{n,r}$ -/

section Orthogonality

/-- The unnormalized squared norm
$h_{n,r} = \frac{(n + r + 1)!(n - r)!}{(2r + 1)(n!)^2}$ of $Q_r^{(n)}$ under counting sum on
$\{0, \dots, n\}$. -/
noncomputable def uniformHahnNormSq (K : Type*) [Field K] (n r : ℕ) : K :=
  ((n + r + 1)! : K) * ((n - r)! : K) / ((2 * (r : K) + 1) * ((n ! : K) ^ 2))

/-- Definitional formula for `Polynomial.uniformHahnNormSq`. -/
theorem uniformHahnNormSq_def (K : Type*) [Field K] (n r : ℕ) :
    uniformHahnNormSq K n r =
      ((n + r + 1)! : K) * ((n - r)! : K) / ((2 * (r : K) + 1) * ((n ! : K) ^ 2)) := by
  rw [uniformHahnNormSq]

/-- Over an ordered field, `uniformHahnNormSq K n r` is strictly positive for every `n, r`. -/
theorem uniformHahnNormSq_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (n r : ℕ) : 0 < uniformHahnNormSq K n r := by
  rw [uniformHahnNormSq_def]
  have h1 : (0 : K) < ((n + r + 1)! : K) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h2 : (0 : K) < ((n - r)! : K) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h3 : (0 : K) < 2 * (r : K) + 1 := by positivity
  have h4 : (0 : K) < (n ! : K) ^ 2 := pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) 2
  exact div_pos (mul_pos h1 h2) (mul_pos h3 h4)

private lemma hahnWeight_zero_zero {K : Type*} [Field K] [CharZero K] {n x : ℕ}
    (hx : x ≤ n) : hahnWeight (0 : K) 0 n x = 1 := by
  rw [hahnWeight_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h, zero_add,
    ascPochhammer_eval_one, ascPochhammer_eval_one,
    div_self (natCast_factorial_ne_zero K x), div_self (natCast_factorial_ne_zero K (n - x)),
    mul_one]

/-- Identification of `Polynomial.uniformHahnNormSq` with `Polynomial.hahnNormSq (0 : K) 0` for
`r ≤ n` over a characteristic-zero field. -/
theorem uniformHahnNormSq_eq_hahnNormSq {K : Type*} [Field K] [CharZero K]
    {n r : ℕ} (hrn : r ≤ n) :
    uniformHahnNormSq K n r = hahnNormSq (0 : K) 0 n r := by
  have h2r : 2 * (r : K) + 0 + 0 + 1 ≠ 0 := by
    simp only [add_zero]; exact_mod_cast (by omega : 2 * r + 1 ≠ 0)
  rw [hahnNormSq_eq_kls (0 : K) 0 hrn h2r, uniformHahnNormSq_def]
  simp only [add_zero, zero_add, ascPochhammer_eval_one,
    ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial]
  have hfac : (r ! : K) * (ascPochhammer K (n + 1)).eval ((r : K) + 1) =
      ((n + r + 1)! : K) := by
    rw [factorial_mul_ascPochhammer, show r + (n + 1) = n + r + 1 by omega]
  have hdesc : (n.descFactorial r : K) * ((n - r)! : K) = (n ! : K) := by
    exact_mod_cast descFactorial_mul_sub_factorial n r hrn
  have hnd : (n.descFactorial r : K) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hdesc; exact natCast_factorial_ne_zero K n hdesc.symm
  have h2r' : 2 * (r : K) + 1 ≠ 0 := by exact_mod_cast (by omega : 2 * r + 1 ≠ 0)
  rw [← hfac, ← hdesc]
  field_simp [natCast_factorial_ne_zero K r, hnd, natCast_factorial_ne_zero K (n - r), h2r',
    pow_ne_zero r (by norm_num : (-1 : K) ≠ 0)]

/-- **Polynomial orthogonality** of uniform Hahn polynomials: every polynomial `P` of degree `< r`
(for `r ≤ n` over a characteristic-zero field) is orthogonal to `uniformHahn K n r` with respect to
the uniform counting sum on `{0, ..., n}`. -/
theorem sum_uniformHahn_mul_eval_eq_zero_of_degree_lt {K : Type*} [Field K] [CharZero K]
    {n r : ℕ} (hrn : r ≤ n) {P : K[X]} (hP : P.degree < r) :
    ∑ x ∈ range (n + 1), P.eval (x : K) * (uniformHahn K n r).eval (x : K) = 0 := by
  have h := sum_hahnWeight_mul_hahnPoly_mul_eval_eq_zero (0 : K) 0 hrn
    (ascPochhammer_eval_zero_add_one_ne_zero K r) hP
  refine Eq.trans (sum_congr rfl fun x hx ↦ ?_) h
  rw [hahnWeight_zero_zero (Nat.lt_succ_iff.mp (mem_range.mp hx)), one_mul,
    uniformHahn_eq_hahnPoly, mul_comm]

/-- **Discrete orthogonality** of distinct uniform Hahn polynomials on `{0, ..., n}`. -/
theorem sum_uniformHahn_mul_eq_zero {K : Type*} [Field K] [CharZero K]
    {n r s : ℕ} (hrn : r ≤ n) (hsn : s ≤ n) (hrs : r ≠ s) :
    ∑ x ∈ range (n + 1),
        (uniformHahn K n r).eval (x : K) * (uniformHahn K n s).eval (x : K) = 0 := by
  have h := sum_hahnWeight_mul_hahnPoly_mul_eq_zero (0 : K) 0 hrn hsn hrs
    (ascPochhammer_eval_zero_add_one_ne_zero K r)
    (ascPochhammer_eval_zero_add_one_ne_zero K s)
  refine Eq.trans (sum_congr rfl fun x hx ↦ ?_) h
  simp_rw [hahnWeight_zero_zero (Nat.lt_succ_iff.mp (mem_range.mp hx)), one_mul,
    uniformHahn_eq_hahnPoly]

/-- **Squared norm formula** for `uniformHahn K n r` on `{0, ..., n}`:
`∑ x ∈ range (n + 1), ((uniformHahn K n r).eval x) ^ 2 = uniformHahnNormSq K n r`. -/
theorem sum_uniformHahn_sq {K : Type*} [Field K] [CharZero K] {n r : ℕ} (hrn : r ≤ n) :
    ∑ x ∈ range (n + 1), ((uniformHahn K n r).eval (x : K)) ^ 2 = uniformHahnNormSq K n r := by
  have h := sum_hahnWeight_mul_hahnPoly_sq (0 : K) 0 hrn
    (ascPochhammer_eval_zero_add_one_ne_zero K r)
  rw [← uniformHahnNormSq_eq_hahnNormSq hrn] at h
  refine Eq.trans (sum_congr rfl fun x hx ↦ ?_) h
  rw [hahnWeight_zero_zero (Nat.lt_succ_iff.mp (mem_range.mp hx)), one_mul,
    uniformHahn_eq_hahnPoly]

/-- Combined Kronecker-delta orthogonality relation for `uniformHahn K n r` on `{0, ..., n}`. -/
theorem sum_uniformHahn_mul_eq {K : Type*} [Field K] [CharZero K]
    {n r s : ℕ} (hrn : r ≤ n) (hsn : s ≤ n) :
    ∑ x ∈ range (n + 1),
        (uniformHahn K n r).eval (x : K) * (uniformHahn K n s).eval (x : K) =
      if r = s then uniformHahnNormSq K n r else 0 := by
  by_cases hrs : r = s
  · subst hrs; simp only [ite_true, ← sq]; exact sum_uniformHahn_sq hrn
  · simp only [hrs, ite_false]; exact sum_uniformHahn_mul_eq_zero hrn hsn hrs

/-- The uniform-probability-normalized squared norm
$H_{n,r} = \frac{h_{n,r}}{n + 1} = \frac{1}{2r + 1} \prod_{j=0}^{r-1} \frac{n + j + 2}{n - j}$. -/
noncomputable def uniformHahnMeanNormSq (K : Type*) [Field K] (n r : ℕ) : K :=
  uniformHahnNormSq K n r / (n + 1 : K)

/-- Definitional relation `uniformHahnMeanNormSq K n r = uniformHahnNormSq K n r / (n + 1)`. -/
theorem uniformHahnMeanNormSq_def (K : Type*) [Field K] (n r : ℕ) :
    uniformHahnMeanNormSq K n r = uniformHahnNormSq K n r / (n + 1 : K) := by
  rw [uniformHahnMeanNormSq]

private lemma uniformHahn_ratio_eq_prod {K : Type*} [Field K] [CharZero K]
    {n r : ℕ} (hrn : r ≤ n) :
    ((n + r + 1)! : K) * ((n - r)! : K) / ((n ! : K) ^ 2 * ((n : K) + 1)) =
      ∏ j ∈ range r, ((n + j + 2 : K) / (n - j : K)) := by
  induction r with
  | zero =>
    have hn1 : ((n + 1)! : K) = ((n : K) + 1) * (n ! : K) := by
      exact_mod_cast Nat.factorial_succ n
    have hn1_ne : (n : K) + 1 ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
    simp only [Nat.add_zero, Nat.sub_zero, range_zero, prod_empty]
    rw [hn1]; field_simp [natCast_factorial_ne_zero K n, hn1_ne]
  | succ r ih =>
    rw [prod_range_succ, ← ih (by omega : r ≤ n)]
    have hf1 : ((n + (r + 1) + 1)! : K) = ((n : K) + r + 2) * ((n + r + 1)! : K) := by
      have ha : (n + r + 2)! = (n + r + 2) * (n + r + 1)! := Nat.factorial_succ (n + r + 1)
      simpa [show n + (r + 1) + 1 = n + r + 2 by omega] using
        (by exact_mod_cast ha : ((n + r + 2)! : K) = ((n : K) + r + 2) * ((n + r + 1)! : K))
    have hf2 : ((n - r)! : K) = ((n : K) - r) * ((n - (r + 1))! : K) := by
      have ha : (n - r)! = (n - r) * (n - (r + 1))! := by
        rw [show n - r = (n - (r + 1)) + 1 by omega, Nat.factorial_succ]
      have hc : ((n - r : ℕ) : K) = (n : K) - r := by rw [Nat.cast_sub (by omega)]
      simpa [hc] using (by exact_mod_cast ha :
        ((n - r)! : K) = ((n - r : ℕ) : K) * ((n - (r + 1))! : K))
    have hnr_ne : (n : K) - r ≠ 0 := by
      rw [← Nat.cast_sub (by omega : r ≤ n)]; exact_mod_cast (by omega : n - r ≠ 0)
    have hn1_ne : (n : K) + 1 ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
    rw [hf1, hf2]; field_simp [hnr_ne, natCast_factorial_ne_zero K n, hn1_ne]

/-- Product representation
$H_{n,r} = \frac{1}{2r + 1} \prod_{j=0}^{r-1} \frac{n + j + 2}{n - j}$ for $0 \le r \le n$. -/
theorem uniformHahnMeanNormSq_eq_prod {K : Type*} [Field K] [CharZero K]
    {n r : ℕ} (hrn : r ≤ n) :
    uniformHahnMeanNormSq K n r =
      (2 * (r : K) + 1)⁻¹ * ∏ j ∈ range r, (((n : K) + j + 2) / ((n : K) - j)) := by
  rw [uniformHahnMeanNormSq_def, uniformHahnNormSq_def, ← uniformHahn_ratio_eq_prod hrn]
  have h2r_ne : (2 * (r : K) + 1) ≠ 0 := by exact_mod_cast (by omega : 2 * r + 1 ≠ 0)
  have hn1_ne : (n : K) + 1 ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
  field_simp [h2r_ne, natCast_factorial_ne_zero K n, hn1_ne]

/-- Over an ordered field, `uniformHahnMeanNormSq K n r` is strictly positive for all `n, r`. -/
theorem uniformHahnMeanNormSq_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (n r : ℕ) : 0 < uniformHahnMeanNormSq K n r :=
  div_pos (uniformHahnNormSq_pos n r) (by positivity)

/-- At `r = s`, `H_{s,s} = (2s choose s) / (s + 1)`. -/
theorem uniformHahnMeanNormSq_self {K : Type*} [Field K] [CharZero K] (s : ℕ) :
    uniformHahnMeanNormSq K s s = ((2 * s).choose s : K) / ((s : K) + 1) := by
  rw [uniformHahnMeanNormSq_def, uniformHahnNormSq_def]
  have h1 : (s + s + 1)! = (2 * s + 1) * (2 * s)! := by
    rw [show s + s + 1 = 2 * s + 1 by omega, Nat.factorial_succ]
  have h2 : (2 * s).choose s * (s !) ^ 2 = (2 * s)! := by
    have ha := Nat.choose_mul_factorial_mul_factorial (by omega : s ≤ 2 * s)
    rw [show 2 * s - s = s by omega] at ha; linear_combination ha
  have hs1_ne : (s : K) + 1 ≠ 0 := by exact_mod_cast (by omega : s + 1 ≠ 0)
  have h2s_ne : (2 * (s : K) + 1) ≠ 0 := by exact_mod_cast (by omega : 2 * s + 1 ≠ 0)
  have h1K : ((s + s + 1)! : K) = (2 * (s : K) + 1) * ((2 * s)! : K) := by exact_mod_cast h1
  have h2K : ((2 * s).choose s : K) * (s ! : K) ^ 2 = ((2 * s)! : K) := by exact_mod_cast h2
  rw [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one, h1K, ← h2K]
  field_simp [natCast_factorial_ne_zero K s, hs1_ne, h2s_ne]

/-- Concrete rationality-checked discrete orthogonality and norm witness at `n = 2`,
covering degrees `r = 0, 1, 2`. -/
theorem uniformHahn_witness_rat :
    (∑ x ∈ range 3, (uniformHahn ℚ 2 0).eval (x : ℚ) * (uniformHahn ℚ 2 1).eval (x : ℚ) = 0) ∧
    (∑ x ∈ range 3, (uniformHahn ℚ 2 1).eval (x : ℚ) * (uniformHahn ℚ 2 2).eval (x : ℚ) = 0) ∧
    (∑ x ∈ range 3, ((uniformHahn ℚ 2 1).eval (x : ℚ)) ^ 2 = uniformHahnNormSq ℚ 2 1) ∧
    uniformHahnMeanNormSq ℚ 2 1 = 2 / 3 := by
  refine ⟨sum_uniformHahn_mul_eq_zero (by omega) (by omega) (by decide),
    sum_uniformHahn_mul_eq_zero (by omega) (by omega) (by decide),
    sum_uniformHahn_sq (by omega), ?_⟩
  rw [uniformHahnMeanNormSq_def, uniformHahnNormSq_def]; norm_num [Nat.factorial]

end Orthogonality

/-! ### Section 4: Uniform Inner Product and Orthonormal Hahn Basis on `Fin (n + 1)` -/

section OrthonormalBasisSection

/-- Normalized uniform inner product
$\langle f, g \rangle_n = \frac{1}{n + 1} \sum_{x=0}^n f(x) g(x)$ on $\{0, \dots, n\}$. -/
noncomputable def uniformInner (n : ℕ) (f g : Fin (n + 1) → ℝ) : ℝ :=
  ((n : ℝ) + 1)⁻¹ * ∑ x : Fin (n + 1), f x * g x

/-- Definitional expansion of `Polynomial.uniformInner`. -/
theorem uniformInner_def (n : ℕ) (f g : Fin (n + 1) → ℝ) :
    uniformInner n f g = ((n : ℝ) + 1)⁻¹ * ∑ x : Fin (n + 1), f x * g x := by rw [uniformInner]

/-- Symmetry of `Polynomial.uniformInner`. -/
theorem uniformInner_comm (n : ℕ) (f g : Fin (n + 1) → ℝ) :
    uniformInner n f g = uniformInner n g f := by simp only [uniformInner_def, mul_comm]

/-- Left additivity of `Polynomial.uniformInner`. -/
theorem uniformInner_add_left (n : ℕ) (f₁ f₂ g : Fin (n + 1) → ℝ) :
    uniformInner n (f₁ + f₂) g = uniformInner n f₁ g + uniformInner n f₂ g := by
  simp only [uniformInner_def, Pi.add_apply, add_mul, sum_add_distrib, mul_add]

/-- Left scalar linearity of `Polynomial.uniformInner`. -/
theorem uniformInner_smul_left (n : ℕ) (c : ℝ) (f g : Fin (n + 1) → ℝ) :
    uniformInner n (c • f) g = c * uniformInner n f g := by
  simp only [uniformInner_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]; ring

/-- Left `Finset.sum` linearity of `Polynomial.uniformInner`. -/
theorem uniformInner_sum_left {ι : Type*} (s : Finset ι) (n : ℕ) (c : ι → ℝ)
    (h : ι → Fin (n + 1) → ℝ) (g : Fin (n + 1) → ℝ) :
    uniformInner n (fun x ↦ ∑ i ∈ s, c i * h i x) g =
      ∑ i ∈ s, c i * uniformInner n (h i) g := by
  simp only [uniformInner_def, sum_mul, mul_assoc]
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun i _ ↦ by rw [← mul_sum, mul_left_comm]

/-- Nonnegativity of `uniformInner n f f`. -/
theorem uniformInner_self_nonneg (n : ℕ) (f : Fin (n + 1) → ℝ) :
    0 ≤ uniformInner n f f := by
  rw [uniformInner_def]
  exact mul_nonneg (by positivity) (Fintype.sum_nonneg fun x ↦ mul_self_nonneg (f x))

/-- The $L^2(\{0,\dots,n\}, \text{uniform})$ norm $\|f\|_n = \sqrt{\langle f, f \rangle_n}$. -/
noncomputable def uniformMeanSqNorm (n : ℕ) (f : Fin (n + 1) → ℝ) : ℝ :=
  √(uniformInner n f f)

/-- Definitional formula for `Polynomial.uniformMeanSqNorm`. -/
theorem uniformMeanSqNorm_def (n : ℕ) (f : Fin (n + 1) → ℝ) :
    uniformMeanSqNorm n f = √(uniformInner n f f) := by rw [uniformMeanSqNorm]

/-- Squared norm identity `uniformMeanSqNorm n f ^ 2 = uniformInner n f f`. -/
theorem uniformMeanSqNorm_sq (n : ℕ) (f : Fin (n + 1) → ℝ) :
    uniformMeanSqNorm n f ^ 2 = uniformInner n f f :=
  Real.sq_sqrt (uniformInner_self_nonneg n f)

/-- Sup-norm vs mean-square-norm bound $\|f\|_\infty \le \sqrt{n + 1}\,\|f\|_n$ for
`f : Fin (n + 1) → ℝ`. -/
theorem norm_le_sqrt_succ_mul_uniformMeanSqNorm (n : ℕ) (f : Fin (n + 1) → ℝ) :
    ‖f‖ ≤ √((n : ℝ) + 1) * uniformMeanSqNorm n f := by
  have hnorm_nn : 0 ≤ uniformMeanSqNorm n f := by rw [uniformMeanSqNorm_def]; positivity
  have hbound_nn : 0 ≤ √((n : ℝ) + 1) * uniformMeanSqNorm n f := by positivity
  rw [pi_norm_le_iff_of_nonneg hbound_nn]; intro x
  have hx_le : f x ^ 2 ≤ ∑ y : Fin (n + 1), f y ^ 2 :=
    Finset.single_le_sum (fun y _ ↦ sq_nonneg (f y)) (Finset.mem_univ x)
  have hsum : ∑ y : Fin (n + 1), f y ^ 2 = ((n : ℝ) + 1) * uniformInner n f f := by
    rw [uniformInner_def]; simp_rw [← sq]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn1]
  have hsq : |f x| ^ 2 ≤ (√((n : ℝ) + 1) * uniformMeanSqNorm n f) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity), uniformMeanSqNorm_sq, ← hsum]; exact hx_le
  exact (abs_le_of_sq_le_sq' hsq hbound_nn).2

/-- The orthonormal Hahn functions $\phi_r^{(n)}(x) = Q_r^{(n)}(x) / \sqrt{H_{n,r}}$ on
$\{0, \dots, n\}$. -/
noncomputable def uniformHahnOrthonormal (n r : ℕ) (x : Fin (n + 1)) : ℝ :=
  (uniformHahn ℝ n r).eval ((x : ℕ) : ℝ) / √(uniformHahnMeanNormSq ℝ n r)

/-- Definitional formula for `Polynomial.uniformHahnOrthonormal`. -/
theorem uniformHahnOrthonormal_def (n r : ℕ) (x : Fin (n + 1)) :
    uniformHahnOrthonormal n r x =
      (uniformHahn ℝ n r).eval ((x : ℕ) : ℝ) / √(uniformHahnMeanNormSq ℝ n r) := by
  rw [uniformHahnOrthonormal]

/-- Orthonormality of `uniformHahnOrthonormal` under `uniformInner n` for `r, s ≤ n`. -/
theorem uniformInner_uniformHahnOrthonormal {n r s : ℕ} (hrn : r ≤ n) (hsn : s ≤ n) :
    uniformInner n (uniformHahnOrthonormal n r) (uniformHahnOrthonormal n s) =
      if r = s then 1 else 0 := by
  rw [uniformInner_def]; simp_rw [uniformHahnOrthonormal_def, div_mul_div_comm, ← sum_div]
  have hsum : ∑ x : Fin (n + 1),
      (uniformHahn ℝ n r).eval ((x : ℕ) : ℝ) * (uniformHahn ℝ n s).eval ((x : ℕ) : ℝ) =
      if r = s then uniformHahnNormSq ℝ n r else 0 := by
    have heq := Fin.sum_univ_eq_sum_range (fun x : ℕ ↦
      (uniformHahn ℝ n r).eval (x : ℝ) * (uniformHahn ℝ n s).eval (x : ℝ)) (n + 1)
    exact heq.trans (sum_uniformHahn_mul_eq hrn hsn)
  rw [hsum]
  by_cases hrs : r = s
  · subst hrs; simp only [ite_true]
    have hH : 0 < uniformHahnMeanNormSq ℝ n r := uniformHahnMeanNormSq_pos n r
    rw [Real.mul_self_sqrt hH.le, uniformHahnMeanNormSq_def]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hHne : uniformHahnNormSq ℝ n r ≠ 0 := (uniformHahnNormSq_pos n r).ne'
    field_simp [hn1, hHne]
  · simp [hrs]

private noncomputable def scaledVec (n : ℕ) (f : Fin (n + 1) → ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (fun x : Fin (n + 1) ↦ f x / √((n : ℝ) + 1))

private lemma inner_scaledVec (n : ℕ) (f g : Fin (n + 1) → ℝ) :
    inner ℝ (scaledVec n f) (scaledVec n g) = uniformInner n f g := by
  rw [PiLp.inner_apply, uniformInner_def, mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  dsimp [scaledVec]
  simp only [starRingEnd_apply, star_trivial, div_mul_div_comm,
    Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]; ring

private lemma orthonormal_uniformHahnBasisVec (n : ℕ) :
    Orthonormal ℝ (fun r : Fin (n + 1) ↦ scaledVec n (uniformHahnOrthonormal n r)) := by
  rw [orthonormal_iff_ite]; intro r s
  rw [inner_scaledVec, uniformInner_uniformHahnOrthonormal (Nat.lt_succ_iff.mp r.2)
    (Nat.lt_succ_iff.mp s.2)]
  simp [Fin.ext_iff]

/-- The orthonormal basis of `EuclideanSpace ℝ (Fin (n + 1))` induced by the uniform Hahn
orthonormal family $\{\phi_r^{(n)}\}_{r \le n}$. -/
noncomputable def uniformHahnBasis (n : ℕ) :
    OrthonormalBasis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
  OrthonormalBasis.mk (orthonormal_uniformHahnBasisVec n)
    ((orthonormal_uniformHahnBasisVec n).linearIndependent.span_eq_top_of_card_eq_finrank
      (by simp)).ge

/-- Coordinate evaluation of `Polynomial.uniformHahnBasis`. -/
theorem uniformHahnBasis_apply (n : ℕ) (r x : Fin (n + 1)) :
    uniformHahnBasis n r x = uniformHahnOrthonormal n r x / √((n : ℝ) + 1) := by
  rw [uniformHahnBasis, OrthonormalBasis.coe_mk]; rfl

/-- Orthonormal Hahn expansion of any function `f : Fin (n + 1) → ℝ`. -/
theorem uniformHahn_expansion (n : ℕ) (f : Fin (n + 1) → ℝ) (x : Fin (n + 1)) :
    f x = ∑ r : Fin (n + 1),
      uniformInner n f (uniformHahnOrthonormal n r) * uniformHahnOrthonormal n r x := by
  have hrepr := (uniformHahnBasis n).sum_repr' (scaledVec n f)
  have hx := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦ v x * √((n : ℝ) + 1)) hrepr
  have hsqrt : √((n : ℝ) + 1) ≠ 0 := by positivity
  have hL : scaledVec n f x * √((n : ℝ) + 1) = f x := by
    dsimp [scaledVec]; rw [div_mul_cancel₀ _ hsqrt]
  have hR : (∑ r : Fin (n + 1),
      inner ℝ (uniformHahnBasis n r) (scaledVec n f) • uniformHahnBasis n r) x *
      √((n : ℝ) + 1) =
      ∑ r : Fin (n + 1),
        uniformInner n f (uniformHahnOrthonormal n r) * uniformHahnOrthonormal n r x := by
    rw [WithLp.ofLp_sum, Finset.sum_apply, sum_mul]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [PiLp.smul_apply, smul_eq_mul, uniformHahnBasis_apply]
    have hin : inner ℝ (uniformHahnBasis n r) (scaledVec n f) =
        uniformInner n f (uniformHahnOrthonormal n r) := by
      rw [uniformHahnBasis, OrthonormalBasis.coe_mk, inner_scaledVec, uniformInner_comm]
    rw [hin, mul_assoc, div_mul_cancel₀ _ hsqrt]
  exact hL.symm.trans (hx.symm.trans hR)

/-- Parseval identity for the uniform Hahn orthonormal basis on `Fin (n + 1) → ℝ`. -/
theorem sum_sq_uniformInner_uniformHahnOrthonormal (n : ℕ) (f : Fin (n + 1) → ℝ) :
    ∑ r : Fin (n + 1), (uniformInner n f (uniformHahnOrthonormal n r)) ^ 2 =
      uniformInner n f f := by
  have hpar := (uniformHahnBasis n).sum_sq_inner_right (scaledVec n f)
  have hL : ∑ r : Fin (n + 1), (inner ℝ (uniformHahnBasis n r) (scaledVec n f)) ^ 2 =
      ∑ r : Fin (n + 1), (uniformInner n f (uniformHahnOrthonormal n r)) ^ 2 :=
    sum_congr rfl fun r _ ↦ by
      rw [uniformHahnBasis, OrthonormalBasis.coe_mk, inner_scaledVec, uniformInner_comm]
  have hR : ‖scaledVec n f‖ ^ 2 = uniformInner n f f := by
    rw [← real_inner_self_eq_norm_sq, inner_scaledVec]
  exact hL.symm.trans (hpar.trans hR)

end OrthonormalBasisSection

end Polynomial
