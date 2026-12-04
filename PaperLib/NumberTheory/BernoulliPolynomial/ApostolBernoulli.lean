module

public import Mathlib.NumberTheory.BernoulliPolynomials

import Mathlib.Algebra.CharZero.Infinite

/-!
# Apostol–Bernoulli Numbers and Polynomials, and Mirimanoff Polynomials

This module develops Apostol's generalized Bernoulli numbers and polynomials over arbitrary fields
of characteristic zero (Apostol, *Proc. Amer. Math. Soc.* 2 (1951), 557–564; Luo and Srivastava,
*Comput. Math. Appl.* 50 (2005), 291–304) together with Mirimanoff polynomials over arbitrary
semirings and the Apostol–Wang–Wang geometric power-sum formula (Mirimanoff, *J. Reine Angew.
Math.* 128 (1905), 45–68; Wang and Wang, *Integral Transforms Spec. Funct.* 21 (2010), 307–318),
following:
* the formal exponential generating series `PowerSeries.apostolBernoulli` over a characteristic-zero
  field $K$, unifying `bernoulliPowerSeries K` at $w = 1$ with $X (w \exp(X) - 1)^{-1}$ for
  $w \neq 1$, its universal generating equation $\mathcal{A}(w; X)(w \exp(X) - 1) = X$ and
  uniqueness, and the Apostol–Bernoulli numbers `apostolBernoulliNumber`;
* the Apostol–Bernoulli polynomials `Polynomial.apostolBernoulli` in $K[X]$, their two-variable
  exponential generating series `PowerSeries.apostolBernoulliPoly`, the factorization
  $\mathcal{A}(x, w; X) = \mathcal{A}(w; X) \exp(x X)$, the twisted forward difference equation
  $w\,\mathcal{B}_{m+1}(X + 1; w) - \mathcal{B}_{m+1}(X; w) = (m + 1) X^m$, and the Appell
  derivative identity $\frac{\mathrm{d}}{\mathrm{d}X}\mathcal{B}_{k+1}(X; w) =
  (k + 1)\,\mathcal{B}_k(X; w)$;
* the Mirimanoff polynomials `Polynomial.mirimanoff` $\Phi_{N, m}(X) = \sum_{k=0}^N k^m X^k \in
  R[X]$ over any semiring $R$, and the Apostol–Wang–Wang closed-form evaluation of weighted power
  sums $\sum_{k=0}^{b-1} k^m w^k$ and Mirimanoff values $\Phi_{b-1, m}(w)$ in terms of
  Apostol–Bernoulli polynomials (including the specialization at $b$-th roots of unity $w^b = 1$).

## Main declarations

- `PowerSeries.apostolBernoulli`, `PowerSeries.apostolBernoulli_mul_exp_sub_one`,
  `PowerSeries.eq_apostolBernoulli_of_mul_exp_sub_one`, `apostolBernoulliNumber`,
  `PowerSeries.coeff_apostolBernoulli`, `apostolBernoulliNumber_one_right`,
  `apostolBernoulliNumber_zero`, `apostolBernoulliNumber_one_of_ne_one`,
  `apostolBernoulliNumber_one_one`: formal exponential generating series and Apostol–Bernoulli
  numbers over characteristic-zero fields
- `Polynomial.apostolBernoulli`, `Polynomial.eval_apostolBernoulli`,
  `Polynomial.eval_zero_apostolBernoulli`, `Polynomial.apostolBernoulli_zero`,
  `Polynomial.apostolBernoulli_one_right`, `Polynomial.eval_apostolBernoulli_one_right`,
  `PowerSeries.apostolBernoulliPoly`, `PowerSeries.apostolBernoulliPoly_eq_mul_exp`,
  `PowerSeries.apostolBernoulliPoly_mul_exp_sub_one`,
  `PowerSeries.eq_apostolBernoulliPoly_of_mul_exp_sub_one`: Apostol–Bernoulli polynomials and their
  two-variable formal exponential generating series
- `PowerSeries.apostolBernoulliPoly_add_one_sub`,
  `Polynomial.mul_eval_apostolBernoulli_add_one_sub`,
  `Polynomial.C_mul_apostolBernoulli_comp_X_add_one_sub`,
  `Polynomial.derivative_apostolBernoulli`: twisted forward difference equation and Appell
  derivative for Apostol–Bernoulli polynomials
- `Polynomial.mirimanoff`, `Polynomial.eval_mirimanoff`, `Polynomial.eval_mirimanoff_pred`,
  `Polynomial.eval_mirimanoff_pred_of_pos`, `sum_range_pow_mul_pow_eq_apostolBernoulli`,
  `Polynomial.eval_mirimanoff_pred_eq_apostolBernoulli`,
  `Polynomial.eval_mirimanoff_pred_of_pow_eq_one`: Mirimanoff polynomials and the
  Apostol–Wang–Wang geometric power-sum formula
-/

@[expose] public section

/-! ### Formal exponential generating series and Apostol–Bernoulli numbers -/

section ApostolBernoulliNumbers

variable {K : Type*} [Field K] [CharZero K]

/-- The formal exponential generating power series $\mathcal{A}(w; X) \in K\llbracket X \rrbracket$
of the Apostol–Bernoulli numbers at parameter $w \in K$: equal to `bernoulliPowerSeries K` when
$w = 1$, and to $X (w \exp(X) - 1)^{-1}$ when $w \neq 1$. -/
noncomputable def PowerSeries.apostolBernoulli (w : K) : PowerSeries K :=
  @ite _ (w = 1) (Classical.propDecidable _) (bernoulliPowerSeries K)
    (PowerSeries.X * Ring.inverse (PowerSeries.C w * PowerSeries.exp K - 1))

/-- Definitional formula for `PowerSeries.apostolBernoulli`. -/
theorem PowerSeries.apostolBernoulli_def (w : K) :
    PowerSeries.apostolBernoulli w =
      @ite _ (w = 1) (Classical.propDecidable _) (bernoulliPowerSeries K)
        (PowerSeries.X * Ring.inverse (PowerSeries.C w * PowerSeries.exp K - 1)) :=
  rfl

/-- At $w = 1$, `PowerSeries.apostolBernoulli` agrees with `bernoulliPowerSeries K`. -/
@[simp, grind =]
theorem PowerSeries.apostolBernoulli_one :
    PowerSeries.apostolBernoulli (1 : K) = bernoulliPowerSeries K := by
  simp [PowerSeries.apostolBernoulli_def]

/-- For $w \neq 1$, `PowerSeries.apostolBernoulli w` is $X (w \exp(X) - 1)^{-1}$. -/
theorem PowerSeries.apostolBernoulli_of_ne_one {w : K} (hw : w ≠ 1) :
    PowerSeries.apostolBernoulli w =
      PowerSeries.X * Ring.inverse (PowerSeries.C w * PowerSeries.exp K - 1) := by
  rw [PowerSeries.apostolBernoulli_def, ite_eq_right hw]

/-- For $w \neq 1$ in a field $K$ of characteristic zero, $w \exp(X) - 1$ has nonzero constant
coefficient $w - 1$ and is therefore a unit in $K\llbracket X \rrbracket$. -/
theorem PowerSeries.isUnit_C_mul_exp_sub_one {w : K} (hw : w ≠ 1) :
    IsUnit (PowerSeries.C w * PowerSeries.exp K - 1) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_mul, PowerSeries.constantCoeff_C,
    PowerSeries.constantCoeff_exp, mul_one, map_one]
  exact (sub_ne_zero.mpr hw).isUnit

/-- Unified generating identity for `PowerSeries.apostolBernoulli` for every $w \in K$:
$\mathcal{A}(w; X)\bigl(w \exp(X) - 1\bigr) = X$ in $K\llbracket X \rrbracket$. -/
theorem PowerSeries.apostolBernoulli_mul_exp_sub_one (w : K) :
    PowerSeries.apostolBernoulli w * (PowerSeries.C w * PowerSeries.exp K - 1) = PowerSeries.X := by
  rcases eq_or_ne w 1 with rfl | hw
  · simpa using bernoulliPowerSeries_mul_exp_sub_one K
  · rw [PowerSeries.apostolBernoulli_of_ne_one hw, mul_assoc,
      Ring.inverse_mul_cancel _ (PowerSeries.isUnit_C_mul_exp_sub_one hw), mul_one]

/-- Uniqueness of `PowerSeries.apostolBernoulli w` from the formal power series relation
$F\bigl(w \exp(X) - 1\bigr) = X$ in $K\llbracket X \rrbracket$. -/
theorem PowerSeries.eq_apostolBernoulli_of_mul_exp_sub_one {w : K} {F : PowerSeries K}
    (hF : F * (PowerSeries.C w * PowerSeries.exp K - 1) = PowerSeries.X) :
    F = PowerSeries.apostolBernoulli w := by
  rw [← PowerSeries.X_mul_inj]
  linear_combination
    PowerSeries.apostolBernoulli w * hF - F * PowerSeries.apostolBernoulli_mul_exp_sub_one w

/-- The $k$-th Apostol–Bernoulli number $\mathcal{B}_k(w) := k!\,[X^k]\mathcal{A}(w; X) \in K$
for $k \in \mathbb{N}$ and $w \in K$ (Apostol, 1951). -/
noncomputable def apostolBernoulliNumber (k : ℕ) (w : K) : K :=
  (k.factorial : K) * PowerSeries.coeff k (PowerSeries.apostolBernoulli w)

/-- Definitional formula for `apostolBernoulliNumber`. -/
theorem apostolBernoulliNumber_def (k : ℕ) (w : K) :
    apostolBernoulliNumber k w =
      (k.factorial : K) * PowerSeries.coeff k (PowerSeries.apostolBernoulli w) :=
  rfl

/-- Extracting the $k$-th coefficient of `PowerSeries.apostolBernoulli w` yields
$(k!)^{-1} \mathcal{B}_k(w)$. -/
theorem PowerSeries.coeff_apostolBernoulli (k : ℕ) (w : K) :
    PowerSeries.coeff k (PowerSeries.apostolBernoulli w) =
      (k.factorial : K)⁻¹ * apostolBernoulliNumber k w := by
  have hfac : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [apostolBernoulliNumber_def, inv_mul_cancel_left₀ hfac]

/-- At $w = 1$, the $k$-th Apostol–Bernoulli number reduces to the classical Bernoulli number
$B_k$ cast into $K$. -/
@[simp, grind =]
theorem apostolBernoulliNumber_one_right (k : ℕ) :
    apostolBernoulliNumber k (1 : K) = algebraMap ℚ K (bernoulli k) := by
  have hfac : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hcast : (k.factorial : K) = algebraMap ℚ K (k.factorial : ℚ) := by simp
  rw [apostolBernoulliNumber_def, PowerSeries.apostolBernoulli_one, bernoulliPowerSeries,
    PowerSeries.coeff_mk, hcast, ← map_mul, mul_div_cancel₀ _ hfac]

/-- Zeroth Apostol–Bernoulli number: $\mathcal{B}_0(w) = 1$ if $w = 1$, and $0$ if $w \neq 1$. -/
@[simp, grind =]
theorem apostolBernoulliNumber_zero (w : K) :
    apostolBernoulliNumber 0 w = @ite _ (w = 1) (Classical.propDecidable _) 1 0 := by
  rcases eq_or_ne w 1 with rfl | hw
  · simp
  · simp [apostolBernoulliNumber_def, PowerSeries.apostolBernoulli_of_ne_one hw, hw]

/-- First Apostol–Bernoulli number for $w \neq 1$: $\mathcal{B}_1(w) = \frac{1}{w - 1}$. -/
theorem apostolBernoulliNumber_one_of_ne_one {w : K} (hw : w ≠ 1) :
    apostolBernoulliNumber 1 w = 1 / (w - 1) := by
  have h1 := congr_arg (PowerSeries.coeff 1) (PowerSeries.apostolBernoulli_mul_exp_sub_one w)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_one] at h1
  simp only [Nat.sub_zero, Nat.sub_self, PowerSeries.coeff_apostolBernoulli,
    apostolBernoulliNumber_zero, ite_eq_right hw, mul_zero, zero_mul, zero_add, Nat.factorial_one,
    Nat.cast_one, inv_one, one_mul, mul_one, map_sub, PowerSeries.coeff_zero_eq_constantCoeff,
    map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_exp, map_one,
    PowerSeries.coeff_X, ↓reduceIte] at h1
  exact eq_div_of_mul_eq (sub_ne_zero.mpr hw) h1

/-- First Apostol–Bernoulli number at $w = 1$: $\mathcal{B}_1(1) = -1/2$. -/
theorem apostolBernoulliNumber_one_one : apostolBernoulliNumber 1 (1 : K) = -1 / 2 := by
  rw [apostolBernoulliNumber_one_right, bernoulli_one]
  norm_num

end ApostolBernoulliNumbers

/-! ### Apostol–Bernoulli polynomials, generating series, and Appell identities -/

section ApostolBernoulliPolynomials

open Finset

variable {K : Type*} [Field K] [CharZero K]

/-- The $k$-th Apostol–Bernoulli polynomial $\mathcal{B}_k(X; w) :=
\sum_{j=0}^k \binom{k}{j} \mathcal{B}_j(w) X^{k - j} \in K[X]$ (Apostol, 1951; Luo and Srivastava,
2005). -/
noncomputable def Polynomial.apostolBernoulli (k : ℕ) (w : K) : Polynomial K :=
  ∑ j ∈ range (k + 1),
    Polynomial.C ((k.choose j : K) * apostolBernoulliNumber j w) * Polynomial.X ^ (k - j)

/-- Definitional binomial expansion of `Polynomial.apostolBernoulli`. -/
theorem Polynomial.apostolBernoulli_def (k : ℕ) (w : K) :
    Polynomial.apostolBernoulli k w =
      ∑ j ∈ range (k + 1),
        Polynomial.C ((k.choose j : K) * apostolBernoulliNumber j w) * Polynomial.X ^ (k - j) :=
  rfl

/-- Pointwise evaluation of `Polynomial.apostolBernoulli k w` at $x \in K$. -/
theorem Polynomial.eval_apostolBernoulli (k : ℕ) (w x : K) :
    (Polynomial.apostolBernoulli k w).eval x =
      ∑ j ∈ range (k + 1), (k.choose j : K) * apostolBernoulliNumber j w * x ^ (k - j) := by
  simp [Polynomial.apostolBernoulli_def, Polynomial.eval_finsetSum]

/-- Evaluating `Polynomial.apostolBernoulli k w` at $0$ recovers `apostolBernoulliNumber k w`. -/
@[simp, grind =]
theorem Polynomial.eval_zero_apostolBernoulli (k : ℕ) (w : K) :
    (Polynomial.apostolBernoulli k w).eval 0 = apostolBernoulliNumber k w := by
  rw [Polynomial.eval_apostolBernoulli, sum_range_succ, sum_eq_zero]
  · simp
  · intro j hj
    have hpos : k - j ≠ 0 := Nat.sub_ne_zero_of_lt (mem_range.mp hj)
    simp [zero_pow hpos]

/-- Zeroth Apostol–Bernoulli polynomial: $\mathcal{B}_0(X; w) = 1$ if $w = 1$, and $0$ if
$w \neq 1$. -/
@[simp, grind =]
theorem Polynomial.apostolBernoulli_zero (w : K) :
    Polynomial.apostolBernoulli 0 w = @ite _ (w = 1) (Classical.propDecidable _) 1 0 := by
  rcases eq_or_ne w 1 with rfl | hw <;> simp [Polynomial.apostolBernoulli_def, *]

/-- First Apostol–Bernoulli polynomial for $w \neq 1$: $\mathcal{B}_1(X; w) = \frac{1}{w - 1}$ is
the constant polynomial $C(1 / (w - 1))$. -/
theorem Polynomial.apostolBernoulli_one_of_ne_one {w : K} (hw : w ≠ 1) :
    Polynomial.apostolBernoulli 1 w = Polynomial.C (1 / (w - 1)) := by
  rw [Polynomial.apostolBernoulli_def, sum_range_succ, sum_range_one]
  simp [hw, apostolBernoulliNumber_one_of_ne_one hw]

/-- First Apostol–Bernoulli polynomial at $w = 1$: $\mathcal{B}_1(X; 1) = X - 1/2$. -/
theorem Polynomial.apostolBernoulli_one_one :
    Polynomial.apostolBernoulli 1 (1 : K) = Polynomial.X - Polynomial.C (1 / 2) := by
  rw [Polynomial.apostolBernoulli_def, sum_range_succ, sum_range_one]
  simp only [Nat.choose_zero_right, Nat.cast_one, apostolBernoulliNumber_zero, ↓reduceIte, mul_one,
    map_one, Nat.sub_zero, pow_one, one_mul, Nat.choose_self, apostolBernoulliNumber_one_one,
    Nat.sub_self, pow_zero]
  rw [neg_div, map_neg, sub_eq_add_neg]

/-- At $w = 1$, `Polynomial.apostolBernoulli k 1` agrees with the classical Bernoulli polynomial
`Polynomial.bernoulli k` mapped from $\mathbb{Q}[X]$ to $K[X]$. -/
@[simp, grind =]
theorem Polynomial.apostolBernoulli_one_right (k : ℕ) :
    Polynomial.apostolBernoulli k (1 : K) = (Polynomial.bernoulli k).map (algebraMap ℚ K) := by
  rw [Polynomial.apostolBernoulli_def, Polynomial.bernoulli, Polynomial.map_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [apostolBernoulliNumber_one_right, Polynomial.map_monomial,
    ← Polynomial.C_mul_X_pow_eq_monomial, map_mul (algebraMap ℚ K),
    map_natCast (algebraMap ℚ K), mul_comm ((algebraMap ℚ K) _)]

/-- Evaluating `Polynomial.apostolBernoulli k 1` at $x \in K$ recovers
`Polynomial.aeval x (Polynomial.bernoulli k)`. -/
@[grind =]
theorem Polynomial.eval_apostolBernoulli_one_right (k : ℕ) (x : K) :
    (Polynomial.apostolBernoulli k (1 : K)).eval x =
      Polynomial.aeval x (Polynomial.bernoulli k) := by
  simp

/-- Concrete rational benchmark: $\mathcal{B}_1(5; 2) = 1$ in $\mathbb{Q}$. -/
theorem Polynomial.eval_apostolBernoulli_one_two_five :
    (Polynomial.apostolBernoulli 1 (2 : ℚ)).eval 5 = 1 := by
  rw [Polynomial.apostolBernoulli_one_of_ne_one (by norm_num : (2 : ℚ) ≠ 1)]
  norm_num

/-- Two-variable formal exponential generating series $\mathcal{A}(x, w; X) :=
\sum_{k=0}^\infty \mathcal{B}_k(x; w) \frac{X^k}{k!} \in K\llbracket X \rrbracket$ of the
Apostol–Bernoulli polynomials evaluated at $x \in K$. -/
noncomputable def PowerSeries.apostolBernoulliPoly (x w : K) : PowerSeries K :=
  PowerSeries.mk fun k ↦ (k.factorial : K)⁻¹ * (Polynomial.apostolBernoulli k w).eval x

/-- Definitional formula for `PowerSeries.apostolBernoulliPoly`. -/
theorem PowerSeries.apostolBernoulliPoly_def (x w : K) :
    PowerSeries.apostolBernoulliPoly x w =
      PowerSeries.mk fun k ↦ (k.factorial : K)⁻¹ * (Polynomial.apostolBernoulli k w).eval x :=
  rfl

/-- Extracting the $k$-th coefficient of `PowerSeries.apostolBernoulliPoly x w` yields
$(k!)^{-1} \mathcal{B}_k(x; w)$. -/
@[simp, grind =]
theorem PowerSeries.coeff_apostolBernoulliPoly (k : ℕ) (x w : K) :
    PowerSeries.coeff k (PowerSeries.apostolBernoulliPoly x w) =
      (k.factorial : K)⁻¹ * (Polynomial.apostolBernoulli k w).eval x :=
  PowerSeries.coeff_mk k _

/-- At $x = 0$, `PowerSeries.apostolBernoulliPoly 0 w` reduces to
`PowerSeries.apostolBernoulli w`. -/
@[simp, grind =]
theorem PowerSeries.apostolBernoulliPoly_zero_left (w : K) :
    PowerSeries.apostolBernoulliPoly 0 w = PowerSeries.apostolBernoulli w := by
  ext k
  rw [PowerSeries.coeff_apostolBernoulliPoly, Polynomial.eval_zero_apostolBernoulli,
    PowerSeries.coeff_apostolBernoulli]

/-- Exponential factorization of `PowerSeries.apostolBernoulliPoly` in $K\llbracket X \rrbracket$:
$\mathcal{A}(x, w; X) = \mathcal{A}(w; X) \exp(x X)$. -/
theorem PowerSeries.apostolBernoulliPoly_eq_mul_exp (x w : K) :
    PowerSeries.apostolBernoulliPoly x w =
      PowerSeries.apostolBernoulli w * PowerSeries.rescale x (PowerSeries.exp K) := by
  ext k
  rw [PowerSeries.coeff_apostolBernoulliPoly, Polynomial.eval_apostolBernoulli, mul_sum,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hfac_k : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hfac_j : (j.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hfac_sub : ((k - j).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (k - j).factorial_ne_zero
  rw [PowerSeries.coeff_apostolBernoulli, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    Nat.cast_choose K hj_le]
  simp only [one_div, map_inv₀, map_natCast]
  field_simp [hfac_k, hfac_j, hfac_sub]

/-- Defining generating function identity for `PowerSeries.apostolBernoulliPoly` for all
$x, w \in K$: $\mathcal{A}(x, w; X)\bigl(w \exp(X) - 1\bigr) = X \exp(x X)$. -/
theorem PowerSeries.apostolBernoulliPoly_mul_exp_sub_one (x w : K) :
    PowerSeries.apostolBernoulliPoly x w * (PowerSeries.C w * PowerSeries.exp K - 1) =
      PowerSeries.X * PowerSeries.rescale x (PowerSeries.exp K) := by
  rw [PowerSeries.apostolBernoulliPoly_eq_mul_exp]
  linear_combination
    PowerSeries.rescale x (PowerSeries.exp K) * PowerSeries.apostolBernoulli_mul_exp_sub_one w

/-- Uniqueness of `PowerSeries.apostolBernoulliPoly x w` from the formal power series relation
$F\bigl(w \exp(X) - 1\bigr) = X \exp(x X)$ in $K\llbracket X \rrbracket$. -/
theorem PowerSeries.eq_apostolBernoulliPoly_of_mul_exp_sub_one {x w : K} {F : PowerSeries K}
    (hF : F * (PowerSeries.C w * PowerSeries.exp K - 1) =
      PowerSeries.X * PowerSeries.rescale x (PowerSeries.exp K)) :
    F = PowerSeries.apostolBernoulliPoly x w := by
  rw [← PowerSeries.X_mul_inj]
  linear_combination
    PowerSeries.apostolBernoulli w * (hF - PowerSeries.apostolBernoulliPoly_mul_exp_sub_one x w) -
      (F - PowerSeries.apostolBernoulliPoly x w) * PowerSeries.apostolBernoulli_mul_exp_sub_one w

/-- Twisted forward difference equation for `PowerSeries.apostolBernoulliPoly` in
$K\llbracket X \rrbracket$: $w\,\mathcal{A}(x + 1, w; X) - \mathcal{A}(x, w; X) = X \exp(x X)$. -/
theorem PowerSeries.apostolBernoulliPoly_add_one_sub (x w : K) :
    PowerSeries.C w * PowerSeries.apostolBernoulliPoly (x + 1) w -
      PowerSeries.apostolBernoulliPoly x w =
        PowerSeries.X * PowerSeries.rescale x (PowerSeries.exp K) := by
  have hexp : PowerSeries.rescale (x + 1) (PowerSeries.exp K) =
      PowerSeries.rescale x (PowerSeries.exp K) * PowerSeries.exp K := by
    rw [← PowerSeries.exp_mul_exp_eq_exp_add, PowerSeries.rescale_one, RingHom.id_apply]
  rw [PowerSeries.apostolBernoulliPoly_eq_mul_exp, PowerSeries.apostolBernoulliPoly_eq_mul_exp,
    hexp]
  linear_combination
    PowerSeries.rescale x (PowerSeries.exp K) * PowerSeries.apostolBernoulli_mul_exp_sub_one w

/-- Apostol's twisted difference equation for all $m \in \mathbb{N}$ and all $x, w \in K$:
$w\,\mathcal{B}_{m+1}(x + 1; w) - \mathcal{B}_{m+1}(x; w) = (m + 1) x^m$. -/
theorem Polynomial.mul_eval_apostolBernoulli_add_one_sub (m : ℕ) (x w : K) :
    w * (Polynomial.apostolBernoulli (m + 1) w).eval (x + 1) -
      (Polynomial.apostolBernoulli (m + 1) w).eval x = ((m + 1 : ℕ) : K) * x ^ m := by
  have hc :=
    congr_arg (PowerSeries.coeff (m + 1)) (PowerSeries.apostolBernoulliPoly_add_one_sub x w)
  rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_apostolBernoulliPoly,
    PowerSeries.coeff_apostolBernoulliPoly, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp] at hc
  simp only [one_div, map_inv₀, map_natCast] at hc
  have hfac_m : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hfac_succ : ((m + 1).factorial : K) = ((m + 1 : ℕ) : K) * (m.factorial : K) := by
    exact_mod_cast Nat.factorial_succ m
  have hfac_succ_ne : ((m + 1).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (m + 1).factorial_ne_zero
  calc w * (Polynomial.apostolBernoulli (m + 1) w).eval (x + 1) -
        (Polynomial.apostolBernoulli (m + 1) w).eval x
      = ((m + 1).factorial : K) *
          (w * (((m + 1).factorial : K)⁻¹ * (Polynomial.apostolBernoulli (m + 1) w).eval (x + 1)) -
            ((m + 1).factorial : K)⁻¹ * (Polynomial.apostolBernoulli (m + 1) w).eval x) := by
        field_simp [hfac_succ_ne]
    _ = ((m + 1).factorial : K) * (x ^ m * (m.factorial : K)⁻¹) := by rw [hc]
    _ = ((m + 1 : ℕ) : K) * x ^ m := by
        rw [hfac_succ]
        field_simp [hfac_m]

/-- Polynomial form of Apostol's twisted difference equation in $K[X]$:
$w\,\mathcal{B}_{m+1}(X + 1; w) - \mathcal{B}_{m+1}(X; w) = (m + 1) X^m$. -/
theorem Polynomial.C_mul_apostolBernoulli_comp_X_add_one_sub (m : ℕ) (w : K) :
    Polynomial.C w * (Polynomial.apostolBernoulli (m + 1) w).comp (Polynomial.X + 1) -
      Polynomial.apostolBernoulli (m + 1) w =
        Polynomial.C ((m + 1 : ℕ) : K) * Polynomial.X ^ m := by
  refine Polynomial.funext fun x ↦ ?_
  simpa [Polynomial.eval_comp] using Polynomial.mul_eval_apostolBernoulli_add_one_sub m x w

/-- Appell derivative identity for Apostol–Bernoulli polynomials:
$\frac{\mathrm{d}}{\mathrm{d}X}\mathcal{B}_{k+1}(X; w) = (k + 1)\,\mathcal{B}_k(X; w)$. -/
theorem Polynomial.derivative_apostolBernoulli (k : ℕ) (w : K) :
    Polynomial.derivative (Polynomial.apostolBernoulli (k + 1) w) =
      Polynomial.C ((k + 1 : ℕ) : K) * Polynomial.apostolBernoulli k w := by
  rw [Polynomial.apostolBernoulli_def, Polynomial.apostolBernoulli_def, sum_range_succ,
    Nat.sub_self, pow_zero, mul_one, map_add, Polynomial.derivative_C, add_zero, map_sum, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hsub : k + 1 - j = (k - j) + 1 := Nat.succ_sub hj_le
  have hch : (((k + 1).choose j : ℕ) : K) * ((k - j + 1 : ℕ) : K) =
      ((k + 1 : ℕ) : K) * (k.choose j : K) := by
    norm_cast
    rw [← hsub, ← Nat.choose_mul_succ_eq k j, mul_comm]
  rw [hsub, Polynomial.derivative_C_mul_X_pow, Nat.add_sub_cancel, ← mul_assoc, ← Polynomial.C_mul]
  congr 2
  calc ((k + 1).choose j : K) * apostolBernoulliNumber j w * ((k - j + 1 : ℕ) : K)
      = (((k + 1).choose j : ℕ) : K) * ((k - j + 1 : ℕ) : K) * apostolBernoulliNumber j w := by
        ring
    _ = ((k + 1 : ℕ) : K) * ((k.choose j : K) * apostolBernoulliNumber j w) := by
        rw [hch, mul_assoc]

end ApostolBernoulliPolynomials

/-! ### Mirimanoff polynomials and the Apostol–Wang–Wang power-sum formula -/

section MirimanoffSemiring

open Finset

/-- The Mirimanoff polynomial $\Phi_{N, m}(X) := \sum_{k=0}^N k^m X^k \in R[X]$ of truncation
index $N \in \mathbb{N}$ and exponent $m \in \mathbb{N}$ over a semiring $R$ (Mirimanoff, 1905;
Wang and Wang, 2010). -/
noncomputable def Polynomial.mirimanoff (R : Type*) [Semiring R] (N m : ℕ) : Polynomial R :=
  ∑ k ∈ range (N + 1), Polynomial.C ((k : R) ^ m) * Polynomial.X ^ k

/-- Definitional monomial-sum expansion of `Polynomial.mirimanoff`. -/
theorem Polynomial.mirimanoff_def (R : Type*) [Semiring R] (N m : ℕ) :
    Polynomial.mirimanoff R N m =
      ∑ k ∈ range (N + 1), Polynomial.C ((k : R) ^ m) * Polynomial.X ^ k :=
  rfl

variable {R : Type*} [Semiring R]

/-- Evaluating `Polynomial.mirimanoff R N m` at $w \in R$ yields $\sum_{k=0}^N k^m w^k$. -/
@[simp, grind =]
theorem Polynomial.eval_mirimanoff (N m : ℕ) (w : R) :
    (Polynomial.mirimanoff R N m).eval w = ∑ k ∈ range (N + 1), (k : R) ^ m * w ^ k := by
  rw [Polynomial.mirimanoff_def, Polynomial.eval_finsetSum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_C_mul, Polynomial.eval_X_pow]

/-- For $b \ge 1$, evaluating `Polynomial.mirimanoff R (b - 1) m` at $w \in R$ gives the range sum
$\sum_{k=0}^{b-1} k^m w^k$. -/
theorem Polynomial.eval_mirimanoff_pred {b : ℕ} (hb : 0 < b) (m : ℕ) (w : R) :
    (Polynomial.mirimanoff R (b - 1) m).eval w = ∑ k ∈ range b, (k : R) ^ m * w ^ k := by
  rw [Polynomial.eval_mirimanoff, Nat.sub_add_cancel hb]

/-- For $b \ge 1$ and $m \ge 1$, the $k = 0$ term vanishes and
`(Polynomial.mirimanoff R (b - 1) m).eval w` equals $\sum_{k=1}^{b-1} k^m w^k$. -/
theorem Polynomial.eval_mirimanoff_pred_of_pos {b m : ℕ} (hb : 0 < b) (hm : 0 < m) (w : R) :
    (Polynomial.mirimanoff R (b - 1) m).eval w = ∑ k ∈ Ico 1 b, (k : R) ^ m * w ^ k := by
  rw [Polynomial.eval_mirimanoff_pred hb, range_eq_Ico, sum_eq_sum_Ico_succ_bot hb,
    Nat.cast_zero, zero_pow hm.ne', zero_mul, zero_add]

/-- Concrete rational benchmark: $\Phi_{2, 2}(2) = 0^2 \cdot 1 + 1^2 \cdot 2 + 2^2 \cdot 4 = 18$
in $\mathbb{Q}$. -/
theorem Polynomial.eval_mirimanoff_rat_two_two_two :
    (Polynomial.mirimanoff ℚ 2 2).eval 2 = 18 := by
  rw [Polynomial.eval_mirimanoff]
  norm_num [sum_range_succ]

end MirimanoffSemiring

section ApostolWangWang

open Finset

variable {K : Type*} [Field K] [CharZero K]

/-- **Apostol–Wang–Wang geometric power-sum formula** (Apostol, 1951; Wang and Wang, 2010): for
all $b, m \in \mathbb{N}$ and all $w \in K$,
$\sum_{k=0}^{b-1} k^m w^k =
\frac{w^b\,\mathcal{B}_{m+1}(b; w) - \mathcal{B}_{m+1}(0; w)}{m + 1}$. -/
theorem sum_range_pow_mul_pow_eq_apostolBernoulli (b m : ℕ) (w : K) :
    ∑ k ∈ range b, (k : K) ^ m * w ^ k =
      (w ^ b * (Polynomial.apostolBernoulli (m + 1) w).eval (b : K) -
        (Polynomial.apostolBernoulli (m + 1) w).eval 0) / ((m + 1 : ℕ) : K) := by
  have hm1 : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  induction b with
  | zero => simp
  | succ b ih =>
    have hdiff := Polynomial.mul_eval_apostolBernoulli_add_one_sub m (b : K) w
    rw [sum_range_succ, ih, Nat.cast_add_one b, pow_succ']
    apply eq_div_of_mul_eq hm1
    have hstep : w * w ^ b * (Polynomial.apostolBernoulli (m + 1) w).eval ((b : K) + 1) -
        w ^ b * (Polynomial.apostolBernoulli (m + 1) w).eval (b : K) =
          w ^ b * (((m + 1 : ℕ) : K) * (b : K) ^ m) := by
      linear_combination w ^ b * hdiff
    calc ((((w ^ b * (Polynomial.apostolBernoulli (m + 1) w).eval (b : K) -
            (Polynomial.apostolBernoulli (m + 1) w).eval 0) / ((m + 1 : ℕ) : K)) +
            (b : K) ^ m * w ^ b) * ((m + 1 : ℕ) : K))
        = (w ^ b * (Polynomial.apostolBernoulli (m + 1) w).eval (b : K) -
            (Polynomial.apostolBernoulli (m + 1) w).eval 0) +
            w ^ b * (((m + 1 : ℕ) : K) * (b : K) ^ m) := by
          field_simp [hm1]
      _ = w * w ^ b * (Polynomial.apostolBernoulli (m + 1) w).eval ((b : K) + 1) -
            (Polynomial.apostolBernoulli (m + 1) w).eval 0 := by
          linear_combination -hstep

/-- Mirimanoff polynomial form of the Apostol–Wang–Wang formula for $b \ge 1$:
$\Phi_{b-1, m}(w) = \frac{w^b\,\mathcal{B}_{m+1}(b; w) - \mathcal{B}_{m+1}(0; w)}{m + 1}$. -/
theorem Polynomial.eval_mirimanoff_pred_eq_apostolBernoulli {b : ℕ} (hb : 0 < b) (m : ℕ)
    (w : K) :
    (Polynomial.mirimanoff K (b - 1) m).eval w =
      (w ^ b * (Polynomial.apostolBernoulli (m + 1) w).eval (b : K) -
        (Polynomial.apostolBernoulli (m + 1) w).eval 0) / ((m + 1 : ℕ) : K) := by
  rw [Polynomial.eval_mirimanoff_pred hb, sum_range_pow_mul_pow_eq_apostolBernoulli]

/-- Specialization of the Mirimanoff–Apostol–Bernoulli formula at $b$-th roots of unity
($w^b = 1$, $b \ge 1$):
$\Phi_{b-1, m}(w) = \frac{\mathcal{B}_{m+1}(b; w) - \mathcal{B}_{m+1}(0; w)}{m + 1}$. -/
theorem Polynomial.eval_mirimanoff_pred_of_pow_eq_one {b : ℕ} (hb : 0 < b) (m : ℕ) {w : K}
    (hw : w ^ b = 1) :
    (Polynomial.mirimanoff K (b - 1) m).eval w =
      ((Polynomial.apostolBernoulli (m + 1) w).eval (b : K) -
        (Polynomial.apostolBernoulli (m + 1) w).eval 0) / ((m + 1 : ℕ) : K) := by
  rw [Polynomial.eval_mirimanoff_pred_eq_apostolBernoulli hb, hw, one_mul]

end ApostolWangWang
