module

public import PaperLib.NumericalAnalysis.Approximation.PadeExp
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Exponential

import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Imaginary-Axis Stability and Unitary Matrix Evaluation of Diagonal Exponential Padé Approximants

Differential-algebraic, spectral, and analytic error theory of the diagonal $[m/m]$ exponential
Padé approximants $p_{m,m}(z) / q_{m,m}(z)$: Bessel-type second-order polynomial differential
equations, the Clausen third-order differential identity and alternating coefficient positivity of
$M_m(z) = p_{m,m}(z)\,q_{m,m}(z)$, unconditional imaginary-axis nonvanishing and unit modulus,
unitary matrix evaluation and spectral $\ell^2$ operator-norm error reduction for skew-Hermitian
matrices $-iA$, and certified Taylor error series via approximate-inverse polynomial bounds.

## Main declarations

* `Polynomial.padeExpNum_diag_ode`, `Polynomial.padeExpDenom_diag_ode`: exact second-order
  polynomial differential equations for $p_{m,m}$ and $q_{m,m}$ in $\mathbb{Q}[X]$.
* `Polynomial.padeExpModulusPoly`, `Polynomial.padeExpModulusPoly_comp_neg_X`,
  `Polynomial.clausen_derivative_padeExpModulusPoly`,
  `Polynomial.coeff_two_mul_padeExpModulusPoly_recurrence`,
  `Polynomial.neg_one_pow_mul_coeff_two_mul_padeExpModulusPoly_pos`: even modulus polynomial
  $M_m = p_{m,m}\,q_{m,m}$, Clausen differential identity, one-step recurrence, and positivity.
* `Polynomial.norm_sq_aeval_I_mul_padeExpNum`, `Polynomial.one_le_norm_sq_aeval_I_mul_padeExpNum`,
  `Polynomial.aeval_I_mul_padeExpNum_ne_zero`, `Polynomial.aeval_I_mul_padeExpDenom_ne_zero`,
  `Polynomial.norm_div_padeExpNum_padeExpDenom_I_mul`: imaginary-axis modulus expansion, lower
  bound $\ge 1$, global nonvanishing, and unit modulus $|p_{m,m}(iy)/q_{m,m}(iy)| = 1$.
* `Matrix.diagPadeExp`, `Matrix.diagPadeExp_diagonal`, `Matrix.diagPadeExp_units_conj`,
  `Matrix.IsHermitian.isUnit_aeval_padeExpDenom_neg_I_smul`,
  `Matrix.IsHermitian.isUnit_aeval_padeExpNum_I_smul`,
  `Matrix.IsHermitian.diagPadeExp_neg_I_smul_eq`,
  `Matrix.IsHermitian.diagPadeExp_neg_I_smul_mem_unitaryGroup`,
  `Matrix.IsHermitian.l2_opNorm_diagPadeExp_neg_I_smul`,
  `Matrix.IsHermitian.l2_opNorm_diagPadeExp_sub_exp_eq_sup'`: matrix diagonal Padé evaluation,
  unitarity of $R_{m,m}(-iA)$ for Hermitian $A$, spectral $\ell^2$ norm $1$, spectral error
  formula, and `Fin 2` non-diagonal sharpness witness.
* `Polynomial.padeExpErrorCoeff`, `Polynomial.padeExpErrorCoeff_of_le`,
  `Polynomial.aeval_padeExpDenom_ne_zero_of_summable_padeExpRecipCoeff`,
  `Polynomial.hasSum_padeExpRecipCoeff_inv_aeval`,
  `Polynomial.hasSum_padeExpErrorCoeff_div_sub_exp`,
  `Polynomial.abs_padeExpRecipCoeff_mul_pow_le_of_approx_inv`,
  `Polynomial.summable_padeExpRecipCoeff_of_approx_inv`,
  `Polynomial.norm_div_padeExp_sub_exp_le_of_approx_inv`: formal and analytic Padé error series,
  approximate-inverse geometric bound on $c_n(m, m)$, and truncated disk error bounds.
-/

public section
open PaperLib.NumericalAnalysis.Approximation
namespace Polynomial
open scoped Nat

/-! ### 1. Second-order Bessel differential equations and the Clausen product identity -/
private lemma coeff_X_mul_derivative (R : ℚ[X]) (j : ℕ) :
    (X * R.derivative).coeff j = (j : ℚ) * R.coeff j := by
  cases j with | zero => simp | succ r => rw [coeff_X_mul, coeff_derivative]; push_cast; ring

private lemma coeff_X_mul_derivative_derivative (R : ℚ[X]) (j : ℕ) :
    (X * R.derivative.derivative).coeff j = (j : ℚ) * (j + 1 : ℚ) * R.coeff (j + 1) := by
  cases j with
  | zero => simp
  | succ r => rw [coeff_X_mul, coeff_derivative, coeff_derivative]; push_cast; ring

/-- Exact second-order polynomial ODE $X P''(X) - (2m + X) P'(X) + m P(X) = 0$ for
$P = p_{m,m} \in \mathbb{Q}[X]$. -/
theorem padeExpNum_diag_ode (m : ℕ) :
    X * (padeExpNum m m).derivative.derivative -
      (C (2 * m : ℚ) + X) * (padeExpNum m m).derivative + C (m : ℚ) * padeExpNum m m = 0 := by
  ext j
  rw [coeff_zero, coeff_add, coeff_sub, add_mul, coeff_add, coeff_X_mul_derivative_derivative,
    coeff_C_mul, coeff_X_mul_derivative, coeff_C_mul, coeff_derivative, coeff_padeExpNum,
    coeff_padeExpNum]
  rcases lt_trichotomy j m with hlt | rfl | hgt
  · have hratio := padeExpOmega_ratio (k := m) hlt
    have hpos : padeExpOmega m m (j + 1) ≠ 0 := (padeExpOmega_pos hlt).ne'
    have hmj : ((m - j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : ((m - j + m : ℕ) : ℚ) = 2 * (m : ℚ) - (j : ℚ) := by
      rw [show m - j + m = 2 * m - j by omega, Nat.cast_sub (by omega), Nat.cast_mul,
        Nat.cast_ofNat]
    rw [div_eq_iff hpos, div_mul_eq_mul_div, eq_div_iff hmj, Nat.cast_sub hlt.le, h2,
      Nat.cast_add, Nat.cast_one] at hratio
    linear_combination hratio
  · rw [padeExpOmega_of_gt (Nat.lt_succ_self j)]; ring
  · rw [padeExpOmega_of_gt hgt, padeExpOmega_of_gt (Nat.lt_succ_of_lt hgt)]; ring

/-- Companion second-order polynomial ODE $-X Q''(X) + (2m - X) Q'(X) + m Q(X) = 0$ for
$Q = q_{m,m} = p_{m,m}(-X) \in \mathbb{Q}[X]$. -/
theorem padeExpDenom_diag_ode (m : ℕ) :
    -X * (padeExpDenom m m).derivative.derivative +
      (C (2 * m : ℚ) - X) * (padeExpDenom m m).derivative + C (m : ℚ) * padeExpDenom m m = 0 := by
  let P := padeExpNum m m; let Q := padeExpDenom m m
  have hQP : Q = P.comp (-X) := (padeExpNum_comp_neg_X m m).symm
  have hd1 : Q.derivative = -P.derivative.comp (-X) := by
    rw [hQP, derivative_comp, derivative_neg, derivative_X]; ring
  have hd2 : Q.derivative.derivative = P.derivative.derivative.comp (-X) := by
    rw [hd1, derivative_neg, derivative_comp, derivative_neg, derivative_X]; ring
  have hcomp := congrArg (fun R : ℚ[X] ↦ R.comp (-X)) (padeExpNum_diag_ode m)
  simp only [zero_comp, add_comp, sub_comp, mul_comp, C_comp, X_comp] at hcomp
  change -X * Q.derivative.derivative + (C (2 * m : ℚ) - X) * Q.derivative + C (m : ℚ) * Q = 0
  rw [hd2, hd1, hQP]; linear_combination hcomp

/-- Diagonal exponential Padé modulus polynomial
$M_m(X) = p_{m,m}(X)\,q_{m,m}(X) \in \mathbb{Q}[X]$. -/
noncomputable def padeExpModulusPoly (m : ℕ) : ℚ[X] := padeExpNum m m * padeExpDenom m m

theorem padeExpModulusPoly_def (m : ℕ) :
    padeExpModulusPoly m = padeExpNum m m * padeExpDenom m m := by rfl

@[simp, grind =] theorem padeExpModulusPoly_zero : padeExpModulusPoly 0 = 1 := by
  have hp0 : padeExpNum 0 0 = 1 := by
    rw [padeExpNum_def, Finset.range_one, Finset.sum_singleton, padeExpOmega_zero, map_one,
      pow_zero, mul_one]
  rw [padeExpModulusPoly, hp0, padeExpDenom_zero_right, mul_one]

@[simp, grind =] theorem eval_zero_padeExpModulusPoly (m : ℕ) :
    (padeExpModulusPoly m).eval 0 = 1 := by
  rw [padeExpModulusPoly, eval_mul, eval_zero_padeExpNum, eval_zero_padeExpDenom, mul_one]

@[simp, grind =] theorem coeff_zero_padeExpModulusPoly (m : ℕ) :
    (padeExpModulusPoly m).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, eval_zero_padeExpModulusPoly]

/-- The modulus polynomial $M_m = p_{m,m}\,q_{m,m}$ is never zero. -/
theorem padeExpModulusPoly_ne_zero (m : ℕ) : padeExpModulusPoly m ≠ 0 :=
  mul_ne_zero (padeExpNum_ne_zero m m) (padeExpDenom_ne_zero m m)

@[simp] theorem degree_padeExpModulusPoly (m : ℕ) :
    (padeExpModulusPoly m).degree = (2 * m : ℕ) := by
  rw [padeExpModulusPoly, degree_mul, degree_padeExpNum, degree_padeExpDenom, two_mul, Nat.cast_add]

@[simp, grind =] theorem natDegree_padeExpModulusPoly (m : ℕ) :
    (padeExpModulusPoly m).natDegree = 2 * m :=
  natDegree_eq_of_degree_eq_some (degree_padeExpModulusPoly m)

/-- Reflection symmetry $M_m(-X) = M_m(X)$ of the diagonal Padé modulus polynomial. -/
theorem padeExpModulusPoly_comp_neg_X (m : ℕ) :
    (padeExpModulusPoly m).comp (-X) = padeExpModulusPoly m := by
  rw [padeExpModulusPoly, mul_comp, padeExpNum_comp_neg_X, padeExpDenom_comp_neg_X, mul_comm]

private lemma neg_X_pow_eq (j : ℕ) : (-X : ℚ[X]) ^ j = C ((-1 : ℚ) ^ j) * X ^ j := by
  induction j with
  | zero => simp
  | succ i ih => rw [pow_succ, pow_succ, ih, map_mul, map_neg, map_one]; ring

private lemma coeff_comp_neg_X (R : ℚ[X]) (j : ℕ) :
    (R.comp (-X)).coeff j = (-1 : ℚ) ^ j * R.coeff j := by
  conv_lhs => rw [R.as_sum_range_C_mul_X_pow, sum_comp]
  rw [finsetSum_coeff]
  have hterm : ∀ i, ((C (R.coeff i) * X ^ i).comp (-X)).coeff j =
      if j = i then (-1 : ℚ) ^ i * R.coeff i else 0 := fun i ↦ by
    rw [mul_comp, C_comp, pow_comp, X_comp, neg_X_pow_eq, ← mul_assoc, ← C_mul,
      coeff_C_mul_X_pow, mul_comm (R.coeff i)]
  simp_rw [hterm]; rw [Finset.sum_ite_eq]; split_ifs with hj
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by simp only [Finset.mem_range] at hj; omega), mul_zero]

/-- All odd-degree coefficients of `Polynomial.padeExpModulusPoly` vanish. -/
theorem coeff_odd_padeExpModulusPoly {m j : ℕ} (hj : Odd j) :
    (padeExpModulusPoly m).coeff j = 0 := by
  have heq := congrArg (fun R : ℚ[X] ↦ R.coeff j) (padeExpModulusPoly_comp_neg_X m)
  rw [coeff_comp_neg_X, hj.neg_one_pow] at heq; linarith

@[simp, grind =] theorem coeff_two_mul_add_one_padeExpModulusPoly (m k : ℕ) :
    (padeExpModulusPoly m).coeff (2 * k + 1) = 0 :=
  coeff_odd_padeExpModulusPoly ⟨k, rfl⟩

/-- Exact third-order Clausen differential identity for $M_m = p_{m,m}\,q_{m,m}$ in $\mathbb{Q}[X]$:
with $\theta(R) = X R'$,
$\frac{d}{dX}\bigl(\theta(\theta(M_m) - (4m+2) M_m) - (2m+1)(\theta(M_m) - (4m+2) M_m)\bigr)
  = X(\theta(M_m) - 2m M_m)$. -/
theorem clausen_derivative_padeExpModulusPoly (m : ℕ) :
    let θP : ℚ[X] → ℚ[X] := fun R ↦ X * R.derivative
    (θP (θP (padeExpModulusPoly m) - C (4 * m + 2 : ℚ) * padeExpModulusPoly m) -
      C (2 * m + 1 : ℚ) *
        (θP (padeExpModulusPoly m) - C (4 * m + 2 : ℚ) * padeExpModulusPoly m)).derivative =
    X * (θP (padeExpModulusPoly m) - C (2 * m : ℚ) * padeExpModulusPoly m) := by
  dsimp only
  let P := padeExpNum m m; let Q := padeExpDenom m m; let M := padeExpModulusPoly m
  have hM1 : M.derivative = P.derivative * Q + P * Q.derivative := by
    rw [show M = P * Q from rfl, derivative_mul]
  have hM2 : M.derivative.derivative = P.derivative.derivative * Q +
      2 * P.derivative * Q.derivative + P * Q.derivative.derivative := by
    rw [hM1, derivative_add, derivative_mul, derivative_mul]; ring
  have hM3 : M.derivative.derivative.derivative =
      P.derivative.derivative.derivative * Q + 3 * P.derivative.derivative * Q.derivative +
      3 * P.derivative * Q.derivative.derivative + P * Q.derivative.derivative.derivative := by
    rw [hM2, derivative_add, derivative_add, derivative_mul, derivative_mul, derivative_mul,
      derivative_mul, show (2 : ℚ[X]).derivative = 0 by simp]; ring
  have hlhs : (X * (X * M.derivative - C (4 * m + 2 : ℚ) * M).derivative -
      C (2 * m + 1 : ℚ) * (X * M.derivative - C (4 * m + 2 : ℚ) * M)).derivative =
      X ^ 2 * M.derivative.derivative.derivative - C (6 * m : ℚ) * X * M.derivative.derivative +
      C (8 * (m : ℚ) ^ 2 + 2 * m) * M.derivative := by
    simp only [derivative_sub, derivative_mul, derivative_add, derivative_X, derivative_C,
      one_mul, zero_mul, zero_add]
    simp only [map_add, map_mul, map_pow, Polynomial.C_ofNat, map_one]; ring
  change (X * (X * M.derivative - C (4 * m + 2 : ℚ) * M).derivative -
      C (2 * m + 1 : ℚ) * (X * M.derivative - C (4 * m + 2 : ℚ) * M)).derivative =
    X * (X * M.derivative - C (2 * m : ℚ) * M)
  rw [hlhs, hM3, hM2, hM1, show M = P * Q from rfl]
  have hp2 := padeExpNum_diag_ode m; have hq2 := padeExpDenom_diag_ode m
  change X * P.derivative.derivative - (C (2 * m : ℚ) + X) * P.derivative + C (m : ℚ) * P = 0 at hp2
  change -X * Q.derivative.derivative + (C (2 * m : ℚ) - X) * Q.derivative +
    C (m : ℚ) * Q = 0 at hq2
  have dp := congrArg Polynomial.derivative hp2; have dq := congrArg Polynomial.derivative hq2
  simp only [derivative_zero, derivative_add, derivative_sub, derivative_mul, derivative_neg,
    derivative_X, derivative_C, one_mul, zero_add, zero_sub, zero_mul] at dp dq
  simp only [map_add, map_mul, map_pow, Polynomial.C_ofNat] at hp2 hq2 dp dq ⊢
  linear_combination X * Q * dp - X * P * dq +
    ((2 * C (m : ℚ) - 1 + X) * Q + 3 * X * Q.derivative - 6 * C (m : ℚ) * Q) * hp2 -
    ((2 * C (m : ℚ) - 1 - X) * P + 3 * X * P.derivative - 6 * C (m : ℚ) * P) * hq2

/-- One-step rational recurrence for the alternating even-degree coefficients of $M_m$: for
$1 \le k \le m$, $4 k (2m - 2k + 1)(2m - k + 1)((-1)^k [X^{2k}] M_m)
  = 2(m - k + 1)((-1)^{k-1} [X^{2(k-1)}] M_m)$. -/
theorem coeff_two_mul_padeExpModulusPoly_recurrence {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    4 * (k : ℚ) * (2 * m - 2 * k + 1 : ℕ) * (2 * m - k + 1 : ℕ) *
      ((-1 : ℚ) ^ k * (padeExpModulusPoly m).coeff (2 * k)) =
    2 * (m - k + 1 : ℕ) * ((-1 : ℚ) ^ (k - 1) * (padeExpModulusPoly m).coeff (2 * (k - 1))) := by
  have hcl := congrArg (·.coeff (2 * k - 1)) (clausen_derivative_padeExpModulusPoly m)
  dsimp only at hcl; have h2k : 2 * k - 1 + 1 = 2 * k := by omega
  rw [coeff_derivative, h2k] at hcl
  simp only [coeff_sub, coeff_X_mul_derivative, coeff_C_mul] at hcl
  conv_rhs at hcl =>
    rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega, coeff_X_mul, coeff_sub,
      coeff_X_mul_derivative, coeff_C_mul]
  have hc1 : ((2 * m - 2 * k + 1 : ℕ) : ℚ) = 2 * (m : ℚ) - 2 * (k : ℚ) + 1 := by
    rw [show 2 * m - 2 * k + 1 = (2 * m + 1) - 2 * k by omega, Nat.cast_sub (by omega)]
    push_cast; ring
  have hc2 : ((2 * m - k + 1 : ℕ) : ℚ) = 2 * (m : ℚ) - (k : ℚ) + 1 := by
    rw [show 2 * m - k + 1 = (2 * m + 1) - k by omega, Nat.cast_sub (by omega)]; push_cast; ring
  have hc3 : ((m - k + 1 : ℕ) : ℚ) = (m : ℚ) - (k : ℚ) + 1 := by
    rw [show m - k + 1 = (m + 1) - k by omega, Nat.cast_sub (by omega)]; push_cast; ring
  have hpow : (-1 : ℚ) ^ k = -((-1 : ℚ) ^ (k - 1)) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    ring
  have h2k_cast : ((2 * k - 1 : ℕ) : ℚ) + 1 = 2 * (k : ℚ) := by
    simpa [Nat.cast_add, Nat.cast_mul] using congrArg (Nat.cast (R := ℚ)) h2k
  rw [hc1, hc2, hc3, hpow]
  rw [Nat.cast_mul 2 (k - 1), Nat.cast_ofNat, Nat.cast_sub hk1, Nat.cast_one, h2k_cast,
    Nat.cast_mul, Nat.cast_ofNat] at hcl
  linear_combination -((-1 : ℚ) ^ (k - 1)) * hcl

/-- Strict positivity $(-1)^k [X^{2k}] M_m(X) > 0$ for every $0 \le k \le m$. -/
theorem neg_one_pow_mul_coeff_two_mul_padeExpModulusPoly_pos {m k : ℕ} (hk : k ≤ m) :
    0 < (-1 : ℚ) ^ k * (padeExpModulusPoly m).coeff (2 * k) := by
  induction k with
  | zero => simp
  | succ r ih =>
    have hrec := coeff_two_mul_padeExpModulusPoly_recurrence (Nat.succ_le_succ (Nat.zero_le r)) hk
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hrec
    have hprev := ih (Nat.le_of_succ_le hk)
    have hm_pos : (0 : ℚ) < ((m - (r + 1) + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
    have hrhs : 0 < 2 * ((m - (r + 1) + 1 : ℕ) : ℚ) *
        ((-1 : ℚ) ^ r * (padeExpModulusPoly m).coeff (2 * r)) := by positivity
    rw [← hrec] at hrhs
    have h1 : (0 : ℚ) < ((r + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
    have h2 : (0 : ℚ) < ((2 * m - 2 * (r + 1) + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
    have h3 : (0 : ℚ) < ((2 * m - (r + 1) + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
    exact pos_of_mul_pos_right hrhs (by positivity)

/-- Vanishing of $[X^{2k}] M_m(X)$ beyond $k = m$. -/
theorem coeff_two_mul_padeExpModulusPoly_of_gt {m k : ℕ} (hk : m < k) :
    (padeExpModulusPoly m).coeff (2 * k) = 0 :=
  coeff_eq_zero_of_natDegree_lt (by rw [natDegree_padeExpModulusPoly]; omega)

/-- Nonnegativity $(-1)^k [X^{2k}] M_m(X) \ge 0$ for all $m, k \in \mathbb{N}$. -/
theorem neg_one_pow_mul_coeff_two_mul_padeExpModulusPoly_nonneg (m k : ℕ) :
    0 ≤ (-1 : ℚ) ^ k * (padeExpModulusPoly m).coeff (2 * k) :=
  if hk : k ≤ m then (neg_one_pow_mul_coeff_two_mul_padeExpModulusPoly_pos hk).le
  else by rw [coeff_two_mul_padeExpModulusPoly_of_gt (lt_of_not_ge hk), mul_zero]

/-! ### 2. Imaginary-axis modulus expansion, nonvanishing, and unit modulus -/

private lemma star_aeval_rat_complex (R : ℚ[X]) (z : ℂ) :
    star (aeval z R) = aeval (star z) R := by
  induction R using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a => simp [aeval_monomial]

/-- Complex conjugation identity $q_{m,m}(iy) = \overline{p_{m,m}(iy)}$ for $m \in \mathbb{N}$,
$y \in \mathbb{R}$. -/
theorem aeval_I_mul_padeExpDenom_eq_star (m : ℕ) (y : ℝ) :
    aeval (Complex.I * (y : ℂ)) (padeExpDenom m m) =
      star (aeval (Complex.I * (y : ℂ)) (padeExpNum m m)) := by
  rw [star_aeval_rat_complex, ← padeExpNum_comp_neg_X, aeval_comp, aeval_neg, aeval_X]
  simp [Complex.conj_I, Complex.conj_ofReal]

/-- Equal modulus $|q_{m,m}(iy)| = |p_{m,m}(iy)|$ along the imaginary axis. -/
theorem norm_aeval_I_mul_padeExpDenom (m : ℕ) (y : ℝ) :
    ‖aeval (Complex.I * (y : ℂ)) (padeExpDenom m m)‖ =
      ‖aeval (Complex.I * (y : ℂ)) (padeExpNum m m)‖ := by
  rw [aeval_I_mul_padeExpDenom_eq_star, norm_star]

/-- Exact positive-coefficient expansion
$|p_{m,m}(iy)|^2 = \sum_{k=0}^m ((-1)^k [X^{2k}] M_m)\, y^{2k}$ for $m \in \mathbb{N}$,
$y \in \mathbb{R}$. -/
theorem norm_sq_aeval_I_mul_padeExpNum (m : ℕ) (y : ℝ) :
    ‖aeval (Complex.I * (y : ℂ)) (padeExpNum m m)‖ ^ 2 =
      ∑ k ∈ Finset.range (m + 1),
        ((-1 : ℝ) ^ k * ((padeExpModulusPoly m).coeff (2 * k) : ℝ)) * y ^ (2 * k) := by
  apply Complex.ofReal_injective
  have hmul : ((‖aeval (Complex.I * (y : ℂ)) (padeExpNum m m)‖ ^ 2 : ℝ) : ℂ) =
      aeval (Complex.I * (y : ℂ)) (padeExpModulusPoly m) := by
    rw [padeExpModulusPoly, map_mul, aeval_I_mul_padeExpDenom_eq_star, RCLike.star_def,
      Complex.mul_conj']
    norm_cast
  rw [hmul, aeval_eq_sum_range' (lt_of_le_of_lt (natDegree_padeExpModulusPoly m).le
    (Nat.lt_succ_self (2 * m)))]
  have hsplit : ∀ r : ℕ, (∑ j ∈ Finset.range (2 * r + 1),
      ((padeExpModulusPoly m).coeff j : ℂ) * (Complex.I * (y : ℂ)) ^ j) =
      ∑ k ∈ Finset.range (r + 1),
        ((padeExpModulusPoly m).coeff (2 * k) : ℂ) * (Complex.I * (y : ℂ)) ^ (2 * k) := fun r ↦ by
    induction r with
    | zero => simp
    | succ s ih =>
      rw [show 2 * (s + 1) + 1 = (2 * s + 1) + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, coeff_two_mul_add_one_padeExpModulusPoly, Rat.cast_zero,
        zero_mul, add_zero, show (2 * s + 1) + 1 = 2 * (s + 1) by omega]
      exact (Finset.sum_range_succ _ (s + 1)).symm
  have hsmul : (∑ j ∈ Finset.range (2 * m + 1),
      (padeExpModulusPoly m).coeff j • (Complex.I * (y : ℂ)) ^ j) =
      ∑ j ∈ Finset.range (2 * m + 1),
        ((padeExpModulusPoly m).coeff j : ℂ) * (Complex.I * (y : ℂ)) ^ j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [Algebra.smul_def, eq_ratCast]
  rw [hsmul, hsplit m, Complex.ofReal_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_pow, pow_mul, Complex.I_sq]; push_cast; ring

/-- Unconditional lower bound $|p_{m,m}(iy)|^2 \ge 1$ for $m \in \mathbb{N}$, $y \in \mathbb{R}$. -/
theorem one_le_norm_sq_aeval_I_mul_padeExpNum (m : ℕ) (y : ℝ) :
    1 ≤ ‖aeval (Complex.I * (y : ℂ)) (padeExpNum m m)‖ ^ 2 := by
  rw [norm_sq_aeval_I_mul_padeExpNum, Finset.sum_range_succ']
  simp only [pow_zero, mul_zero, mul_one, coeff_zero_padeExpModulusPoly, Rat.cast_one]
  have hnonneg : 0 ≤ ∑ k ∈ Finset.range m,
      ((-1 : ℝ) ^ (k + 1) * ((padeExpModulusPoly m).coeff (2 * (k + 1)) : ℝ)) *
        y ^ (2 * (k + 1)) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg
      (by exact_mod_cast neg_one_pow_mul_coeff_two_mul_padeExpModulusPoly_nonneg m (k + 1))
      (by rw [pow_mul]; positivity)
  linarith

/-- Unconditional norm lower bound $|p_{m,m}(iy)| \ge 1$ along the imaginary axis. -/
theorem one_le_norm_aeval_I_mul_padeExpNum (m : ℕ) (y : ℝ) :
    1 ≤ ‖aeval (Complex.I * (y : ℂ)) (padeExpNum m m)‖ := by
  nlinarith [one_le_norm_sq_aeval_I_mul_padeExpNum m y,
    norm_nonneg (aeval (Complex.I * (y : ℂ)) (padeExpNum m m))]

/-- Global nonvanishing $p_{m,m}(iy) \neq 0$ for all $m \in \mathbb{N}$ and $y \in \mathbb{R}$. -/
theorem aeval_I_mul_padeExpNum_ne_zero (m : ℕ) (y : ℝ) :
    aeval (Complex.I * (y : ℂ)) (padeExpNum m m) ≠ 0 := fun h ↦ by
  have h1 := one_le_norm_aeval_I_mul_padeExpNum m y; rw [h, norm_zero] at h1; linarith

/-- Global nonvanishing $q_{m,m}(iy) \neq 0$ for all $m \in \mathbb{N}$ and $y \in \mathbb{R}$. -/
theorem aeval_I_mul_padeExpDenom_ne_zero (m : ℕ) (y : ℝ) :
    aeval (Complex.I * (y : ℂ)) (padeExpDenom m m) ≠ 0 := fun h ↦ by
  have hnorm := norm_aeval_I_mul_padeExpDenom m y
  rw [h, norm_zero, eq_comm, norm_eq_zero] at hnorm
  exact aeval_I_mul_padeExpNum_ne_zero m y hnorm

/-- Exact unit modulus $|p_{m,m}(iy) / q_{m,m}(iy)| = 1$ for $y \in \mathbb{R}$. -/
theorem norm_div_padeExpNum_padeExpDenom_I_mul (m : ℕ) (y : ℝ) :
    ‖aeval (Complex.I * (y : ℂ)) (padeExpNum m m) /
      aeval (Complex.I * (y : ℂ)) (padeExpDenom m m)‖ = 1 := by
  rw [norm_div, norm_aeval_I_mul_padeExpDenom,
    div_self (norm_ne_zero_iff.mpr (aeval_I_mul_padeExpNum_ne_zero m y))]
end Polynomial
namespace Matrix
open scoped Polynomial
/-! ### 3. Matrix diagonal Padé evaluation and unconditional unitarity -/
/-- The degree-$m$ matrix diagonal exponential Padé approximant
$R_{m,m}(X) = p_{m,m}(X)\,q_{m,m}(X)^{-1} \in \mathrm{Matrix}\,n\,n\,\mathbb{C}$. -/
noncomputable def diagPadeExp (m : ℕ) {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) : Matrix n n ℂ :=
  Polynomial.aeval X (padeExpNum m m) *
    (Polynomial.aeval X (padeExpDenom m m))⁻¹
section DiagPadeExp
variable {n : Type*} [Fintype n] [DecidableEq n]
theorem diagPadeExp_def (m : ℕ) (X : Matrix n n ℂ) :
    diagPadeExp m X = Polynomial.aeval X (padeExpNum m m) *
      (Polynomial.aeval X (padeExpDenom m m))⁻¹ := by rfl

@[simp, grind =] theorem diagPadeExp_zero_left (X : Matrix n n ℂ) : diagPadeExp 0 X = 1 := by
  have hp0 : padeExpNum 0 0 = 1 := by
    rw [padeExpNum_def, Finset.range_one, Finset.sum_singleton,
      padeExpOmega_zero, map_one, pow_zero, mul_one]
  rw [diagPadeExp, hp0, padeExpDenom_zero_right, map_one, inv_one, mul_one]

private lemma aeval_zero_rat_matrix (R : ℚ[X]) :
    Polynomial.aeval (0 : Matrix n n ℂ) R = algebraMap ℚ (Matrix n n ℂ) (R.eval 0) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, ← Polynomial.coeff_zero_eq_eval_zero]

@[simp, grind =] theorem diagPadeExp_zero (m : ℕ) : diagPadeExp m (0 : Matrix n n ℂ) = 1 := by
  rw [diagPadeExp, aeval_zero_rat_matrix, aeval_zero_rat_matrix, eval_zero_padeExpNum,
    eval_zero_padeExpDenom, map_one, inv_one, mul_one]

private lemma aeval_diagonal_rat_matrix (R : ℚ[X]) (d : n → ℂ) :
    Polynomial.aeval (diagonal d) R = diagonal (fun i ↦ Polynomial.aeval (d i) R) := by
  let φ : (n → ℂ) →ₐ[ℚ] Matrix n n ℂ :=
    { diagonalRingHom n ℂ with
      commutes' q := by
        ext i j; by_cases hij : i = j <;> simp [Algebra.algebraMap_eq_smul_one, hij] }
  have hpi : ∀ i, (Polynomial.aeval d R) i = Polynomial.aeval (d i) R := fun i ↦
    (Polynomial.aeval_algHom_apply (Pi.evalAlgHom ℚ (fun _ : n ↦ ℂ) i) d R).symm
  simpa [φ, funext hpi] using Polynomial.aeval_algHom_apply φ d R

/-- Evaluation of `Matrix.diagPadeExp` on a diagonal matrix with nonvanishing scalar Padé
denominators. -/
theorem diagPadeExp_diagonal (m : ℕ) (d : n → ℂ)
    (hd : ∀ i, Polynomial.aeval (d i) (padeExpDenom m m) ≠ 0) :
    diagPadeExp m (diagonal d) =
      diagonal (fun i ↦ Polynomial.aeval (d i) (padeExpNum m m) /
        Polynomial.aeval (d i) (padeExpDenom m m)) := by
  let q : n → ℂ := fun i ↦ Polynomial.aeval (d i) (padeExpDenom m m)
  let uD : (Matrix n n ℂ)ˣ := ⟨diagonal q, diagonal fun i ↦ (q i)⁻¹,
    by rw [diagonal_mul_diagonal, ← diagonal_one]
       exact congrArg diagonal (funext fun i ↦ mul_inv_cancel₀ (hd i)),
    by rw [diagonal_mul_diagonal, ← diagonal_one]
       exact congrArg diagonal (funext fun i ↦ inv_mul_cancel₀ (hd i))⟩
  have hinv : (diagonal q)⁻¹ = diagonal (fun i ↦ (q i)⁻¹) := (Matrix.coe_units_inv uD).symm
  rw [diagPadeExp, aeval_diagonal_rat_matrix, aeval_diagonal_rat_matrix, hinv,
    diagonal_mul_diagonal]
  exact congrArg diagonal (funext fun i ↦ (div_eq_mul_inv _ _).symm)

private lemma aeval_units_conj_rat_matrix (U : (Matrix n n ℂ)ˣ) (X : Matrix n n ℂ) (R : ℚ[X]) :
    Polynomial.aeval ((U : Matrix n n ℂ) * X * (↑(U⁻¹) : Matrix n n ℂ)) R =
      (U : Matrix n n ℂ) * Polynomial.aeval X R * (↑(U⁻¹) : Matrix n n ℂ) := by
  let ψ : Matrix n n ℂ →ₐ[ℚ] Matrix n n ℂ :=
    { toFun := fun M ↦ (U : Matrix n n ℂ) * M * (↑(U⁻¹) : Matrix n n ℂ)
      map_one' := by simp, map_mul' := fun _ _ ↦ by simp [mul_assoc]
      map_zero' := by simp, map_add' := fun _ _ ↦ by noncomm_ring
      commutes' := fun q ↦ by
        rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, Units.mul_inv] }
  exact Polynomial.aeval_algHom_apply ψ X R

private lemma inv_units_conj_matrix (U : (Matrix n n ℂ)ˣ) (B : Matrix n n ℂ) :
    ((U : Matrix n n ℂ) * B * (↑(U⁻¹) : Matrix n n ℂ))⁻¹ =
      (U : Matrix n n ℂ) * B⁻¹ * (↑(U⁻¹) : Matrix n n ℂ) := by
  by_cases hB : IsUnit B
  · obtain ⟨b, rfl⟩ := hB
    have hprod : (U : Matrix n n ℂ) * (b : Matrix n n ℂ) * (↑(U⁻¹) : Matrix n n ℂ) =
        ((U * b * U⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) := by simp [mul_assoc]
    rw [hprod, ← Matrix.coe_units_inv, ← Matrix.coe_units_inv]; simp [mul_assoc]
  · have hUB : ¬ IsUnit ((U : Matrix n n ℂ) * B * (↑(U⁻¹) : Matrix n n ℂ)) := fun ⟨v, hv⟩ ↦
      hB ⟨U⁻¹ * v * U, by
        simp only [Units.val_mul]
        calc (↑(U⁻¹) : Matrix n n ℂ) * ↑v * ↑U
            = (↑(U⁻¹) : Matrix n n ℂ) * ((U : Matrix n n ℂ) * B * (↑(U⁻¹) : Matrix n n ℂ)) * ↑U :=
              by rw [hv]
          _ = B := by simp [mul_assoc]⟩
    rw [nonsing_inv_apply_not_isUnit _ (mt (isUnit_iff_isUnit_det _).mpr hUB),
      nonsing_inv_apply_not_isUnit _ (mt (isUnit_iff_isUnit_det B).mpr hB), mul_zero, zero_mul]

/-- Similarity equivariance $R_{m,m}(U X U^{-1}) = U R_{m,m}(X) U^{-1}$ for any matrix unit $U$. -/
theorem diagPadeExp_units_conj (m : ℕ) (U : (Matrix n n ℂ)ˣ) (X : Matrix n n ℂ) :
    diagPadeExp m ((U : Matrix n n ℂ) * X * (↑(U⁻¹) : Matrix n n ℂ)) =
      (U : Matrix n n ℂ) * diagPadeExp m X * (↑(U⁻¹) : Matrix n n ℂ) := by
  rw [diagPadeExp, aeval_units_conj_rat_matrix, aeval_units_conj_rat_matrix, inv_units_conj_matrix,
    diagPadeExp]; simp [mul_assoc]
end DiagPadeExp

namespace IsHermitian
section SpectralUnitary
variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
private lemma spectral_smul_eq (hA : A.IsHermitian) (c : ℂ) :
    c • A = (Unitary.toUnits hA.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i ↦ c * (hA.eigenvalues i : ℂ)) *
      (↑(Unitary.toUnits hA.eigenvectorUnitary)⁻¹ : Matrix n n ℂ) := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, ← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul]; rfl

/-- Conjugate-transpose symmetry $p_{m,m}(-iA)^{\mathsf{H}} = p_{m,m}(iA)$ for Hermitian $A$. -/
theorem conjTranspose_aeval_neg_I_smul_padeExpNum (hA : A.IsHermitian) (m : ℕ) :
    (Polynomial.aeval ((-Complex.I) • A) (padeExpNum m m))ᴴ =
      Polynomial.aeval (Complex.I • A) (padeExpNum m m) := by
  have hpow : ∀ j : ℕ, (((-Complex.I) • A) ^ j)ᴴ = (Complex.I • A) ^ j := fun j ↦ by
    induction j with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, conjTranspose_mul, ih, conjTranspose_smul, hA.eq, star_neg, RCLike.star_def,
        Complex.conj_I, neg_neg, ← pow_succ']
  rw [padeExpNum_def, map_sum, map_sum, conjTranspose_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, map_pow, map_pow,
    Polynomial.aeval_X, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, conjTranspose_mul,
    conjTranspose_smul, conjTranspose_one, hpow j, star_trivial, mul_smul_comm, mul_one,
    smul_mul_assoc, one_mul]

/-- Reflection identity $q_{m,m}(-iA) = p_{m,m}(iA)$ for a Hermitian matrix $A$. -/
theorem aeval_neg_I_smul_padeExpDenom_eq (hA : A.IsHermitian) (m : ℕ) :
    Polynomial.aeval ((-Complex.I) • A) (padeExpDenom m m) =
      Polynomial.aeval (Complex.I • A) (padeExpNum m m) := by
  rw [spectral_smul_eq hA (-Complex.I), spectral_smul_eq hA Complex.I,
    aeval_units_conj_rat_matrix, aeval_units_conj_rat_matrix, aeval_diagonal_rat_matrix,
    aeval_diagonal_rat_matrix]
  congr 2; refine congrArg diagonal (funext fun i ↦ ?_)
  rw [← padeExpNum_comp_neg_X, Polynomial.aeval_comp, Polynomial.aeval_neg,
    Polynomial.aeval_X, neg_mul, neg_neg]

/-- Unconditional invertibility of $p_{m,m}(iA)$ for Hermitian $A$ and $m \in \mathbb{N}$. -/
theorem isUnit_aeval_padeExpNum_I_smul (hA : A.IsHermitian) (m : ℕ) :
    IsUnit (Polynomial.aeval (Complex.I • A) (padeExpNum m m)) := by
  rw [spectral_smul_eq hA Complex.I, aeval_units_conj_rat_matrix, aeval_diagonal_rat_matrix]
  have hd : IsUnit (diagonal fun i ↦
      Polynomial.aeval (Complex.I * (hA.eigenvalues i : ℂ)) (padeExpNum m m)) := by
    refine IsUnit.of_mul_eq_one (diagonal fun i ↦
      (Polynomial.aeval (Complex.I * (hA.eigenvalues i : ℂ)) (padeExpNum m m))⁻¹) ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i ↦
      mul_inv_cancel₀ (Polynomial.aeval_I_mul_padeExpNum_ne_zero m (hA.eigenvalues i)))
  exact ((Unitary.toUnits hA.eigenvectorUnitary).isUnit.mul hd).mul
    (Unitary.toUnits hA.eigenvectorUnitary)⁻¹.isUnit

/-- Unconditional invertibility of $q_{m,m}(-iA)$ for Hermitian $A$ and $m \in \mathbb{N}$. -/
theorem isUnit_aeval_padeExpDenom_neg_I_smul (hA : A.IsHermitian) (m : ℕ) :
    IsUnit (Polynomial.aeval ((-Complex.I) • A) (padeExpDenom m m)) := by
  rw [hA.aeval_neg_I_smul_padeExpDenom_eq m]; exact hA.isUnit_aeval_padeExpNum_I_smul m

/-- Symmetric factored form $R_{m,m}(-iA) = p_{m,m}(-iA)\,p_{m,m}(iA)^{-1}$ for Hermitian $A$. -/
theorem diagPadeExp_neg_I_smul_eq (hA : A.IsHermitian) (m : ℕ) :
    Matrix.diagPadeExp m ((-Complex.I) • A) =
      Polynomial.aeval ((-Complex.I) • A) (padeExpNum m m) *
        (Polynomial.aeval (Complex.I • A) (padeExpNum m m))⁻¹ := by
  rw [Matrix.diagPadeExp_def, hA.aeval_neg_I_smul_padeExpDenom_eq m]

private lemma diagPadeExp_neg_I_smul_spectral (hA : A.IsHermitian) (m : ℕ) :
    Matrix.diagPadeExp m ((-Complex.I) • A) =
      (hA.eigenvectorUnitary : Matrix n n ℂ) *
        diagonal (fun i ↦
          Polynomial.aeval (-Complex.I * (hA.eigenvalues i : ℂ)) (padeExpNum m m) /
            Polynomial.aeval (-Complex.I * (hA.eigenvalues i : ℂ)) (padeExpDenom m m)) *
        (star hA.eigenvectorUnitary : Matrix n n ℂ) := by
  have hd : ∀ i, Polynomial.aeval (-Complex.I * (hA.eigenvalues i : ℂ))
      (padeExpDenom m m) ≠ 0 := fun i ↦ by
    simpa [neg_mul] using Polynomial.aeval_I_mul_padeExpDenom_ne_zero m (-hA.eigenvalues i)
  rw [spectral_smul_eq hA (-Complex.I), Matrix.diagPadeExp_units_conj,
    Matrix.diagPadeExp_diagonal m _ hd]; rfl

/-- Unconditional unitarity: for every Hermitian matrix $A \in \mathrm{Matrix}\,n\,n\,\mathbb{C}$
and $m \in \mathbb{N}$, $R_{m,m}(-iA)$ belongs to `Matrix.unitaryGroup n ℂ`. -/
theorem diagPadeExp_neg_I_smul_mem_unitaryGroup (hA : A.IsHermitian) (m : ℕ) :
    Matrix.diagPadeExp m ((-Complex.I) • A) ∈ Matrix.unitaryGroup n ℂ := by
  rw [diagPadeExp_neg_I_smul_spectral hA m]
  let w : n → ℂ := fun i ↦
    Polynomial.aeval (-Complex.I * (hA.eigenvalues i : ℂ)) (padeExpNum m m) /
      Polynomial.aeval (-Complex.I * (hA.eigenvalues i : ℂ)) (padeExpDenom m m)
  have hw_norm : ∀ i, ‖w i‖ = 1 := fun i ↦ by
    simpa [w, neg_mul] using Polynomial.norm_div_padeExpNum_padeExpDenom_I_mul m (-hA.eigenvalues i)
  have hdiag : diagonal w ∈ Matrix.unitaryGroup n ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose,
      diagonal_mul_diagonal, ← diagonal_one]
    refine congrArg diagonal (funext fun i ↦ ?_)
    rw [Pi.star_apply, RCLike.star_def, Complex.mul_conj', hw_norm i]; norm_num
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hA.eigenvectorUnitary.prop hdiag)
    (star hA.eigenvectorUnitary).prop

open scoped Matrix.Norms.L2Operator in
/-- Euclidean $\ell^2$ operator norm identity $\|R_{m,m}(-iA)\|_2 = 1$ for Hermitian $A$ over a
nonempty finite index type $n$. -/
theorem l2_opNorm_diagPadeExp_neg_I_smul [Nonempty n] (hA : A.IsHermitian) (m : ℕ) :
    ‖Matrix.diagPadeExp m ((-Complex.I) • A)‖ = 1 :=
  CStarRing.norm_of_mem_unitary (hA.diagPadeExp_neg_I_smul_mem_unitaryGroup m)

open scoped Matrix.Norms.L2Operator in
/-- Exact spectral reduction of the Euclidean $\ell^2$ operator-norm error between $R_{m,m}(-iA)$
and $\exp(-iA)$ for Hermitian $A$. -/
theorem l2_opNorm_diagPadeExp_sub_exp_eq_sup' [Nonempty n] (hA : A.IsHermitian) (m : ℕ) :
    ‖Matrix.diagPadeExp m ((-Complex.I) • A) - NormedSpace.exp ((-Complex.I) • A)‖ =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦
        ‖Polynomial.aeval (-Complex.I * (hA.eigenvalues i : ℂ)) (padeExpNum m m) /
            Polynomial.aeval (-Complex.I * (hA.eigenvalues i : ℂ)) (padeExpDenom m m) -
          Complex.exp (-Complex.I * hA.eigenvalues i)‖ := by
  let U := hA.eigenvectorUnitary; let d : n → ℂ := fun i ↦ -Complex.I * (hA.eigenvalues i : ℂ)
  let err : n → ℂ := fun i ↦
    Polynomial.aeval (d i) (padeExpNum m m) /
      Polynomial.aeval (d i) (padeExpDenom m m) - Complex.exp (d i)
  have hexp : NormedSpace.exp ((-Complex.I) • A) =
      (U : Matrix n n ℂ) * diagonal (fun i ↦ Complex.exp (d i)) * (star U : Matrix n n ℂ) := by
    have hconj := Matrix.exp_units_conj (Unitary.toUnits U) (diagonal d)
    have hexp_fn : NormedSpace.exp d = fun i ↦ Complex.exp (d i) :=
      funext fun i ↦ by rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
    rw [spectral_smul_eq hA (-Complex.I)]
    exact hconj.trans (by rw [Matrix.exp_diagonal, hexp_fn]; rfl)
  have hdiff : Matrix.diagPadeExp m ((-Complex.I) • A) - NormedSpace.exp ((-Complex.I) • A) =
      (U : Matrix n n ℂ) * diagonal err * ((star U : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) := by
    rw [diagPadeExp_neg_I_smul_spectral hA m, hexp]
    change (U : Matrix n n ℂ) *
        diagonal (fun i ↦ Polynomial.aeval (d i) (padeExpNum m m) /
          Polynomial.aeval (d i) (padeExpDenom m m)) * (star U : Matrix n n ℂ) -
      (U : Matrix n n ℂ) * diagonal (fun i ↦ Complex.exp (d i)) * (star U : Matrix n n ℂ) = _
    rw [← sub_mul, ← mul_sub, ← diagonal_sub]; rfl
  rw [hdiff, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  refine le_antisymm ?_ (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ norm_le_pi_norm err i)
  obtain ⟨i₀⟩ := ‹Nonempty n›
  exact (pi_norm_le_iff_of_nonneg (le_trans (norm_nonneg (err i₀))
    (Finset.le_sup' (fun i ↦ ‖err i‖) (Finset.mem_univ i₀)))).mpr
    fun i ↦ Finset.le_sup' (fun j ↦ ‖err j‖) (Finset.mem_univ i)
end SpectralUnitary
end IsHermitian

section NonDiagonalSharpness
/-- Evaluation of the $[1/0]$ Padé approximant $p_{1,0}(X)\,q_{1,0}(X)^{-1} = 1 + X$ on $2 \times 2$
complex matrices. -/
theorem padeExp_one_zero_eval_eq (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Polynomial.aeval X (padeExpNum 1 0) *
      (Polynomial.aeval X (padeExpDenom 1 0))⁻¹ = 1 + X := by
  have hp : padeExpNum 1 0 = 1 + Polynomial.X := by
    rw [padeExpNum_def, show Finset.range (1 + 1) = {0, 1} by decide,
      Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), padeExpOmega_zero,
      padeExpOmega_one]; norm_num
  rw [hp, padeExpDenom_zero_right, map_add, map_one, Polynomial.aeval_X, inv_one,
    mul_one]

/-- Concrete `Fin 2` sharpness witness: for the Hermitian matrix $A = I_2$ (`Matrix.of`), the
$[1/0]$ Padé evaluation $I_2 + (-i) A$ is not in `Matrix.unitaryGroup (Fin 2) ℂ`. -/
theorem not_mem_unitaryGroup_one_add_neg_I_smul_one :
    (1 + (-Complex.I) • (Matrix.of fun i j : Fin 2 ↦ if i = j then (1 : ℂ) else 0)) ∉
      Matrix.unitaryGroup (Fin 2) ℂ := by
  have hA1 : (Matrix.of fun i j : Fin 2 ↦ if i = j then (1 : ℂ) else 0) = 1 := by
    ext i j; simp [Matrix.one_apply]
  rw [hA1, mem_unitaryGroup_iff]; intro hmem
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hmem
  simp only [star_eq_conjTranspose, conjTranspose_add, conjTranspose_one, conjTranspose_smul,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    RCLike.star_def, star_neg, Complex.conj_I] at h00
  have hre := congrArg Complex.re h00; norm_num at hre

/-- Existence of a $2 \times 2$ Hermitian matrix whose $[1/0]$ non-diagonal Padé evaluation fails
to be unitary. -/
theorem exists_isHermitian_padeExp_one_zero_not_mem_unitaryGroup :
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ, A.IsHermitian ∧
      Polynomial.aeval ((-Complex.I) • A) (padeExpNum 1 0) *
        (Polynomial.aeval ((-Complex.I) • A) (padeExpDenom 1 0))⁻¹ ∉
          Matrix.unitaryGroup (Fin 2) ℂ := by
  refine ⟨Matrix.of fun i j ↦ if i = j then 1 else 0, ?_, ?_⟩
  · ext i j; by_cases hij : i = j <;> simp [hij, eq_comm]
  · rw [padeExp_one_zero_eval_eq]; exact not_mem_unitaryGroup_one_add_neg_I_smul_one
end NonDiagonalSharpness
end Matrix

namespace Polynomial

open scoped Nat

/-! ### 4. Formal and analytic Padé error series and approximate-inverse geometric bounds -/

/-- The $k$-th formal Taylor error coefficient
$e_{m,k} = \bigl(\sum_{j=0}^{\min(m,k)} \omega_{m,m}(j)\,c_{k-j}(m, m)\bigr) - (k!)^{-1}$
of $p_{m,m}(z)/q_{m,m}(z) - e^z$ at $z = 0$. -/
noncomputable def padeExpErrorCoeff (m k : ℕ) : ℚ :=
  (∑ j ∈ Finset.range (min m k + 1), padeExpOmega m m j * padeExpRecipCoeff m m (k - j)) -
    (k ! : ℚ)⁻¹

theorem padeExpErrorCoeff_def (m k : ℕ) :
    padeExpErrorCoeff m k =
      (∑ j ∈ Finset.range (min m k + 1), padeExpOmega m m j * padeExpRecipCoeff m m (k - j)) -
        (k ! : ℚ)⁻¹ := by rfl

private lemma coeff_poly_mul_padeExpRecipSeries (P : ℚ[X]) (m n : ℕ) :
    PowerSeries.coeff n ((P : PowerSeries ℚ) * padeExpRecipSeries m m) =
      ∑ j ∈ Finset.range (min P.natDegree n + 1), P.coeff j * padeExpRecipCoeff m m (n - j) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i (P : PowerSeries ℚ) *
      PowerSeries.coeff j (padeExpRecipSeries m m))]
  simp_rw [Polynomial.coeff_coe, ← padeExpRecipCoeff_def]; symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_right _ _)))
    fun j hj hnot ↦ ?_
  rw [Finset.mem_range] at hj hnot; rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

/-- Identification of `Polynomial.padeExpErrorCoeff` with the $k$-th formal power-series
coefficient of $p_{m,m}(X)\,q_{m,m}(X)^{-1} - e^X$ in `PowerSeries ℚ`. -/
theorem coeff_padeExpNum_mul_padeExpRecipSeries_sub_exp (m k : ℕ) :
    PowerSeries.coeff k ((padeExpNum m m : PowerSeries ℚ) * padeExpRecipSeries m m -
      PowerSeries.exp ℚ) = padeExpErrorCoeff m k := by
  rw [map_sub, coeff_poly_mul_padeExpRecipSeries, natDegree_padeExpNum, PowerSeries.coeff_exp,
    Algebra.algebraMap_self, RingHom.id_apply, one_div, padeExpErrorCoeff]
  simp_rw [coeff_padeExpNum]

/-- Order-$2m$ vanishing of diagonal Padé error coefficients: $e_{m,k} = 0$ for all $k \le 2m$. -/
@[simp, grind =] theorem padeExpErrorCoeff_of_le {m k : ℕ} (hk : k ≤ 2 * m) :
    padeExpErrorCoeff m k = 0 := by
  rw [← coeff_padeExpNum_mul_padeExpRecipSeries_sub_exp]
  have hfac : (padeExpNum m m : PowerSeries ℚ) * padeExpRecipSeries m m - PowerSeries.exp ℚ =
      -(padeExpRecipSeries m m * ((padeExpDenom m m : PowerSeries ℚ) * PowerSeries.exp ℚ -
        (padeExpNum m m : PowerSeries ℚ))) := by
    linear_combination (PowerSeries.exp ℚ) * padeExpRecipSeries_mul_padeExpDenom m m
  rw [hfac, map_neg, PowerSeries.coeff_mul, Finset.sum_eq_zero fun p hp ↦ by
    rw [coeff_padeExpDenom_mul_exp_sub_padeExpNum m m p.2
      (by have := Finset.mem_antidiagonal.mp hp; omega), mul_zero], neg_zero]

private lemma hasSum_aeval_mul_series (P : ℚ[X]) {c : ℕ → ℂ} {z S : ℂ}
    (hs : HasSum (fun n : ℕ ↦ c n * z ^ n) S) :
    HasSum (fun n : ℕ ↦ (∑ j ∈ Finset.range (min P.natDegree n + 1),
      (P.coeff j : ℂ) * c (n - j)) * z ^ n) (aeval z P * S) := by
  have hp_expand : aeval z P = ∑ j ∈ Finset.range (P.natDegree + 1), (P.coeff j : ℂ) * z ^ j := by
    rw [aeval_eq_sum_range' (Nat.lt_succ_self P.natDegree)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Algebra.smul_def, eq_ratCast]
  have hterm : ∀ j ∈ Finset.range (P.natDegree + 1), HasSum
      (fun n ↦ (if j ≤ n then (P.coeff j : ℂ) * c (n - j) else 0) * z ^ n)
      ((P.coeff j : ℂ) * z ^ j * S) := fun j _ ↦ by
    rw [← hasSum_nat_add_iff' j,
      Finset.sum_eq_zero fun i hi ↦ by simp [not_le_of_gt (Finset.mem_range.mp hi)], sub_zero]
    refine (hs.mul_left ((P.coeff j : ℂ) * z ^ j)).congr_fun fun n ↦ ?_
    rw [ite_eq_left (Nat.le_add_left j n), Nat.add_sub_cancel, pow_add]; ring
  have h := hasSum_sum hterm
  rw [← Finset.sum_mul, ← hp_expand] at h
  refine h.congr_fun fun n ↦ ?_
  rw [← Finset.sum_mul]; congr 1
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left P.natDegree n)))
    fun j hj hnot ↦ by rw [Finset.mem_range] at hj hnot; exact ite_eq_right (by omega)]
  exact Finset.sum_congr rfl fun j hj ↦ (ite_eq_left (by rw [Finset.mem_range] at hj; omega)).symm

private lemma aeval_mul_hasSum_padeExpRecipCoeff {m : ℕ} {z S : ℂ}
    (hs : HasSum (fun n : ℕ ↦ (padeExpRecipCoeff m m n : ℂ) * z ^ n) S) :
    aeval z (padeExpDenom m m) * S = 1 := by
  have hprod := hasSum_aeval_mul_series (padeExpDenom m m) hs
  rw [natDegree_padeExpDenom] at hprod
  have hcoeff : ∀ n : ℕ, (∑ j ∈ Finset.range (min m n + 1),
      ((padeExpDenom m m).coeff j : ℂ) * (padeExpRecipCoeff m m (n - j) : ℂ)) =
      if n = 0 then 1 else 0 := fun n ↦ by
    have hm1 := congrArg (PowerSeries.coeff n) (padeExpDenom_mul_padeExpRecipSeries m m)
    rw [coeff_poly_mul_padeExpRecipSeries, natDegree_padeExpDenom, PowerSeries.coeff_one] at hm1
    simpa [apply_ite (Rat.cast (K := ℂ))] using congrArg (Rat.cast (K := ℂ)) hm1
  have hone : HasSum (fun n : ℕ ↦ (if n = 0 then (1 : ℂ) else 0) * z ^ n) 1 :=
    (hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun n ↦ by split_ifs with hn <;> simp [hn]
  exact (hprod.congr_fun fun n ↦ by rw [hcoeff n]).unique hone

private lemma summable_padeExpRecipCoeff_complex {m : ℕ} {z : ℂ}
    (hsum : Summable (fun n : ℕ ↦ |(padeExpRecipCoeff m m n : ℝ)| * ‖z‖ ^ n)) :
    Summable (fun n : ℕ ↦ (padeExpRecipCoeff m m n : ℂ) * z ^ n) :=
  Summable.of_norm <| hsum.congr fun n ↦ by
    rw [norm_mul, norm_pow, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]

/-- Analytic nonvanishing: wherever $\sum_{n=0}^\infty |c_n(m, m)|\,|z|^n$ converges,
$q_{m,m}(z) \neq 0$. -/
theorem aeval_padeExpDenom_ne_zero_of_summable_padeExpRecipCoeff {m : ℕ} {z : ℂ}
    (hsum : Summable (fun n : ℕ ↦ |(padeExpRecipCoeff m m n : ℝ)| * ‖z‖ ^ n)) :
    aeval z (padeExpDenom m m) ≠ 0 :=
  left_ne_zero_of_mul_eq_one
    (aeval_mul_hasSum_padeExpRecipCoeff (summable_padeExpRecipCoeff_complex hsum).hasSum)

/-- Analytic reciprocal series identity: wherever $\sum_{n=0}^\infty |c_n(m, m)|\,|z|^n$
converges, $\sum_{n=0}^\infty c_n(m, m)\,z^n = q_{m,m}(z)^{-1}$. -/
theorem hasSum_padeExpRecipCoeff_inv_aeval {m : ℕ} {z : ℂ}
    (hsum : Summable (fun n : ℕ ↦ |(padeExpRecipCoeff m m n : ℝ)| * ‖z‖ ^ n)) :
    HasSum (fun n : ℕ ↦ (padeExpRecipCoeff m m n : ℂ) * z ^ n)
      (aeval z (padeExpDenom m m))⁻¹ := by
  have hs := (summable_padeExpRecipCoeff_complex hsum).hasSum
  have hmul := aeval_mul_hasSum_padeExpRecipCoeff hs
  have hne : aeval z (padeExpDenom m m) ≠ 0 := left_ne_zero_of_mul_eq_one hmul
  have heq : (∑' n : ℕ, (padeExpRecipCoeff m m n : ℂ) * z ^ n) =
      (aeval z (padeExpDenom m m))⁻¹ := by
    rw [← one_mul (∑' n : ℕ, (padeExpRecipCoeff m m n : ℂ) * z ^ n),
      ← inv_mul_cancel₀ hne, mul_assoc, hmul, mul_one]
  rwa [← heq]

/-- Analytic Padé error series: wherever $\sum_{n=0}^\infty |c_n(m, m)|\,|z|^n$ converges,
$\sum_{k=0}^\infty e_{m,2m+1+k}\,z^{2m+1+k} = p_{m,m}(z) / q_{m,m}(z) - e^z$. -/
theorem hasSum_padeExpErrorCoeff_div_sub_exp {m : ℕ} {z : ℂ}
    (hsum : Summable (fun n : ℕ ↦ |(padeExpRecipCoeff m m n : ℝ)| * ‖z‖ ^ n)) :
    HasSum (fun k : ℕ ↦ (padeExpErrorCoeff m (2 * m + 1 + k) : ℂ) * z ^ (2 * m + 1 + k))
      (aeval z (padeExpNum m m) / aeval z (padeExpDenom m m) - Complex.exp z) := by
  have hrat := hasSum_aeval_mul_series (padeExpNum m m) (hasSum_padeExpRecipCoeff_inv_aeval hsum)
  rw [natDegree_padeExpNum, ← div_eq_mul_inv] at hrat
  have hexp : HasSum (fun k : ℕ ↦ ((k ! : ℂ)⁻¹) * z ^ k) (Complex.exp z) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp z).congr_fun fun k ↦ by rw [div_eq_inv_mul]
  have hfull : HasSum (fun k : ℕ ↦ (padeExpErrorCoeff m k : ℂ) * z ^ k)
      (aeval z (padeExpNum m m) / aeval z (padeExpDenom m m) - Complex.exp z) := by
    refine (hrat.sub hexp).congr_fun fun k ↦ ?_
    simp only [padeExpErrorCoeff_def, coeff_padeExpNum]; push_cast; ring
  have hshift := (hasSum_nat_add_iff' (2 * m + 1)).mpr hfull
  rw [Finset.sum_eq_zero fun k hk ↦ by
    rw [padeExpErrorCoeff_of_le (by rw [Finset.mem_range] at hk; omega), Rat.cast_zero, zero_mul],
    sub_zero] at hshift
  exact hshift.congr_fun fun k ↦ by rw [Nat.add_comm]

/-- Fixed-point formal power series identity
$q_{m,m}(X)^{-1} = W(X) + (1 - W(X)\,q_{m,m}(X))\,q_{m,m}(X)^{-1}$ in `PowerSeries ℚ`. -/
theorem padeExpRecipSeries_eq_add_one_sub_mul (m : ℕ) (W : ℚ[X]) :
    padeExpRecipSeries m m =
      (W : PowerSeries ℚ) +
        ((1 - W * padeExpDenom m m : ℚ[X]) : PowerSeries ℚ) * padeExpRecipSeries m m := by
  rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul]
  linear_combination (W : PowerSeries ℚ) * padeExpDenom_mul_padeExpRecipSeries m m

private lemma padeExpRecipCoeff_eq_add_sum_approx_inv {m : ℕ} {W : ℚ[X]} (hW : W.coeff 0 = 1)
    (n : ℕ) :
    let B : ℚ[X] := 1 - W * padeExpDenom m m
    padeExpRecipCoeff m m n =
      W.coeff n + ∑ j ∈ Finset.Icc 1 (min B.natDegree n),
        B.coeff j * padeExpRecipCoeff m m (n - j) := by
  dsimp only
  set B : ℚ[X] := 1 - W * padeExpDenom m m
  have hB0 : B.coeff 0 = 0 := by simp [B, mul_coeff_zero, hW]
  have hser := congrArg (PowerSeries.coeff n) (padeExpRecipSeries_eq_add_one_sub_mul m W)
  rw [← padeExpRecipCoeff_def, map_add, Polynomial.coeff_coe] at hser
  change padeExpRecipCoeff m m n = W.coeff n + PowerSeries.coeff n ((B : PowerSeries ℚ) * _) at hser
  rw [coeff_poly_mul_padeExpRecipSeries, Finset.sum_range_succ', hB0, zero_mul, add_zero] at hser
  rw [hser]; congr 1
  exact Finset.sum_nbij (· + 1)
    (fun j hj ↦ by rw [Finset.mem_Icc]; have := Finset.mem_range.mp hj; omega)
    (fun _ _ _ _ hab ↦ by dsimp only at hab; omega)
    (fun j hj ↦ by
      rw [Finset.mem_coe, Finset.mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩)
    (fun _ _ ↦ rfl)

/-- Approximate-inverse polynomial geometric bound on
`PaperLib.NumericalAnalysis.Approximation.padeExpRecipCoeff`: for any
$W \in \mathbb{Q}[X]$ with $W(0) = 1$, $R > 0$, and $\rho < 1$, if $B = 1 - W\,q_{m,m}$ satisfies
$\sum_{j=1}^{\deg B} |[X^j] B|\,R^j \le \rho$, then
$|c_n(m, m)|\,R^n \le \bigl(\sum_{k=0}^{\deg W} |[X^k] W|\,R^k\bigr) / (1 - \rho)$. -/
theorem abs_padeExpRecipCoeff_mul_pow_le_of_approx_inv {m : ℕ} {W : ℚ[X]} (hW : W.coeff 0 = 1)
    {R ρ : ℝ} (hR : 0 < R) (hρ : ρ < 1)
    (hB : ∑ j ∈ Finset.Icc 1 (1 - W * padeExpDenom m m).natDegree,
      |((1 - W * padeExpDenom m m).coeff j : ℝ)| * R ^ j ≤ ρ) (n : ℕ) :
    |(padeExpRecipCoeff m m n : ℝ)| * R ^ n ≤
      (∑ k ∈ Finset.range (W.natDegree + 1), |(W.coeff k : ℝ)| * R ^ k) / (1 - ρ) := by
  let B : ℚ[X] := 1 - W * padeExpDenom m m
  let MW : ℝ := ∑ k ∈ Finset.range (W.natDegree + 1), |(W.coeff k : ℝ)| * R ^ k
  let CW : ℝ := MW / (1 - ρ)
  have hMW_nonneg : 0 ≤ MW := Finset.sum_nonneg fun _ _ ↦ by positivity
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ
  have hCW_nonneg : 0 ≤ CW := div_nonneg hMW_nonneg h1ρ.le
  have hW_term : ∀ r : ℕ, |(W.coeff r : ℝ)| * R ^ r ≤ MW := fun r ↦
    if hr : r ≤ W.natDegree then Finset.single_le_sum (f := fun k ↦ |(W.coeff k : ℝ)| * R ^ k)
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
    else by
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hr), Rat.cast_zero, abs_zero, zero_mul]
      exact hMW_nonneg
  have hCW_eq : MW + ρ * CW = CW := by dsimp [CW]; field_simp [h1ρ.ne']; ring
  change |(padeExpRecipCoeff m m n : ℝ)| * R ^ n ≤ CW
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hrec : (padeExpRecipCoeff m m n : ℝ) * R ^ n = (W.coeff n : ℝ) * R ^ n +
        ∑ j ∈ Finset.Icc 1 (min B.natDegree n),
          ((B.coeff j : ℝ) * R ^ j) * ((padeExpRecipCoeff m m (n - j) : ℝ) * R ^ (n - j)) := by
      have hq : (padeExpRecipCoeff m m n : ℝ) = (W.coeff n : ℝ) +
          ∑ j ∈ Finset.Icc 1 (min B.natDegree n),
            (B.coeff j : ℝ) * (padeExpRecipCoeff m m (n - j) : ℝ) := by
        exact_mod_cast padeExpRecipCoeff_eq_add_sum_approx_inv (m := m) hW n
      rw [hq, add_mul, Finset.sum_mul]; congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2.trans (min_le_right _ _)
      rw [show R ^ n = R ^ j * R ^ (n - j) by rw [← pow_add, Nat.add_sub_of_le hjn]]; ring
    calc |(padeExpRecipCoeff m m n : ℝ)| * R ^ n
        = |(padeExpRecipCoeff m m n : ℝ) * R ^ n| := by rw [abs_mul, abs_of_pos (pow_pos hR n)]
      _ ≤ |(W.coeff n : ℝ) * R ^ n| + ∑ j ∈ Finset.Icc 1 (min B.natDegree n),
            |((B.coeff j : ℝ) * R ^ j) * ((padeExpRecipCoeff m m (n - j) : ℝ) * R ^ (n - j))| := by
          rw [hrec]
          exact (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
      _ ≤ MW + ∑ j ∈ Finset.Icc 1 (min B.natDegree n), (|(B.coeff j : ℝ)| * R ^ j) * CW := by
          refine add_le_add (by rw [abs_mul, abs_of_pos (pow_pos hR n)]; exact hW_term n)
            (Finset.sum_le_sum fun j hj ↦ ?_)
          have hj_mem := Finset.mem_Icc.mp hj
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (pow_pos hR j), abs_of_pos (pow_pos hR (n - j))]
          exact mul_le_mul_of_nonneg_left (ih (n - j) (by omega)) (by positivity)
      _ ≤ MW + (∑ j ∈ Finset.Icc 1 B.natDegree, |(B.coeff j : ℝ)| * R ^ j) * CW := by
          rw [← Finset.sum_mul]; refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hCW_nonneg)
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Icc_subset_Icc_right (min_le_left _ _)) fun _ _ _ ↦ by positivity
      _ ≤ CW := (add_le_add le_rfl (mul_le_mul_of_nonneg_right hB hCW_nonneg)).trans_eq hCW_eq

/-- Certified summability of $\sum_{n=0}^\infty |c_n(m, m)|\,|z|^n$ on $|z| < R$ from an
approximate-inverse polynomial $W \in \mathbb{Q}[X]$. -/
theorem summable_padeExpRecipCoeff_of_approx_inv {m : ℕ} {W : ℚ[X]} (hW : W.coeff 0 = 1)
    {R ρ : ℝ} (hR : 0 < R) (hρ : ρ < 1)
    (hB : ∑ j ∈ Finset.Icc 1 (1 - W * padeExpDenom m m).natDegree,
      |((1 - W * padeExpDenom m m).coeff j : ℝ)| * R ^ j ≤ ρ) {z : ℂ} (hz : ‖z‖ < R) :
    Summable (fun n : ℕ ↦ |(padeExpRecipCoeff m m n : ℝ)| * ‖z‖ ^ n) := by
  let CW : ℝ := (∑ k ∈ Finset.range (W.natDegree + 1), |(W.coeff k : ℝ)| * R ^ k) / (1 - ρ)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (div_nonneg (norm_nonneg z) hR.le)
      ((div_lt_one hR).mpr hz)).mul_left CW)
  rw [show ‖z‖ ^ n = R ^ n * (‖z‖ / R) ^ n by
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero n hR.ne')], ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (abs_padeExpRecipCoeff_mul_pow_le_of_approx_inv hW hR hρ hB n)
    (pow_nonneg (div_nonneg (norm_nonneg z) hR.le) n)

private lemma abs_padeExpErrorCoeff_mul_pow_le_of_approx_inv {m : ℕ} {W : ℚ[X]}
    (hW : W.coeff 0 = 1) {R ρ : ℝ} (hR : 0 < R) (hρ : ρ < 1)
    (hB : ∑ j ∈ Finset.Icc 1 (1 - W * padeExpDenom m m).natDegree,
      |((1 - W * padeExpDenom m m).coeff j : ℝ)| * R ^ j ≤ ρ) (s : ℕ) :
    |(padeExpErrorCoeff m s : ℝ)| * R ^ s ≤
      ((∑ k ∈ Finset.range (W.natDegree + 1), |(W.coeff k : ℝ)| * R ^ k) / (1 - ρ)) *
        (∑ j ∈ Finset.range (m + 1), (padeExpOmega m m j : ℝ) * R ^ j) + R ^ s / (s ! : ℝ) := by
  let CW : ℝ := (∑ k ∈ Finset.range (W.natDegree + 1), |(W.coeff k : ℝ)| * R ^ k) / (1 - ρ)
  have hCW_nonneg : 0 ≤ CW := div_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (sub_pos.mpr hρ).le
  have heq : (padeExpErrorCoeff m s : ℝ) * R ^ s =
      (∑ j ∈ Finset.range (min m s + 1), ((padeExpOmega m m j : ℝ) * R ^ j) *
        ((padeExpRecipCoeff m m (s - j) : ℝ) * R ^ (s - j))) - R ^ s / (s ! : ℝ) := by
    rw [padeExpErrorCoeff_def, Rat.cast_sub, Rat.cast_sum, sub_mul, Finset.sum_mul,
      Rat.cast_inv, Rat.cast_natCast, inv_mul_eq_div]; congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjs : j ≤ s := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans (min_le_right _ _)
    rw [Rat.cast_mul, show R ^ s = R ^ j * R ^ (s - j) by rw [← pow_add, Nat.add_sub_of_le hjs]]
    ring
  calc |(padeExpErrorCoeff m s : ℝ)| * R ^ s
      = |(padeExpErrorCoeff m s : ℝ) * R ^ s| := by rw [abs_mul, abs_of_pos (pow_pos hR s)]
    _ ≤ (∑ j ∈ Finset.range (min m s + 1),
          |((padeExpOmega m m j : ℝ) * R ^ j) *
            ((padeExpRecipCoeff m m (s - j) : ℝ) * R ^ (s - j))|) + |R ^ s / (s ! : ℝ)| := by
        rw [heq]; exact (abs_sub _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl)
    _ ≤ (∑ j ∈ Finset.range (min m s + 1), ((padeExpOmega m m j : ℝ) * R ^ j) * CW) +
          R ^ s / (s ! : ℝ) := by
        refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_)
          (le_of_eq (abs_of_nonneg (div_nonneg (pow_nonneg hR.le s) (by positivity))))
        have hω : 0 ≤ (padeExpOmega m m j : ℝ) := by exact_mod_cast padeExpOmega_nonneg m m j
        rw [abs_mul, abs_of_nonneg (mul_nonneg hω (pow_nonneg hR.le j)), abs_mul,
          abs_of_pos (pow_pos hR (s - j))]
        exact mul_le_mul_of_nonneg_left
          (abs_padeExpRecipCoeff_mul_pow_le_of_approx_inv hW hR hρ hB (s - j)) (by positivity)
    _ ≤ CW * (∑ j ∈ Finset.range (m + 1), (padeExpOmega m m j : ℝ) * R ^ j) +
          R ^ s / (s ! : ℝ) := by
        rw [← Finset.sum_mul, mul_comm _ CW]
        refine add_le_add (mul_le_mul_of_nonneg_left ?_ hCW_nonneg) le_rfl
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.succ_le_succ (min_le_left m s))) fun j _ _ ↦ by
            have hω : 0 ≤ (padeExpOmega m m j : ℝ) := by exact_mod_cast padeExpOmega_nonneg m m j
            positivity

/-- Explicit rational-plus-tail Padé error bound on $\|z\| \le \theta < R$ at order $N$. -/
theorem norm_div_padeExp_sub_exp_le_of_approx_inv {m : ℕ} {W : ℚ[X]} (hW : W.coeff 0 = 1)
    {R ρ θ : ℝ} (hR : 0 < R) (hρ : ρ < 1)
    (hB : ∑ j ∈ Finset.Icc 1 (1 - W * padeExpDenom m m).natDegree,
      |((1 - W * padeExpDenom m m).coeff j : ℝ)| * R ^ j ≤ ρ)
    (hθ0 : 0 ≤ θ) (hθR : θ < R) (N : ℕ) {z : ℂ} (hz : ‖z‖ ≤ θ) :
    ‖aeval z (padeExpNum m m) / aeval z (padeExpDenom m m) - Complex.exp z‖ ≤
      (∑ k ∈ Finset.range N, |(padeExpErrorCoeff m (2 * m + 1 + k) : ℝ)| * θ ^ (2 * m + 1 + k)) +
      ((∑ k ∈ Finset.range (W.natDegree + 1), |(W.coeff k : ℝ)| * R ^ k) / (1 - ρ)) *
        (∑ j ∈ Finset.range (m + 1), (padeExpOmega m m j : ℝ) * R ^ j) *
        ((θ / R) ^ (2 * m + 1 + N) / (1 - θ / R)) +
      θ ^ (2 * m + 1 + N) / ((2 * m + 1 + N)! : ℝ) * Real.exp θ := by
  let CW : ℝ := (∑ k ∈ Finset.range (W.natDegree + 1), |(W.coeff k : ℝ)| * R ^ k) / (1 - ρ)
  let PR : ℝ := ∑ j ∈ Finset.range (m + 1), (padeExpOmega m m j : ℝ) * R ^ j
  let M := 2 * m + 1 + N
  have herr_sum := hasSum_padeExpErrorCoeff_div_sub_exp
    (summable_padeExpRecipCoeff_of_approx_inv hW hR hρ hB (lt_of_le_of_lt hz hθR))
  have hq0 : 0 ≤ θ / R := div_nonneg hθ0 hR.le; have hq1 : θ / R < 1 := (div_lt_one hR).mpr hθR
  have hmajor_tail : ∀ r : ℕ, |(padeExpErrorCoeff m (M + r) : ℝ)| * θ ^ (M + r) ≤
      CW * PR * (θ / R) ^ M * (θ / R) ^ r + (θ ^ M / (M ! : ℝ)) * (θ ^ r / (r ! : ℝ)) := fun r ↦ by
    have hs : |(padeExpErrorCoeff m (M + r) : ℝ)| * R ^ (M + r) ≤
        CW * PR + R ^ (M + r) / ((M + r)! : ℝ) :=
      abs_padeExpErrorCoeff_mul_pow_le_of_approx_inv hW hR hρ hB (M + r)
    have hθ_eq : θ ^ (M + r) = R ^ (M + r) * (θ / R) ^ (M + r) := by
      rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero (M + r) hR.ne')]
    have h1 := mul_le_mul_of_nonneg_right hs (pow_nonneg hq0 (M + r))
    rw [mul_assoc, ← hθ_eq, add_mul, div_mul_eq_mul_div (R ^ (M + r)), ← hθ_eq] at h1
    refine h1.trans (add_le_add (by rw [pow_add, ← mul_assoc]) ?_)
    rw [pow_add, ← mul_div_mul_comm]
    refine div_le_div_of_nonneg_left (by rw [← pow_add]; exact pow_nonneg hθ0 (M + r))
      (by positivity) ?_
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos (M + r))
      (Nat.factorial_mul_factorial_dvd_factorial_add M r)
  have hsum_geom : HasSum (fun r : ℕ ↦ CW * PR * (θ / R) ^ M * (θ / R) ^ r)
      (CW * PR * ((θ / R) ^ M / (1 - θ / R))) := by
    simpa [mul_assoc, div_eq_mul_inv] using
      (hasSum_geometric_of_lt_one hq0 hq1).mul_left (CW * PR * (θ / R) ^ M)
  have hsum_exp : HasSum (fun r : ℕ ↦ (θ ^ M / (M ! : ℝ)) * (θ ^ r / (r ! : ℝ)))
      ((θ ^ M / (M ! : ℝ)) * Real.exp θ) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp θ).mul_left (θ ^ M / (M ! : ℝ))
  have hsum_major := hsum_geom.add hsum_exp
  have hsum_abs_θ : Summable (fun k : ℕ ↦
      |(padeExpErrorCoeff m (2 * m + 1 + k) : ℝ)| * θ ^ (2 * m + 1 + k)) := by
    rw [← summable_nat_add_iff N]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ ?_) hsum_major.summable
    simpa [show 2 * m + 1 + (r + N) = M + r by dsimp [M]; omega] using hmajor_tail r
  have hnorm_le_θ : ∀ k : ℕ, ‖(padeExpErrorCoeff m (2 * m + 1 + k) : ℂ) * z ^ (2 * m + 1 + k)‖ ≤
      |(padeExpErrorCoeff m (2 * m + 1 + k) : ℝ)| * θ ^ (2 * m + 1 + k) := fun k ↦ by
    rw [norm_mul, norm_pow, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz _) (abs_nonneg _)
  have hsum_norm_z := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le_θ hsum_abs_θ
  have htsum_norm : ‖aeval z (padeExpNum m m) / aeval z (padeExpDenom m m) - Complex.exp z‖ ≤
      ∑' k : ℕ, |(padeExpErrorCoeff m (2 * m + 1 + k) : ℝ)| * θ ^ (2 * m + 1 + k) := by
    rw [← herr_sum.tsum_eq]
    exact (norm_tsum_le_tsum_norm hsum_norm_z).trans
      (Summable.tsum_le_tsum hnorm_le_θ hsum_norm_z hsum_abs_θ)
  rw [← hsum_abs_θ.sum_add_tsum_nat_add N] at htsum_norm
  have htail_le : (∑' r : ℕ,
      |(padeExpErrorCoeff m (2 * m + 1 + (r + N)) : ℝ)| * θ ^ (2 * m + 1 + (r + N))) ≤
      CW * PR * ((θ / R) ^ M / (1 - θ / R)) + (θ ^ M / (M ! : ℝ)) * Real.exp θ := by
    rw [← hsum_major.tsum_eq]
    refine Summable.tsum_le_tsum (fun r ↦ ?_) (hsum_abs_θ.comp_injective (add_left_injective N))
      hsum_major.summable
    simpa [show 2 * m + 1 + (r + N) = M + r by dsimp [M]; omega] using hmajor_tail r
  have hcomb : ‖aeval z (padeExpNum m m) / aeval z (padeExpDenom m m) - Complex.exp z‖ ≤
      (∑ k ∈ Finset.range N, |(padeExpErrorCoeff m (2 * m + 1 + k) : ℝ)| * θ ^ (2 * m + 1 + k)) +
      CW * PR * ((θ / R) ^ M / (1 - θ / R)) + (θ ^ M / (M ! : ℝ)) * Real.exp θ := by linarith
  exact hcomb

/-- Concrete non-vacuity check for `Polynomial.abs_padeExpRecipCoeff_mul_pow_le_of_approx_inv` at
$m = 1$, $W = 1$, $R = 1$, $\rho = 1 / 2$, certifying $|c_n(1, 1)| \le 2$. -/
theorem abs_padeExpRecipCoeff_one_one_le_two (n : ℕ) : |(padeExpRecipCoeff 1 1 n : ℝ)| ≤ 2 := by
  have hB_eq : (1 : ℚ[X]) - 1 * padeExpDenom 1 1 = C (1 / 2 : ℚ) * X := by
    rw [one_mul, padeExpDenom_one_right]; norm_num
  have hdegB : ((1 : ℚ[X]) - 1 * padeExpDenom 1 1).natDegree = 1 := by rw [hB_eq]; compute_degree!
  have hB : ∑ j ∈ Finset.Icc 1 ((1 : ℚ[X]) - 1 * padeExpDenom 1 1).natDegree,
      |(((1 : ℚ[X]) - 1 * padeExpDenom 1 1).coeff j : ℝ)| * (1 : ℝ) ^ j ≤ 1 / 2 := by
    rw [hdegB, Finset.Icc_self, Finset.sum_singleton, hB_eq]; norm_num
  have hbound := abs_padeExpRecipCoeff_mul_pow_le_of_approx_inv (m := 1) (W := 1)
    (by simp) (R := 1) (ρ := 1 / 2) (by norm_num) (by norm_num) hB n
  norm_num at hbound; exact hbound
end Polynomial
