module

public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import PaperLib.Analysis.Asymptotics.EulerMaclaurin

import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.RingTheory.Coprime.Lemmas
import PaperLib.NumberTheory.BernoulliPolynomial.PeriodicBernoulli

/-!
# Bernoulli Polynomials, Euler–Maclaurin Summation, Faulhaber's Formula, and von Staudt–Clausen

This module develops a unified core theory of Bernoulli numbers and Bernoulli polynomials,
combining algebraic, analytic, asymptotic, and arithmetic facets under standard Lean axioms:

1. **Bernoulli polynomials and the 1-periodic Bernoulli kernel**: the periodic kernel
   $\tilde{B}_k(x) = B_k(\{x\})$, its continuity, piecewise differentiation, unit-interval
   vanishing, Appell differentiation $B_k' = k B_{k-1}$ (`polynomial_bernoulli_derivative`),
   forward difference identity, reflection symmetry (`polynomial_bernoulli_reflection`),
   and Raabe's multiplication theorem over $\mathbb{Q}$ and $\mathbb{R}$.
2. **Faulhaber's exact power-sum formula**: exact evaluation of $\sum_{n=1}^N n^p$ via
   Bernoulli polynomials and in expanded binomial form, together with low-degree checks.
3. **Fourier cosine expansion and Euler's even zeta formula**: the uniformly convergent cosine
   series for $\tilde{B}_{2k}$, Euler's closed form for $\zeta(2k)$, the alternating sign of
   $B_{2k}$, and the sharp uniform bound $|\tilde{B}_{2m}(x)| \le |B_{2m}|$.
4. **Order-$m$ Euler–Maclaurin summation and Stirling's asymptotic series**: the exact
   order-$m$ Euler–Maclaurin identity for $C^{2m}$ functions on $[a, b]$ with sharp remainder
   bound, applied to $\log$ to derive the full order-$m$ Stirling expansion for $\log(n!)$
   and $\log \Gamma(n+1)$ with explicit error bound.
5. **von Staudt–Clausen exact denominator congruence**: the integrality of
   $B_{2k} + \sum_{(p-1) \mid 2k} 1/p$, the exact prime-product formula for the reduced
   denominator of $B_{2k}$, and its squarefreeness.
-/

open scoped Topology Real BigOperators
open Filter MeasureTheory Set

namespace PaperLib.NumberTheory.BernoulliEulerMaclaurin

public section

/-! ### Section 1: Bernoulli Polynomials and the 1-Periodic Bernoulli Kernel -/

/-- The 1-periodic Bernoulli kernel $\tilde{B}_k(x) = B_k(\{x\})$, where $\{x\} \in [0, 1)$
denotes the fractional part of $x \in \mathbb{R}$. -/
@[expose] noncomputable def periodicBernoulliKernel (k : ℕ) (x : ℝ) : ℝ :=
  bernoulliFun k (Int.fract x)

/-- Definitional unfolding of the 1-periodic Bernoulli kernel. -/
theorem periodicBernoulliKernel_def (k : ℕ) (x : ℝ) :
    periodicBernoulliKernel k x = bernoulliFun k (Int.fract x) :=
  rfl

/-- Agreement with `Asymptotics.periodicBernoulli`. -/
theorem periodicBernoulliKernel_eq_asymptotics (k : ℕ) (x : ℝ) :
    periodicBernoulliKernel k x = Asymptotics.periodicBernoulli k x :=
  rfl

/-- Constant value of the degree-$0$ periodic Bernoulli kernel. -/
@[simp] theorem periodicBernoulliKernel_zero (x : ℝ) :
    periodicBernoulliKernel 0 x = 1 :=
  Asymptotics.periodicBernoulli_zero x

/-- Sawtooth formula for the degree-$1$ periodic Bernoulli kernel. -/
theorem periodicBernoulliKernel_one (x : ℝ) :
    periodicBernoulliKernel 1 x = Int.fract x - 1 / 2 :=
  Asymptotics.periodicBernoulli_one_eq x

/-- Explicit quadratic formula for the degree-$2$ periodic Bernoulli kernel. -/
theorem periodicBernoulliKernel_two (x : ℝ) :
    periodicBernoulliKernel 2 x = Int.fract x ^ 2 - Int.fract x + 1 / 6 :=
  Asymptotics.periodicBernoulli_two_eq x

/-- At every integer, the 1-periodic Bernoulli kernel evaluates to the Bernoulli number $B_k$. -/
@[simp] theorem periodicBernoulliKernel_intCast (k : ℕ) (n : ℤ) :
    periodicBernoulliKernel k n = (bernoulli k : ℝ) :=
  Asymptotics.periodicBernoulli_intCast k n

/-- Invariance of the periodic Bernoulli kernel under integer translation. -/
@[simp] theorem periodicBernoulliKernel_add_intCast (k : ℕ) (x : ℝ) (n : ℤ) :
    periodicBernoulliKernel k (x + n) = periodicBernoulliKernel k x :=
  Asymptotics.periodicBernoulli_add_intCast k x n

/-- Unit-shift invariance of the periodic Bernoulli kernel. -/
@[simp] theorem periodicBernoulliKernel_add_one (k : ℕ) (x : ℝ) :
    periodicBernoulliKernel k (x + 1) = periodicBernoulliKernel k x :=
  Asymptotics.periodicBernoulli_add_one k x

/-- The kernel $\tilde{B}_k$ is 1-periodic for every $k \in \mathbb{N}$. -/
theorem periodic_periodicBernoulliKernel (k : ℕ) :
    Function.Periodic (periodicBernoulliKernel k) 1 :=
  Asymptotics.periodic_periodicBernoulli k

/-- For $k \ge 2$, the 1-periodic Bernoulli kernel $\tilde{B}_k$ is continuous on $\mathbb{R}$. -/
theorem continuous_periodicBernoulliKernel {k : ℕ} (hk : 2 ≤ k) :
    Continuous (periodicBernoulliKernel k) :=
  Asymptotics.continuous_periodicBernoulli hk

/-- The degree-$1$ sawtooth kernel $\tilde{B}_1$ is not continuous on $\mathbb{R}$. -/
theorem not_continuous_periodicBernoulliKernel_one :
    ¬ Continuous (periodicBernoulliKernel 1) :=
  Asymptotics.not_continuous_periodicBernoulli_one

/-- On each open unit interval $(n, n+1)$, the derivative of $\tilde{B}_{k+1}$ is
$(k + 1) \tilde{B}_k$. -/
theorem hasDerivAt_periodicBernoulliKernel_succ (k : ℕ) {n : ℤ} {x : ℝ}
    (hx : x ∈ Set.Ioo (n : ℝ) (n + 1)) :
    HasDerivAt (periodicBernoulliKernel (k + 1))
      ((k + 1 : ℝ) * periodicBernoulliKernel k x) x :=
  Asymptotics.hasDerivAt_periodicBernoulli_succ k hx

/-- For every $k \ge 1$, the 1-periodic Bernoulli kernel has mean zero over $[0, 1]$. -/
theorem integral_periodicBernoulliKernel_unit {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in (0 : ℝ)..1, periodicBernoulliKernel k x = 0 := by
  simpa only [periodicBernoulliKernel_eq_asymptotics, Int.cast_zero, zero_add] using
    Asymptotics.integral_periodicBernoulli_intCast_succ hk 0

/-- Concrete evaluation $\tilde{B}_2(0) = 1 / 6$. -/
theorem periodicBernoulliKernel_two_zero :
    periodicBernoulliKernel 2 0 = 1 / 6 := by
  simpa [bernoulli_two] using periodicBernoulliKernel_intCast 2 0

/-- Concrete evaluation $\tilde{B}_2(1/2) = -1 / 12$. -/
theorem periodicBernoulliKernel_two_half :
    periodicBernoulliKernel 2 (1 / 2) = -1 / 12 := by
  rw [periodicBernoulliKernel_two]
  have hfr : Int.fract ((1 : ℝ) / 2) = 1 / 2 :=
    Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
  rw [hfr]
  norm_num

/-- Concrete evaluation $\tilde{B}_1(1/2) = 0$. -/
theorem periodicBernoulliKernel_one_half :
    periodicBernoulliKernel 1 (1 / 2) = 0 := by
  rw [periodicBernoulliKernel_one]
  have hfr : Int.fract ((1 : ℝ) / 2) = 1 / 2 :=
    Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
  rw [hfr]
  norm_num

/-- Appell differentiation for rational Bernoulli polynomials: $B_k' = k B_{k-1}$. -/
theorem polynomial_bernoulli_derivative (k : ℕ) :
    Polynomial.derivative (Polynomial.bernoulli k) = k * Polynomial.bernoulli (k - 1) :=
  Polynomial.derivative_bernoulli k

/-- Appell differentiation for real Bernoulli polynomial functions:
$\frac{d}{dx} B_k(x) = k B_{k-1}(x)$. -/
theorem bernoulliFun_hasDerivAt (k : ℕ) (x : ℝ) :
    HasDerivAt (bernoulliFun k) ((k : ℝ) * bernoulliFun (k - 1) x) x :=
  hasDerivAt_bernoulliFun k x

/-- Forward difference identity for rational Bernoulli polynomials:
$B_k(x + 1) - B_k(x) = k x^{k-1}$. -/
theorem polynomial_bernoulli_diff (k : ℕ) (x : ℚ) :
    (Polynomial.bernoulli k).eval (x + 1) - (Polynomial.bernoulli k).eval x =
      (k : ℚ) * x ^ (k - 1) := by
  rw [add_comm x 1, Polynomial.bernoulli_eval_one_add]
  ring

/-- Forward difference identity for real Bernoulli polynomial functions:
$B_k(x + 1) - B_k(x) = k x^{k-1}$. -/
theorem bernoulliFun_diff (k : ℕ) (x : ℝ) :
    bernoulliFun k (x + 1) - bernoulliFun k x = (k : ℝ) * x ^ (k - 1) := by
  have hpoly := Polynomial.bernoulli_comp_one_add_X k
  rw [nsmul_eq_mul] at hpoly
  have heval := congr_arg (fun P ↦ (P.map (algebraMap ℚ ℝ)).eval x) hpoly
  simp only [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_one, Polynomial.map_X,
    Polynomial.map_mul, Polynomial.map_natCast, Polynomial.map_pow, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_natCast, Polynomial.eval_pow] at heval
  rw [bernoulliFun, bernoulliFun, add_comm x 1]
  linarith

/-- Reflection symmetry for rational Bernoulli polynomials:
$B_k(1 - x) = (-1)^k B_k(x)$. -/
theorem polynomial_bernoulli_reflection (k : ℕ) (x : ℚ) :
    (Polynomial.bernoulli k).eval (1 - x) = (-1) ^ k * (Polynomial.bernoulli k).eval x :=
  Polynomial.bernoulli_eval_one_sub k x

/-- Reflection symmetry for real Bernoulli polynomial functions:
$B_k(1 - x) = (-1)^k B_k(x)$. -/
theorem bernoulliFun_reflection (k : ℕ) (x : ℝ) :
    bernoulliFun k (1 - x) = (-1) ^ k * bernoulliFun k x :=
  bernoulliFun_eval_one_sub

/-- **Raabe's multiplication theorem** for rational Bernoulli polynomials: for any $m \ne 0$,
$$B_k(m x) = m^{k - 1} \sum_{j = 0}^{m - 1} B_k\!\left(x + \frac{j}{m}\right).$$ -/
theorem bernoulliPoly_raabe_multiplication (k : ℕ) {m : ℕ} (hm : m ≠ 0) (x : ℚ) :
    (Polynomial.bernoulli k).eval ((m : ℚ) * x) =
      (m : ℚ) ^ k / (m : ℚ) *
        ∑ j ∈ Finset.range m, (Polynomial.bernoulli k).eval (x + (j : ℚ) / m) := by
  have hpos : 0 < m := Nat.pos_of_ne_zero hm
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hraabe := Polynomial.bernoulli_eval_raabe k m hpos x
  rw [hraabe, ← mul_assoc]
  have hpow : (m : ℚ) ^ k / (m : ℚ) * (m : ℚ) ^ (1 - (k : ℤ)) = 1 := by
    rw [div_eq_mul_inv, zpow_sub₀ hm0, zpow_one, zpow_natCast]
    field_simp [hm0]
  rw [hpow, one_mul]

/-- **Raabe's multiplication theorem** for real Bernoulli polynomial functions. -/
theorem bernoulliFun_raabe_multiplication (k : ℕ) {m : ℕ} (hm : m ≠ 0) (x : ℝ) :
    bernoulliFun k ((m : ℝ) * x) =
      (m : ℝ) ^ k / (m : ℝ) *
        ∑ j ∈ Finset.range m, bernoulliFun k (x + (j : ℝ) / m) :=
  bernoulliFun_mul k hm x

/-! ### Section 2: Faulhaber's Exact Power-Sum Formula -/

/-- Faulhaber's power-sum formula over `Finset.range (N + 1)`, valid for every $p \in \mathbb{N}$
(including $p = 0$, where $0^0 = 1$). -/
theorem faulhaber_powerSum_range_bernoulli (N p : ℕ) :
    ∑ n ∈ Finset.range (N + 1), (n : ℚ) ^ p =
      ((Polynomial.bernoulli (p + 1)).eval ((N + 1 : ℕ) : ℚ) - bernoulli (p + 1)) /
        (p + 1 : ℚ) := by
  have hp1 : (p + 1 : ℚ) ≠ 0 := by positivity
  have h := Polynomial.sum_range_pow_eq_bernoulli_sub (N + 1) p
  rw [eq_div_iff hp1, mul_comm]
  exact h

/-- **Faulhaber's exact power-sum formula** in terms of Bernoulli polynomials: for $p \ge 1$,
$$\sum_{n = 1}^{N} n^p = \frac{B_{p+1}(N + 1) - B_{p+1}}{p + 1}.$$
(The condition $p \ge 1$ excludes $0^0 = 1$ at $n = 0$; see `faulhaber_powerSum_range_bernoulli`
and `faulhaber_powerSum_bernoulli_all` for versions valid at $p = 0$.) -/
theorem faulhaber_powerSum_bernoulli (N : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℚ) ^ p =
      ((Polynomial.bernoulli (p + 1)).eval ((N + 1 : ℕ) : ℚ) - bernoulli (p + 1)) /
        (p + 1 : ℚ) := by
  rw [← faulhaber_powerSum_range_bernoulli N p]
  have hsplit : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext n
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have h0 : ((0 : ℕ) : ℚ) ^ p = 0 := by
    rw [Nat.cast_zero, zero_pow (by omega)]
  rw [h0, zero_add]

/-- Universal form of Faulhaber's power-sum formula over `Finset.Icc 1 N` valid for all
$p \in \mathbb{N}$ (using the second-kind Bernoulli number $B'_{p+1} = B_{p+1}(1)$). -/
theorem faulhaber_powerSum_bernoulli_all (N p : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℚ) ^ p =
      ((Polynomial.bernoulli (p + 1)).eval ((N + 1 : ℕ) : ℚ) - bernoulli' (p + 1)) /
        (p + 1 : ℚ) := by
  by_cases hp : p = 0
  · subst hp
    simp [Polynomial.bernoulli_one, bernoulli'_one]
    ring
  · rw [faulhaber_powerSum_bernoulli N (Nat.one_le_iff_ne_zero.mpr hp),
      bernoulli_eq_bernoulli'_of_ne_one (by omega)]

/-- Expanded binomial form of Faulhaber's power-sum formula for all $N, p \in \mathbb{N}$:
$$\sum_{n = 1}^{N} n^p = \frac{1}{p + 1} \sum_{i = 0}^{p} \binom{p + 1}{i} B'_i N^{p + 1 - i}.$$ -/
theorem faulhaber_powerSum_bernoulli_expanded (N p : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℚ) ^ p =
      ∑ i ∈ Finset.range (p + 1),
        bernoulli' i * ((p + 1).choose i : ℚ) * (N : ℚ) ^ (p + 1 - i) / (p + 1 : ℚ) := by
  have hset : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hset]
  exact sum_Ico_pow N p

/-- Concrete Faulhaber check for $p = 1$: $\sum_{n=1}^N n = N (N + 1) / 2$. -/
theorem faulhaber_powerSum_one (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℚ) ^ 1 = (N : ℚ) * ((N : ℚ) + 1) / 2 := by
  rw [faulhaber_powerSum_bernoulli_expanded N 1]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    bernoulli'_zero, bernoulli'_one]
  norm_num
  ring

/-- Concrete Faulhaber check for $p = 2$: $\sum_{n=1}^N n^2 = N (N + 1) (2 N + 1) / 6$. -/
theorem faulhaber_powerSum_two (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℚ) ^ 2 =
      (N : ℚ) * ((N : ℚ) + 1) * (2 * (N : ℚ) + 1) / 6 := by
  rw [faulhaber_powerSum_bernoulli_expanded N 2]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    bernoulli'_zero, bernoulli'_one, bernoulli'_two]
  norm_num
  ring

/-- Concrete Faulhaber check for $p = 3$: $\sum_{n=1}^N n^3 = (N (N + 1) / 2)^2$. -/
theorem faulhaber_powerSum_three (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℚ) ^ 3 = ((N : ℚ) * ((N : ℚ) + 1) / 2) ^ 2 := by
  rw [faulhaber_powerSum_bernoulli_expanded N 3]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three]
  have hc : Nat.choose 4 2 = 6 := by decide
  rw [hc]
  norm_num
  ring

/-! ### Section 3: Fourier Expansion of $\tilde{B}_{2k}$ and Euler's Even Zeta Formula -/

/-- **Fourier cosine series** of the even-order 1-periodic Bernoulli kernel $\tilde{B}_{2k}$:
for every $k \ne 0$ and $x \in \mathbb{R}$,
$$\tilde{B}_{2k}(x) = (-1)^{k+1} \frac{2 (2k)!}{(2\pi)^{2k}}
  \sum_{n = 1}^{\infty} \frac{\cos(2\pi n x)}{n^{2k}}.$$ -/
theorem periodicBernoulliKernel_even_hasSum_cos {k : ℕ} (hk : k ≠ 0) (x : ℝ) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ (k + 1) * 2 * ((2 * k).factorial : ℝ) / (2 * Real.pi) ^ (2 * k) *
          (1 / (n : ℝ) ^ (2 * k) * Real.cos (2 * Real.pi * n * x)))
      (periodicBernoulliKernel (2 * k) x) := by
  have hfr : Int.fract x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg x, le_of_lt (Int.fract_lt_one x)⟩
  have hcos := hasSum_one_div_nat_pow_mul_cos hk hfr
  have hcos_eq :
      (fun n : ℕ ↦ 1 / (n : ℝ) ^ (2 * k) * Real.cos (2 * Real.pi * n * Int.fract x)) =
      (fun n : ℕ ↦ 1 / (n : ℝ) ^ (2 * k) * Real.cos (2 * Real.pi * n * x)) := by
    funext n
    congr 1
    have hx : x = Int.fract x + (⌊x⌋ : ℝ) := by
      rw [Int.fract_add_floor]
    conv_rhs => rw [hx]
    have harg : 2 * Real.pi * (n : ℝ) * (Int.fract x + (⌊x⌋ : ℝ)) =
        2 * Real.pi * (n : ℝ) * Int.fract x + ((n : ℤ) * ⌊x⌋ : ℤ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [harg, Real.cos_add_int_mul_two_pi]
  rw [hcos_eq] at hcos
  set c : ℝ := (-1 : ℝ) ^ (k + 1) * 2 * ((2 * k).factorial : ℝ) / (2 * Real.pi) ^ (2 * k)
  have hscaled := hcos.mul_left c
  have hpi : (2 * Real.pi) ^ (2 * k) ≠ 0 := by positivity
  have hfac : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
  have hrhs : c * ((-1 : ℝ) ^ (k + 1) * (2 * Real.pi) ^ (2 * k) / 2 / ((2 * k).factorial : ℝ) *
      ((Polynomial.bernoulli (2 * k)).map (algebraMap ℚ ℝ)).eval (Int.fract x)) =
      periodicBernoulliKernel (2 * k) x := by
    rw [periodicBernoulliKernel_def, bernoulliFun]
    dsimp only [c]
    have hcoeff :
        ((-1 : ℝ) ^ (k + 1) * 2 * ((2 * k).factorial : ℝ) / (2 * Real.pi) ^ (2 * k)) *
        ((-1 : ℝ) ^ (k + 1) * (2 * Real.pi) ^ (2 * k) / 2 / ((2 * k).factorial : ℝ)) = 1 := by
      field_simp [hpi, hfac]
      rw [← pow_mul, mul_comm (k + 1) 2, pow_mul]
      norm_num
    calc
      ((-1 : ℝ) ^ (k + 1) * 2 * ((2 * k).factorial : ℝ) / (2 * Real.pi) ^ (2 * k)) *
          ((-1 : ℝ) ^ (k + 1) * (2 * Real.pi) ^ (2 * k) / 2 / ((2 * k).factorial : ℝ) *
            ((Polynomial.bernoulli (2 * k)).map (algebraMap ℚ ℝ)).eval (Int.fract x))
        = (((-1 : ℝ) ^ (k + 1) * 2 * ((2 * k).factorial : ℝ) / (2 * Real.pi) ^ (2 * k)) *
            ((-1 : ℝ) ^ (k + 1) * (2 * Real.pi) ^ (2 * k) / 2 / ((2 * k).factorial : ℝ))) *
          ((Polynomial.bernoulli (2 * k)).map (algebraMap ℚ ℝ)).eval (Int.fract x) := by ring
      _ = ((Polynomial.bernoulli (2 * k)).map (algebraMap ℚ ℝ)).eval (Int.fract x) := by
          rw [hcoeff, one_mul]
  rwa [hrhs] at hscaled

/-- **Euler's even zeta formula**: for every $k \ne 0$,
$$\zeta(2k) = (-1)^{k+1} \frac{(2\pi)^{2k} B_{2k}}{2 (2k)!}.$$ -/
theorem bernoulliPoly_fourierSeries_evenZeta {k : ℕ} (hk : k ≠ 0) :
    riemannZeta (2 * k : ℕ) =
      (-1 : ℂ) ^ (k + 1) * (2 * (Real.pi : ℂ)) ^ (2 * k) * (bernoulli (2 * k) : ℂ) /
        (2 * ((2 * k).factorial : ℂ)) := by
  have h := riemannZeta_two_mul_nat hk
  have hcast : ((2 * k : ℕ) : ℂ) = 2 * (k : ℂ) := by push_cast; rfl
  rw [hcast, h]
  have hk2 : 1 ≤ 2 * k := by omega
  have hpow : (2 * (Real.pi : ℂ)) ^ (2 * k) =
      2 * ((2 : ℂ) ^ (2 * k - 1) * (Real.pi : ℂ) ^ (2 * k)) := by
    rw [mul_pow]
    have h2 : (2 : ℂ) ^ (2 * k) = 2 * (2 : ℂ) ^ (2 * k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk2, pow_succ']
    rw [h2]
    ring
  rw [hpow]
  have hfac : ((2 * k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hfac]

/-- Concrete Euler even-zeta check at $k = 1$: $\zeta(2) = \pi^2 / 6$. -/
theorem riemannZeta_two_from_bernoulli :
    riemannZeta (2 : ℕ) = (Real.pi : ℂ) ^ 2 / 6 := by
  have h := bernoulliPoly_fourierSeries_evenZeta (k := 1) one_ne_zero
  norm_num [bernoulli_two] at h
  rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num] at h
  rw [h]
  ring

/-- Concrete Euler even-zeta check at $k = 2$: $\zeta(4) = \pi^4 / 90$. -/
theorem riemannZeta_four_from_bernoulli :
    riemannZeta (4 : ℕ) = (Real.pi : ℂ) ^ 4 / 90 := by
  have h := bernoulliPoly_fourierSeries_evenZeta (k := 2) (by decide)
  have hb4 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
  have hfac : ((2 * 2).factorial : ℂ) = 24 := by norm_num
  norm_num [hb4, hfac] at h
  rw [show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num] at h
  rw [h]
  ring

/-- Alternating sign of even Bernoulli numbers: $(-1)^{m+1} B_{2m} > 0$ for all $m \ge 1$. -/
theorem bernoulli_even_sign {m : ℕ} (hm : 1 ≤ m) :
    0 < (-1 : ℝ) ^ (m + 1) * (bernoulli (2 * m) : ℝ) := by
  have hm0 : m ≠ 0 := by omega
  have hzeta := hasSum_zeta_nat hm0
  have hpos : (0 : ℝ) < ∑' n : ℕ, 1 / (n : ℝ) ^ (2 * m) := by
    have hle : (1 : ℝ) / ((1 : ℕ) : ℝ) ^ (2 * m) ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ (2 * m) :=
      hzeta.summable.le_tsum 1 fun n _ ↦ by positivity
    have h1 : (1 : ℝ) / ((1 : ℕ) : ℝ) ^ (2 * m) = 1 := by norm_num
    linarith
  rw [hzeta.tsum_eq] at hpos
  have hcoeff_pos :
      (0 : ℝ) < (2 : ℝ) ^ (2 * m - 1) * Real.pi ^ (2 * m) / ((2 * m).factorial : ℝ) := by
    positivity
  have heq : (-1 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (2 * m - 1) * Real.pi ^ (2 * m) *
      (bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ) =
      ((2 : ℝ) ^ (2 * m - 1) * Real.pi ^ (2 * m) / ((2 * m).factorial : ℝ)) *
        ((-1 : ℝ) ^ (m + 1) * (bernoulli (2 * m) : ℝ)) := by ring
  rw [heq] at hpos
  exact (mul_pos_iff_of_pos_left hcoeff_pos).mp hpos

/-- **Sharp uniform bound for even-order periodic Bernoulli kernels**: for every $m \ge 1$ and
$x \in \mathbb{R}$,
$$|\tilde{B}_{2m}(x)| \le |B_{2m}|.$$ -/
theorem abs_periodicBernoulliKernel_even_le {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    |periodicBernoulliKernel (2 * m) x| ≤ |(bernoulli (2 * m) : ℝ)| := by
  have hm0 : m ≠ 0 := by omega
  have hcos := periodicBernoulliKernel_even_hasSum_cos hm0 x
  have hzeta := hasSum_zeta_nat hm0
  set a : ℝ := 2 * ((2 * m).factorial : ℝ) / (2 * Real.pi) ^ (2 * m)
  have ha_pos : 0 < a := by positivity
  have hbound_sum :
      HasSum (fun n : ℕ ↦ a * (1 / (n : ℝ) ^ (2 * m))) |(bernoulli (2 * m) : ℝ)| := by
    have hmul := hzeta.mul_left a
    have hsign_pos := bernoulli_even_sign hm
    have habs : |(bernoulli (2 * m) : ℝ)| = (-1 : ℝ) ^ (m + 1) * (bernoulli (2 * m) : ℝ) := by
      have h1 : |(-1 : ℝ) ^ (m + 1) * (bernoulli (2 * m) : ℝ)| = |(bernoulli (2 * m) : ℝ)| := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      rw [← h1, abs_of_pos hsign_pos]
    have hm2 : 1 ≤ 2 * m := by omega
    have hpi : Real.pi ^ (2 * m) ≠ 0 := by positivity
    have h2pow : (2 : ℝ) ^ (2 * m) = 2 * (2 : ℝ) ^ (2 * m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm2, pow_succ']
    have h2ne : (2 : ℝ) ^ (2 * m - 1) ≠ 0 := by positivity
    have hfac : ((2 * m).factorial : ℝ) ≠ 0 := by positivity
    have heq : a * ((-1 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (2 * m - 1) * Real.pi ^ (2 * m) *
        (bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ)) =
        |(bernoulli (2 * m) : ℝ)| := by
      rw [habs]
      dsimp only [a]
      rw [mul_pow, h2pow]
      field_simp [hpi, h2ne, hfac]
    rwa [heq] at hmul
  have hterm : ∀ n : ℕ,
      |(-1 : ℝ) ^ (m + 1) * 2 * ((2 * m).factorial : ℝ) / (2 * Real.pi) ^ (2 * m) *
        (1 / (n : ℝ) ^ (2 * m) * Real.cos (2 * Real.pi * n * x))| ≤
      a * (1 / (n : ℝ) ^ (2 * m)) := fun n ↦ by
    have hc_abs :
        |(-1 : ℝ) ^ (m + 1) * 2 * ((2 * m).factorial : ℝ) / (2 * Real.pi) ^ (2 * m)| = a := by
      have heq : (-1 : ℝ) ^ (m + 1) * 2 * ((2 * m).factorial : ℝ) / (2 * Real.pi) ^ (2 * m) =
          (-1 : ℝ) ^ (m + 1) * a := by
        dsimp only [a]; ring
      rw [heq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos ha_pos]
    rw [abs_mul, hc_abs, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ) ^ (2 * m))]
    have hcos_le : |Real.cos (2 * Real.pi * n * x)| ≤ 1 := Real.abs_cos_le_one _
    calc a * (1 / (n : ℝ) ^ (2 * m) * |Real.cos (2 * Real.pi * n * x)|)
        ≤ a * (1 / (n : ℝ) ^ (2 * m) * 1) := by gcongr
      _ = a * (1 / (n : ℝ) ^ (2 * m)) := by rw [mul_one]
  have hnorm_le : ∀ n : ℕ,
      ‖(-1 : ℝ) ^ (m + 1) * 2 * ((2 * m).factorial : ℝ) / (2 * Real.pi) ^ (2 * m) *
        (1 / (n : ℝ) ^ (2 * m) * Real.cos (2 * Real.pi * n * x))‖ ≤
      a * (1 / (n : ℝ) ^ (2 * m)) := fun n ↦ by
    rw [Real.norm_eq_abs]
    exact hterm n
  have hnorm_sum : Summable (fun n : ℕ ↦
      ‖(-1 : ℝ) ^ (m + 1) * 2 * ((2 * m).factorial : ℝ) / (2 * Real.pi) ^ (2 * m) *
        (1 / (n : ℝ) ^ (2 * m) * Real.cos (2 * Real.pi * n * x))‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le hbound_sum.summable
  calc |periodicBernoulliKernel (2 * m) x|
      = ‖∑' n : ℕ, (-1 : ℝ) ^ (m + 1) * 2 * ((2 * m).factorial : ℝ) / (2 * Real.pi) ^ (2 * m) *
          (1 / (n : ℝ) ^ (2 * m) * Real.cos (2 * Real.pi * n * x))‖ := by
        rw [hcos.tsum_eq, Real.norm_eq_abs]
    _ ≤ ∑' n : ℕ, ‖(-1 : ℝ) ^ (m + 1) * 2 * ((2 * m).factorial : ℝ) / (2 * Real.pi) ^ (2 * m) *
          (1 / (n : ℝ) ^ (2 * m) * Real.cos (2 * Real.pi * n * x))‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, a * (1 / (n : ℝ) ^ (2 * m)) :=
        hnorm_sum.tsum_le_tsum hnorm_le hbound_sum.summable
    _ = |(bernoulli (2 * m) : ℝ)| := hbound_sum.tsum_eq

/-! ### Section 4: Order-$m$ Euler–Maclaurin Summation and Stirling's Series -/

private lemma hasDerivAt_iteratedDeriv_of_contDiffAt {f : ℝ → ℝ} {n r : ℕ} {x : ℝ}
    (hf : ContDiffAt ℝ n f x) (hr : r < n) :
    HasDerivAt (iteratedDeriv r f) (iteratedDeriv (r + 1) f x) x := by
  have hsub : ((1 : ℕ) + (r : ℕ) : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by
    exact_mod_cast (show 1 + r ≤ n by omega)
  have hF : ContDiffAt ℝ 1 (iteratedFDeriv ℝ r f) x := hf.iteratedFDeriv_right hsub
  let heval : ContinuousLinearMap (RingHom.id ℝ)
      (ContinuousMultilinearMap ℝ (fun _ : Fin r ↦ ℝ) ℝ) ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin r ↦ ℝ) ℝ (fun _ ↦ (1 : ℝ))
  have hdiff : DifferentiableAt ℝ (iteratedDeriv r f) x := by
    have hcomp : DifferentiableAt ℝ (fun y ↦ heval (iteratedFDeriv ℝ r f y)) x :=
      heval.differentiableAt.comp x (hF.differentiableAt (by simp))
    have hfun : (fun y ↦ heval (iteratedFDeriv ℝ r f y)) = iteratedDeriv r f := by
      funext y
      exact (iteratedDeriv_eq_iteratedFDeriv (n := r) (f := f) (x := y)).symm
    rwa [hfun] at hcomp
  rw [iteratedDeriv_succ]
  exact hdiff.hasDerivAt

private lemma continuousOn_iteratedDeriv_of_contDiffAt {f : ℝ → ℝ} {n : ℕ} {s : Set ℝ}
    (hf : ∀ x ∈ s, ContDiffAt ℝ n f x) :
    ContinuousOn (iteratedDeriv n f) s := fun x hx ↦ by
  have hF : ContDiffAt ℝ 0 (iteratedFDeriv ℝ n f) x :=
    (hf x hx).iteratedFDeriv_right (by simp)
  let heval : ContinuousLinearMap (RingHom.id ℝ)
      (ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ ℝ) ℝ) ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ ℝ) ℝ (fun _ ↦ (1 : ℝ))
  have hcont : ContinuousAt (fun y ↦ heval (iteratedFDeriv ℝ n f y)) x :=
    heval.continuous.continuousAt.comp hF.continuousAt
  have hfun : (fun y ↦ heval (iteratedFDeriv ℝ n f y)) = iteratedDeriv n f := by
    funext y
    exact (iteratedDeriv_eq_iteratedFDeriv (n := n) (f := f) (x := y)).symm
  rw [hfun] at hcont
  exact hcont.continuousWithinAt

private lemma sum_Icc_two_even_bernoulli {m : ℕ} (g : ℕ → ℝ) :
    ∑ r ∈ Finset.Icc 2 (2 * m),
      ((-1 : ℝ) ^ r * (bernoulli r : ℝ) / (r.factorial : ℝ)) * g r =
    ∑ k ∈ Finset.Icc 1 m,
      ((bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ)) * g (2 * k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero =>
      simp only [Nat.reduceAdd, mul_one, Finset.Icc_self, Finset.sum_singleton]
      norm_num
    | succ m =>
      have hsplit : Finset.Icc 2 (2 * (m + 2)) =
          insert (2 * (m + 2)) (insert (2 * (m + 1) + 1) (Finset.Icc 2 (2 * (m + 1)))) := by
        ext r
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have h1 : 2 * (m + 2) ∉ insert (2 * (m + 1) + 1) (Finset.Icc 2 (2 * (m + 1))) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have h2 : 2 * (m + 1) + 1 ∉ Finset.Icc 2 (2 * (m + 1)) := by
        simp only [Finset.mem_Icc]; omega
      have hIcc_succ : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hmem : m + 2 ∉ Finset.Icc 1 (m + 1) := by simp
      rw [hsplit, Finset.sum_insert h1, Finset.sum_insert h2, hIcc_succ, Finset.sum_insert hmem, ih]
      have hzero : bernoulli (2 * (m + 1) + 1) = 0 :=
        bernoulli_eq_zero_of_odd ⟨m + 1, rfl⟩ (by omega)
      have heven_sign : (-1 : ℝ) ^ (2 * (m + 2)) = 1 := by
        rw [pow_mul]; norm_num
      simp [hzero, heven_sign]

/-- **Full order-$m$ Euler–Maclaurin summation formula with exact remainder**: for every
$m \ge 1$, integers $a \le b$, and $f : \mathbb{R} \to \mathbb{R}$ which is $C^{2m}$ at every
point of $[a, b]$,
$$\sum_{n = a}^{b} f(n) = \int_a^b f(x)\,dx + \frac{f(a) + f(b)}{2}
  + \sum_{k = 1}^{m} \frac{B_{2k}}{(2k)!}\bigl(f^{(2k-1)}(b) - f^{(2k-1)}(a)\bigr)
  - \frac{1}{(2m)!} \int_a^b \tilde{B}_{2m}(x) f^{(2m)}(x)\,dx.$$ -/
theorem eulerMaclaurin_exact_remainder {f : ℝ → ℝ} {m : ℕ} (hm : 1 ≤ m) {a b : ℤ}
    (hab : a ≤ b)
    (hf : ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ), ContDiffAt ℝ (2 * m) f x) :
    ∑ n ∈ Finset.Icc a b, f n =
      (∫ x in (a : ℝ)..(b : ℝ), f x) + (f a + f b) / 2 +
      ∑ k ∈ Finset.Icc 1 m,
        ((bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ)) *
          (iteratedDeriv (2 * k - 1) f b - iteratedDeriv (2 * k - 1) f a) -
      (((2 * m).factorial : ℝ))⁻¹ *
        ∫ x in (a : ℝ)..(b : ℝ),
          periodicBernoulliKernel (2 * m) x * iteratedDeriv (2 * m) f x := by
  have hIcc : Finset.Icc a b = insert a (Finset.Ioc a b) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
  rw [hIcc, Finset.sum_insert (by simp)]
  have hem := Asymptotics.sum_Ioc_euler_maclaurin_derivChain
    (D := fun r ↦ iteratedDeriv r f) (m := 2 * m) (by omega) hab
    (fun r hr x hx ↦ hasDerivAt_iteratedDeriv_of_contDiffAt (hf x hx) hr)
    (continuousOn_iteratedDeriv_of_contDiffAt hf)
  simp only [iteratedDeriv_zero] at hem
  rw [hem]
  have hsum :
      ∑ r ∈ Finset.Icc 2 (2 * m),
        ((-1 : ℝ) ^ r * (bernoulli r : ℝ) / (r.factorial : ℝ)) *
          (iteratedDeriv (r - 1) f b - iteratedDeriv (r - 1) f a) =
      ∑ k ∈ Finset.Icc 1 m,
        ((bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ)) *
          (iteratedDeriv (2 * k - 1) f b - iteratedDeriv (2 * k - 1) f a) :=
    sum_Icc_two_even_bernoulli (fun r ↦ iteratedDeriv (r - 1) f b - iteratedDeriv (r - 1) f a)
  rw [hsum]
  have hrem_sign : (-1 : ℝ) ^ (2 * m + 1) / ((2 * m).factorial : ℝ) =
      -(((2 * m).factorial : ℝ))⁻¹ := by
    rw [pow_succ, pow_mul]
    norm_num
    ring
  rw [hrem_sign]
  simp only [periodicBernoulliKernel_eq_asymptotics]
  ring

/-- Global $C^{2m}$ corollary of `eulerMaclaurin_exact_remainder`. -/
theorem eulerMaclaurin_exact_remainder_of_contDiff {f : ℝ → ℝ} {m : ℕ} (hm : 1 ≤ m) {a b : ℤ}
    (hab : a ≤ b) (hf : ContDiff ℝ (2 * m) f) :
    ∑ n ∈ Finset.Icc a b, f n =
      (∫ x in (a : ℝ)..(b : ℝ), f x) + (f a + f b) / 2 +
      ∑ k ∈ Finset.Icc 1 m,
        ((bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ)) *
          (iteratedDeriv (2 * k - 1) f b - iteratedDeriv (2 * k - 1) f a) -
      (((2 * m).factorial : ℝ))⁻¹ *
        ∫ x in (a : ℝ)..(b : ℝ),
          periodicBernoulliKernel (2 * m) x * iteratedDeriv (2 * m) f x :=
  eulerMaclaurin_exact_remainder hm hab fun _ _ ↦ hf.contDiffAt

/-- **Sharp remainder bound** for the order-$m$ Euler–Maclaurin formula using
$|\tilde{B}_{2m}(x)| \le |B_{2m}|$:
$$\left|\frac{1}{(2m)!} \int_a^b \tilde{B}_{2m}(x) f^{(2m)}(x)\,dx\right|
  \le \frac{|B_{2m}|}{(2m)!} \int_a^b |f^{(2m)}(x)|\,dx.$$ -/
theorem abs_eulerMaclaurin_remainder_le {f : ℝ → ℝ} {m : ℕ} (hm : 1 ≤ m) {a b : ℤ}
    (hab : a ≤ b)
    (hf : ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ), ContDiffAt ℝ (2 * m) f x) :
    |(((2 * m).factorial : ℝ))⁻¹ *
        ∫ x in (a : ℝ)..(b : ℝ),
          periodicBernoulliKernel (2 * m) x * iteratedDeriv (2 * m) f x| ≤
      (|(bernoulli (2 * m) : ℝ)| / ((2 * m).factorial : ℝ)) *
        ∫ x in (a : ℝ)..(b : ℝ), |iteratedDeriv (2 * m) f x| := by
  have habR : (a : ℝ) ≤ (b : ℝ) := Int.cast_le.mpr hab
  have hcontD : ContinuousOn (iteratedDeriv (2 * m) f) (Set.Icc (a : ℝ) (b : ℝ)) :=
    continuousOn_iteratedDeriv_of_contDiffAt hf
  have hcontB : Continuous (periodicBernoulliKernel (2 * m)) :=
    continuous_periodicBernoulliKernel (by omega)
  have hint_abs :
      IntervalIntegrable (fun x ↦ |iteratedDeriv (2 * m) f x|) volume (a : ℝ) (b : ℝ) :=
    (continuous_abs.comp_continuousOn hcontD).intervalIntegrable_of_Icc habR
  have hfac_nonneg : (0 : ℝ) ≤ (((2 * m).factorial : ℝ))⁻¹ := by positivity
  rw [abs_mul, abs_of_nonneg hfac_nonneg]
  have hint_le :
      |∫ x in (a : ℝ)..(b : ℝ),
          periodicBernoulliKernel (2 * m) x * iteratedDeriv (2 * m) f x| ≤
      |(bernoulli (2 * m) : ℝ)| *
        ∫ x in (a : ℝ)..(b : ℝ), |iteratedDeriv (2 * m) f x| := by
    calc |∫ x in (a : ℝ)..(b : ℝ),
            periodicBernoulliKernel (2 * m) x * iteratedDeriv (2 * m) f x|
        ≤ ∫ x in (a : ℝ)..(b : ℝ),
            |periodicBernoulliKernel (2 * m) x * iteratedDeriv (2 * m) f x| := by
          simpa [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_integral_norm
              (f := fun x ↦ periodicBernoulliKernel (2 * m) x * iteratedDeriv (2 * m) f x) habR
      _ ≤ ∫ x in (a : ℝ)..(b : ℝ),
            |(bernoulli (2 * m) : ℝ)| * |iteratedDeriv (2 * m) f x| := by
          refine intervalIntegral.integral_mono_on habR
            (continuous_abs.comp_continuousOn (hcontB.continuousOn.mul hcontD)
              |>.intervalIntegrable_of_Icc habR)
            (hint_abs.const_mul _) fun x _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (abs_periodicBernoulliKernel_even_le hm x)
            (abs_nonneg _)
      _ = |(bernoulli (2 * m) : ℝ)| *
            ∫ x in (a : ℝ)..(b : ℝ), |iteratedDeriv (2 * m) f x| :=
          intervalIntegral.integral_const_mul _ _
  calc (((2 * m).factorial : ℝ))⁻¹ *
        |∫ x in (a : ℝ)..(b : ℝ),
            periodicBernoulliKernel (2 * m) x * iteratedDeriv (2 * m) f x|
      ≤ (((2 * m).factorial : ℝ))⁻¹ *
          (|(bernoulli (2 * m) : ℝ)| *
            ∫ x in (a : ℝ)..(b : ℝ), |iteratedDeriv (2 * m) f x|) :=
        mul_le_mul_of_nonneg_left hint_le hfac_nonneg
    _ = (|(bernoulli (2 * m) : ℝ)| / ((2 * m).factorial : ℝ)) *
          ∫ x in (a : ℝ)..(b : ℝ), |iteratedDeriv (2 * m) f x| := by ring

private lemma iteratedDeriv_log_of_pos {r : ℕ} (hr : 1 ≤ r) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv r Real.log x =
      (-1 : ℝ) ^ (r - 1) * ((r - 1).factorial : ℝ) / x ^ r := by
  induction r generalizing x with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero =>
      simp only [Nat.reduceAdd, iteratedDeriv_one, Real.deriv_log, tsub_self, pow_zero,
        Nat.factorial_zero, Nat.cast_one, mul_one, pow_one, one_div]
    | succ r =>
      have hsucc : iteratedDeriv (r + 1) Real.log =ᶠ[𝓝 x]
          fun y : ℝ ↦ (-1 : ℝ) ^ r * (r.factorial : ℝ) / y ^ (r + 1) := by
        filter_upwards [eventually_gt_nhds hx] with y hy
        simpa using ih (by omega) hy
      rw [iteratedDeriv_succ, hsucc.deriv_eq]
      have hd : HasDerivAt (fun y : ℝ ↦ (-1 : ℝ) ^ r * (r.factorial : ℝ) / y ^ (r + 1))
          ((-1 : ℝ) ^ (r + 1) * ((r + 1).factorial : ℝ) / x ^ (r + 2)) x := by
        have hpow : HasDerivAt (fun y : ℝ ↦ (y ^ (r + 1))⁻¹)
            (-((r + 1 : ℕ) * x ^ r) / (x ^ (r + 1)) ^ 2) x :=
          (hasDerivAt_pow (r + 1) x).inv (pow_ne_zero _ hx.ne')
        have hmul := hpow.const_mul ((-1 : ℝ) ^ r * (r.factorial : ℝ))
        have hfun : (fun y : ℝ ↦ (-1 : ℝ) ^ r * (r.factorial : ℝ) * (y ^ (r + 1))⁻¹) =
            (fun y : ℝ ↦ (-1 : ℝ) ^ r * (r.factorial : ℝ) / y ^ (r + 1)) := by
          funext y; rw [div_eq_mul_inv]
        rw [hfun] at hmul
        convert hmul using 1
        rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
        have hx0 : x ≠ 0 := hx.ne'
        field_simp [hx0]
        ring
      exact hd.deriv

private lemma sum_Icc_log_eq_sub_factorial {n N : ℕ} (hn : 1 ≤ n) (hN : n ≤ N) :
    ∑ j ∈ Finset.Icc (n : ℤ) (N : ℤ), Real.log (j : ℝ) =
      Real.log (N.factorial : ℝ) - Real.log (n.factorial : ℝ) + Real.log (n : ℝ) := by
  have hcast :
      ∑ j ∈ Finset.Icc (n : ℤ) (N : ℤ), Real.log (j : ℝ) =
      ∑ j ∈ Finset.Icc n N, Real.log (j : ℝ) := by
    refine Finset.sum_bij (fun (j : ℤ) _ ↦ j.toNat) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Icc] at hj ⊢
      omega
    · intro j₁ hj₁ j₂ hj₂ h
      simp only [Finset.mem_Icc] at hj₁ hj₂
      omega
    · intro k hk
      refine ⟨(k : ℤ), ?_, by simp⟩
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      have hj0 : 0 ≤ j := by omega
      have : ((j.toNat : ℕ) : ℝ) = (j : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hj0
      rw [this]
  rw [hcast]
  have hlog_fac : ∀ k : ℕ, Real.log (k.factorial : ℝ) = ∑ j ∈ Finset.Icc 1 k, Real.log (j : ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ← ih, Nat.factorial_succ, Nat.cast_mul,
        Real.log_mul (by positivity) (by positivity)]
  rw [hlog_fac N, hlog_fac n]
  have hsplit : Finset.Icc 1 N = Finset.Icc 1 n ∪ Finset.Icc (n + 1) N := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 n) (Finset.Icc (n + 1) N) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_Icc] at hj1 hj2
    omega
  have hIcc_n : Finset.Icc n N = insert n (Finset.Icc (n + 1) N) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_union hdisj, hIcc_n, Finset.sum_insert (by simp)]
  ring

private lemma integral_inv_pow_even {m : ℕ} (hm : 1 ≤ m) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in a..b, (1 : ℝ) / x ^ (2 * m) =
      ((2 * m - 1 : ℝ) * a ^ (2 * m - 1))⁻¹ - ((2 * m - 1 : ℝ) * b ^ (2 * m - 1))⁻¹ := by
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1 : (2 * m - 1 : ℝ) ≠ 0 := by linarith
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ ↦ -((2 * m - 1 : ℝ) * x ^ (2 * m - 1))⁻¹)
    (f' := fun x : ℝ ↦ (1 : ℝ) / x ^ (2 * m))
    (a := a) (b := b)
    (fun x hx ↦ by
      rw [Set.uIcc_of_le hab] at hx
      have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
      have hpow : HasDerivAt (fun y : ℝ ↦ (2 * m - 1 : ℝ) * y ^ (2 * m - 1))
          ((2 * m - 1 : ℝ) * ((2 * m - 1 : ℕ) * x ^ (2 * m - 1 - 1))) x :=
        (hasDerivAt_pow (2 * m - 1) x).const_mul (2 * m - 1 : ℝ)
      have hinv := (hpow.inv (mul_ne_zero hm1 (pow_ne_zero _ hxpos.ne'))).neg
      convert hinv using 1
      have hnat : ((2 * m - 1 : ℕ) : ℝ) = (2 * m - 1 : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      have hx0 : x ≠ 0 := hxpos.ne'
      have hpow_eq : x ^ (2 * m - 1 - 1) * x ^ (2 * m) = (x ^ (2 * m - 1)) ^ 2 := by
        rw [← pow_add, ← pow_mul]
        congr 1
        omega
      rw [hnat]
      field_simp [hm1, hx0]
      linarith [hpow_eq])
    (by
      refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
      intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
      exact (continuousAt_const.div ((continuous_pow (2 * m)).continuousAt)
        (pow_ne_zero _ hxpos.ne')).continuousWithinAt)
  rw [hFTC]
  ring

private lemma tendsto_log_factorial_sub_main :
    Tendsto (fun N : ℕ ↦
      Real.log (N.factorial : ℝ) -
        ((N : ℝ) * Real.log (N : ℝ) - (N : ℝ) + Real.log (N : ℝ) / 2))
      atTop (𝓝 (Real.log (2 * Real.pi) / 2)) := by
  have hst := Stirling.tendsto_stirlingSeq_sqrt_pi
  have hlog : Tendsto (fun N : ℕ ↦ Real.log (Stirling.stirlingSeq N)) atTop
      (𝓝 (Real.log (Real.sqrt Real.pi))) :=
    (Real.continuousAt_log (Real.sqrt_ne_zero'.mpr Real.pi_pos)).tendsto.comp hst
  have hadd : Tendsto (fun N : ℕ ↦ Real.log (Stirling.stirlingSeq N) + Real.log 2 / 2) atTop
      (𝓝 (Real.log (Real.sqrt Real.pi) + Real.log 2 / 2)) :=
    hlog.add tendsto_const_nhds
  have hlim : Real.log (Real.sqrt Real.pi) + Real.log 2 / 2 = Real.log (2 * Real.pi) / 2 := by
    rw [Real.log_sqrt Real.pi_pos.le, Real.log_mul (by positivity) Real.pi_pos.ne']
    ring
  rw [hlim] at hadd
  refine hadd.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  rw [Stirling.log_stirlingSeq_formula N, Real.log_mul (by positivity) hNpos.ne',
    Real.log_div hNpos.ne' (Real.exp_ne_zero 1), Real.log_exp]
  ring

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun N ↦ ∑ i ∈ s, f i N) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd := h1.add h2
    rw [add_zero] at hadd
    exact hadd.congr fun N ↦ (Finset.sum_insert ha).symm

/-- **Order-$m$ Stirling asymptotic expansion for $\log(n!)$ with sharp error bound**:
for every $m \ge 1$ and $n \ge 1$,
$$\left|\log(n!) - \left(n \log n - n + \frac{\log(2\pi n)}{2}
  + \sum_{k = 1}^{m} \frac{B_{2k}}{2k (2k - 1) n^{2k - 1}}\right)\right|
  \le \frac{|B_{2m}|}{2m (2m - 1) n^{2m - 1}}.$$ -/
theorem stirling_log_factorial_expansion {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    |Real.log (n.factorial : ℝ) -
        ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + Real.log (2 * Real.pi * (n : ℝ)) / 2 +
          ∑ k ∈ Finset.Icc 1 m,
            (bernoulli (2 * k) : ℝ) /
              ((2 * k : ℝ) * (2 * k - 1 : ℝ) * (n : ℝ) ^ (2 * k - 1)))| ≤
      |(bernoulli (2 * m) : ℝ)| /
        ((2 * m : ℝ) * (2 * m - 1 : ℝ) * (n : ℝ) ^ (2 * m - 1)) := by
  set C : ℝ := |(bernoulli (2 * m) : ℝ)| /
    ((2 * m : ℝ) * (2 * m - 1 : ℝ) * (n : ℝ) ^ (2 * m - 1))
  set g : ℕ → ℝ := fun N ↦
    Real.log (N.factorial : ℝ) -
      ((N : ℝ) * Real.log (N : ℝ) - (N : ℝ) + Real.log (N : ℝ) / 2)
  set S : ℕ → ℝ := fun N ↦
    ∑ k ∈ Finset.Icc 1 m,
      (bernoulli (2 * k) : ℝ) /
        ((2 * k : ℝ) * (2 * k - 1 : ℝ) * (N : ℝ) ^ (2 * k - 1))
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hS_tendsto : Tendsto S atTop (𝓝 0) := by
    refine tendsto_finset_sum_zero (Finset.Icc 1 m) _ fun k hk ↦ ?_
    simp only [Finset.mem_Icc] at hk
    have hpow : Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ (2 * k - 1))⁻¹) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun x : ℝ ↦ x ^ (2 * k - 1)) atTop atTop :=
        tendsto_pow_atTop (by omega)
      exact tendsto_inv_atTop_zero.comp (h2.comp h1)
    have hmul := hpow.const_mul ((bernoulli (2 * k) : ℝ) / ((2 * k : ℝ) * (2 * k - 1 : ℝ)))
    rw [mul_zero] at hmul
    refine hmul.congr fun N ↦ ?_
    simp only [div_eq_mul_inv, mul_inv, mul_assoc]
  have hmain_tendsto :
      Tendsto (fun N : ℕ ↦ |g n - S n - g N + S N|) atTop
        (𝓝 |g n - S n - Real.log (2 * Real.pi) / 2 + 0|) := by
    have h1 : Tendsto (fun N : ℕ ↦ g n - S n - g N + S N) atTop
        (𝓝 (g n - S n - Real.log (2 * Real.pi) / 2 + 0)) :=
      ((tendsto_const_nhds.sub tendsto_log_factorial_sub_main).add hS_tendsto)
    exact continuous_abs.continuousAt.tendsto.comp h1
  have heventually : ∀ᶠ N : ℕ in atTop, |g n - S n - g N + S N| ≤ C := by
    filter_upwards [eventually_ge_atTop n] with N hN
    have hN1 : 1 ≤ N := le_trans hn hN
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hleR : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
    have hf_smooth : ∀ x ∈ Set.Icc (((n : ℤ) : ℝ)) (((N : ℤ) : ℝ)),
        ContDiffAt ℝ (2 * m) Real.log x := fun x hx ↦ by
      have hxpos : 0 < x := lt_of_lt_of_le hn_pos (by simpa using hx.1)
      exact Real.contDiffAt_log.mpr hxpos.ne'
    have hem := eulerMaclaurin_exact_remainder hm (a := (n : ℤ)) (b := (N : ℤ))
      (Int.ofNat_le.mpr hN) hf_smooth
    simp only [Int.cast_natCast] at hem
    have hsum_log : ∑ j ∈ Finset.Icc (n : ℤ) (N : ℤ), Real.log (j : ℝ) =
        Real.log (N.factorial : ℝ) - Real.log (n.factorial : ℝ) + Real.log (n : ℝ) :=
      sum_Icc_log_eq_sub_factorial hn hN
    rw [hsum_log, integral_log] at hem
    have hterms :
        ∑ k ∈ Finset.Icc 1 m,
          ((bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ)) *
            (iteratedDeriv (2 * k - 1) Real.log (N : ℝ) -
              iteratedDeriv (2 * k - 1) Real.log (n : ℝ)) =
        S N - S n := by
      dsimp only [S]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_Icc] at hk
      rw [iteratedDeriv_log_of_pos (by omega) hN_pos,
        iteratedDeriv_log_of_pos (by omega) hn_pos]
      have hsign : (-1 : ℝ) ^ (2 * k - 1 - 1) = 1 := by
        have heven : 2 * k - 1 - 1 = 2 * (k - 1) := by omega
        rw [heven, pow_mul]; norm_num
      have hfac : ((2 * k).factorial : ℝ) =
          (2 * k : ℝ) * (2 * k - 1 : ℝ) * ((2 * k - 1 - 1).factorial : ℝ) := by
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have hnat : (2 * (j + 1)).factorial =
            (2 * (j + 1)) * (2 * j + 1) * (2 * j).factorial := by
          have : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
          rw [this, Nat.factorial_succ, Nat.factorial_succ]
          ring
        have hsub : 2 * (j + 1) - 1 - 1 = 2 * j := by omega
        rw [hsub, hnat]
        push_cast
        ring
      have hfac0 : ((2 * k - 1 - 1).factorial : ℝ) ≠ 0 := by positivity
      have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
      have hk2 : (2 * k : ℝ) ≠ 0 := by linarith
      have hk21 : (2 * k - 1 : ℝ) ≠ 0 := by linarith
      rw [hsign, one_mul, hfac]
      field_simp [hfac0, hk2, hk21, hN_pos.ne', hn_pos.ne']
    rw [hterms] at hem
    have hident : g n - S n - g N + S N =
        (((2 * m).factorial : ℝ))⁻¹ *
          ∫ x in (n : ℝ)..(N : ℝ),
            periodicBernoulliKernel (2 * m) x * iteratedDeriv (2 * m) Real.log x := by
      dsimp only [g]
      linarith
    rw [hident]
    have hrem := abs_eulerMaclaurin_remainder_le hm (a := (n : ℤ)) (b := (N : ℤ))
      (Int.ofNat_le.mpr hN) hf_smooth
    simp only [Int.cast_natCast] at hrem
    have hint_eq :
        ∫ x in (n : ℝ)..(N : ℝ), |iteratedDeriv (2 * m) Real.log x| =
        ((2 * m - 1).factorial : ℝ) * ∫ x in (n : ℝ)..(N : ℝ), (1 : ℝ) / x ^ (2 * m) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le hleR] at hx
      have hxpos : 0 < x := lt_of_lt_of_le hn_pos hx.1
      rw [iteratedDeriv_log_of_pos (by omega) hxpos, abs_div, abs_mul, abs_pow, abs_neg,
        abs_one, one_pow, one_mul,
        abs_of_pos (by positivity : (0 : ℝ) < ((2 * m - 1).factorial : ℝ)),
        abs_of_pos (pow_pos hxpos _)]
      ring
    rw [hint_eq, integral_inv_pow_even hm hn_pos hleR] at hrem
    have hfac2m : ((2 * m).factorial : ℝ) = (2 * m : ℝ) * ((2 * m - 1).factorial : ℝ) := by
      have h1 : 2 * m = (2 * m - 1) + 1 := by omega
      have hnat : (2 * m).factorial = (2 * m) * (2 * m - 1).factorial := by
        conv_lhs => rw [h1, Nat.factorial_succ]
        rw [← h1]
      rw [hnat, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    have hm1_pos : (0 : ℝ) < (2 * m - 1 : ℝ) := by linarith
    have hsub_le :
        ((2 * m - 1 : ℝ) * (n : ℝ) ^ (2 * m - 1))⁻¹ -
          ((2 * m - 1 : ℝ) * (N : ℝ) ^ (2 * m - 1))⁻¹ ≤
        ((2 * m - 1 : ℝ) * (n : ℝ) ^ (2 * m - 1))⁻¹ := by
      have hnonneg : 0 ≤ ((2 * m - 1 : ℝ) * (N : ℝ) ^ (2 * m - 1))⁻¹ := by positivity
      linarith
    have hcoeff_nonneg :
        0 ≤ (|(bernoulli (2 * m) : ℝ)| / ((2 * m).factorial : ℝ)) *
          ((2 * m - 1).factorial : ℝ) := by positivity
    calc |(((2 * m).factorial : ℝ))⁻¹ *
            ∫ x in (n : ℝ)..(N : ℝ),
              periodicBernoulliKernel (2 * m) x * iteratedDeriv (2 * m) Real.log x|
        ≤ (|(bernoulli (2 * m) : ℝ)| / ((2 * m).factorial : ℝ)) *
            (((2 * m - 1).factorial : ℝ) *
              (((2 * m - 1 : ℝ) * (n : ℝ) ^ (2 * m - 1))⁻¹ -
                ((2 * m - 1 : ℝ) * (N : ℝ) ^ (2 * m - 1))⁻¹)) := hrem
      _ = ((|(bernoulli (2 * m) : ℝ)| / ((2 * m).factorial : ℝ)) *
            ((2 * m - 1).factorial : ℝ)) *
            (((2 * m - 1 : ℝ) * (n : ℝ) ^ (2 * m - 1))⁻¹ -
              ((2 * m - 1 : ℝ) * (N : ℝ) ^ (2 * m - 1))⁻¹) := by ring
      _ ≤ ((|(bernoulli (2 * m) : ℝ)| / ((2 * m).factorial : ℝ)) *
            ((2 * m - 1).factorial : ℝ)) *
            ((2 * m - 1 : ℝ) * (n : ℝ) ^ (2 * m - 1))⁻¹ :=
          mul_le_mul_of_nonneg_left hsub_le hcoeff_nonneg
      _ = C := by
          dsimp only [C]
          rw [hfac2m]
          have hfac0 : ((2 * m - 1).factorial : ℝ) ≠ 0 := by positivity
          have hm2 : (2 * m : ℝ) ≠ 0 := by linarith
          have hm1 : (2 * m - 1 : ℝ) ≠ 0 := hm1_pos.ne'
          field_simp [hfac0, hm2, hm1, hn_pos.ne']
  have hlim_le : |g n - S n - Real.log (2 * Real.pi) / 2 + 0| ≤ C :=
    le_of_tendsto hmain_tendsto heventually
  have hEq :
      Real.log (n.factorial : ℝ) -
        ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + Real.log (2 * Real.pi * (n : ℝ)) / 2 + S n) =
      g n - S n - Real.log (2 * Real.pi) / 2 + 0 := by
    dsimp only [g]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [Real.log_mul (by positivity : (2 * Real.pi : ℝ) ≠ 0) hn_pos.ne']
    ring
  rw [hEq]
  exact hlim_le

/-- **Order-$m$ Stirling asymptotic expansion for $\log \Gamma(n + 1)$**: immediate corollary
of `stirling_log_factorial_expansion` via $\Gamma(n + 1) = n!$. -/
theorem stirling_log_gamma_nat_expansion {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    |Real.log (Real.Gamma ((n + 1 : ℕ) : ℝ)) -
        ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + Real.log (2 * Real.pi * (n : ℝ)) / 2 +
          ∑ k ∈ Finset.Icc 1 m,
            (bernoulli (2 * k) : ℝ) /
              ((2 * k : ℝ) * (2 * k - 1 : ℝ) * (n : ℝ) ^ (2 * k - 1)))| ≤
      |(bernoulli (2 * m) : ℝ)| /
        ((2 * m : ℝ) * (2 * m - 1 : ℝ) * (n : ℝ) ^ (2 * m - 1)) := by
  rw [Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]
  exact stirling_log_factorial_expansion hm hn

/-! ### Section 5: von Staudt–Clausen Exact Denominator Congruence -/

private lemma rat_den_dvd_of_mul_eq_int {q : ℚ} {P : ℕ} {z : ℤ} (h : (P : ℚ) * q = z) :
    q.den ∣ P := by
  have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  rw [hq] at h
  have hintQ : ((P : ℤ) * q.num : ℚ) = (z * (q.den : ℤ) : ℚ) := by
    have := congr_arg (· * (q.den : ℚ)) h
    push_cast
    field_simp [hden0] at this ⊢
    linarith
  have hint : (P : ℤ) * q.num = z * (q.den : ℤ) := by exact_mod_cast hintQ
  have hdvd_mul : (q.den : ℤ) ∣ (P : ℤ) * q.num := ⟨z, by linarith⟩
  have hcop : IsCoprime (q.den : ℤ) q.num := by
    have hnat : Nat.Coprime q.den q.num.natAbs := q.reduced.symm
    have h1 : IsCoprime (q.den : ℤ) (q.num.natAbs : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr hnat
    rcases Int.natAbs_eq q.num with hpos | hneg
    · rwa [← hpos] at h1
    · rw [hneg]
      exact h1.neg_right
  have hdvd_int : (q.den : ℤ) ∣ (P : ℤ) := hcop.dvd_of_dvd_mul_right hdvd_mul
  exact Int.ofNat_dvd.mp hdvd_int

private lemma squarefree_prod_primes (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have hp_prime : p.Prime := hs p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq ↦ hs q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq ↦
        (Nat.coprime_primes hp_prime (hs_prime q hq)).mpr (fun heq ↦ hp (heq ▸ hq))
    exact Nat.squarefree_mul_iff.mpr ⟨hcop, hp_prime.squarefree, ih hs_prime⟩

/-- **von Staudt–Clausen exact denominator congruence**: for every $k \in \mathbb{N}$,
1. $B_{2k} + \sum_{p \text{ prime},\, (p-1) \mid 2k} \frac{1}{p} \in \mathbb{Z}$, and
2. the reduced denominator of $B_{2k}$ equals the exact product
   $\prod_{p \text{ prime},\, (p-1) \mid 2k} p$. -/
theorem vonStaudtClausen_denominator_congruence (k : ℕ) :
    (∃ m : ℤ,
      bernoulli (2 * k) +
        ∑ p ∈ (Finset.range (2 * k + 2)).filter (fun p ↦ p.Prime ∧ p - 1 ∣ 2 * k),
          (1 : ℚ) / p = m) ∧
    (bernoulli (2 * k)).den =
      ∏ p ∈ (Finset.range (2 * k + 2)).filter (fun p ↦ p.Prime ∧ p - 1 ∣ 2 * k), p := by
  set S : Finset ℕ := (Finset.range (2 * k + 2)).filter (fun p ↦ p.Prime ∧ p - 1 ∣ 2 * k)
  have hcong : ∃ m : ℤ, bernoulli (2 * k) + ∑ p ∈ S, (1 : ℚ) / p = m := by
    rcases Bernoulli.vonStaudt_clausen k with ⟨m, hm⟩
    exact ⟨m, hm.symm⟩
  refine ⟨hcong, ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hS : S = ∅ := by
      ext p
      simp only [S, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
      rintro ⟨hp2, hp_prime, _⟩
      have := hp_prime.two_le
      omega
    rw [hS]
    simp [bernoulli_zero]
  · set P : ℕ := ∏ p ∈ S, p
    have hP_dvd : P ∣ (bernoulli (2 * k)).den := by
      have hpair : (S : Set ℕ).Pairwise (fun p q ↦ IsCoprime (p : ℤ) (q : ℤ)) := by
        intro p hp q hq hpq
        have hp' : p.Prime := (Finset.mem_filter.mp hp).2.1
        have hq' : q.Prime := (Finset.mem_filter.mp hq).2.1
        exact Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp' hq').mpr hpq)
      have heach : ∀ p ∈ S, (p : ℤ) ∣ ((bernoulli (2 * k)).den : ℤ) := fun p hp ↦ by
        rcases (Finset.mem_filter.mp hp).2 with ⟨hp_prime, hdiv⟩
        have : Fact p.Prime := ⟨hp_prime⟩
        exact Int.ofNat_dvd.mpr (Bernoulli.dvd_den_bernoulli hk hdiv)
      have hprod_int : (∏ p ∈ S, (p : ℤ)) ∣ ((bernoulli (2 * k)).den : ℤ) :=
        Finset.prod_dvd_of_coprime hpair heach
      rw [← Nat.cast_prod] at hprod_int
      exact Int.ofNat_dvd.mp hprod_int
    have hden_dvd : (bernoulli (2 * k)).den ∣ P := by
      rcases hcong with ⟨m, hm⟩
      have hB : bernoulli (2 * k) = (m : ℚ) - ∑ p ∈ S, (1 : ℚ) / p := by linarith
      set z : ℤ := (P : ℤ) * m - ∑ p ∈ S, ((P / p : ℕ) : ℤ)
      have hmul : (P : ℚ) * bernoulli (2 * k) = (z : ℚ) := by
        rw [hB, mul_sub, Finset.mul_sum]
        have hterm : ∑ p ∈ S, (P : ℚ) * ((1 : ℚ) / p) =
            ∑ p ∈ S, ((P / p : ℕ) : ℚ) := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2.1
          have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
          have hdvd : p ∣ P := Finset.dvd_prod_of_mem id hp
          have hPeq : (P : ℚ) = ((P / p : ℕ) : ℚ) * (p : ℚ) := by
            exact_mod_cast (Nat.div_mul_cancel hdvd).symm
          rw [hPeq]
          field_simp [hp0]
        rw [hterm]
        dsimp only [z]
        push_cast
        rfl
      exact rat_den_dvd_of_mul_eq_int hmul
    exact Nat.dvd_antisymm hden_dvd hP_dvd

/-- Exact prime-product formula for the reduced denominator of $B_{2k}$. -/
theorem bernoulli_even_den_eq_prod (k : ℕ) :
    (bernoulli (2 * k)).den =
      ∏ p ∈ (Finset.range (2 * k + 2)).filter (fun p ↦ p.Prime ∧ p - 1 ∣ 2 * k), p :=
  (vonStaudtClausen_denominator_congruence k).2

/-- The reduced denominator of every even-index Bernoulli number $B_{2k}$ is squarefree. -/
theorem squarefree_bernoulli_even_den (k : ℕ) :
    Squarefree (bernoulli (2 * k)).den := by
  rw [bernoulli_even_den_eq_prod k]
  exact squarefree_prod_primes _ fun p hp ↦ (Finset.mem_filter.mp hp).2.1

/-- Concrete von Staudt–Clausen witness at $k = 1$: $\mathrm{den}(B_2) = 6$. -/
theorem bernoulli_two_den : (bernoulli 2).den = 6 := by
  rw [bernoulli_two]
  norm_num

/-- Concrete von Staudt–Clausen witness at $k = 2$: $\mathrm{den}(B_4) = 30$. -/
theorem bernoulli_four_den : (bernoulli 4).den = 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
  norm_num

/-- Concrete von Staudt–Clausen witness at $k = 3$: $\mathrm{den}(B_6) = 42$. -/
theorem bernoulli_six_den : (bernoulli 6).den = 42 := by
  have h := bernoulli_even_den_eq_prod 3
  have hS : (Finset.range (2 * 3 + 2)).filter (fun p ↦ p.Prime ∧ p - 1 ∣ 2 * 3) = {2, 3, 7} := by
    decide
  rw [hS] at h
  simpa using h

end

end PaperLib.NumberTheory.BernoulliEulerMaclaurin
