module

public import PaperLib.Analysis.Approximation.LegendreProjection
public import PaperLib.Analysis.OrthogonalPolynomials.MehlerHeine
public import PaperLib.Analysis.SpecialFunctions.ModifiedSphericalBessel

import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.AdditionTheorem
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Legendre Secant Polynomials, Endpoint Derivative Bounds, and General Mehler--Heine Limits

Develops divided-difference secant analysis and general-sequence Mehler--Heine asymptotics for
classical real Legendre polynomials $P_n \in \mathbb{R}[X]$ on top of
`PaperLib.Analysis.Approximation.LegendreProjection`,
`PaperLib.Analysis.SpecialFunctions.ModifiedSphericalBessel`, and
`PaperLib.Analysis.OrthogonalPolynomials.MehlerHeine` under standard Lean axioms:

1. **Sharp derivative bound on $[-1, 1]$**: proves $|P_n'(x)| \le n(n + 1) / 2$ uniformly on
   $[-1, 1]$ from `derivative_legendre_succ_two_sub` and `abs_legendre_eval_le_one`.
2. **Legendre divided-difference secant polynomial `Polynomial.legendreSecant`**: defines
   $Q_n(X) = \sum_{k=0}^{n-1} \frac{1}{k + 1}(P_{k+1}'(X) + P_k'(X))$, proves the polynomial
   factorization $(1 - X) Q_n(X) = 1 - P_n(X)$, endpoint evaluation $Q_n(1) = n(n + 1) / 2$ via
   `iterate_derivative_legendre_eval_one`, pointwise nonnegativity $0 \le Q_n(x)$ and uniform
   bound $|Q_n(x)| \le n(n + 1) / 2$ on $[-1, 1]$, and exact harmonic $L^1([-1, 1])$ evaluation
   $\int_{-1}^1 |Q_n(x)|\,dx = \sum_{k=0}^{n-1} \frac{2}{k + 1} \le 2n$.
3. **General-sequence Mehler--Heine limit**: deduces $\lim_{n \to \infty} P_n(\cos\zeta_n) =
   J_0(z)$ whenever $n\zeta_n \to z$ directly from the uniform compact cosine Mehler--Heine
   convergence `tendstoUniformlyOn_legendre_cos_div`.

## Main declarations

* `Polynomial.abs_derivative_legendre_eval_le`.
* `Polynomial.legendreSecant`, `Polynomial.legendreSecant_def`, `Polynomial.legendreSecant_zero`,
  `Polynomial.legendreSecant_succ`, `Polynomial.one_sub_X_mul_legendreSecant`,
  `Polynomial.legendre_sub_one_eq_X_sub_one_mul_legendreSecant`,
  `Polynomial.eval_legendreSecant_of_ne_one`, `Polynomial.legendreSecant_eval_one`,
  `Polynomial.legendreSecant_eval_nonneg`, `Polynomial.abs_legendreSecant_eval_le`,
  `Polynomial.integral_abs_legendreSecant_eq_two_harmonic`,
  `Polynomial.integral_abs_legendreSecant_le_two_mul`.
* `Polynomial.tendsto_legendre_cos_of_tendsto_mul`.
* `Polynomial.legendreSecant_one`, `Polynomial.legendreSecant_two`,
  `Polynomial.legendreSecant_two_eval_zero`, `Polynomial.integral_abs_legendreSecant_two`,
  `Polynomial.tendsto_legendre_cos_div_zero`.
-/

public noncomputable section

open MeasureTheory Set Filter
open scoped Real Topology

namespace Polynomial

-- ## Sharp Legendre derivative bound on `[-1, 1]`

private lemma derivative_legendre_eval_one_aux (n : ℕ) :
    (derivative (legendre n)).eval 1 = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  have h := iterate_derivative_legendre_eval_one n 1
  rw [Function.iterate_one] at h
  cases n with
  | zero =>
    simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte] at h
    rw [h]; norm_num
  | succ k =>
    have hk : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    simp only [hk, ↓reduceIte, pow_one, Nat.factorial_one, mul_one,
      Nat.add_one_sub_one] at h
    rw [h]
    have hfac :
        ((k + 1 + 1).factorial : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      have h1 : (k + 1 + 1).factorial = (k + 2) * (k + 1) * k.factorial := by
        rw [show k + 1 + 1 = (k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        ring
      exact_mod_cast h1
    have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    push_cast
    rw [hfac]
    field_simp [hfac_ne]
    ring

/-- Sharp uniform bound $|P_n'(x)| \le n(n + 1) / 2$ for the derivative of the `n`-th Legendre
polynomial on $[-1, 1]$. -/
theorem abs_derivative_legendre_eval_le :
    ∀ (n : ℕ) {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 →
      |(derivative (legendre n)).eval x| ≤ (n : ℝ) * ((n : ℝ) + 1) / 2
  | 0, _, _ => by simp [legendre_zero]
  | 1, _, _ => by simp [legendre_one]
  | n + 2, x, hx => by
    have hstep := congr_arg (eval x) (derivative_legendre_succ_two_sub n)
    simp only [eval_sub, eval_mul, eval_C] at hstep
    have heq : (derivative (legendre (n + 2))).eval x =
        (derivative (legendre n)).eval x + (2 * (n : ℝ) + 3) * (legendre (n + 1)).eval x := by
      linarith
    have hpos : (0 : ℝ) ≤ 2 * (n : ℝ) + 3 := by positivity
    have hleg : |(legendre (n + 1)).eval x| ≤ 1 := abs_legendre_eval_le_one (n + 1) hx
    have ih := abs_derivative_legendre_eval_le n hx
    calc |(derivative (legendre (n + 2))).eval x|
        ≤ |(derivative (legendre n)).eval x| +
            |(2 * (n : ℝ) + 3) * (legendre (n + 1)).eval x| := by
          rw [heq]; exact abs_add_le _ _
      _ = |(derivative (legendre n)).eval x| +
            (2 * (n : ℝ) + 3) * |(legendre (n + 1)).eval x| := by
          rw [abs_mul, abs_of_nonneg hpos]
      _ ≤ (n : ℝ) * ((n : ℝ) + 1) / 2 + (2 * (n : ℝ) + 3) * 1 := by
          gcongr
      _ = ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) + 1) / 2 := by
          push_cast; ring

-- ## Divided-difference secant polynomial `legendreSecant`

/-- Divided-difference secant polynomial of the `n`-th Legendre polynomial at `1`,
$Q_n(X) = \sum_{k=0}^{n-1} \frac{1}{k + 1}(P_{k+1}'(X) + P_k'(X))$, satisfying
$(1 - X) Q_n(X) = 1 - P_n(X)$. -/
def legendreSecant (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range n, C (1 / ((k : ℝ) + 1)) *
    (derivative (legendre (k + 1)) + derivative (legendre k))

/-- Definitional equation for `Polynomial.legendreSecant`. -/
theorem legendreSecant_def (n : ℕ) :
    legendreSecant n =
      ∑ k ∈ Finset.range n, C (1 / ((k : ℝ) + 1)) *
        (derivative (legendre (k + 1)) + derivative (legendre k)) := by
  rw [legendreSecant]

/-- Degree-zero base case `legendreSecant 0 = 0`. -/
@[simp] theorem legendreSecant_zero : legendreSecant 0 = 0 := by
  simp [legendreSecant_def]

/-- Step relation $Q_{n+1}(X) = Q_n(X) + \frac{1}{n + 1}(P_{n+1}'(X) + P_n'(X))$ for the Legendre
secant polynomial. -/
theorem legendreSecant_succ (n : ℕ) :
    legendreSecant (n + 1) =
      legendreSecant n +
        C (1 / ((n : ℝ) + 1)) * (derivative (legendre (n + 1)) + derivative (legendre n)) := by
  rw [legendreSecant_def, Finset.sum_range_succ, ← legendreSecant_def]

/-- Polynomial secant identity $(1 - X) Q_n(X) = 1 - P_n(X)$ in $\mathbb{R}[X]$. -/
theorem one_sub_X_mul_legendreSecant (n : ℕ) :
    (1 - X) * legendreSecant n = 1 - legendre n := by
  induction n with
  | zero => simp [legendre_zero]
  | succ n ih =>
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    calc (1 - X) * legendreSecant (n + 1)
        = (1 - X) * legendreSecant n +
            C (1 / ((n : ℝ) + 1)) *
              ((1 - X) * (derivative (legendre (n + 1)) + derivative (legendre n))) := by
          rw [legendreSecant_succ, mul_add, mul_left_comm]
      _ = (1 - legendre n) +
            C (1 / ((n : ℝ) + 1)) * (C ((n : ℝ) + 1) * (legendre n - legendre (n + 1))) := by
          rw [ih, one_sub_X_mul_derivative_legendre_add]
      _ = (1 - legendre n) + C ((1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1)) *
            (legendre n - legendre (n + 1)) := by
          rw [← mul_assoc, ← C_mul]
      _ = 1 - legendre (n + 1) := by
          rw [one_div_mul_cancel hn, C_1, one_mul]; ring

/-- Equivalent polynomial factorization $P_n(X) - 1 = (X - 1) Q_n(X)$ in $\mathbb{R}[X]$. -/
theorem legendre_sub_one_eq_X_sub_one_mul_legendreSecant (n : ℕ) :
    legendre n - 1 = (X - 1) * legendreSecant n := by
  linear_combination one_sub_X_mul_legendreSecant n

/-- Pointwise secant evaluation $Q_n(x) = (1 - P_n(x)) / (1 - x)$ away from $x = 1$. -/
theorem eval_legendreSecant_of_ne_one (n : ℕ) {x : ℝ} (hx : x ≠ 1) :
    (legendreSecant n).eval x = (1 - (legendre n).eval x) / (1 - x) := by
  have hsub : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  have h := congr_arg (eval x) (one_sub_X_mul_legendreSecant n)
  simp only [eval_mul, eval_sub, eval_one, eval_X] at h
  exact (eq_div_iff hsub).mpr (by linarith)

private lemma eval_sum_eq {ι : Type*} (x : ℝ) (s : Finset ι) (f : ι → ℝ[X]) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

private lemma sum_range_add_one_eq (n : ℕ) :
    (∑ k ∈ Finset.range n, ((k : ℝ) + 1)) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Endpoint evaluation $Q_n(1) = n(n + 1) / 2$ of the Legendre secant polynomial. -/
theorem legendreSecant_eval_one (n : ℕ) :
    (legendreSecant n).eval 1 = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  rw [legendreSecant_def, eval_sum_eq]
  have hterm : ∀ k ∈ Finset.range n,
      (C (1 / ((k : ℝ) + 1)) * (derivative (legendre (k + 1)) + derivative (legendre k))).eval 1 =
        (k : ℝ) + 1 := by
    intro k _
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    simp only [eval_mul, eval_C, eval_add, derivative_legendre_eval_one_aux]
    push_cast
    field_simp [hk]
    ring
  rw [Finset.sum_congr rfl hterm, sum_range_add_one_eq]

/-- Pointwise nonnegativity $0 \le Q_n(x)$ of the Legendre secant polynomial on $[-1, 1]$. -/
theorem legendreSecant_eval_nonneg (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ (legendreSecant n).eval x := by
  rcases eq_or_ne x 1 with rfl | hx1
  · rw [legendreSecant_eval_one]; positivity
  · rw [eval_legendreSecant_of_ne_one n hx1]
    have hnum : 0 ≤ 1 - (legendre n).eval x := by
      have hle : (legendre n).eval x ≤ |(legendre n).eval x| := le_abs_self _
      linarith [abs_legendre_eval_le_one n hx]
    have hden : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    exact div_nonneg hnum hden

/-- Sharp uniform bound $|Q_n(x)| \le n(n + 1) / 2$ for the Legendre secant polynomial on
$[-1, 1]$. -/
theorem abs_legendreSecant_eval_le (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(legendreSecant n).eval x| ≤ (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  rw [legendreSecant_def, eval_sum_eq]
  calc |∑ k ∈ Finset.range n,
          (C (1 / ((k : ℝ) + 1)) *
            (derivative (legendre (k + 1)) + derivative (legendre k))).eval x|
      ≤ ∑ k ∈ Finset.range n,
          |(C (1 / ((k : ℝ) + 1)) *
            (derivative (legendre (k + 1)) + derivative (legendre k))).eval x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range n, ((k : ℝ) + 1) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        simp only [eval_mul, eval_C, eval_add]
        rw [abs_mul, abs_of_pos (one_div_pos.mpr hkpos)]
        have h1 := abs_derivative_legendre_eval_le (k + 1) hx
        have h0 := abs_derivative_legendre_eval_le k hx
        have hsum :
            |(derivative (legendre (k + 1))).eval x + (derivative (legendre k)).eval x| ≤
              ((k : ℝ) + 1) ^ 2 := by
          calc |(derivative (legendre (k + 1))).eval x + (derivative (legendre k)).eval x|
              ≤ |(derivative (legendre (k + 1))).eval x| + |(derivative (legendre k)).eval x| :=
                abs_add_le _ _
            _ ≤ ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) / 2 +
                  (k : ℝ) * ((k : ℝ) + 1) / 2 := add_le_add h1 h0
            _ = ((k : ℝ) + 1) ^ 2 := by push_cast; ring
        calc 1 / ((k : ℝ) + 1) *
              |(derivative (legendre (k + 1))).eval x + (derivative (legendre k)).eval x|
            ≤ 1 / ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ 2 :=
              mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = (k : ℝ) + 1 := by field_simp [hkpos.ne']
    _ = (n : ℝ) * ((n : ℝ) + 1) / 2 := sum_range_add_one_eq n

private lemma intervalIntegrable_eval (p : ℝ[X]) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ p.eval x) volume a b :=
  (continuous_iff_continuousAt.mpr fun x ↦ (p.hasDerivAt x).continuousAt).intervalIntegrable a b

private lemma integral_derivative_legendre (m : ℕ) :
    ∫ x in (-1 : ℝ)..1, (derivative (legendre m)).eval x = 1 - (-1 : ℝ) ^ m := by
  have hd : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (legendre m).eval t) ((derivative (legendre m)).eval x) x :=
    fun x _ ↦ (legendre m).hasDerivAt x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (intervalIntegrable_eval (derivative (legendre m)) (-1) 1),
    legendre_eval_one, legendre_eval_neg_one]

private lemma integral_legendreSecant (n : ℕ) :
    ∫ x in (-1 : ℝ)..1, (legendreSecant n).eval x =
      ∑ k ∈ Finset.range n, 2 / ((k : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hfun : (fun x : ℝ ↦ (legendreSecant (n + 1)).eval x) =
        fun x : ℝ ↦ (legendreSecant n).eval x +
          (1 / ((n : ℝ) + 1)) *
            ((derivative (legendre (n + 1))).eval x + (derivative (legendre n)).eval x) := by
      ext x
      simp [legendreSecant_succ]
    have hi1 := intervalIntegrable_eval (legendreSecant n) (-1) 1
    have hi2 := intervalIntegrable_eval (derivative (legendre (n + 1))) (-1) 1
    have hi3 := intervalIntegrable_eval (derivative (legendre n)) (-1) 1
    rw [hfun, intervalIntegral.integral_add hi1 ((hi2.add hi3).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi2 hi3, ih,
      integral_derivative_legendre, integral_derivative_legendre, Finset.sum_range_succ]
    have hpow : (1 - (-1 : ℝ) ^ (n + 1)) + (1 - (-1 : ℝ) ^ n) = 2 := by
      rw [pow_succ]; ring
    rw [hpow]
    ring

/-- Exact harmonic $L^1([-1, 1])$ evaluation
$\int_{-1}^1 |Q_n(x)|\,dx = \sum_{k=0}^{n-1} \frac{2}{k + 1}$ for the Legendre secant
polynomial. -/
theorem integral_abs_legendreSecant_eq_two_harmonic (n : ℕ) :
    ∫ x in (-1 : ℝ)..1, |(legendreSecant n).eval x| =
      ∑ k ∈ Finset.range n, 2 / ((k : ℝ) + 1) := by
  have hcongr : Set.EqOn (fun x : ℝ ↦ |(legendreSecant n).eval x|)
      (fun x : ℝ ↦ (legendreSecant n).eval x) (Set.uIcc (-1 : ℝ) 1) := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    exact abs_of_nonneg (legendreSecant_eval_nonneg n hx)
  rw [intervalIntegral.integral_congr hcongr, integral_legendreSecant]

/-- Sharp linear $L^1([-1, 1])$ bound $\int_{-1}^1 |Q_n(x)|\,dx \le 2n$ valid for every
$n \in \mathbb{N}$. -/
theorem integral_abs_legendreSecant_le_two_mul (n : ℕ) :
    ∫ x in (-1 : ℝ)..1, |(legendreSecant n).eval x| ≤ 2 * (n : ℝ) := by
  rw [integral_abs_legendreSecant_eq_two_harmonic]
  calc ∑ k ∈ Finset.range n, 2 / ((k : ℝ) + 1)
      ≤ ∑ _k ∈ Finset.range n, (2 : ℝ) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        exact div_le_self (by norm_num) hk
    _ = 2 * (n : ℝ) := by simp [mul_comm]

-- ## General-sequence Mehler--Heine asymptotic formula

/-- **Mehler--Heine asymptotic formula for general scaled sequences**: if $n\zeta_n \to z$ in
$\mathbb{R}$ as $n \to \infty$, then $P_n(\cos\zeta_n) \to J_0(z)$, deduced directly from uniform
compact convergence in `Polynomial.tendstoUniformlyOn_legendre_cos_div`. -/
theorem tendsto_legendre_cos_of_tendsto_mul {ζ : ℕ → ℝ} {z : ℝ}
    (hζ : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * ζ n) Filter.atTop (nhds z)) :
    Filter.Tendsto (fun n : ℕ ↦ (legendre n).eval (Real.cos (ζ n)))
      Filter.atTop (nhds (Real.besselJ 0 z)) := by
  let K : Set ℝ := Set.Icc (z - 1) (z + 1)
  have hunif : TendstoUniformlyOn
      (fun n : ℕ ↦ fun w : ℝ ↦ (legendre n).eval (Real.cos (w / (n : ℝ))))
      (Real.besselJ 0) atTop K :=
    tendstoUniformlyOn_legendre_cos_div isCompact_Icc
  have hcont : Continuous (Real.besselJ 0) := by simpa using Real.continuous_besselJ_natCast 0
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := z)) (ε / 2)
    (half_pos hε)
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hζ) (min δ 1) (lt_min hδ_pos zero_lt_one)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendstoUniformlyOn_iff.mp hunif) (ε / 2) (half_pos hε)
    |>.exists_forall_of_atTop
  refine ⟨max (max N₁ N₂) 1, fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_pos : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let w : ℝ := (n : ℝ) * ζ n
  have hw_dist : dist w z < min δ 1 := hN₁ n hn1
  have hwK : w ∈ K := by
    have hd1 : |w - z| < 1 := (Real.dist_eq w z ▸ hw_dist).trans_le (min_le_right _ _)
    exact ⟨by linarith [(abs_lt.mp hd1).1], by linarith [(abs_lt.mp hd1).2]⟩
  have hJ : dist (Real.besselJ 0 w) (Real.besselJ 0 z) < ε / 2 :=
    hδ (hw_dist.trans_le (min_le_left _ _))
  have hP : dist (Real.besselJ 0 w) ((legendre n).eval (Real.cos (w / (n : ℝ)))) < ε / 2 :=
    hN₂ n hn2 w hwK
  have hdiv : w / (n : ℝ) = ζ n := by dsimp only [w]; field_simp [hn_ne]
  rw [hdiv] at hP
  exact (dist_triangle ((legendre n).eval (Real.cos (ζ n))) (Real.besselJ 0 w)
    (Real.besselJ 0 z)).trans_lt (by rw [dist_comm] at hP; linarith)

-- ## Explicit low-degree evaluations and concrete Mehler--Heine witness

/-- Explicit degree-`1` Legendre secant polynomial $Q_1(X) = 1$. -/
theorem legendreSecant_one : legendreSecant 1 = 1 := by
  rw [legendreSecant_succ, legendreSecant_zero, zero_add, legendre_one, legendre_zero]
  simp

/-- Explicit degree-`2` Legendre secant polynomial $Q_2(X) = \frac{3}{2}X + \frac{3}{2}$. -/
theorem legendreSecant_two : legendreSecant 2 = C (3 / 2 : ℝ) * X + C (3 / 2 : ℝ) := by
  rw [legendreSecant_succ, legendreSecant_one, legendre_two, legendre_one]
  refine Polynomial.funext fun x ↦ ?_
  simp only [derivative_sub, derivative_mul, derivative_C, derivative_X_pow, derivative_X,
    zero_mul, zero_add, sub_zero, eval_add, eval_mul, eval_C, eval_X, eval_one, Nat.cast_ofNat,
    Nat.add_one_sub_one, pow_one]
  ring

/-- Concrete midpoint evaluation $Q_2(0) = 3 / 2$. -/
theorem legendreSecant_two_eval_zero : (legendreSecant 2).eval 0 = 3 / 2 := by
  rw [legendreSecant_two]
  norm_num

/-- Concrete $L^1([-1, 1])$ evaluation $\int_{-1}^1 |Q_2(x)|\,dx = 3$. -/
theorem integral_abs_legendreSecant_two :
    ∫ x in (-1 : ℝ)..1, |(legendreSecant 2).eval x| = 3 := by
  rw [integral_abs_legendreSecant_eq_two_harmonic]
  norm_num [Finset.sum_range_succ]

/-- Concrete Mehler--Heine witness at $z = 0$:
$\lim_{n \to \infty} P_n(\cos(0 / n)) = 1$. -/
theorem tendsto_legendre_cos_div_zero :
    Filter.Tendsto (fun n : ℕ ↦ (legendre n).eval (Real.cos ((0 : ℝ) / (n : ℝ))))
      Filter.atTop (nhds 1) := by
  have h : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * ((0 : ℝ) / (n : ℝ))) Filter.atTop (nhds 0) := by
    simp
  simpa [Real.besselJ_zero_zero] using tendsto_legendre_cos_of_tendsto_mul h

end Polynomial
