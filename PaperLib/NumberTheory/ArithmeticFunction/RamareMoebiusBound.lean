module

public import PaperLib.NumberTheory.ArithmeticFunction.HigherMoebiusSum

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.MeasureTheory.Function.Floor
import PaperLib.NumberTheory.ArithmeticFunction.MoebiusReciprocalCert
import PaperLib.NumberTheory.ArithmeticFunction.MoebiusSplitIdentity
import PaperLib.NumberTheory.ArithmeticFunction.VonMangoldtBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaFixedPoint

/-!
# Explicit First-Order Bound for Coprime Möbius Logarithmic Sums

This module proves Olivier Ramaré's explicit upper bound
$$\check{m}_1^{(1)}(X, 1) = \sum_{1 \le n \le \lfloor X \rfloor_+}
  \frac{\mu(n)}{n} \log\left(\frac{X}{n}\right) \le 1.00303 \qquad (X \ge 1)$$
unconditionally under standard Lean axioms (`ArithmeticFunction.checkMoebiusSum_one_one_le`),
combining the kernel-verified finite range $X \in [1, 100{,}000]$
(`PaperLib.NumberTheory.ArithmeticFunction.MoebiusReciprocalCert`) with a coupled $2 \times 2$
supremum contraction on $[100{,}000, \infty)$ driven by the explicit squarefree reciprocal bounds
and Balazard identity (`PaperLib.NumberTheory.ArithmeticFunction.SquarefreeDensity`), the
elementary Möbius–von Mangoldt split identities
(`PaperLib.NumberTheory.ArithmeticFunction.MoebiusSplitIdentity`), and the explicit second-order
von Mangoldt remainder bound (`PaperLib.NumberTheory.ArithmeticFunction.VonMangoldtBounds`).

From this unweighted bound, the module derives the general first-order, unified all-$k$, and
quadratic coprime Möbius logarithmic sum bounds via
`ArithmeticFunction.checkMoebiusSum_one_le_of_unweighted` and
`ArithmeticFunction.checkMoebiusSum_le_of_two_le`, together with a direct small-$X$ base case
($1 \le X \le 2$), a domain-sharpness counterexample ($0 < X < 1$), and the explicit lower bound
$\check{m}_1^{(1)}(30, 1) > 1.003$.

## Main results

- `ArithmeticFunction.checkMoebiusSum_one_one_le`: Ramaré's explicit bound
  $\check{m}_1^{(1)}(X, 1) \le 1.00303$ for all $X \ge 1$.
- `ArithmeticFunction.checkMoebiusSum_one_le`, `ArithmeticFunction.checkMoebiusSum_le`,
  `ArithmeticFunction.checkMoebiusSum_one_sq_le`: general $(q \ge 1, \sigma \ge 1)$ first-order,
  unified all-$k$, and quadratic upper bounds.
- `ArithmeticFunction.checkMoebiusSum_one_one_le_of_le_two`: direct proof on $1 \le X \le 2$.
- `ArithmeticFunction.not_checkMoebiusSum_one_le_of_lt_one`: domain-sharpness counterexample on
  $0 < X < 1$.
- `ArithmeticFunction.one_lt_checkMoebiusSum_one_one_thirty`: certified lower bound
  $1.003 < \check{m}_1^{(1)}(30, 1)$.

## References

- O. Ramaré, *Explicit estimates on several summatory functions involving the Moebius function*,
  Math. Comp. **84** (2015), no. 293, 1359–1387.
- M. Haye Betah, *Sommes pondérées explicites de la fonction de Möbius*,
  Funct. Approx. Comment. Math. **60** (2019), no. 2, 177–193.
-/

public section

open Filter MeasureTheory Set
open scoped ArithmeticFunction.Moebius BigOperators

namespace ArithmeticFunction

open PaperLib.ArithmeticFunction

/-! ### 1. Auxiliary Numerical Bounds and Contraction Ingredients -/

private lemma log_two_bounds :
    (693147 / 1000000 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 693148 / 1000000 :=
  ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩

private lemma log_three_bounds :
    (1098612 / 1000000 : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ 1098613 / 1000000 := by
  have h := primeLogData_bounds (p := 3) (by decide) (by decide) (by decide)
  have h3 : primeLogData 3 = (1098612288658, 26) := rfl
  have hS : primorialScale = 1000000000000 := rfl
  rw [h3, hS] at h
  norm_num at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma log_five_bounds :
    (1609437 / 1000000 : ℝ) ≤ Real.log 5 ∧ Real.log 5 ≤ 1609438 / 1000000 := by
  have h := primeLogData_bounds (p := 5) (by decide) (by decide) (by decide)
  have h5 : primeLogData 5 = (1609437912417, 52) := rfl
  have hS : primorialScale = 1000000000000 := rfl
  rw [h5, hS] at h
  norm_num at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma log_100000_bounds :
    (1151292 / 100000 : ℝ) ≤ Real.log 100000 ∧ Real.log 100000 ≤ 1151293 / 100000 := by
  have hEq : Real.log (100000 : ℝ) = 5 * (Real.log 2 + Real.log 5) := by
    rw [show (100000 : ℝ) = (2 * 5 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow,
      Real.log_mul (by norm_num) (by norm_num)]
    push_cast; ring
  rw [hEq]
  exact ⟨by linarith [log_two_bounds.1, log_five_bounds.1],
    by linarith [log_two_bounds.2, log_five_bounds.2]⟩

private lemma sqrt_100000_ge : (316 : ℝ) ≤ Real.sqrt 100000 := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num

private lemma exp_le_inv_one_sub {t : ℝ} (ht : t < 1) : Real.exp t ≤ 1 / (1 - t) := by
  have hpos : 0 < 1 - t := by linarith
  have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  rw [Real.exp_neg] at h1
  have h2 : (1 - t) * Real.exp t ≤ 1 := by
    calc (1 - t) * Real.exp t ≤ (Real.exp t)⁻¹ * Real.exp t :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos t).le
      _ = 1 := inv_mul_cancel₀ (Real.exp_pos t).ne'
  exact (le_div_iff₀' hpos).mpr h2

private lemma abs_vonMangoldtErrorTwo_tail {y : ℝ} (hy : 100000 ≤ y) :
    |vonMangoldtErrorTwo vonMangoldtLogConst y| ≤
      3 / 10000 + (221 / 1000 : ℝ) / Real.sqrt y := by
  have hbase := abs_vonMangoldtErrorTwo_le (y := y) (by linarith)
  have hy0 : 0 < y := by linarith
  have hsq_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy0
  have hsq_ge : (100 : ℝ) ≤ Real.sqrt y := by
    rw [Real.le_sqrt (by norm_num) hy0.le]; linarith
  have hcub : 1 / (8 * y ^ 3) ≤ (1 / 1000 : ℝ) / Real.sqrt y := by
    rw [div_le_div_iff₀ (by positivity) hsq_pos]
    have hy_sq : y = Real.sqrt y ^ 2 := (Real.sq_sqrt hy0.le).symm
    nlinarith [sq_nonneg y]
  have hrhs : 3 / 10000 + (22 / 100 : ℝ) / Real.sqrt y + (1 / 1000 : ℝ) / Real.sqrt y =
      3 / 10000 + (221 / 1000 : ℝ) / Real.sqrt y := by ring
  linarith

private lemma abs_vonMangoldtErrorOne_tail {y : ℝ} (hy : 100000 ≤ y) :
    |vonMangoldtErrorOne y| ≤ 97 / 2800 + (13 : ℝ) / Real.sqrt y := by
  have hδ : (0 : ℝ) < 7 / 200 := by norm_num
  have hexp_d : Real.exp (7 / 200 : ℝ) ≤ 200 / 193 := by
    simpa [show (1 : ℝ) - 7 / 200 = 193 / 200 by norm_num] using
      exp_le_inv_one_sub (t := 7 / 200) (by norm_num)
  have hexp_dh : Real.exp ((7 / 200 : ℝ) / 2) ≤ 400 / 393 := by
    simpa [show (1 : ℝ) - (7 / 200 : ℝ) / 2 = 393 / 400 by norm_num] using
      exp_le_inv_one_sub (t := (7 / 200 : ℝ) / 2) (by norm_num)
  have hT0y : (50000 : ℝ) * Real.exp (7 / 200 : ℝ) ≤ y := by nlinarith
  have hE2 : ∀ t : ℝ, 50000 ≤ t →
      |vonMangoldtErrorTwo vonMangoldtLogConst t| ≤
        3 / 10000 + (22 / 100 : ℝ) / Real.sqrt t + (1 / (8 * 50000 ^ 2) : ℝ) / t := by
    intro t ht
    have hbase := abs_vonMangoldtErrorTwo_le (y := t) (by linarith)
    have ht0 : 0 < t := by linarith
    have h1 : 1 / (8 * t ^ 3) ≤ (1 / (8 * 50000 ^ 2) : ℝ) / t := by
      rw [div_le_div_iff₀ (by positivity) ht0]
      have ht2 : (50000 : ℝ) ^ 2 ≤ t ^ 2 := by nlinarith
      nlinarith
    linarith
  have htr := abs_vonMangoldtErrorOne_le_of_errorTwo (c := vonMangoldtLogConst)
    (A := 3 / 10000) (B := 22 / 100) (C := 1 / (8 * 50000 ^ 2)) (T₀ := 50000) (δ := 7 / 200)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hδ hT0y hE2
  have hy0 : 0 < y := by linarith
  have hsq_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy0
  have hsq_ge : (316 : ℝ) ≤ Real.sqrt y := sqrt_100000_ge.trans (Real.sqrt_le_sqrt hy)
  have hinv_y : (1 : ℝ) / y ≤ (1 / 316 : ℝ) / Real.sqrt y := by
    rw [div_le_div_iff₀ hy0 hsq_pos, one_mul]
    have hsq : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy0.le
    nlinarith
  have hCterm : (1 / (8 * 50000 ^ 2) : ℝ) * Real.exp (7 / 200 : ℝ) / y ≤
      ((1 / (8 * 50000 ^ 2) : ℝ) * (200 / 193) * (1 / 316)) / Real.sqrt y := by
    calc (1 / (8 * 50000 ^ 2) : ℝ) * Real.exp (7 / 200 : ℝ) / y
        = ((1 / (8 * 50000 ^ 2) : ℝ) * Real.exp (7 / 200 : ℝ)) * (1 / y) := by ring
      _ ≤ ((1 / (8 * 50000 ^ 2) : ℝ) * (200 / 193)) * ((1 / 316 : ℝ) / Real.sqrt y) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_d (by norm_num)) hinv_y
            (by positivity) (by positivity)
      _ = ((1 / (8 * 50000 ^ 2) : ℝ) * (200 / 193) * (1 / 316)) / Real.sqrt y := by ring
  have hBterm : (22 / 100 : ℝ) * Real.exp ((7 / 200 : ℝ) / 2) / Real.sqrt y ≤
      ((22 / 100 : ℝ) * (400 / 393)) / Real.sqrt y :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_dh (by norm_num)) hsq_pos.le
  have hcomb : (2 / (7 / 200 : ℝ)) *
      (((22 / 100 : ℝ) * (400 / 393)) / Real.sqrt y +
        ((1 / (8 * 50000 ^ 2) : ℝ) * (200 / 193) * (1 / 316)) / Real.sqrt y) ≤
      (13 : ℝ) / Real.sqrt y := by
    have hcoeff : (2 / (7 / 200 : ℝ)) *
        ((22 / 100 : ℝ) * (400 / 393) +
          (1 / (8 * 50000 ^ 2) : ℝ) * (200 / 193) * (1 / 316)) ≤ 13 := by norm_num
    have heq : (2 / (7 / 200 : ℝ)) *
        (((22 / 100 : ℝ) * (400 / 393)) / Real.sqrt y +
          ((1 / (8 * 50000 ^ 2) : ℝ) * (200 / 193) * (1 / 316)) / Real.sqrt y) =
        ((2 / (7 / 200 : ℝ)) *
          ((22 / 100 : ℝ) * (400 / 393) +
            (1 / (8 * 50000 ^ 2) : ℝ) * (200 / 193) * (1 / 316))) / Real.sqrt y := by ring
    rw [heq]
    exact div_le_div_of_nonneg_right hcoeff hsq_pos.le
  linarith [htr, hBterm, hCterm, hcomb]

private lemma sum_Icc_split_Ioc {a b : ℕ} (hab : a ≤ b) (g : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 b, g n =
      (∑ n ∈ Finset.Icc 1 a, g n) + ∑ n ∈ Finset.Ioc a b, g n := by
  have hd : Disjoint (Finset.Icc 1 a) (Finset.Ioc a b) :=
    Finset.disjoint_left.mpr fun n h1 h2 ↦ by
      rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega
  have hu : Finset.Icc 1 a ∪ Finset.Ioc a b = Finset.Icc 1 b := by
    ext n; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [← hu, Finset.sum_union hd]

private lemma sum_Ioc_bin_bound {x a b e : ℝ} {f : ℝ → ℝ}
    (hx : 100000 ≤ x) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 100000) (he : 0 ≤ e)
    (hf : ∀ {y : ℝ}, a ≤ y → y ≤ b → f y ≤ e) :
    ∑ n ∈ Finset.Ioc ⌊x / b⌋₊ ⌊x / a⌋₊, |(μ n : ℝ)| / (n : ℝ) * f (x / (n : ℝ)) ≤
      e * ((2 / 3 : ℝ) * Real.log (b / a) + 8 * b / (3 * 100000)) := by
  have hb0 : 0 < b := lt_of_lt_of_le ha hab
  have hx0 : 0 < x := by linarith
  have hxb_ge1 : 1 ≤ x / b := (one_le_div hb0).mpr (hb.trans hx)
  have hxb_le : x / b ≤ x / a := div_le_div_of_nonneg_left hx0.le ha hab
  have h1 : ∑ n ∈ Finset.Ioc ⌊x / b⌋₊ ⌊x / a⌋₊, |(μ n : ℝ)| / (n : ℝ) * f (x / (n : ℝ)) ≤
      ∑ n ∈ Finset.Ioc ⌊x / b⌋₊ ⌊x / a⌋₊, |(μ n : ℝ)| / (n : ℝ) * e := by
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn_mem := Finset.mem_Ioc.mp hn
    have hgt : x / b < (n : ℝ) := (Nat.floor_lt (div_nonneg hx0.le hb0.le)).mp hn_mem.1
    have hn0 : (0 : ℝ) < (n : ℝ) := lt_trans (div_pos hx0 hb0) hgt
    have hn_le : (n : ℝ) ≤ x / a :=
      (by exact_mod_cast hn_mem.2 : (n : ℝ) ≤ ⌊x / a⌋₊).trans
        (Nat.floor_le (div_nonneg hx0.le ha.le))
    have hya : a ≤ x / (n : ℝ) := (le_div_iff₀ hn0).mpr (by linarith [(le_div_iff₀ ha).mp hn_le])
    have hyb : x / (n : ℝ) ≤ b := (div_le_iff₀ hn0).mpr (by linarith [(div_lt_iff₀ hb0).mp hgt])
    exact mul_le_mul_of_nonneg_left (hf hya hyb) (by positivity)
  rw [← Finset.sum_mul, mul_comm] at h1
  have h2 := sum_Ioc_abs_moebius_div_le hxb_ge1 hxb_le
  have hdiv_eq : (x / a) / (x / b) = b / a := by field_simp [hx0.ne', ha.ne', hb0.ne']
  rw [hdiv_eq] at h2
  have h3 : 8 / (3 * (x / b)) ≤ 8 * b / (3 * 100000) := by
    have heq : 8 / (3 * (x / b)) = 8 * b / (3 * x) := by field_simp [hx0.ne', hb0.ne']
    rw [heq]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) he)

private lemma sum_Icc_tail_bound {x A B : ℝ} {f : ℝ → ℝ}
    (hx : 100000 ≤ x) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∀ {y : ℝ}, 100000 ≤ y → f y ≤ A + B / Real.sqrt y) :
    ∑ n ∈ Finset.Icc 1 ⌊x / 100000⌋₊, |(μ n : ℝ)| / (n : ℝ) * f (x / (n : ℝ)) ≤
      (2 / 3 : ℝ) * A * Real.log (x / 100000) + (6 / 5 : ℝ) * A +
        4 * B / (3 * Real.sqrt 100000) := by
  have hx0 : 0 < x := by linarith
  have hxv : 1 ≤ x / 100000 := (one_le_div (by norm_num)).mpr hx
  have h1 : ∑ n ∈ Finset.Icc 1 ⌊x / 100000⌋₊, |(μ n : ℝ)| / (n : ℝ) * f (x / (n : ℝ)) ≤
      A * (∑ n ∈ Finset.Icc 1 ⌊x / 100000⌋₊, |(μ n : ℝ)| / (n : ℝ)) +
        (B / Real.sqrt x) *
          (∑ n ∈ Finset.Icc 1 ⌊x / 100000⌋₊, |(μ n : ℝ)| / Real.sqrt (n : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn_mem := Finset.mem_Icc.mp hn
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_mem.1
    have hn_le : (n : ℝ) ≤ x / 100000 :=
      (by exact_mod_cast hn_mem.2 : (n : ℝ) ≤ ⌊x / 100000⌋₊).trans
        (Nat.floor_le (div_nonneg hx0.le (by norm_num)))
    have hyn : 100000 ≤ x / (n : ℝ) := (le_div_iff₀ hn0).mpr (by linarith)
    have hstep := mul_le_mul_of_nonneg_left (hf hyn)
      (div_nonneg (abs_nonneg (μ n : ℝ)) hn0.le)
    have hsqrt_div : Real.sqrt (x / (n : ℝ)) = Real.sqrt x / Real.sqrt (n : ℝ) :=
      Real.sqrt_div hx0.le (n : ℝ)
    have hsq_n : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn0.le
    have hsq_n_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
    have hsq_x_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx0).ne'
    have halg : |(μ n : ℝ)| / (n : ℝ) * (A + B / Real.sqrt (x / (n : ℝ))) =
        A * (|(μ n : ℝ)| / (n : ℝ)) + B / Real.sqrt x * (|(μ n : ℝ)| / Real.sqrt (n : ℝ)) := by
      rw [hsqrt_div]
      field_simp [hsq_n_ne, hsq_x_ne, hn0.ne']
      calc |(μ n : ℝ)| * Real.sqrt (n : ℝ) * (A * Real.sqrt x + B * Real.sqrt (n : ℝ))
          = |(μ n : ℝ)| * (A * Real.sqrt x * Real.sqrt (n : ℝ) +
              (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * B) := by ring
        _ = |(μ n : ℝ)| * (A * Real.sqrt x * Real.sqrt (n : ℝ) + (n : ℝ) * B) := by rw [hsq_n]
    linarith
  have h2 := sum_abs_moebius_div_le hxv
  have h3 := sum_abs_moebius_div_sqrt_le hxv
  have hsqrt_cancel : (B / Real.sqrt x) * ((4 / 3 : ℝ) * Real.sqrt (x / 100000)) =
      4 * B / (3 * Real.sqrt 100000) := by
    rw [Real.sqrt_div hx0.le 100000]
    have hsq_x_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx0).ne'
    have hsq_10_ne : Real.sqrt 100000 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hsq_x_ne, hsq_10_ne]
  have hA_mul := mul_le_mul_of_nonneg_left h2 hA
  have hB_mul := mul_le_mul_of_nonneg_left h3 (div_nonneg hB (Real.sqrt_nonneg x))
  linarith

private lemma sum_Icc_eight_bins_and_tail {x A B e0 e1 e2 e3 e4 e5 e6 e7 : ℝ} {f : ℝ → ℝ}
    (hx : 100000 ≤ x) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (he0 : 0 ≤ e0) (he1 : 0 ≤ e1) (he2 : 0 ≤ e2) (he3 : 0 ≤ e3)
    (he4 : 0 ≤ e4) (he5 : 0 ≤ e5) (he6 : 0 ≤ e6) (he7 : 0 ≤ e7)
    (hb0 : ∀ {y : ℝ}, 200 ≤ y → y ≤ 400 → f y ≤ e0)
    (hb1 : ∀ {y : ℝ}, 400 ≤ y → y ≤ 1000 → f y ≤ e1)
    (hb2 : ∀ {y : ℝ}, 1000 ≤ y → y ≤ 3000 → f y ≤ e2)
    (hb3 : ∀ {y : ℝ}, 3000 ≤ y → y ≤ 10000 → f y ≤ e3)
    (hb4 : ∀ {y : ℝ}, 10000 ≤ y → y ≤ 25000 → f y ≤ e4)
    (hb5 : ∀ {y : ℝ}, 25000 ≤ y → y ≤ 50000 → f y ≤ e5)
    (hb6 : ∀ {y : ℝ}, 50000 ≤ y → y ≤ 75000 → f y ≤ e6)
    (hb7 : ∀ {y : ℝ}, 75000 ≤ y → y ≤ 100000 → f y ≤ e7)
    (htail : ∀ {y : ℝ}, 100000 ≤ y → f y ≤ A + B / Real.sqrt y) :
    ∑ n ∈ Finset.Icc 1 ⌊x / 200⌋₊, |(μ n : ℝ)| / (n : ℝ) * f (x / (n : ℝ)) ≤
      e0 * ((2 / 3 : ℝ) * Real.log (400 / 200) + 8 * 400 / (3 * 100000)) +
      e1 * ((2 / 3 : ℝ) * Real.log (1000 / 400) + 8 * 1000 / (3 * 100000)) +
      e2 * ((2 / 3 : ℝ) * Real.log (3000 / 1000) + 8 * 3000 / (3 * 100000)) +
      e3 * ((2 / 3 : ℝ) * Real.log (10000 / 3000) + 8 * 10000 / (3 * 100000)) +
      e4 * ((2 / 3 : ℝ) * Real.log (25000 / 10000) + 8 * 25000 / (3 * 100000)) +
      e5 * ((2 / 3 : ℝ) * Real.log (50000 / 25000) + 8 * 50000 / (3 * 100000)) +
      e6 * ((2 / 3 : ℝ) * Real.log (75000 / 50000) + 8 * 75000 / (3 * 100000)) +
      e7 * ((2 / 3 : ℝ) * Real.log (100000 / 75000) + 8 * 100000 / (3 * 100000)) +
      ((2 / 3 : ℝ) * A * Real.log (x / 100000) + (6 / 5 : ℝ) * A +
        4 * B / (3 * Real.sqrt 100000)) := by
  have hx0 : 0 ≤ x := by linarith
  have hm : ∀ {a b : ℝ}, 0 < a → a ≤ b → ⌊x / b⌋₊ ≤ ⌊x / a⌋₊ := fun ha hab ↦
    Nat.floor_mono (div_le_div_of_nonneg_left hx0 ha hab)
  rw [sum_Icc_split_Ioc (hm (by norm_num) (by norm_num : (200 : ℝ) ≤ 400)),
      sum_Icc_split_Ioc (hm (by norm_num) (by norm_num : (400 : ℝ) ≤ 1000)),
      sum_Icc_split_Ioc (hm (by norm_num) (by norm_num : (1000 : ℝ) ≤ 3000)),
      sum_Icc_split_Ioc (hm (by norm_num) (by norm_num : (3000 : ℝ) ≤ 10000)),
      sum_Icc_split_Ioc (hm (by norm_num) (by norm_num : (10000 : ℝ) ≤ 25000)),
      sum_Icc_split_Ioc (hm (by norm_num) (by norm_num : (25000 : ℝ) ≤ 50000)),
      sum_Icc_split_Ioc (hm (by norm_num) (by norm_num : (50000 : ℝ) ≤ 75000)),
      sum_Icc_split_Ioc (hm (by norm_num) (by norm_num : (75000 : ℝ) ≤ 100000))]
  have s0 := sum_Ioc_bin_bound hx (by norm_num) (by norm_num) (by norm_num) he0 hb0
  have s1 := sum_Ioc_bin_bound hx (by norm_num) (by norm_num) (by norm_num) he1 hb1
  have s2 := sum_Ioc_bin_bound hx (by norm_num) (by norm_num) (by norm_num) he2 hb2
  have s3 := sum_Ioc_bin_bound hx (by norm_num) (by norm_num) (by norm_num) he3 hb3
  have s4 := sum_Ioc_bin_bound hx (by norm_num) (by norm_num) (by norm_num) he4 hb4
  have s5 := sum_Ioc_bin_bound hx (by norm_num) (by norm_num) (by norm_num) he5 hb5
  have s6 := sum_Ioc_bin_bound hx (by norm_num) (by norm_num) (by norm_num) he6 hb6
  have s7 := sum_Ioc_bin_bound hx (by norm_num) (by norm_num) (by norm_num) he7 hb7
  have st := sum_Icc_tail_bound hx hA hB htail
  linarith

private lemma bin_log_identities :
    Real.log (400 / 200 : ℝ) = Real.log 2 ∧
    Real.log (1000 / 400 : ℝ) = Real.log 5 - Real.log 2 ∧
    Real.log (3000 / 1000 : ℝ) = Real.log 3 ∧
    Real.log (10000 / 3000 : ℝ) = Real.log 2 + Real.log 5 - Real.log 3 ∧
    Real.log (25000 / 10000 : ℝ) = Real.log 5 - Real.log 2 ∧
    Real.log (50000 / 25000 : ℝ) = Real.log 2 ∧
    Real.log (75000 / 50000 : ℝ) = Real.log 3 - Real.log 2 ∧
    Real.log (100000 / 75000 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
  refine ⟨by norm_num, ?_, by norm_num, ?_, ?_, by norm_num, ?_, ?_⟩
  · rw [show (1000 / 400 : ℝ) = 5 / 2 by norm_num, Real.log_div (by norm_num) (by norm_num)]
  · rw [show (10000 / 3000 : ℝ) = (2 * 5) / 3 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  · rw [show (25000 / 10000 : ℝ) = 5 / 2 by norm_num, Real.log_div (by norm_num) (by norm_num)]
  · rw [show (75000 / 50000 : ℝ) = 3 / 2 by norm_num, Real.log_div (by norm_num) (by norm_num)]
  · rw [show (100000 / 75000 : ℝ) = (2 ^ (2 : ℕ)) / 3 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    push_cast; ring

private lemma sum_abs_moebius_div_mul_E1_le {x : ℝ} (hx : 100000 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x / 200⌋₊,
        |(μ n : ℝ)| / (n : ℝ) * |vonMangoldtErrorOne (x / (n : ℝ))| ≤
      195 / 1000 + (2 / 3 : ℝ) * (97 / 2800) * Real.log (x / 100000) := by
  have hcb := vonMangoldtLogConst_bounds
  have hbins := vonMangoldtError_bins_cert hcb.1 hcb.2.1 hcb.2.2.1 hcb.2.2.2
  have h8 := sum_Icc_eight_bins_and_tail (f := fun y ↦ |vonMangoldtErrorOne y|)
    (A := 97 / 2800) (B := 13)
    (e0 := 436 / 10000) (e1 := 256 / 10000) (e2 := 207 / 10000) (e3 := 117 / 10000)
    (e4 := 69 / 10000) (e5 := 41 / 10000) (e6 := 35 / 10000) (e7 := 24 / 10000)
    hx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun h1 h2 ↦ (hbins.1 h1 h2).1)
    (fun h1 h2 ↦ (hbins.2.1 h1 h2).1)
    (fun h1 h2 ↦ (hbins.2.2.1 h1 h2).1)
    (fun h1 h2 ↦ (hbins.2.2.2.1 h1 h2).1)
    (fun h1 h2 ↦ (hbins.2.2.2.2.1 h1 h2).1)
    (fun h1 h2 ↦ (hbins.2.2.2.2.2.1 h1 h2).1)
    (fun h1 h2 ↦ (hbins.2.2.2.2.2.2.1 h1 h2).1)
    (fun h1 h2 ↦ (hbins.2.2.2.2.2.2.2 h1 h2).1)
    (fun hy ↦ abs_vonMangoldtErrorOne_tail hy)
  have hlog := bin_log_identities
  rw [hlog.1, hlog.2.1, hlog.2.2.1, hlog.2.2.2.1, hlog.2.2.2.2.1, hlog.2.2.2.2.2.1,
    hlog.2.2.2.2.2.2.1, hlog.2.2.2.2.2.2.2] at h8
  have hinv_sq : 4 * (13 : ℝ) / (3 * Real.sqrt 100000) ≤ 4 * 13 / (3 * 316) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [sqrt_100000_ge])
  linarith [h8, hinv_sq, log_two_bounds.1, log_two_bounds.2, log_three_bounds.1,
    log_three_bounds.2, log_five_bounds.1, log_five_bounds.2]

private lemma sum_abs_moebius_div_mul_E2_le {x : ℝ} (hx : 100000 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x / 200⌋₊,
        |(μ n : ℝ)| / (n : ℝ) * |vonMangoldtErrorTwo vonMangoldtLogConst (x / (n : ℝ))| ≤
      489 / 100000 + (2 / 3 : ℝ) * (3 / 10000) * Real.log (x / 100000) := by
  have hcb := vonMangoldtLogConst_bounds
  have hbins := vonMangoldtError_bins_cert hcb.1 hcb.2.1 hcb.2.2.1 hcb.2.2.2
  have h8 := sum_Icc_eight_bins_and_tail
    (f := fun y ↦ |vonMangoldtErrorTwo vonMangoldtLogConst y|)
    (A := 3 / 10000) (B := 221 / 1000)
    (e0 := 139 / 100000) (e1 := 82 / 100000) (e2 := 52 / 100000) (e3 := 44 / 100000)
    (e4 := 26 / 100000) (e5 := 19 / 100000) (e6 := 18 / 100000) (e7 := 14 / 100000)
    hx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun h1 h2 ↦ (hbins.1 h1 h2).2)
    (fun h1 h2 ↦ (hbins.2.1 h1 h2).2)
    (fun h1 h2 ↦ (hbins.2.2.1 h1 h2).2)
    (fun h1 h2 ↦ (hbins.2.2.2.1 h1 h2).2)
    (fun h1 h2 ↦ (hbins.2.2.2.2.1 h1 h2).2)
    (fun h1 h2 ↦ (hbins.2.2.2.2.2.1 h1 h2).2)
    (fun h1 h2 ↦ (hbins.2.2.2.2.2.2.1 h1 h2).2)
    (fun h1 h2 ↦ (hbins.2.2.2.2.2.2.2 h1 h2).2)
    (fun hy ↦ abs_vonMangoldtErrorTwo_tail hy)
  have hlog := bin_log_identities
  rw [hlog.1, hlog.2.1, hlog.2.2.1, hlog.2.2.2.1, hlog.2.2.2.2.1, hlog.2.2.2.2.2.1,
    hlog.2.2.2.2.2.2.1, hlog.2.2.2.2.2.2.2] at h8
  have hinv_sq : 4 * (221 / 1000 : ℝ) / (3 * Real.sqrt 100000) ≤ 4 * (221 / 1000) / (3 * 316) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [sqrt_100000_ge])
  linarith [h8, hinv_sq, log_two_bounds.1, log_two_bounds.2, log_three_bounds.1,
    log_three_bounds.2, log_five_bounds.1, log_five_bounds.2]

private lemma intervalIntegrable_fract_div_sq_local {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun y : ℝ ↦ (y - (⌊y⌋₊ : ℝ)) / y ^ 2) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  refine (integrableOn_const (C := (1 : ℝ)) (hs := isCompact_Icc.measure_lt_top.ne)).mono' ?_ ?_
  · exact ((measurable_id.sub (measurable_from_top.comp measurable_id.nat_floor)).div
      (measurable_id.pow_const 2)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    have hy1 : 1 ≤ y := ha.trans hy.1
    have hnn : 0 ≤ y - (⌊y⌋₊ : ℝ) := by linarith [Nat.floor_le (by linarith : (0 : ℝ) ≤ y)]
    have hlt : y - (⌊y⌋₊ : ℝ) < 1 := by linarith [Nat.lt_floor_add_one y]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnn (by positivity))]
    exact (div_le_one (by positivity)).mpr (by nlinarith)

private lemma continuousOn_checkMoebiusSum_one_one {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun t : ℝ ↦ checkMoebiusSum 1 1 t 1) (Set.Icc a b) := by
  have hfilt : (Finset.Icc 1 ⌊b⌋₊).filter (Nat.Coprime · 1) = Finset.Icc 1 ⌊b⌋₊ := by
    ext n; simp
  have hcont : ContinuousOn
      (fun t : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊b⌋₊, ((μ n : ℝ) / (n : ℝ)) * Real.posLog (t / (n : ℝ)))
      (Set.Icc a b) := by
    induction Finset.Icc 1 ⌊b⌋₊ using Finset.induction_on with
    | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc a b))
    | insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      exact (continuousOn_const.mul (Real.continuous_posLog.comp_continuousOn
        (continuousOn_id.div_const _))).add ih
  refine hcont.congr fun t ht ↦ ?_
  rw [checkMoebiusSum_eq_sum_posLog 1 le_rfl (lt_of_lt_of_le ha ht.1) (Nat.floor_mono ht.2) 1,
    hfilt]
  refine Finset.sum_congr rfl fun n _ ↦ by simp

private lemma div_affine_mono_le {K α L u : ℝ} (hL : 0 < L) (hLu : L ≤ u) (hαL : α * L ≤ K) :
    (K + α * (u - L)) / u ≤ K / L := by
  rw [div_le_div_iff₀ (lt_of_lt_of_le hL hLu) hL]
  nlinarith

private lemma contraction_step_M {X x Mbar Cbar : ℝ}
    (hx1 : 100000 ≤ x) (hxX : x ≤ X) (hMbar : 16 / 1000 ≤ Mbar) (hCbar : 0 ≤ Cbar)
    (hM : ∀ t ∈ Set.Icc (500 : ℝ) X, |moebiusReciprocalSum t| ≤ Mbar)
    (hC : ∀ t ∈ Set.Icc (200 : ℝ) X, |checkMoebiusSum 1 1 t 1 - 1| ≤ Cbar) :
    |moebiusReciprocalSum x| ≤ (195 / 1000 + 481 / 100 * Mbar + 2 * Cbar) / (115129 / 10000) := by
  have hcb := vonMangoldtLogConst_bounds
  have hcut := (vonMangoldt_cutoff200_cert hcb.1 hcb.2.1 hcb.2.2.1 hcb.2.2.2).1
  have hid := log_mul_moebiusReciprocalSum_eq (x := x) (Y := 200) (by norm_num) (by linarith)
  have hS_bound :
      |∑ d ∈ Finset.Icc 1 ⌊(200 : ℝ)⌋₊, Λ d / (d : ℝ) * moebiusReciprocalSum (x / (d : ℝ))| ≤
        vonMangoldtReciprocalSum 200 * Mbar := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [vonMangoldtReciprocalSum_eq_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun d hd ↦ ?_
    have hd_mem := Finset.mem_Icc.mp hd
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_mem.1
    have hd200 : (d : ℝ) ≤ 200 := by
      have : ⌊(200 : ℝ)⌋₊ = 200 := by norm_num
      exact_mod_cast (this ▸ hd_mem.2)
    have hxd_lo : 500 ≤ x / (d : ℝ) := (le_div_iff₀ (by linarith)).mpr (by linarith)
    have hxd_hi : x / (d : ℝ) ≤ X := (div_le_self (by linarith) hd1).trans hxX
    rw [abs_mul, abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by linarith))]
    exact mul_le_mul_of_nonneg_left (hM _ ⟨hxd_lo, hxd_hi⟩)
      (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by linarith))
  have hE1_sum_bound :
      |∑ n ∈ Finset.Icc 1 ⌊x / 200⌋₊, (μ n : ℝ) / (n : ℝ) * vonMangoldtErrorOne (x / (n : ℝ))| ≤
        195 / 1000 + (2 / 3 : ℝ) * (97 / 2800) * Real.log (x / 100000) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have heq : (∑ n ∈ Finset.Icc 1 ⌊x / 200⌋₊,
          |(μ n : ℝ) / (n : ℝ) * vonMangoldtErrorOne (x / (n : ℝ))|) =
        ∑ n ∈ Finset.Icc 1 ⌊x / 200⌋₊,
          |(μ n : ℝ)| / (n : ℝ) * |vonMangoldtErrorOne (x / (n : ℝ))| :=
      Finset.sum_congr rfl fun n _ ↦ by
        rw [abs_mul, abs_div, show |(n : ℝ)| = (n : ℝ) from abs_of_nonneg (Nat.cast_nonneg n)]
    rw [heq]
    exact sum_abs_moebius_div_mul_E1_le hx1
  have hE1_200 : |vonMangoldtErrorOne 200 * moebiusReciprocalSum (x / 200)| ≤
      |vonMangoldtErrorOne 200| * Mbar := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hM _ ⟨by linarith, by linarith⟩) (abs_nonneg _)
  have hC_diff : |checkMoebiusSum 1 1 x 1 - checkMoebiusSum 1 1 (x / 200) 1| ≤ 2 * Cbar := by
    have h1 := hC x ⟨by linarith, hxX⟩
    have h2 := hC (x / 200) ⟨by linarith, by linarith⟩
    rw [show checkMoebiusSum 1 1 x 1 - checkMoebiusSum 1 1 (x / 200) 1 =
        (checkMoebiusSum 1 1 x 1 - 1) - (checkMoebiusSum 1 1 (x / 200) 1 - 1) by ring]
    exact (abs_sub _ _).trans (by linarith)
  have hlogx_pos : 0 < Real.log x :=
    lt_of_lt_of_le (by linarith [log_100000_bounds.1]) (Real.log_le_log (by norm_num) hx1)
  have hprod : Real.log x * |moebiusReciprocalSum x| ≤
      (195 / 1000 + 481 / 100 * Mbar + 2 * Cbar) +
        (2 / 3 : ℝ) * (97 / 2800) * (Real.log x - Real.log 100000) := by
    have habs : |Real.log x * moebiusReciprocalSum x| = Real.log x * |moebiusReciprocalSum x| := by
      rw [abs_mul, abs_of_pos hlogx_pos]
    rw [← habs, hid]
    have htri : |-(∑ n ∈ Finset.Icc 1 ⌊x / 200⌋₊,
            (μ n : ℝ) / (n : ℝ) * vonMangoldtErrorOne (x / (n : ℝ))) -
          (∑ d ∈ Finset.Icc 1 ⌊(200 : ℝ)⌋₊,
            Λ d / (d : ℝ) * moebiusReciprocalSum (x / (d : ℝ))) +
          (checkMoebiusSum 1 1 x 1 - checkMoebiusSum 1 1 (x / 200) 1) +
          vonMangoldtErrorOne 200 * moebiusReciprocalSum (x / 200)| ≤
        |∑ n ∈ Finset.Icc 1 ⌊x / 200⌋₊,
            (μ n : ℝ) / (n : ℝ) * vonMangoldtErrorOne (x / (n : ℝ))| +
        |∑ d ∈ Finset.Icc 1 ⌊(200 : ℝ)⌋₊,
            Λ d / (d : ℝ) * moebiusReciprocalSum (x / (d : ℝ))| +
        |checkMoebiusSum 1 1 x 1 - checkMoebiusSum 1 1 (x / 200) 1| +
        |vonMangoldtErrorOne 200 * moebiusReciprocalSum (x / 200)| := by
      have h1 := abs_add_le
        (-(∑ n ∈ Finset.Icc 1 ⌊x / 200⌋₊,
            (μ n : ℝ) / (n : ℝ) * vonMangoldtErrorOne (x / (n : ℝ))) -
          (∑ d ∈ Finset.Icc 1 ⌊(200 : ℝ)⌋₊,
            Λ d / (d : ℝ) * moebiusReciprocalSum (x / (d : ℝ))) +
          (checkMoebiusSum 1 1 x 1 - checkMoebiusSum 1 1 (x / 200) 1))
        (vonMangoldtErrorOne 200 * moebiusReciprocalSum (x / 200))
      have h2 := abs_add_le
        (-(∑ n ∈ Finset.Icc 1 ⌊x / 200⌋₊,
            (μ n : ℝ) / (n : ℝ) * vonMangoldtErrorOne (x / (n : ℝ))) -
          (∑ d ∈ Finset.Icc 1 ⌊(200 : ℝ)⌋₊,
            Λ d / (d : ℝ) * moebiusReciprocalSum (x / (d : ℝ))))
        (checkMoebiusSum 1 1 x 1 - checkMoebiusSum 1 1 (x / 200) 1)
      have h3 := abs_sub
        (-(∑ n ∈ Finset.Icc 1 ⌊x / 200⌋₊,
            (μ n : ℝ) / (n : ℝ) * vonMangoldtErrorOne (x / (n : ℝ))))
        (∑ d ∈ Finset.Icc 1 ⌊(200 : ℝ)⌋₊,
            Λ d / (d : ℝ) * moebiusReciprocalSum (x / (d : ℝ)))
      rw [abs_neg] at h3
      linarith
    have hlog_div : Real.log (x / 100000) = Real.log x - Real.log 100000 :=
      Real.log_div (by linarith) (by norm_num)
    have hMcut : (vonMangoldtReciprocalSum 200 + |vonMangoldtErrorOne 200|) * Mbar ≤
        481 / 100 * Mbar := mul_le_mul_of_nonneg_right hcut (by linarith)
    rw [hlog_div] at hE1_sum_bound
    linarith
  have hdiv : |moebiusReciprocalSum x| ≤
      ((195 / 1000 + 481 / 100 * Mbar + 2 * Cbar) +
        (2 / 3 : ℝ) * (97 / 2800) * (Real.log x - Real.log 100000)) / Real.log x :=
    (le_div_iff₀' hlogx_pos).mpr hprod
  have hmono := div_affine_mono_le
    (K := 195 / 1000 + 481 / 100 * Mbar + 2 * Cbar)
    (α := (2 / 3 : ℝ) * (97 / 2800)) (L := Real.log 100000) (u := Real.log x)
    (by linarith [log_100000_bounds.1]) (Real.log_le_log (by norm_num) hx1)
    (by linarith [log_100000_bounds.2])
  have hden : (195 / 1000 + 481 / 100 * Mbar + 2 * Cbar) / Real.log 100000 ≤
      (195 / 1000 + 481 / 100 * Mbar + 2 * Cbar) / (115129 / 10000) :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith [log_100000_bounds.1])
  exact hdiv.trans (hmono.trans hden)

private lemma contraction_step_C {X x Mbar Cbar : ℝ}
    (hx1 : 100000 ≤ x) (hxX : x ≤ X) (hMbar : 16 / 1000 ≤ Mbar) (hCbar : 0 ≤ Cbar)
    (hM : ∀ t ∈ Set.Icc (500 : ℝ) X, |moebiusReciprocalSum t| ≤ Mbar)
    (hC : ∀ t ∈ Set.Icc (200 : ℝ) X, |checkMoebiusSum 1 1 t 1 - 1| ≤ Cbar) :
    |checkMoebiusSum 1 1 x 1 - 1| ≤
      (59 / 10000 + 81 / 100 * Mbar + 4228 / 10000 * Cbar) / (109356 / 10000) := by
  have hcb := vonMangoldtLogConst_bounds
  have hcut := (vonMangoldt_cutoff200_cert hcb.1 hcb.2.1 hcb.2.2.1 hcb.2.2.2).2
  have hγ := eulerMascheroniConstant_tight_bounds
  have hid := log_sub_gamma_mul_one_sub_checkMoebiusSum_eq (x := x) (Y := 200)
    (by norm_num) (by linarith) vonMangoldtLogConst
  have hbal_bound :
      |(1 / 2 : ℝ) * checkMoebiusSum 1 2 x 1 - Real.log x + Real.eulerMascheroniConstant| ≤
        1 / 100000 + 1 / 1000 + 4228 / 10000 * Cbar := by
    rw [half_checkMoebiusSum_two_sub_log_add_gamma (by linarith)]
    have hsc := abs_half_checkMoebiusSum_two_sub_log_add_gamma_le (x := x) (by linarith)
    have hsc_abs : |Real.eulerMascheroniConstant - 1 + 1 / x +
        ∫ y in (1 : ℝ)..x, (y - (⌊y⌋₊ : ℝ)) / y ^ 2| ≤ 1 / 100000 := by
      rw [abs_of_nonneg hsc.1]
      exact hsc.2.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hx1)
    have hint_f : ∀ {a b : ℝ}, 1 ≤ a → a ≤ b →
        IntervalIntegrable
          (fun y : ℝ ↦ (checkMoebiusSum 1 1 (x / y) 1 - 1) * ((y - (⌊y⌋₊ : ℝ)) / y ^ 2))
          volume a b := by
      intro a b ha hab
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
      have hcomp : ContinuousOn (fun y : ℝ ↦ checkMoebiusSum 1 1 (x / y) 1 - 1) (Set.Icc a b) := by
        have hdiv_cont : ContinuousOn (fun y : ℝ ↦ x / y) (Set.Icc a b) :=
          continuousOn_const.div continuousOn_id fun y hy ↦ ne_of_gt (by linarith [hy.1])
        have hmaps : Set.MapsTo (fun y : ℝ ↦ x / y) (Set.Icc a b) (Set.Icc (x / b) (x / a)) :=
          fun y hy ↦ ⟨div_le_div_of_nonneg_left (by linarith) (by linarith [hy.1]) hy.2,
            div_le_div_of_nonneg_left (by linarith) (by linarith) hy.1⟩
        exact ((continuousOn_checkMoebiusSum_one_one (div_pos (by linarith) (by linarith))).comp
          hdiv_cont hmaps).sub continuousOn_const
      exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
        (intervalIntegrable_fract_div_sq_local ha hab)).continuousOn_mul hcomp isCompact_Icc
    have hsplit : (∫ y in (1 : ℝ)..x,
          (checkMoebiusSum 1 1 (x / y) 1 - 1) * ((y - (⌊y⌋₊ : ℝ)) / y ^ 2)) =
        (∫ y in (1 : ℝ)..(x / 200),
          (checkMoebiusSum 1 1 (x / y) 1 - 1) * ((y - (⌊y⌋₊ : ℝ)) / y ^ 2)) +
        (∫ y in (x / 200)..x,
          (checkMoebiusSum 1 1 (x / y) 1 - 1) * ((y - (⌊y⌋₊ : ℝ)) / y ^ 2)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hint_f le_rfl (by linarith))
        (hint_f (by linarith) (by linarith))).symm
    have hI1 : |∫ y in (1 : ℝ)..(x / 200),
          (checkMoebiusSum 1 1 (x / y) 1 - 1) * ((y - (⌊y⌋₊ : ℝ)) / y ^ 2)| ≤
        4228 / 10000 * Cbar := by
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le (by linarith : (1 : ℝ) ≤ x / 200)
        (f := fun y : ℝ ↦ (checkMoebiusSum 1 1 (x / y) 1 - 1) * ((y - (⌊y⌋₊ : ℝ)) / y ^ 2))
        (g := fun y : ℝ ↦ Cbar * ((y - (⌊y⌋₊ : ℝ)) / y ^ 2))
        (Filter.Eventually.of_forall fun y hy ↦ by
          have hy0 : 0 < y := by linarith [hy.1]
          have hxy_lo : 200 ≤ x / y := (le_div_iff₀ hy0).mpr (by linarith [hy.2])
          have hxy_hi : x / y ≤ X := (div_le_self (by linarith) hy.1.le).trans hxX
          have hw_nn : 0 ≤ (y - (⌊y⌋₊ : ℝ)) / y ^ 2 :=
            div_nonneg (by linarith [Nat.floor_le hy0.le]) (by positivity)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nn]
          exact mul_le_mul_of_nonneg_right (hC _ ⟨hxy_lo, hxy_hi⟩) hw_nn)
        ((intervalIntegrable_fract_div_sq_local le_rfl (by linarith)).const_mul Cbar)
      rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at hnorm
      have hfr := integral_fract_div_sq_le_one_sub_gamma (b := x / 200) (by linarith)
      have h1g : 1 - Real.eulerMascheroniConstant ≤ 4228 / 10000 := by linarith [hγ.1]
      exact hnorm.trans (by nlinarith [mul_le_mul_of_nonneg_left (hfr.trans h1g) hCbar])
    have hI2 : |∫ y in (x / 200)..x,
          (checkMoebiusSum 1 1 (x / y) 1 - 1) * ((y - (⌊y⌋₊ : ℝ)) / y ^ 2)| ≤ 1 / 1000 := by
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le (by linarith : x / 200 ≤ x)
        (f := fun y : ℝ ↦ (checkMoebiusSum 1 1 (x / y) 1 - 1) * ((y - (⌊y⌋₊ : ℝ)) / y ^ 2))
        (g := fun y : ℝ ↦ (y - (⌊y⌋₊ : ℝ)) / y ^ 2)
        (Filter.Eventually.of_forall fun y hy ↦ by
          have hy0 : 0 < y := by linarith [hy.1]
          have hxy_lo : 1 ≤ x / y := (one_le_div hy0).mpr hy.2
          have hxy_hi : x / y ≤ 200 := (div_le_iff₀ hy0).mpr (by linarith [hy.1])
          have hnn := checkMoebiusSum_nonneg (x / y) (q := 1) (k := 1) (σ := 1) le_rfl le_rfl le_rfl
          have hub := checkMoebiusSum_one_one_le_of_le_cutoff hxy_lo (by linarith)
          have habs1 : |checkMoebiusSum 1 1 (x / y) 1 - 1| ≤ 1 :=
            abs_le.mpr ⟨by linarith, by linarith⟩
          have hw_nn : 0 ≤ (y - (⌊y⌋₊ : ℝ)) / y ^ 2 :=
            div_nonneg (by linarith [Nat.floor_le hy0.le]) (by positivity)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nn]
          exact (mul_le_mul_of_nonneg_right habs1 hw_nn).trans (by linarith))
        (intervalIntegrable_fract_div_sq_local (by linarith) (by linarith))
      rw [Real.norm_eq_abs] at hnorm
      have hfr := integral_fract_div_sq_Icc_le (a := x / 200) (b := x) (by linarith) (by linarith)
      have hfl500 : (500 : ℝ) ≤ (⌊x / 200⌋₊ : ℝ) := by
        exact_mod_cast ((Nat.le_floor_iff (by linarith : (0 : ℝ) ≤ x / 200)).mpr (by linarith))
      have htail : 1 / (2 * (⌊x / 200⌋₊ : ℝ)) ≤ 1 / 1000 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      exact hnorm.trans (hfr.trans htail)
    have htri_I := abs_add_le
      (∫ y in (1 : ℝ)..(x / 200),
        (checkMoebiusSum 1 1 (x / y) 1 - 1) * ((y - (⌊y⌋₊ : ℝ)) / y ^ 2))
      (∫ y in (x / 200)..x,
        (checkMoebiusSum 1 1 (x / y) 1 - 1) * ((y - (⌊y⌋₊ : ℝ)) / y ^ 2))
    refine (abs_add_le _ _).trans ?_
    rw [hsplit]
    linarith [hsc_abs, hI1, hI2, htri_I]
  have hE2_200 : |vonMangoldtErrorTwo vonMangoldtLogConst 200 * moebiusReciprocalSum (x / 200)| ≤
      |vonMangoldtErrorTwo vonMangoldtLogConst 200| * Mbar := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hM _ ⟨by linarith, by linarith⟩) (abs_nonneg _)
  have hInt200 : |∫ y in (1 : ℝ)..200, moebiusReciprocalSum (x / y) * (vonMangoldtErrorOne y / y)| ≤
      Mbar * ∫ y in (1 : ℝ)..200, |vonMangoldtErrorOne y| / y := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (1 : ℝ) ≤ 200)
      (f := fun y : ℝ ↦ moebiusReciprocalSum (x / y) * (vonMangoldtErrorOne y / y))
      (g := fun y : ℝ ↦ Mbar * (|vonMangoldtErrorOne y| / y))
      (Filter.Eventually.of_forall fun y hy ↦ by
        have hy0 : 0 < y := by linarith [hy.1]
        have hxy_lo : 500 ≤ x / y := (le_div_iff₀ hy0).mpr (by linarith [hy.2])
        have hxy_hi : x / y ≤ X := (div_le_self (by linarith) hy.1.le).trans hxX
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hy0]
        exact mul_le_mul_of_nonneg_right (hM _ ⟨hxy_lo, hxy_hi⟩) (by positivity))
      ((intervalIntegrable_abs_vonMangoldtErrorOne_div (by norm_num) (by norm_num)).const_mul Mbar)
    rwa [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at hnorm
  have hE2_sum_bound :
      |∑ n ∈ Finset.Icc 1 ⌊x / 200⌋₊,
          (μ n : ℝ) / (n : ℝ) * vonMangoldtErrorTwo vonMangoldtLogConst (x / (n : ℝ))| ≤
        489 / 100000 + (2 / 3 : ℝ) * (3 / 10000) * Real.log (x / 100000) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have heq : (∑ n ∈ Finset.Icc 1 ⌊x / 200⌋₊,
          |(μ n : ℝ) / (n : ℝ) * vonMangoldtErrorTwo vonMangoldtLogConst (x / (n : ℝ))|) =
        ∑ n ∈ Finset.Icc 1 ⌊x / 200⌋₊,
          |(μ n : ℝ)| / (n : ℝ) * |vonMangoldtErrorTwo vonMangoldtLogConst (x / (n : ℝ))| :=
      Finset.sum_congr rfl fun n _ ↦ by
        rw [abs_mul, abs_div, show |(n : ℝ)| = (n : ℝ) from abs_of_nonneg (Nat.cast_nonneg n)]
    rw [heq]
    exact sum_abs_moebius_div_mul_E2_le hx1
  have hL0_pos : 0 < Real.log 100000 - Real.eulerMascheroniConstant := by
    linarith [log_100000_bounds.1, hγ.2]
  have hLx_ge : Real.log 100000 - Real.eulerMascheroniConstant ≤
      Real.log x - Real.eulerMascheroniConstant :=
    sub_le_sub_right (Real.log_le_log (by norm_num) hx1) _
  have hLx_pos : 0 < Real.log x - Real.eulerMascheroniConstant := lt_of_lt_of_le hL0_pos hLx_ge
  have hprod : (Real.log x - Real.eulerMascheroniConstant) * |checkMoebiusSum 1 1 x 1 - 1| ≤
      (59 / 10000 + 81 / 100 * Mbar + 4228 / 10000 * Cbar) +
        (2 / 3 : ℝ) * (3 / 10000) *
          ((Real.log x - Real.eulerMascheroniConstant) -
            (Real.log 100000 - Real.eulerMascheroniConstant)) := by
    have habs : |(Real.log x - Real.eulerMascheroniConstant) * (1 - checkMoebiusSum 1 1 x 1)| =
        (Real.log x - Real.eulerMascheroniConstant) * |checkMoebiusSum 1 1 x 1 - 1| := by
      rw [abs_mul, abs_of_pos hLx_pos, abs_sub_comm]
    rw [← habs, hid]
    have htri : |-((1 / 2 : ℝ) * checkMoebiusSum 1 2 x 1 - Real.log x +
            Real.eulerMascheroniConstant) -
          vonMangoldtErrorTwo vonMangoldtLogConst 200 * moebiusReciprocalSum (x / 200) +
          (∫ y in (1 : ℝ)..200, moebiusReciprocalSum (x / y) * (vonMangoldtErrorOne y / y)) +
          ∑ n ∈ Finset.Icc 1 ⌊x / 200⌋₊,
            (μ n : ℝ) / (n : ℝ) * vonMangoldtErrorTwo vonMangoldtLogConst (x / (n : ℝ))| ≤
        |(1 / 2 : ℝ) * checkMoebiusSum 1 2 x 1 - Real.log x + Real.eulerMascheroniConstant| +
        |vonMangoldtErrorTwo vonMangoldtLogConst 200 * moebiusReciprocalSum (x / 200)| +
        |∫ y in (1 : ℝ)..200, moebiusReciprocalSum (x / y) * (vonMangoldtErrorOne y / y)| +
        |∑ n ∈ Finset.Icc 1 ⌊x / 200⌋₊,
            (μ n : ℝ) / (n : ℝ) * vonMangoldtErrorTwo vonMangoldtLogConst (x / (n : ℝ))| := by
      have h1 := abs_add_le
        (-((1 / 2 : ℝ) * checkMoebiusSum 1 2 x 1 - Real.log x + Real.eulerMascheroniConstant) -
          vonMangoldtErrorTwo vonMangoldtLogConst 200 * moebiusReciprocalSum (x / 200) +
          (∫ y in (1 : ℝ)..200, moebiusReciprocalSum (x / y) * (vonMangoldtErrorOne y / y)))
        (∑ n ∈ Finset.Icc 1 ⌊x / 200⌋₊,
          (μ n : ℝ) / (n : ℝ) * vonMangoldtErrorTwo vonMangoldtLogConst (x / (n : ℝ)))
      have h2 := abs_add_le
        (-((1 / 2 : ℝ) * checkMoebiusSum 1 2 x 1 - Real.log x + Real.eulerMascheroniConstant) -
          vonMangoldtErrorTwo vonMangoldtLogConst 200 * moebiusReciprocalSum (x / 200))
        (∫ y in (1 : ℝ)..200, moebiusReciprocalSum (x / y) * (vonMangoldtErrorOne y / y))
      have h3 := abs_sub
        (-((1 / 2 : ℝ) * checkMoebiusSum 1 2 x 1 - Real.log x + Real.eulerMascheroniConstant))
        (vonMangoldtErrorTwo vonMangoldtLogConst 200 * moebiusReciprocalSum (x / 200))
      rw [abs_neg] at h3
      linarith
    have hlog_div : Real.log (x / 100000) =
        (Real.log x - Real.eulerMascheroniConstant) -
          (Real.log 100000 - Real.eulerMascheroniConstant) := by
      rw [Real.log_div (by linarith) (by norm_num)]; ring
    have hMcut : (|vonMangoldtErrorTwo vonMangoldtLogConst 200| +
          ∫ y in (1 : ℝ)..200, |vonMangoldtErrorOne y| / y) * Mbar ≤ 81 / 100 * Mbar :=
      mul_le_mul_of_nonneg_right hcut (by linarith)
    rw [hlog_div] at hE2_sum_bound
    linarith
  have hdiv : |checkMoebiusSum 1 1 x 1 - 1| ≤
      ((59 / 10000 + 81 / 100 * Mbar + 4228 / 10000 * Cbar) +
        (2 / 3 : ℝ) * (3 / 10000) *
          ((Real.log x - Real.eulerMascheroniConstant) -
            (Real.log 100000 - Real.eulerMascheroniConstant))) /
        (Real.log x - Real.eulerMascheroniConstant) :=
    (le_div_iff₀' hLx_pos).mpr hprod
  have hmono := div_affine_mono_le
    (K := 59 / 10000 + 81 / 100 * Mbar + 4228 / 10000 * Cbar)
    (α := (2 / 3 : ℝ) * (3 / 10000))
    (L := Real.log 100000 - Real.eulerMascheroniConstant)
    (u := Real.log x - Real.eulerMascheroniConstant)
    hL0_pos hLx_ge (by linarith [log_100000_bounds.2, hγ.1])
  have hden : (59 / 10000 + 81 / 100 * Mbar + 4228 / 10000 * Cbar) /
        (Real.log 100000 - Real.eulerMascheroniConstant) ≤
      (59 / 10000 + 81 / 100 * Mbar + 4228 / 10000 * Cbar) / (109356 / 10000) :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith [log_100000_bounds.1, hγ.2])
  exact hdiv.trans (hmono.trans hden)

/-! ### 2. Main Explicit Bound and General Corollaries -/

/-- Explicit upper bound for the unweighted first-order Möbius logarithmic sum: for every real
$X \ge 1$,
$$\check{m}_1^{(1)}(X, 1) = \sum_{1 \le n \le \lfloor X \rfloor_+}
  \frac{\mu(n)}{n} \log\left(\frac{X}{n}\right) \le \frac{100303}{100000},$$
attaining its global maximum $1.00302134\dots$ at $X = 30$.

Reference: Olivier Ramaré (2015), "Explicit estimates on several summatory functions involving the
Möbius function", *Math. Comp.* **84** (293), 1359–1387; see also M. Haye Betah (2019),
*Funct. Approx. Comment. Math.* **60** (2), 177–193. -/
theorem checkMoebiusSum_one_one_le {X : ℝ} (hX : 1 ≤ X) :
    checkMoebiusSum 1 1 X 1 ≤ (100303 / 100000 : ℝ) := by
  by_cases hXle : X ≤ 100000
  · exact checkMoebiusSum_one_one_le_of_le_cutoff hX hXle
  push Not at hXle
  have hXge : (100000 : ℝ) ≤ X := hXle.le
  have hfl_ge : 100000 ≤ ⌊X⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by simpa using hXge)
  obtain ⟨nM, hnM_mem, hnM_max⟩ := Finset.exists_max_image (Finset.Icc 100000 ⌊X⌋₊)
    (fun n : ℕ ↦ |moebiusReciprocalSum (n : ℝ)|)
    ⟨100000, Finset.mem_Icc.mpr ⟨le_rfl, hfl_ge⟩⟩
  set xM : ℝ := (nM : ℝ)
  have hxM_lo : (100000 : ℝ) ≤ xM := by
    simpa [xM] using (Nat.cast_le (α := ℝ)).mpr (Finset.mem_Icc.mp hnM_mem).1
  have hxM_hi : xM ≤ X :=
    (by simpa [xM] using (Nat.cast_le (α := ℝ)).mpr (Finset.mem_Icc.mp hnM_mem).2 :
      xM ≤ (⌊X⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
  have hM_max : ∀ t ∈ Set.Icc (100000 : ℝ) X,
      |moebiusReciprocalSum t| ≤ |moebiusReciprocalSum xM| := by
    intro t ht
    rw [moebiusReciprocalSum_eq_floor t]
    exact hnM_max ⌊t⌋₊ (Finset.mem_Icc.mpr
      ⟨(Nat.le_floor_iff (by linarith [ht.1])).mpr (by simpa using ht.1), Nat.floor_mono ht.2⟩)
  have hcont_C : ContinuousOn (fun t : ℝ ↦ |checkMoebiusSum 1 1 t 1 - 1|) (Set.Icc 100000 X) :=
    ((continuousOn_checkMoebiusSum_one_one (by norm_num)).sub continuousOn_const).abs
  obtain ⟨xC, hxC_mem, hxC_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hXge) hcont_C
  set M : ℝ := |moebiusReciprocalSum xM|
  set C : ℝ := |checkMoebiusSum 1 1 xC 1 - 1|
  set Mbar : ℝ := max (16 / 1000 : ℝ) M
  set Cbar : ℝ := max (15 / 10000 : ℝ) C
  have hM_all : ∀ t ∈ Set.Icc (500 : ℝ) X, |moebiusReciprocalSum t| ≤ Mbar := by
    intro t ht
    by_cases ht10 : t ≤ 100000
    · exact (abs_moebiusReciprocalSum_le_on_cutoff ht.1 ht10).trans (le_max_left _ _)
    · exact (hM_max t ⟨le_of_not_ge ht10, ht.2⟩).trans (le_max_right _ _)
  have hC_all : ∀ t ∈ Set.Icc (200 : ℝ) X, |checkMoebiusSum 1 1 t 1 - 1| ≤ Cbar := by
    intro t ht
    by_cases ht10 : t ≤ 100000
    · exact (abs_checkMoebiusSum_sub_one_le_on_cutoff.2 ht.1 ht10).trans (le_max_left _ _)
    · exact (hxC_max ⟨le_of_not_ge ht10, ht.2⟩).trans (le_max_right _ _)
  have hstepM : M ≤ (195 / 1000 + 481 / 100 * Mbar + 2 * Cbar) / (115129 / 10000) :=
    contraction_step_M hxM_lo hxM_hi (le_max_left _ _) (le_trans (by norm_num) (le_max_left _ _))
      hM_all hC_all
  have hstepC : C ≤ (59 / 10000 + 81 / 100 * Mbar + 4228 / 10000 * Cbar) / (109356 / 10000) :=
    contraction_step_C hxC_mem.1 hxC_mem.2 (le_max_left _ _)
      (le_trans (by norm_num) (le_max_left _ _)) hM_all hC_all
  have hC_bound : C ≤ 303 / 100000 := by
    by_cases hCsmall : C ≤ 15 / 10000
    · linarith
    · have hCbar_eq : Cbar = C := max_eq_right (le_of_not_ge hCsmall)
      rw [hCbar_eq] at hstepM hstepC
      by_cases hMsmall : M ≤ 16 / 1000
      · have hMbar_eq : Mbar = 16 / 1000 := max_eq_left hMsmall
        rw [hMbar_eq] at hstepC
        linarith
      · have hMbar_eq : Mbar = M := max_eq_right (le_of_not_ge hMsmall)
        rw [hMbar_eq] at hstepM hstepC
        linarith
  have hX_le_C : |checkMoebiusSum 1 1 X 1 - 1| ≤ C := hxC_max ⟨hXge, le_rfl⟩
  linarith [(abs_le.mp (hX_le_C.trans hC_bound)).2]

/-- General first-order coprime Möbius logarithmic sum upper bound: for all $q \ge 1$, $X \ge 1$,
and $\sigma \ge 1$,
$\check{m}_q^{(1)}(X, \sigma) \le 1.00303 \frac{q}{\varphi(q)} \bigl(1 + (\sigma - 1)\log X\bigr)$.
-/
theorem checkMoebiusSum_one_le {q : ℕ} {X σ : ℝ} (hq : 1 ≤ q) (hX : 1 ≤ X) (hσ : 1 ≤ σ) :
    checkMoebiusSum q 1 X σ ≤
      (100303 / 100000 : ℝ) * ((q : ℝ) / (q.totient : ℝ)) * (1 + (σ - 1) * Real.log X) :=
  checkMoebiusSum_one_le_of_unweighted (by norm_num) (fun _ hY ↦ checkMoebiusSum_one_one_le hY)
    hq hX hσ

/-- Unified upper bound for `checkMoebiusSum` across all orders $k \ge 1$: for all $q \ge 1$,
$k \ge 1$, $X \ge 1$, and $\sigma \ge 1$,
$\check{m}_q^{(k)}(X, \sigma) \le c_k \frac{q}{\varphi(q)} \bigl(k + (\sigma - 1)\log X\bigr)
(\log X)^{k - 1}$, with $c_1 = 1.00303$ and $c_k = 1$ for $k \ge 2$. -/
theorem checkMoebiusSum_le {q k : ℕ} {X σ : ℝ} (hq : 1 ≤ q) (hk : 1 ≤ k) (hX : 1 ≤ X)
    (hσ : 1 ≤ σ) :
    checkMoebiusSum q k X σ ≤
      (if k = 1 then (100303 / 100000 : ℝ) else 1) * ((q : ℝ) / (q.totient : ℝ)) *
        ((k : ℝ) + (σ - 1) * Real.log X) * (Real.log X) ^ (k - 1) := by
  rcases eq_or_lt_of_le hk with hkeq | hk2
  · subst hkeq
    simpa using checkMoebiusSum_one_le hq hX hσ
  · have hk_ne : k ≠ 1 := by omega
    simp only [hk_ne, ↓reduceIte, one_mul]
    exact checkMoebiusSum_le_of_two_le hq hk2 hX hσ

/-- Quadratic bound for the first-order coprime Möbius logarithmic sum: for all $q \ge 1$,
$X \ge 1$, and $\sigma \ge 1$,
$\check{m}_q^{(1)}(X, \sigma)^2 \le 1.00303 \frac{q}{\varphi(q)} \check{m}_q^{(1)}(X, \sigma)
\bigl(1 + (\sigma - 1)\log X\bigr)$. -/
theorem checkMoebiusSum_one_sq_le {q : ℕ} {X σ : ℝ} (hq : 1 ≤ q) (hX : 1 ≤ X) (hσ : 1 ≤ σ) :
    (checkMoebiusSum q 1 X σ) ^ 2 ≤
      (100303 / 100000 : ℝ) * ((q : ℝ) / (q.totient : ℝ)) * checkMoebiusSum q 1 X σ *
        (1 + (σ - 1) * Real.log X) := by
  have hnn : 0 ≤ checkMoebiusSum q 1 X σ := checkMoebiusSum_nonneg X hq le_rfl hσ
  have hub := checkMoebiusSum_one_le hq hX hσ
  calc (checkMoebiusSum q 1 X σ) ^ 2
      = checkMoebiusSum q 1 X σ * checkMoebiusSum q 1 X σ := sq _
    _ ≤ checkMoebiusSum q 1 X σ *
          ((100303 / 100000 : ℝ) * ((q : ℝ) / (q.totient : ℝ)) * (1 + (σ - 1) * Real.log X)) :=
        mul_le_mul_of_nonneg_left hub hnn
    _ = (100303 / 100000 : ℝ) * ((q : ℝ) / (q.totient : ℝ)) * checkMoebiusSum q 1 X σ *
          (1 + (σ - 1) * Real.log X) := by ring

/-! ### 3. Base Case and Sharpness Witnesses -/

/-- Direct base case on $1 \le X \le 2$: $\check{m}_1^{(1)}(X, 1) \le 1.00303$. -/
theorem checkMoebiusSum_one_one_le_of_le_two {X : ℝ} (hX1 : 1 ≤ X) (hX2 : X ≤ 2) :
    checkMoebiusSum 1 1 X 1 ≤ (100303 / 100000 : ℝ) := by
  rcases lt_or_eq_of_le hX2 with hlt | rfl
  · rw [checkMoebiusSum_one_of_one_le_lt_two 1 1 hX1 hlt 1, pow_one]
    have hlog : Real.log X ≤ Real.log 2 := Real.log_le_log (by linarith) hlt.le
    linarith [Real.log_two_lt_d9]
  · have hfl : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
    have hfilt : (Finset.Icc 1 2).filter (Nat.Coprime · 1) = {1, 2} := by decide
    rw [checkMoebiusSum_apply, hfl, hfilt, Finset.sum_pair (by decide)]
    have hmu1 : μ 1 = 1 := ArithmeticFunction.moebius_apply_one
    have hmu2 : μ 2 = -1 := ArithmeticFunction.moebius_apply_prime Nat.prime_two
    simp only [hmu1, hmu2, Real.rpow_one, pow_one, Nat.cast_one, div_one, Int.cast_one,
      Int.cast_neg]
    norm_num
    linarith [Real.log_two_lt_d9]

/-- Domain-sharpness counterexample for $k = 1$: at $q = 1$, $X = 1 / 2 \in (0, 1)$, and
$\sigma = 3 > 1$, $\check{m}_1^{(1)}(1 / 2, 3) = 0$ whereas the first-order upper-bound formula
evaluates to $1.00303 (1 - 2\log 2) < 0$. -/
theorem not_checkMoebiusSum_one_le_of_lt_one :
    checkMoebiusSum 1 1 (1 / 2 : ℝ) 3 = 0 ∧
      (100303 / 100000 : ℝ) * ((1 : ℝ) / ((1 : ℕ).totient : ℝ)) *
          (1 + (3 - 1) * Real.log (1 / 2 : ℝ)) <
        checkMoebiusSum 1 1 (1 / 2 : ℝ) 3 := by
  have h0 : checkMoebiusSum 1 1 (1 / 2 : ℝ) 3 = 0 :=
    checkMoebiusSum_eq_zero_of_lt_one 1 1 (by norm_num) 3
  have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  refine ⟨h0, ?_⟩
  rw [h0, hlog]
  norm_num [Nat.totient_one]
  linarith [Real.log_two_gt_d9]

private lemma le_log_of_expNegSplit_cert {p lo : ℕ} (hp : 0 < p)
    (hcert : (Complex.fpS : ℤ) ≤ (p : ℤ) * (Complex.expNegSplit (lo * 10000) - 25)) :
    (lo : ℝ) / 100000 ≤ Real.log (p : ℝ) := by
  set n : ℕ := lo * 10000
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hfpS_pos : (0 : ℝ) < (Complex.fpS : ℝ) := by norm_num [Complex.fpS_def]
  have herr := abs_le.mp (Complex.abs_fpVal_expNegSplit_sub_le n)
  rw [Complex.fpVal_def] at herr
  have hle_exp :
      ((Complex.expNegSplit n - 25 : ℤ) : ℝ) / (Complex.fpS : ℝ) ≤
        Real.exp (-((n : ℝ) / (Complex.fpS : ℝ))) := by
    push_cast
    rw [sub_div]
    linarith [herr.2]
  have hcertR : (Complex.fpS : ℝ) ≤ (p : ℝ) * ((Complex.expNegSplit n - 25 : ℤ) : ℝ) := by
    exact_mod_cast hcert
  have hmul : 1 ≤ (p : ℝ) * Real.exp (-((n : ℝ) / (Complex.fpS : ℝ))) := by
    have h1 : 1 ≤ (p : ℝ) * (((Complex.expNegSplit n - 25 : ℤ) : ℝ) / (Complex.fpS : ℝ)) := by
      rw [← mul_div_assoc, one_le_div hfpS_pos]
      exact hcertR
    exact h1.trans (mul_le_mul_of_nonneg_left hle_exp hpR.le)
  have hexp_le : Real.exp ((n : ℝ) / (Complex.fpS : ℝ)) ≤ (p : ℝ) := by
    calc Real.exp ((n : ℝ) / (Complex.fpS : ℝ))
        = 1 * Real.exp ((n : ℝ) / (Complex.fpS : ℝ)) := (one_mul _).symm
      _ ≤ (p : ℝ) * Real.exp (-((n : ℝ) / (Complex.fpS : ℝ))) *
            Real.exp ((n : ℝ) / (Complex.fpS : ℝ)) := by gcongr
      _ = (p : ℝ) := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have heq : (n : ℝ) / (Complex.fpS : ℝ) = (lo : ℝ) / 100000 := by
    simp only [n, Complex.fpS_def]
    push_cast
    ring
  rw [← heq]
  exact (Real.le_log_iff_exp_le hpR).mpr hexp_le

private lemma moebius_eq_zero_of_prime_sq {p n : ℕ} (hp : p.Prime) (hdvd : p * p ∣ n) :
    μ n = 0 :=
  ArithmeticFunction.moebius_eq_zero_of_not_squarefree fun hsf ↦ hp.not_isUnit (hsf p hdvd)

private lemma moebius_prime_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    μ (p * q) = 1 := by
  have hcop : p.Coprime q :=
    hp.coprime_iff_not_dvd.mpr fun hd ↦ hne ((hq.dvd_iff_eq hp.ne_one).mp hd).symm
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
    ArithmeticFunction.moebius_apply_prime hp, ArithmeticFunction.moebius_apply_prime hq]
  norm_num

/-- Constant-sharpness witness: at $X = 30$, $1.003 < \check{m}_1^{(1)}(30, 1)$, proving that the
higher-order leading constant $1$ fails for $k = 1$ and that Ramaré's constant $1.00303$ is sharp to
within $3 \times 10^{-5}$. -/
theorem one_lt_checkMoebiusSum_one_one_thirty :
    (1003 / 1000 : ℝ) < checkMoebiusSum 1 1 30 1 := by
  have hfl : ⌊(30 : ℝ)⌋₊ = 30 := by norm_num
  have hfilt : (Finset.Icc 1 30).filter (Nat.Coprime · 1) = Finset.Icc 1 30 := by
    ext n
    simp
  rw [checkMoebiusSum_apply, hfl, hfilt]
  iterate 29 rw [Finset.sum_Icc_succ_top (by norm_num)]
  rw [Finset.Icc_self, Finset.sum_singleton]
  have hm1 : μ 1 = 1 := ArithmeticFunction.moebius_apply_one
  have hm2 : μ 2 = -1 := ArithmeticFunction.moebius_apply_prime (by decide)
  have hm3 : μ 3 = -1 := ArithmeticFunction.moebius_apply_prime (by decide)
  have hm4 : μ 4 = 0 := moebius_eq_zero_of_prime_sq (p := 2) (by decide) (by decide)
  have hm5 : μ 5 = -1 := ArithmeticFunction.moebius_apply_prime (by decide)
  have hm6 : μ 6 = 1 := moebius_prime_mul (p := 2) (q := 3) (by decide) (by decide) (by decide)
  have hm7 : μ 7 = -1 := ArithmeticFunction.moebius_apply_prime (by decide)
  have hm8 : μ 8 = 0 := moebius_eq_zero_of_prime_sq (p := 2) (by decide) (by decide)
  have hm9 : μ 9 = 0 := moebius_eq_zero_of_prime_sq (p := 3) (by decide) (by decide)
  have hm10 : μ 10 = 1 := moebius_prime_mul (p := 2) (q := 5) (by decide) (by decide) (by decide)
  have hm11 : μ 11 = -1 := ArithmeticFunction.moebius_apply_prime (by decide)
  have hm12 : μ 12 = 0 := moebius_eq_zero_of_prime_sq (p := 2) (by decide) (by decide)
  have hm13 : μ 13 = -1 := ArithmeticFunction.moebius_apply_prime (by decide)
  have hm14 : μ 14 = 1 := moebius_prime_mul (p := 2) (q := 7) (by decide) (by decide) (by decide)
  have hm15 : μ 15 = 1 := moebius_prime_mul (p := 3) (q := 5) (by decide) (by decide) (by decide)
  have hm16 : μ 16 = 0 := moebius_eq_zero_of_prime_sq (p := 2) (by decide) (by decide)
  have hm17 : μ 17 = -1 := ArithmeticFunction.moebius_apply_prime (by decide)
  have hm18 : μ 18 = 0 := moebius_eq_zero_of_prime_sq (p := 3) (by decide) (by decide)
  have hm19 : μ 19 = -1 := ArithmeticFunction.moebius_apply_prime (by decide)
  have hm20 : μ 20 = 0 := moebius_eq_zero_of_prime_sq (p := 2) (by decide) (by decide)
  have hm21 : μ 21 = 1 := moebius_prime_mul (p := 3) (q := 7) (by decide) (by decide) (by decide)
  have hm22 : μ 22 = 1 := moebius_prime_mul (p := 2) (q := 11) (by decide) (by decide) (by decide)
  have hm23 : μ 23 = -1 := ArithmeticFunction.moebius_apply_prime (by decide)
  have hm24 : μ 24 = 0 := moebius_eq_zero_of_prime_sq (p := 2) (by decide) (by decide)
  have hm25 : μ 25 = 0 := moebius_eq_zero_of_prime_sq (p := 5) (by decide) (by decide)
  have hm26 : μ 26 = 1 := moebius_prime_mul (p := 2) (q := 13) (by decide) (by decide) (by decide)
  have hm27 : μ 27 = 0 := moebius_eq_zero_of_prime_sq (p := 3) (by decide) (by decide)
  have hm28 : μ 28 = 0 := moebius_eq_zero_of_prime_sq (p := 2) (by decide) (by decide)
  have hm29 : μ 29 = -1 := ArithmeticFunction.moebius_apply_prime (by decide)
  simp only [hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11, hm12, hm13, hm14, hm15,
    hm16, hm17, hm18, hm19, hm20, hm21, hm22, hm23, hm24, hm25, hm26, hm27, hm28, hm29,
    Real.rpow_one, pow_one, Int.cast_zero, Int.cast_one, Int.cast_neg, zero_div, zero_mul,
    add_zero]
  have hl30_30 : Real.log ((30 : ℝ) / ((30 : ℕ) : ℝ)) = 0 := by norm_num
  rw [hl30_30, mul_zero, add_zero]
  norm_num only [Nat.cast_ofNat, Nat.cast_one]
  have hlog30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  have hlog15 : Real.log 15 = Real.log 3 + Real.log 5 := by
    rw [show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hlog10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hlog6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hlog30_7 : Real.log (30 / 7 : ℝ) = Real.log 30 - Real.log 7 :=
    Real.log_div (by norm_num) (by norm_num)
  have hlog30_11 : Real.log (30 / 11 : ℝ) = Real.log 30 - Real.log 11 :=
    Real.log_div (by norm_num) (by norm_num)
  have hlog30_13 : Real.log (30 / 13 : ℝ) = Real.log 30 - Real.log 13 :=
    Real.log_div (by norm_num) (by norm_num)
  have hlog15_7 : Real.log (15 / 7 : ℝ) = Real.log 15 - Real.log 7 :=
    Real.log_div (by norm_num) (by norm_num)
  have hlog30_17 : Real.log (30 / 17 : ℝ) = Real.log 30 - Real.log 17 :=
    Real.log_div (by norm_num) (by norm_num)
  have hlog30_19 : Real.log (30 / 19 : ℝ) = Real.log 30 - Real.log 19 :=
    Real.log_div (by norm_num) (by norm_num)
  have hlog10_7 : Real.log (10 / 7 : ℝ) = Real.log 10 - Real.log 7 :=
    Real.log_div (by norm_num) (by norm_num)
  have hlog15_11 : Real.log (15 / 11 : ℝ) = Real.log 15 - Real.log 11 :=
    Real.log_div (by norm_num) (by norm_num)
  have hlog30_23 : Real.log (30 / 23 : ℝ) = Real.log 30 - Real.log 23 :=
    Real.log_div (by norm_num) (by norm_num)
  have hlog15_13 : Real.log (15 / 13 : ℝ) = Real.log 15 - Real.log 13 :=
    Real.log_div (by norm_num) (by norm_num)
  have hlog30_29 : Real.log (30 / 29 : ℝ) = Real.log 30 - Real.log 29 :=
    Real.log_div (by norm_num) (by norm_num)
  rw [hlog30_7, hlog30_11, hlog30_13, hlog15_7, hlog30_17, hlog30_19, hlog10_7, hlog15_11,
    hlog30_23, hlog15_13, hlog30_29, hlog30, hlog15, hlog10, hlog6]
  have hp2 := le_log_of_expNegSplit_cert (p := 2) (lo := 69314) (by decide) (by decide)
  have hp3 := le_log_of_expNegSplit_cert (p := 3) (lo := 109860) (by decide) (by decide)
  have hp5 := le_log_of_expNegSplit_cert (p := 5) (lo := 160943) (by decide) (by decide)
  have hp7 := le_log_of_expNegSplit_cert (p := 7) (lo := 194590) (by decide) (by decide)
  have hp11 := le_log_of_expNegSplit_cert (p := 11) (lo := 239789) (by decide) (by decide)
  have hp13 := le_log_of_expNegSplit_cert (p := 13) (lo := 256494) (by decide) (by decide)
  have hp17 := le_log_of_expNegSplit_cert (p := 17) (lo := 283320) (by decide) (by decide)
  have hp19 := le_log_of_expNegSplit_cert (p := 19) (lo := 294443) (by decide) (by decide)
  have hp23 := le_log_of_expNegSplit_cert (p := 23) (lo := 313548) (by decide) (by decide)
  have hp29 := le_log_of_expNegSplit_cert (p := 29) (lo := 336729) (by decide) (by decide)
  norm_num at hp2 hp3 hp5 hp7 hp11 hp13 hp17 hp19 hp23 hp29
  linarith

end ArithmeticFunction
