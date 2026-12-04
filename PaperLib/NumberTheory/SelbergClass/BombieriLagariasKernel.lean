module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Bombieri–Lagarias / Mazhouda Test Functions and Mellin–Laplace Transforms

This module develops the one-parameter Bombieri–Lagarias test functions and their compactly
supported truncations used in the Weil–Barner explicit formula for generalized Li coefficients
in the Selberg class.

1. **Polynomial and exponential kernel**:
   `bombieriLagariasPoly a n x` is $\sum_{l=1}^{n} \binom{n}{l} \frac{(1 - 2a)^l}{(l-1)!} x^{l-1}$,
   `bombieriLagariasKernel a n x` multiplies by $e^{(1/2 - a)x}$. `bombieriLagariasTestFun`
   defines $f_{a,n}$ supported on $(-\infty, 0]$ with midpoint value $\frac{n}{2}(1 - 2a)$ at $0$.
   `bombieriLagariasTruncTestFun` defines the compact truncation $f_{a,n,X}$ on $[-\log X, 0]$
   with midpoint values at both jumps $-\log X$ and $0$ (guarded for $X \le 1$ against
   `Real.log (-x) = Real.log x`, while retaining the value $\frac{n}{2}(1 - 2a)$ at $x = 0$).
2. **Mellin–Laplace transforms**:
   Explicit antiderivative `monomialExpAntideriv` and interval integral of
   $\frac{x^{l-1}}{(l-1)!} e^{\alpha x}$ on $[-L, 0]$, yielding the closed-form truncated transform
   $H_{a,n,X}(s)$ for all $X \ge 1$ and $s \neq a$, the polynomial case $s = a$, specializations
   at $s = 0$ and $s = 1$, quantitative $O((\log X)^n / X^{\sigma - a})$ bounds on half-planes
   $\mathrm{Re}(s) \ge \sigma > a$, integrability and improper transform evaluation
   $H_{a,n}(s) = 1 - \left(1 + \frac{2a - 1}{s - a}\right)^n$ for $\mathrm{Re}(s) > a$,
   and uniform convergence on closed right half-planes $\mathrm{Re}(s) \ge \sigma > a$.
3. **Barner / Weil regularity**:
   `IsMidpointNormalized` (with positive, negative, and `X = 1` sharpness witnesses), global
   finiteness of `eVariationOn (fun x ↦ f_{a,n,X}(x) * Real.exp (r * |x|)) Set.univ` for all
   $r \in \mathbb{R}$ (in particular $r = 1/2 + b$ for all $b$), `BoundedVariationOn` on every
   interval $[c, d]$, and first-order symmetric phase regularity $G(x) + G(-x) = 2 f(0) + O(|x|)$.
4. **Arithmetic sum identity**:
   Exact finite sums of $g(k) k^{-1/2} f_{a,n,X}(-\log k)$ for general $X > 1$ (explicit
   half-weight at integer $k = X$) and non-integer $X > 1$, plus the combined Weil arithmetic sum.

## Main declarations

- `bombieriLagariasPoly`, `bombieriLagariasPoly_def`, `bombieriLagariasPoly_zero`,
  `bombieriLagariasPoly_one`, `bombieriLagariasPoly_eval_zero`, `bombieriLagariasPoly_half`,
  `contDiff_bombieriLagariasPoly`, `continuous_bombieriLagariasPoly`,
  `differentiable_bombieriLagariasPoly`
- `bombieriLagariasKernel`, `bombieriLagariasKernel_def`, `bombieriLagariasKernel_zero`,
  `bombieriLagariasKernel_one`, `bombieriLagariasKernel_eval_zero`, `bombieriLagariasKernel_half`,
  `contDiff_bombieriLagariasKernel`, `continuous_bombieriLagariasKernel`,
  `differentiable_bombieriLagariasKernel`
- `bombieriLagariasTestFun`, `bombieriLagariasTestFun_def`, `bombieriLagariasTestFun_of_neg`,
  `bombieriLagariasTestFun_eval_zero`, `bombieriLagariasTestFun_of_pos`,
  `bombieriLagariasTestFun_zero`
- `bombieriLagariasTruncTestFun`, `bombieriLagariasTruncTestFun_def`,
  `bombieriLagariasTruncTestFun_zero`, `bombieriLagariasTruncTestFun_eval_zero`,
  `bombieriLagariasTruncTestFun_of_mem_Ioo`, `bombieriLagariasTruncTestFun_at_neg_log`,
  `bombieriLagariasTruncTestFun_eq_zero_of_pos`,
  `bombieriLagariasTruncTestFun_eq_zero_of_lt_neg_log`,
  `bombieriLagariasTruncTestFun_eq_zero_of_le_one`,
  `bombieriLagariasTruncTestFun_at_log_nat`, `bombieriLagariasTruncTestFun_at_neg_log_k`,
  `bombieriLagariasTruncTestFun_at_neg_log_k_eq`
- `weilTransform`, `weilTransform_def`, `bombieriLagariasTransform`,
  `bombieriLagariasTransform_def`, `bombieriLagariasTransform_zero_index`,
  `bombieriLagariasTruncTransform`, `bombieriLagariasTruncTransform_def`,
  `bombieriLagariasTruncTransform_zero_index`, `bombieriLagariasTruncTransform_of_le_one`,
  `bombieriLagariasTruncTransform_eq_intervalIntegral`
- `monomialExpAntideriv`, `monomialExpAntideriv_def`, `hasDerivAt_monomialExpAntideriv`,
  `integral_monomial_div_factorial_mul_exp`
- `bombieriLagariasTruncTransform_eq`, `bombieriLagariasTruncTransform_at_param`,
  `bombieriLagariasTruncTransform_zero`, `bombieriLagariasTruncTransform_one`
- `norm_truncTransform_sub_rational_le`, `exists_norm_truncTransform_sub_rational_le_of_le_re`,
  `exists_norm_truncTransform_one_sub_le`, `tendsto_bombieriLagariasTruncTransform_one`
- `integrable_bombieriLagariasTestFun_mul_exp`, `bombieriLagariasTransform_eq`,
  `tendsto_bombieriLagariasTruncTransform`, `tendstoUniformlyOn_bombieriLagariasTruncTransform`
- `IsMidpointNormalized`, `isMidpointNormalized_def`, `isMidpointNormalized_iff`,
  `isMidpointNormalized_of_continuous`, `not_isMidpointNormalized_indicator_zero`,
  `isMidpointNormalized_bombieriLagariasTestFun`,
  `isMidpointNormalized_bombieriLagariasTruncTestFun`,
  `not_isMidpointNormalized_bombieriLagariasTruncTestFun_at_one`
- `eVariationOn_bombieriLagariasTruncTestFun_mul_exp_abs_lt_top`,
  `boundedVariationOn_bombieriLagariasTruncTestFun_univ`,
  `boundedVariationOn_bombieriLagariasTruncTestFun`,
  `eVariationOn_bombieriLagariasTruncTestFun_barner_lt_top`,
  `exists_pos_eVariationOn_bombieriLagariasTruncTestFun_lt_top`,
  `isBigO_bombieriLagariasTruncTestFun_symm_phase`
- `sum_weighted_bombieriLagariasTruncTestFun_eq_general`,
  `sum_weighted_bombieriLagariasTruncTestFun_eq`,
  `sum_weil_arith_bombieriLagariasTruncTestFun_eq`
-/

@[expose] public section

namespace SelbergClass

open Complex Real Filter MeasureTheory Set Topology
open scoped NNReal ENNReal

/-! ### 1. Polynomial, Kernel, and Test Functions -/

/-- The polynomial factor $\sum_{l=1}^{n} \binom{n}{l} \frac{(1 - 2a)^l}{(l-1)!} x^{l-1}$. -/
noncomputable def bombieriLagariasPoly (a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 n,
    (n.choose l : ℝ) * (1 - 2 * a) ^ l / ((l - 1).factorial : ℝ) * x ^ (l - 1)

lemma bombieriLagariasPoly_def (a : ℝ) (n : ℕ) (x : ℝ) :
    bombieriLagariasPoly a n x =
      ∑ l ∈ Finset.Icc 1 n,
        (n.choose l : ℝ) * (1 - 2 * a) ^ l / ((l - 1).factorial : ℝ) * x ^ (l - 1) := rfl

@[simp]
lemma bombieriLagariasPoly_zero (a x : ℝ) : bombieriLagariasPoly a 0 x = 0 := by
  simp [bombieriLagariasPoly]

@[simp]
lemma bombieriLagariasPoly_one (a x : ℝ) : bombieriLagariasPoly a 1 x = 1 - 2 * a := by
  simp [bombieriLagariasPoly]

@[simp]
lemma bombieriLagariasPoly_eval_zero (a : ℝ) (n : ℕ) :
    bombieriLagariasPoly a n 0 = (n : ℝ) * (1 - 2 * a) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [bombieriLagariasPoly, Finset.sum_eq_single 1]
    · simp
    · intro l hl hl1
      have hge : 1 ≤ l := (Finset.mem_Icc.mp hl).1
      simp [zero_pow (show l - 1 ≠ 0 by omega)]
    · intro h1; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos m⟩) h1

lemma bombieriLagariasPoly_half (n : ℕ) (x : ℝ) : bombieriLagariasPoly (1 / 2) n x = 0 := by
  rw [bombieriLagariasPoly]
  refine Finset.sum_eq_zero fun l hl ↦ ?_
  have hl0 : l ≠ 0 := by have := (Finset.mem_Icc.mp hl).1; omega
  simp [zero_pow hl0]

lemma contDiff_bombieriLagariasPoly (a : ℝ) (n : ℕ) (k : WithTop ℕ∞) :
    ContDiff ℝ k (bombieriLagariasPoly a n) := by
  unfold bombieriLagariasPoly
  exact ContDiff.sum fun l _ ↦ contDiff_const.mul (contDiff_id.pow (l - 1))

lemma continuous_bombieriLagariasPoly (a : ℝ) (n : ℕ) :
    Continuous (bombieriLagariasPoly a n) :=
  (contDiff_bombieriLagariasPoly a n 0).continuous

lemma differentiable_bombieriLagariasPoly (a : ℝ) (n : ℕ) :
    Differentiable ℝ (bombieriLagariasPoly a n) :=
  (contDiff_bombieriLagariasPoly a n 1).differentiable (by simp)

/-- The Bombieri–Lagarias / Mazhouda exponential-polynomial kernel
$P_{a, n}(x) = e^{(1/2 - a)x} \mathrm{bombieriLagariasPoly}(a, n, x)$. -/
noncomputable def bombieriLagariasKernel (a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.exp ((1 / 2 - a) * x) * bombieriLagariasPoly a n x

lemma bombieriLagariasKernel_def (a : ℝ) (n : ℕ) (x : ℝ) :
    bombieriLagariasKernel a n x = Real.exp ((1 / 2 - a) * x) * bombieriLagariasPoly a n x := rfl

@[simp]
lemma bombieriLagariasKernel_zero (a x : ℝ) : bombieriLagariasKernel a 0 x = 0 := by
  simp [bombieriLagariasKernel]

@[simp]
lemma bombieriLagariasKernel_one (a x : ℝ) :
    bombieriLagariasKernel a 1 x = Real.exp ((1 / 2 - a) * x) * (1 - 2 * a) := by
  simp [bombieriLagariasKernel]

@[simp]
lemma bombieriLagariasKernel_eval_zero (a : ℝ) (n : ℕ) :
    bombieriLagariasKernel a n 0 = (n : ℝ) * (1 - 2 * a) := by
  simp [bombieriLagariasKernel]

lemma bombieriLagariasKernel_half (n : ℕ) (x : ℝ) :
    bombieriLagariasKernel (1 / 2) n x = 0 := by
  rw [bombieriLagariasKernel, bombieriLagariasPoly_half, mul_zero]

lemma contDiff_bombieriLagariasKernel (a : ℝ) (n : ℕ) (k : WithTop ℕ∞) :
    ContDiff ℝ k (bombieriLagariasKernel a n) := by
  unfold bombieriLagariasKernel
  exact ((contDiff_const.mul contDiff_id).exp).mul (contDiff_bombieriLagariasPoly a n k)

lemma continuous_bombieriLagariasKernel (a : ℝ) (n : ℕ) :
    Continuous (bombieriLagariasKernel a n) :=
  (contDiff_bombieriLagariasKernel a n 0).continuous

lemma differentiable_bombieriLagariasKernel (a : ℝ) (n : ℕ) :
    Differentiable ℝ (bombieriLagariasKernel a n) :=
  (contDiff_bombieriLagariasKernel a n 1).differentiable (by simp)

/-- The untruncated test function $f_{a, n}$: equals $P_{a, n}(x)$ for $x < 0$,
$\frac{n}{2}(1 - 2a)$ at $x = 0$, and $0$ for $x > 0$. -/
noncomputable def bombieriLagariasTestFun (a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  if x < 0 then bombieriLagariasKernel a n x
  else if x = 0 then (n : ℝ) / 2 * (1 - 2 * a)
  else 0

lemma bombieriLagariasTestFun_def (a : ℝ) (n : ℕ) (x : ℝ) :
    bombieriLagariasTestFun a n x =
      if x < 0 then bombieriLagariasKernel a n x
      else if x = 0 then (n : ℝ) / 2 * (1 - 2 * a)
      else 0 := rfl

lemma bombieriLagariasTestFun_of_neg {a x : ℝ} {n : ℕ} (hx : x < 0) :
    bombieriLagariasTestFun a n x = bombieriLagariasKernel a n x := by
  simp [bombieriLagariasTestFun, hx]

@[simp]
lemma bombieriLagariasTestFun_eval_zero (a : ℝ) (n : ℕ) :
    bombieriLagariasTestFun a n 0 = (n : ℝ) / 2 * (1 - 2 * a) := by
  simp [bombieriLagariasTestFun]

lemma bombieriLagariasTestFun_of_pos {a x : ℝ} {n : ℕ} (hx : 0 < x) :
    bombieriLagariasTestFun a n x = 0 := by
  simp [bombieriLagariasTestFun, not_lt.mpr hx.le, hx.ne']

@[simp]
lemma bombieriLagariasTestFun_zero (a x : ℝ) : bombieriLagariasTestFun a 0 x = 0 := by
  simp [bombieriLagariasTestFun]

/-- The truncated test function $f_{a, n, X}$ on $[-\log X, 0]$ for $X > 1$, with midpoint values
at $-\log X$ and $0$. Guarding the first two branches with `1 < X` prevents `Real.log (-x) =
Real.log x` from activating when $X \le 1$, while the $x = 0$ branch retains the value
$\frac{n}{2}(1 - 2a)$ for all $X$. -/
noncomputable def bombieriLagariasTruncTestFun (a : ℝ) (n : ℕ) (X x : ℝ) : ℝ :=
  if 1 < X ∧ -Real.log X < x ∧ x < 0 then bombieriLagariasKernel a n x
  else if x = -Real.log X ∧ 1 < X then bombieriLagariasKernel a n (-Real.log X) / 2
  else if x = 0 then (n : ℝ) / 2 * (1 - 2 * a)
  else 0

lemma bombieriLagariasTruncTestFun_def (a : ℝ) (n : ℕ) (X x : ℝ) :
    bombieriLagariasTruncTestFun a n X x =
      if 1 < X ∧ -Real.log X < x ∧ x < 0 then bombieriLagariasKernel a n x
      else if x = -Real.log X ∧ 1 < X then bombieriLagariasKernel a n (-Real.log X) / 2
      else if x = 0 then (n : ℝ) / 2 * (1 - 2 * a)
      else 0 := rfl

@[simp]
lemma bombieriLagariasTruncTestFun_zero (a X x : ℝ) :
    bombieriLagariasTruncTestFun a 0 X x = 0 := by
  simp [bombieriLagariasTruncTestFun]

@[simp]
lemma bombieriLagariasTruncTestFun_eval_zero (a : ℝ) (n : ℕ) (X : ℝ) :
    bombieriLagariasTruncTestFun a n X 0 = (n : ℝ) / 2 * (1 - 2 * a) := by
  simp only [bombieriLagariasTruncTestFun, lt_irrefl, and_false, ↓reduceIte]
  split_ifs with h
  · linarith [Real.log_pos h.2, h.1]
  · rfl

lemma bombieriLagariasTruncTestFun_of_mem_Ioo {a X x : ℝ} {n : ℕ}
    (hX : 1 < X) (hx₁ : -Real.log X < x) (hx₂ : x < 0) :
    bombieriLagariasTruncTestFun a n X x = bombieriLagariasKernel a n x := by
  simp [bombieriLagariasTruncTestFun, hX, hx₁, hx₂]

lemma bombieriLagariasTruncTestFun_at_neg_log {a X : ℝ} {n : ℕ} (hX : 1 < X) :
    bombieriLagariasTruncTestFun a n X (-Real.log X) =
      bombieriLagariasKernel a n (-Real.log X) / 2 := by
  simp [bombieriLagariasTruncTestFun, hX]

lemma bombieriLagariasTruncTestFun_eq_zero_of_pos {a X x : ℝ} {n : ℕ} (hx : 0 < x) :
    bombieriLagariasTruncTestFun a n X x = 0 := by
  unfold bombieriLagariasTruncTestFun
  split_ifs with h1 h2 h3
  · linarith [h1.2.2]
  · linarith [Real.log_pos h2.2, h2.1]
  · linarith
  · rfl

lemma bombieriLagariasTruncTestFun_eq_zero_of_lt_neg_log {a X x : ℝ} {n : ℕ}
    (hX : 1 ≤ X) (hx : x < -Real.log X) :
    bombieriLagariasTruncTestFun a n X x = 0 := by
  have hlog : 0 ≤ Real.log X := Real.log_nonneg hX
  unfold bombieriLagariasTruncTestFun
  split_ifs with h1 h2 h3 <;> linarith

lemma bombieriLagariasTruncTestFun_eq_zero_of_le_one {a X x : ℝ} {n : ℕ}
    (hX : X ≤ 1) (hx : x ≠ 0) :
    bombieriLagariasTruncTestFun a n X x = 0 := by
  unfold bombieriLagariasTruncTestFun
  simp [not_lt.mpr hX, hx]

lemma bombieriLagariasTruncTestFun_at_log_nat {a X : ℝ} {n k : ℕ} (hk : 1 < k) :
    bombieriLagariasTruncTestFun a n X (Real.log k) = 0 :=
  bombieriLagariasTruncTestFun_eq_zero_of_pos (Real.log_pos (by exact_mod_cast hk))

private lemma kernel_neg_log_nat_div_sqrt (a : ℝ) (n : ℕ) {k : ℕ} (hk : 0 < k) :
    bombieriLagariasKernel a n (-Real.log k) / Real.sqrt k =
      (1 / (k : ℝ) ^ (1 - a)) *
        ∑ l ∈ Finset.Icc 1 n,
          (n.choose l : ℝ) * (-1 : ℝ) ^ (l - 1) * (1 - 2 * a) ^ l /
            ((l - 1).factorial : ℝ) * (Real.log k) ^ (l - 1) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hexp :
      Real.exp ((1 / 2 - a) * -Real.log (k : ℝ)) / Real.sqrt (k : ℝ) =
        1 / (k : ℝ) ^ (1 - a) := by
    rw [Real.sqrt_eq_rpow, show (1 / 2 - a) * -Real.log (k : ℝ) =
      Real.log (k : ℝ) * (a - 1 / 2) by ring, ← Real.rpow_def_of_pos hkpos,
      ← Real.rpow_sub hkpos, one_div ((k : ℝ) ^ (1 - a)), ← Real.rpow_neg hkpos.le]
    congr 1; ring
  rw [bombieriLagariasKernel, mul_div_right_comm, hexp]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [neg_eq_neg_one_mul (Real.log (k : ℝ)), mul_pow]; ring

/-- Pointwise evaluation of `bombieriLagariasTruncTestFun a n X (-Real.log k) / Real.sqrt k`
for integers `1 < k < X`. -/
theorem bombieriLagariasTruncTestFun_at_neg_log_k {a X : ℝ} {n k : ℕ}
    (hk : 1 < k) (hkX : (k : ℝ) < X) :
    bombieriLagariasTruncTestFun a n X (-Real.log k) / Real.sqrt k =
      (1 / (k : ℝ) ^ (1 - a)) *
        ∑ l ∈ Finset.Icc 1 n,
          (n.choose l : ℝ) * (-1 : ℝ) ^ (l - 1) * (1 - 2 * a) ^ l /
            ((l - 1).factorial : ℝ) * (Real.log k) ^ (l - 1) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have h1k : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [bombieriLagariasTruncTestFun_of_mem_Ioo (h1k.trans hkX)
    (neg_lt_neg (Real.log_lt_log hkpos hkX)) (neg_lt_zero.mpr (Real.log_pos h1k))]
  exact kernel_neg_log_nat_div_sqrt a n (by omega)

/-- Pointwise evaluation at the integer boundary `k = X > 1`, carrying the midpoint factor
`1 / 2`. -/
theorem bombieriLagariasTruncTestFun_at_neg_log_k_eq {a X : ℝ} {n k : ℕ}
    (hk : 1 < k) (hkX : (k : ℝ) = X) :
    bombieriLagariasTruncTestFun a n X (-Real.log k) / Real.sqrt k =
      (1 / 2) * ((1 / (k : ℝ) ^ (1 - a)) *
        ∑ l ∈ Finset.Icc 1 n,
          (n.choose l : ℝ) * (-1 : ℝ) ^ (l - 1) * (1 - 2 * a) ^ l /
            ((l - 1).factorial : ℝ) * (Real.log k) ^ (l - 1)) := by
  have hX : 1 < X := by rw [← hkX]; exact_mod_cast hk
  rw [hkX, bombieriLagariasTruncTestFun_at_neg_log hX, ← hkX, div_right_comm, ← one_div_mul_eq_div]
  rw [kernel_neg_log_nat_div_sqrt a n (by omega)]

/-! ### 2. Weil / Mellin–Laplace Transform and Monomial-Exponential Antiderivative -/

/-- The Weil / Mellin–Laplace transform
$H(s) = \int_{-\infty}^{+\infty} f(x) e^{(s - 1/2)x}\,dx$. -/
noncomputable def weilTransform (f : ℝ → ℝ) (s : ℂ) : ℂ :=
  ∫ x : ℝ, (f x : ℂ) * Complex.exp ((s - 1 / 2) * (x : ℂ))

lemma weilTransform_def (f : ℝ → ℝ) (s : ℂ) :
    weilTransform f s = ∫ x : ℝ, (f x : ℂ) * Complex.exp ((s - 1 / 2) * (x : ℂ)) := rfl

/-- The Mellin–Laplace transform $H_{a, n}(s)$ of `bombieriLagariasTestFun a n`. -/
noncomputable def bombieriLagariasTransform (a : ℝ) (n : ℕ) (s : ℂ) : ℂ :=
  weilTransform (bombieriLagariasTestFun a n) s

lemma bombieriLagariasTransform_def (a : ℝ) (n : ℕ) (s : ℂ) :
    bombieriLagariasTransform a n s = weilTransform (bombieriLagariasTestFun a n) s := rfl

@[simp]
lemma bombieriLagariasTransform_zero_index (a : ℝ) (s : ℂ) :
    bombieriLagariasTransform a 0 s = 0 := by
  simp [bombieriLagariasTransform, weilTransform]

/-- The Mellin–Laplace transform $H_{a, n, X}(s)$ of `bombieriLagariasTruncTestFun a n X`. -/
noncomputable def bombieriLagariasTruncTransform (a : ℝ) (n : ℕ) (X : ℝ) (s : ℂ) : ℂ :=
  weilTransform (bombieriLagariasTruncTestFun a n X) s

lemma bombieriLagariasTruncTransform_def (a : ℝ) (n : ℕ) (X : ℝ) (s : ℂ) :
    bombieriLagariasTruncTransform a n X s =
      weilTransform (bombieriLagariasTruncTestFun a n X) s := rfl

@[simp]
lemma bombieriLagariasTruncTransform_zero_index (a X : ℝ) (s : ℂ) :
    bombieriLagariasTruncTransform a 0 X s = 0 := by
  simp [bombieriLagariasTruncTransform, weilTransform]

lemma bombieriLagariasTruncTransform_of_le_one {a X : ℝ} {n : ℕ} {s : ℂ} (hX : X ≤ 1) :
    bombieriLagariasTruncTransform a n X s = 0 := by
  rw [bombieriLagariasTruncTransform, weilTransform]
  have hzero : (fun x : ℝ ↦ (bombieriLagariasTruncTestFun a n X x : ℂ) *
      Complex.exp ((s - 1 / 2) * (x : ℂ))) =ᵐ[volume] fun _ ↦ (0 : ℂ) := by
    filter_upwards [show ∀ᵐ x : ℝ ∂volume, x ≠ 0 by rw [ae_iff]; simp] with x hx
    simp [bombieriLagariasTruncTestFun_eq_zero_of_le_one hX hx]
  rw [integral_congr_ae hzero, integral_zero]

/-- For $X \ge 1$, `bombieriLagariasTruncTransform` equals the interval integral over
$[-\log X, 0]$. -/
theorem bombieriLagariasTruncTransform_eq_intervalIntegral {a X : ℝ} {n : ℕ} {s : ℂ}
    (hX : 1 ≤ X) :
    bombieriLagariasTruncTransform a n X s =
      ∫ x in (-Real.log X)..0,
        (bombieriLagariasKernel a n x : ℂ) * Complex.exp ((s - 1 / 2) * (x : ℂ)) := by
  rcases hX.eq_or_lt with rfl | hXgt
  · simp [bombieriLagariasTruncTransform_of_le_one le_rfl]
  rw [bombieriLagariasTruncTransform, weilTransform,
    intervalIntegral.integral_of_le (neg_nonpos.mpr (Real.log_pos hXgt).le),
    ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae ?_
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ -Real.log X ∧ x ≠ 0 :=
    (show ∀ᵐ x : ℝ ∂volume, x ≠ -Real.log X by rw [ae_iff]; simp).and
      (by rw [ae_iff]; simp)
  filter_upwards [hne] with x ⟨hx1, hx2⟩
  by_cases hmem : x ∈ Ioc (-Real.log X) 0
  · rw [indicator_of_mem hmem,
      bombieriLagariasTruncTestFun_of_mem_Ioo hXgt hmem.1 (lt_of_le_of_ne hmem.2 hx2)]
  · rw [indicator_of_notMem hmem]
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at hmem
    rcases hmem with hle | hpos
    · simp [bombieriLagariasTruncTestFun_eq_zero_of_lt_neg_log hXgt.le (lt_of_le_of_ne hle hx1)]
    · simp [bombieriLagariasTruncTestFun_eq_zero_of_pos hpos]

/-- Explicit antiderivative of $\frac{x^{l-1}}{(l-1)!} e^{\alpha x}$ for $\alpha \neq 0$ and
$l \ge 1$: $F_l(x) = e^{\alpha x} \sum_{m=0}^{l-1} \frac{(-1)^{l-1-m} x^m}{m!\,\alpha^{l-m}}$. -/
noncomputable def monomialExpAntideriv (α : ℂ) (l : ℕ) (x : ℝ) : ℂ :=
  Complex.exp (α * (x : ℂ)) *
    ∑ m ∈ Finset.range l,
      (-1 : ℂ) ^ (l - 1 - m) * (x : ℂ) ^ m / ((m.factorial : ℂ) * α ^ (l - m))

lemma monomialExpAntideriv_def (α : ℂ) (l : ℕ) (x : ℝ) :
    monomialExpAntideriv α l x =
      Complex.exp (α * (x : ℂ)) *
        ∑ m ∈ Finset.range l,
          (-1 : ℂ) ^ (l - 1 - m) * (x : ℂ) ^ m / ((m.factorial : ℂ) * α ^ (l - m)) := rfl

private lemma monomialExpAntideriv_succ (α : ℂ) (l : ℕ) (x : ℝ) :
    monomialExpAntideriv α (l + 1) x =
      Complex.exp (α * (x : ℂ)) * ((x : ℂ) ^ l / ((l.factorial : ℂ) * α)) -
        α⁻¹ * monomialExpAntideriv α l x := by
  unfold monomialExpAntideriv
  rw [Finset.sum_range_succ, mul_add]
  have hlast : (-1 : ℂ) ^ (l + 1 - 1 - l) * (x : ℂ) ^ l / ((l.factorial : ℂ) * α ^ (l + 1 - l)) =
      (x : ℂ) ^ l / ((l.factorial : ℂ) * α) := by simp
  rw [hlast, add_comm, sub_eq_add_neg,
    show -(α⁻¹ * (Complex.exp (α * (x : ℂ)) * _)) =
      Complex.exp (α * (x : ℂ)) *
        (-(α⁻¹ * ∑ m ∈ Finset.range l,
          (-1 : ℂ) ^ (l - 1 - m) * (x : ℂ) ^ m / ((m.factorial : ℂ) * α ^ (l - m)))) by ring]
  congr 2
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hml : m < l := Finset.mem_range.mp hm
  rw [show l + 1 - 1 - m = (l - 1 - m) + 1 by omega, show l + 1 - m = (l - m) + 1 by omega,
    pow_succ, pow_succ]
  ring

/-- Derivative of `monomialExpAntideriv α l`: $\frac{d}{dx} F_l(x) = \frac{x^{l-1}}{(l-1)!}
e^{\alpha x}$ for $\alpha \neq 0$ and $l \ge 1$. -/
theorem hasDerivAt_monomialExpAntideriv {α : ℂ} (hα : α ≠ 0) {l : ℕ} (hl : 1 ≤ l) (x : ℝ) :
    HasDerivAt (monomialExpAntideriv α l)
      ((x : ℂ) ^ (l - 1) / ((l - 1).factorial : ℂ) * Complex.exp (α * (x : ℂ))) x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hl
  have h_exp : HasDerivAt (fun t : ℝ ↦ Complex.exp (α * (t : ℂ)))
      (Complex.exp (α * (x : ℂ)) * α) x :=
    ((hasDerivAt_id (x : ℂ)).const_mul α).cexp.comp_ofReal |> fun h ↦ by simpa using h
  clear hl
  induction k with
  | zero =>
    have hfun : monomialExpAntideriv α 1 = fun t : ℝ ↦ Complex.exp (α * (t : ℂ)) * α⁻¹ := by
      ext t; simp [monomialExpAntideriv, div_eq_mul_inv]
    rw [hfun]
    convert h_exp.mul_const α⁻¹ using 1
    simp [mul_assoc, mul_inv_cancel₀ hα]
  | succ k ih =>
    have hfun : monomialExpAntideriv α (k + 1 + 1) = fun t : ℝ ↦
        Complex.exp (α * (t : ℂ)) * ((t : ℂ) ^ (k + 1) / (((k + 1).factorial : ℂ) * α)) -
          α⁻¹ * monomialExpAntideriv α (k + 1) t := by
      ext t; exact monomialExpAntideriv_succ α (k + 1) t
    rw [hfun]
    have h_pow : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (k + 1)) ((k + 1 : ℂ) * (x : ℂ) ^ k) x := by
      simpa using (hasDerivAt_pow (k + 1) (x : ℂ)).comp_ofReal
    have h_sub := (h_exp.mul (h_pow.div_const (((k + 1).factorial : ℂ) * α))).sub
      (HasDerivAt.const_mul α⁻¹ ih)
    convert h_sub using 1
    have hfac : ((k + 1).factorial : ℂ) = (k + 1 : ℂ) * (k.factorial : ℂ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hkfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    simp only [Nat.add_sub_cancel]
    rw [hfac]; field_simp [hα, hkfac, hk1]; ring

/-- Explicit interval integral of $\frac{x^{l-1}}{(l-1)!} e^{\alpha x}$ on $[-L, 0]$ for
$\alpha \neq 0$ and $l \ge 1$. -/
theorem integral_monomial_div_factorial_mul_exp {α : ℂ} (hα : α ≠ 0) {l : ℕ} (hl : 1 ≤ l)
    (L : ℝ) :
    ∫ x in (-L)..0,
        (x : ℂ) ^ (l - 1) / ((l - 1).factorial : ℂ) * Complex.exp (α * (x : ℂ)) =
      (-1 : ℂ) ^ (l - 1) / α ^ l *
        (1 - Complex.exp (-α * (L : ℂ)) *
          ∑ k ∈ Finset.range l, (α * (L : ℂ)) ^ k / (k.factorial : ℂ)) := by
  have hcont : Continuous (fun x : ℝ ↦
      (x : ℂ) ^ (l - 1) / ((l - 1).factorial : ℂ) * Complex.exp (α * (x : ℂ))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -L) (b := 0)
    (fun x _ ↦ hasDerivAt_monomialExpAntideriv hα hl x) (hcont.intervalIntegrable (-L) 0)]
  have h0 : monomialExpAntideriv α l 0 = (-1 : ℂ) ^ (l - 1) / α ^ l := by
    unfold monomialExpAntideriv
    rw [Finset.sum_eq_single 0 (fun m _ hm ↦ by simp [zero_pow hm])
      (fun h ↦ absurd (Finset.mem_range.mpr hl) h)]
    simp
  have hL : monomialExpAntideriv α l (-L) = (-1 : ℂ) ^ (l - 1) / α ^ l *
      (Complex.exp (-α * (L : ℂ)) *
        ∑ k ∈ Finset.range l, (α * (L : ℂ)) ^ k / (k.factorial : ℂ)) := by
    unfold monomialExpAntideriv
    rw [show α * ((-L : ℝ) : ℂ) = -α * (L : ℂ) by push_cast; ring,
      mul_left_comm ((-1 : ℂ) ^ (l - 1) / α ^ l) (Complex.exp (-α * (L : ℂ)))]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkl : k < l := Finset.mem_range.mp hk
    have hp1 : (-1 : ℂ) ^ (l - 1 - k) * (-1 : ℂ) ^ k = (-1 : ℂ) ^ (l - 1) := by
      rw [← pow_add]; congr 1; omega
    have hp2 : α ^ (l - k) * α ^ k = α ^ l := by rw [← pow_add]; congr 1; omega
    have hαl : α ^ l ≠ 0 := pow_ne_zero l hα
    have hαlk : α ^ (l - k) ≠ 0 := pow_ne_zero (l - k) hα
    have hkfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [show ((-L : ℝ) : ℂ) ^ k = (-1 : ℂ) ^ k * (L : ℂ) ^ k by
      push_cast; rw [neg_eq_neg_one_mul, mul_pow], mul_pow]
    field_simp [hαl, hαlk, hkfac]
    rw [← hp2, ← hp1]; ring
  rw [h0, hL]; ring

/-! ### 3. Closed-Form Truncated Transform, Specializations, and Quantitative Bounds -/

private lemma kernel_mul_exp_eq_sum (a : ℝ) (n : ℕ) (s : ℂ) (x : ℝ) :
    (bombieriLagariasKernel a n x : ℂ) * Complex.exp ((s - 1 / 2) * (x : ℂ)) =
      ∑ l ∈ Finset.Icc 1 n,
        (n.choose l : ℂ) * (1 - 2 * (a : ℂ)) ^ l *
          ((x : ℂ) ^ (l - 1) / ((l - 1).factorial : ℂ) *
            Complex.exp ((s - (a : ℂ)) * (x : ℂ))) := by
  rw [bombieriLagariasKernel, bombieriLagariasPoly]
  push_cast
  have hexp : Complex.exp ((1 / 2 - (a : ℂ)) * (x : ℂ)) * Complex.exp ((s - 1 / 2) * (x : ℂ)) =
      Complex.exp ((s - (a : ℂ)) * (x : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  calc
    (Complex.exp ((1 / 2 - (a : ℂ)) * (x : ℂ)) *
        ∑ l ∈ Finset.Icc 1 n,
          (n.choose l : ℂ) * (1 - 2 * (a : ℂ)) ^ l / ((l - 1).factorial : ℂ) *
            (x : ℂ) ^ (l - 1)) * Complex.exp ((s - 1 / 2) * (x : ℂ))
      = (Complex.exp ((1 / 2 - (a : ℂ)) * (x : ℂ)) * Complex.exp ((s - 1 / 2) * (x : ℂ))) *
          ∑ l ∈ Finset.Icc 1 n,
            (n.choose l : ℂ) * (1 - 2 * (a : ℂ)) ^ l / ((l - 1).factorial : ℂ) *
              (x : ℂ) ^ (l - 1) := by ring
    _ = _ := by rw [hexp, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring

private lemma neg_one_pow_pred_mul_sub (z : ℂ) {l : ℕ} (hl : 1 ≤ l) :
    (1 - 2 * z) ^ l * (-1 : ℂ) ^ (l - 1) = -(2 * z - 1) ^ l := by
  rw [show 1 - 2 * z = (-1 : ℂ) * (2 * z - 1) by ring, mul_pow,
    show (-1 : ℂ) ^ l * (2 * z - 1) ^ l * (-1 : ℂ) ^ (l - 1) =
      ((-1 : ℂ) ^ l * (-1 : ℂ) ^ (l - 1)) * (2 * z - 1) ^ l by ring, ← pow_add,
    show l + (l - 1) = 2 * (l - 1) + 1 by omega, pow_succ, pow_mul]
  norm_num

/-- Closed form of the truncated transform $H_{a, n, X}(s)$ for all $X \ge 1$ and $s \neq a$. -/
theorem bombieriLagariasTruncTransform_eq {a X : ℝ} {n : ℕ} {s : ℂ}
    (hX : 1 ≤ X) (hs : s ≠ (a : ℂ)) :
    bombieriLagariasTruncTransform a n X s =
      (1 - (1 + (2 * (a : ℂ) - 1) / (s - (a : ℂ))) ^ n) +
        ∑ l ∈ Finset.Icc 1 n,
          (n.choose l : ℂ) * (2 * (a : ℂ) - 1) ^ l *
            Complex.exp (-(s - (a : ℂ)) * (Real.log X : ℂ)) *
            ∑ k ∈ Finset.range l,
              (Real.log X : ℂ) ^ k / ((k.factorial : ℂ) * (s - (a : ℂ)) ^ (l - k)) := by
  have hα : s - (a : ℂ) ≠ 0 := sub_ne_zero.mpr hs
  rw [bombieriLagariasTruncTransform_eq_intervalIntegral hX]
  simp_rw [kernel_mul_exp_eq_sum]
  rw [intervalIntegral.integral_finsetSum (fun l _ ↦
    (by fun_prop : Continuous fun x : ℝ ↦ _).intervalIntegrable _ _)]
  have hterm : ∀ l ∈ Finset.Icc 1 n,
      ∫ x in (-Real.log X)..0,
        (n.choose l : ℂ) * (1 - 2 * (a : ℂ)) ^ l *
          ((x : ℂ) ^ (l - 1) / ((l - 1).factorial : ℂ) *
            Complex.exp ((s - (a : ℂ)) * (x : ℂ))) =
        -(n.choose l : ℂ) * ((2 * (a : ℂ) - 1) / (s - (a : ℂ))) ^ l +
          (n.choose l : ℂ) * (2 * (a : ℂ) - 1) ^ l *
            Complex.exp (-(s - (a : ℂ)) * (Real.log X : ℂ)) *
            ∑ k ∈ Finset.range l,
              (Real.log X : ℂ) ^ k / ((k.factorial : ℂ) * (s - (a : ℂ)) ^ (l - k)) := by
    intro l hl
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    rw [intervalIntegral.integral_const_mul,
      integral_monomial_div_factorial_mul_exp hα hl1 (Real.log X)]
    have hsum : (∑ k ∈ Finset.range l,
        ((s - (a : ℂ)) * (Real.log X : ℂ)) ^ k / (k.factorial : ℂ)) / (s - (a : ℂ)) ^ l =
        ∑ k ∈ Finset.range l,
          (Real.log X : ℂ) ^ k / ((k.factorial : ℂ) * (s - (a : ℂ)) ^ (l - k)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkl : k < l := Finset.mem_range.mp hk
      have hpow : (s - (a : ℂ)) ^ l = (s - (a : ℂ)) ^ (l - k) * (s - (a : ℂ)) ^ k := by
        rw [← pow_add]; congr 1; omega
      have hαk : (s - (a : ℂ)) ^ k ≠ 0 := pow_ne_zero k hα
      have hαlk : (s - (a : ℂ)) ^ (l - k) ≠ 0 := pow_ne_zero (l - k) hα
      have hkfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [mul_pow, hpow]; field_simp [hαk, hαlk, hkfac]
    have hsign := neg_one_pow_pred_mul_sub (a : ℂ) hl1
    set B : ℂ := ∑ k ∈ Finset.range l,
      ((s - (a : ℂ)) * (Real.log X : ℂ)) ^ k / (k.factorial : ℂ)
    rw [div_pow, ← hsum]
    calc
      (n.choose l : ℂ) * (1 - 2 * (a : ℂ)) ^ l *
          ((-1 : ℂ) ^ (l - 1) / (s - (a : ℂ)) ^ l *
            (1 - Complex.exp (-(s - (a : ℂ)) * (Real.log X : ℂ)) * B))
        = (n.choose l : ℂ) * ((1 - 2 * (a : ℂ)) ^ l * (-1 : ℂ) ^ (l - 1)) /
            (s - (a : ℂ)) ^ l *
            (1 - Complex.exp (-(s - (a : ℂ)) * (Real.log X : ℂ)) * B) := by ring
      _ = _ := by rw [hsign]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  congr 1
  have hbinom : (1 + (2 * (a : ℂ) - 1) / (s - (a : ℂ))) ^ n =
      1 + ∑ l ∈ Finset.Icc 1 n, (n.choose l : ℂ) * ((2 * (a : ℂ) - 1) / (s - (a : ℂ))) ^ l := by
    rw [add_comm 1 _, add_pow, Finset.sum_range_succ']
    simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one]
    rw [add_comm]; congr 1
    rw [show Finset.Icc 1 n = Finset.image Nat.succ (Finset.range n) by
      ext m; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨m - 1, by omega, by omega⟩, fun ⟨k, hk, h⟩ ↦ by omega⟩,
      Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ_injective h)]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [Nat.succ_eq_add_one]; ring
  rw [hbinom, sub_add_cancel_left, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- Polynomial specialization of the truncated transform at $s = a$ for $X \ge 1$. -/
theorem bombieriLagariasTruncTransform_at_param {a X : ℝ} {n : ℕ} (hX : 1 ≤ X) :
    bombieriLagariasTruncTransform a n X (a : ℂ) =
      -∑ l ∈ Finset.Icc 1 n,
        (n.choose l : ℂ) * (2 * (a : ℂ) - 1) ^ l * (Real.log X : ℂ) ^ l / (l.factorial : ℂ) := by
  rw [bombieriLagariasTruncTransform_eq_intervalIntegral hX]
  simp_rw [kernel_mul_exp_eq_sum]
  rw [intervalIntegral.integral_finsetSum (fun l _ ↦
    (by fun_prop : Continuous fun x : ℝ ↦ _).intervalIntegrable _ _), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
  simp only [sub_self, zero_mul, Complex.exp_zero, mul_one]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div]
  have hl0 : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hint : ∫ x in (-Real.log X)..0, (x : ℂ) ^ (l - 1) =
      -(((-Real.log X : ℝ) : ℂ) ^ l) / (l : ℂ) := by
    have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ l / (l : ℂ))
        ((x : ℂ) ^ (l - 1)) x := fun x ↦ by
      convert ((hasDerivAt_pow l (x : ℂ)).comp_ofReal).div_const (l : ℂ) using 1
      field_simp [hl0]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -Real.log X) (b := 0)
      (fun x _ ↦ hderiv x)
      ((by fun_prop : Continuous fun x : ℝ ↦ (x : ℂ) ^ (l - 1)).intervalIntegrable _ _)]
    simp [zero_pow (show l ≠ 0 by omega), neg_div]
  have hfac : (l.factorial : ℂ) = (l : ℂ) * ((l - 1).factorial : ℂ) := by
    cases l with | zero => omega | succ m => rw [Nat.factorial_succ]; push_cast; ring
  have hlm1 : ((l - 1).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (l - 1))
  have hsign : (1 - 2 * (a : ℂ)) ^ l * -((-1 : ℂ) ^ l) = -(2 * (a : ℂ) - 1) ^ l := by
    rw [show 1 - 2 * (a : ℂ) = (-1 : ℂ) * (2 * (a : ℂ) - 1) by ring, mul_pow]
    have hsq : (-1 : ℂ) ^ l * (-1 : ℂ) ^ l = 1 := by rw [← mul_pow]; norm_num
    linear_combination -(2 * (a : ℂ) - 1) ^ l * hsq
  rw [hint, show ((-Real.log X : ℝ) : ℂ) ^ l = (-1 : ℂ) ^ l * (Real.log X : ℂ) ^ l by
    push_cast; rw [neg_eq_neg_one_mul, mul_pow], hfac]
  field_simp [hl0, hlm1]
  linear_combination (n.choose l : ℂ) * (Real.log X : ℂ) ^ l * hsign

/-- Closed-form specialization of `bombieriLagariasTruncTransform` at $s = 0$ for $X \ge 1$ and
$a \neq 0$. -/
theorem bombieriLagariasTruncTransform_zero {a X : ℝ} {n : ℕ} (hX : 1 ≤ X) (ha : a ≠ 0) :
    bombieriLagariasTruncTransform a n X 0 =
      (1 - (1 - (2 * (a : ℂ) - 1) / (a : ℂ)) ^ n) +
        ∑ l ∈ Finset.Icc 1 n,
          (n.choose l : ℂ) * (2 * (a : ℂ) - 1) ^ l * ((X ^ a : ℝ) : ℂ) *
            ∑ k ∈ Finset.range l,
              (Real.log X : ℂ) ^ k / ((k.factorial : ℂ) * (-(a : ℂ)) ^ (l - k)) := by
  have hs : (0 : ℂ) ≠ (a : ℂ) := fun h ↦ ha (Complex.ofReal_injective h.symm)
  rw [bombieriLagariasTruncTransform_eq hX hs]
  have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hexp : Complex.exp (-((0 : ℂ) - (a : ℂ)) * (Real.log X : ℂ)) = ((X ^ a : ℝ) : ℂ) := by
    rw [zero_sub, neg_neg, Real.rpow_def_of_pos hXpos, Complex.ofReal_exp]
    congr 1; push_cast; ring
  simp_rw [hexp]
  simp only [zero_sub, div_neg, ← sub_eq_add_neg]

/-- Closed-form specialization of `bombieriLagariasTruncTransform` at $s = 1$ for $X \ge 1$ and
$a \neq 1$. -/
theorem bombieriLagariasTruncTransform_one {a X : ℝ} {n : ℕ} (hX : 1 ≤ X) (ha : a ≠ 1) :
    bombieriLagariasTruncTransform a n X 1 =
      (1 - (1 + (2 * (a : ℂ) - 1) / (1 - (a : ℂ))) ^ n) +
        ∑ l ∈ Finset.Icc 1 n,
          (n.choose l : ℂ) * (2 * (a : ℂ) - 1) ^ l * ((X ^ (a - 1) : ℝ) : ℂ) *
            ∑ k ∈ Finset.range l,
              (Real.log X : ℂ) ^ k / ((k.factorial : ℂ) * (1 - (a : ℂ)) ^ (l - k)) := by
  have hs : (1 : ℂ) ≠ (a : ℂ) := fun h ↦ ha (Complex.ofReal_injective (by simpa using h.symm))
  rw [bombieriLagariasTruncTransform_eq hX hs]
  have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hexp : Complex.exp (-((1 : ℂ) - (a : ℂ)) * (Real.log X : ℂ)) =
      ((X ^ (a - 1) : ℝ) : ℂ) := by
    rw [Real.rpow_def_of_pos hXpos, Complex.ofReal_exp]
    congr 1; push_cast; ring
  simp_rw [hexp]

/-- Explicit pointwise remainder bound for `bombieriLagariasTruncTransform a n X s`, valid for all
$X \ge 1$ and $s \neq a$. -/
theorem norm_truncTransform_sub_rational_le {a X : ℝ} {n : ℕ} {s : ℂ}
    (hX : 1 ≤ X) (hs : s ≠ (a : ℂ)) :
    ‖bombieriLagariasTruncTransform a n X s -
        (1 - (1 + (2 * (a : ℂ) - 1) / (s - (a : ℂ))) ^ n)‖ ≤
      X ^ (a - s.re) * ∑ l ∈ Finset.Icc 1 n,
        (n.choose l : ℝ) * |2 * a - 1| ^ l *
          ∑ k ∈ Finset.range l,
            (Real.log X) ^ k / ((k.factorial : ℝ) * ‖s - (a : ℂ)‖ ^ (l - k)) := by
  have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hlog : 0 ≤ Real.log X := Real.log_nonneg hX
  rw [bombieriLagariasTruncTransform_eq hX hs, add_sub_cancel_left]
  have hnorm_exp : ‖Complex.exp (-(s - (a : ℂ)) * (Real.log X : ℂ))‖ = X ^ (a - s.re) := by
    rw [Complex.norm_exp, Real.rpow_def_of_pos hXpos]
    congr 1
    simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    ring
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  have hsub : ‖(2 * (a : ℂ) - 1)‖ = |2 * a - 1| := by
    rw [show 2 * (a : ℂ) - 1 = ((2 * a - 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
  simp only [norm_mul, norm_pow, Complex.norm_natCast, hnorm_exp, hsub]
  set T : ℝ := ‖∑ k ∈ Finset.range l,
    (Real.log X : ℂ) ^ k / ((k.factorial : ℂ) * (s - (a : ℂ)) ^ (l - k))‖
  have hcomm : (n.choose l : ℝ) * |2 * a - 1| ^ l * X ^ (a - s.re) * T =
      X ^ (a - s.re) * ((n.choose l : ℝ) * |2 * a - 1| ^ l * T) := by ring
  rw [hcomm]
  gcongr
  refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
  simp [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog]

/-- Uniform quantitative remainder bound $O((\log X)^n / X^{\sigma - a})$ on the half-plane
$\{s \in \mathbb{C} \mid \sigma \le \mathrm{Re}(s)\}$ for any $\sigma > a$. -/
theorem exists_norm_truncTransform_sub_rational_le_of_le_re (a : ℝ) (n : ℕ) {σ : ℝ} (hσ : a < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, Real.exp 1 ≤ X → ∀ s : ℂ, σ ≤ s.re →
      ‖bombieriLagariasTruncTransform a n X s -
          (1 - (1 + (2 * (a : ℂ) - 1) / (s - (a : ℂ))) ^ n)‖ ≤
        C * ((Real.log X) ^ n / X ^ (σ - a)) := by
  let δ : ℝ := σ - a
  have hδ : 0 < δ := sub_pos.mpr hσ
  let S : ℝ := ∑ l ∈ Finset.Icc 1 n, (n.choose l : ℝ) * |2 * a - 1| ^ l *
    ∑ k ∈ Finset.range l, 1 / ((k.factorial : ℝ) * δ ^ (l - k))
  have hS : 0 ≤ S := Finset.sum_nonneg fun l _ ↦ mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (abs_nonneg _) _))
    (Finset.sum_nonneg fun k _ ↦ by positivity)
  refine ⟨1 + S, by linarith, fun X hX s hs ↦ ?_⟩
  have h1X : 1 ≤ X := le_trans (Real.one_le_exp zero_le_one) hX
  have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one h1X
  have hlog1 : 1 ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos 1) hX; rwa [Real.log_exp] at this
  have hnorm_ge : δ ≤ ‖s - (a : ℂ)‖ :=
    (show δ ≤ (s - (a : ℂ)).re by simp [δ]; linarith).trans (Complex.re_le_norm _)
  have hsne : s ≠ (a : ℂ) := fun h ↦ by rw [h] at hs; simp at hs; linarith
  have hrpow : X ^ (a - s.re) ≤ (X ^ δ)⁻¹ := by
    rw [← Real.rpow_neg hXpos.le]
    exact Real.rpow_le_rpow_of_exponent_le h1X (by simp only [δ]; linarith)
  refine (norm_truncTransform_sub_rational_le (n := n) h1X hsne).trans ?_
  have hsum_le : ∑ l ∈ Finset.Icc 1 n, (n.choose l : ℝ) * |2 * a - 1| ^ l *
        ∑ k ∈ Finset.range l, (Real.log X) ^ k / ((k.factorial : ℝ) * ‖s - (a : ℂ)‖ ^ (l - k)) ≤
      S * (Real.log X) ^ n := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun l hl ↦ ?_
    calc
      (n.choose l : ℝ) * |2 * a - 1| ^ l *
          ∑ k ∈ Finset.range l, (Real.log X) ^ k / ((k.factorial : ℝ) * ‖s - (a : ℂ)‖ ^ (l - k))
        ≤ (n.choose l : ℝ) * |2 * a - 1| ^ l *
            ∑ k ∈ Finset.range l, (Real.log X) ^ n / ((k.factorial : ℝ) * δ ^ (l - k)) := by
          gcongr with k hk
          exact (Finset.mem_range.mp hk).le.trans (Finset.mem_Icc.mp hl).2
      _ = (n.choose l : ℝ) * |2 * a - 1| ^ l *
            (∑ k ∈ Finset.range l, 1 / ((k.factorial : ℝ) * δ ^ (l - k))) * (Real.log X) ^ n := by
          have hf : ∑ k ∈ Finset.range l, (Real.log X) ^ n / ((k.factorial : ℝ) * δ ^ (l - k)) =
              (∑ k ∈ Finset.range l, 1 / ((k.factorial : ℝ) * δ ^ (l - k))) * (Real.log X) ^ n := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
          rw [hf]; ring
  have hsum_nn : 0 ≤ ∑ l ∈ Finset.Icc 1 n, (n.choose l : ℝ) * |2 * a - 1| ^ l *
      ∑ k ∈ Finset.range l, (Real.log X) ^ k / ((k.factorial : ℝ) * ‖s - (a : ℂ)‖ ^ (l - k)) :=
    Finset.sum_nonneg fun l _ ↦ mul_nonneg (by positivity)
      (Finset.sum_nonneg fun k _ ↦ by positivity)
  calc
    X ^ (a - s.re) * _ ≤ (X ^ δ)⁻¹ * (S * (Real.log X) ^ n) :=
      mul_le_mul hrpow hsum_le hsum_nn (by positivity)
    _ = S * ((Real.log X) ^ n / X ^ δ) := by ring
    _ ≤ (1 + S) * ((Real.log X) ^ n / X ^ δ) := by
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- Quantitative $O((\log X)^n / X^{1 - a})$ remainder bound at $s = 1$ for $a < 1$. -/
theorem exists_norm_truncTransform_one_sub_le (a : ℝ) (n : ℕ) (ha : a < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, Real.exp 1 ≤ X →
      ‖bombieriLagariasTruncTransform a n X 1 -
          (1 - (1 + (2 * (a : ℂ) - 1) / (1 - (a : ℂ))) ^ n)‖ ≤
        C * ((Real.log X) ^ n / X ^ (1 - a)) := by
  obtain ⟨C, hCpos, hC⟩ := exists_norm_truncTransform_sub_rational_le_of_le_re a n ha
  exact ⟨C, hCpos, fun X hX ↦ hC X hX 1 (by simp)⟩

private lemma tendsto_log_pow_div_rpow_atTop (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun X : ℝ ↦ (Real.log X) ^ n / X ^ δ) atTop (nhds 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) δ hδ).comp Real.tendsto_log_atTop
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
  simp only [Function.comp_apply, Real.rpow_natCast]
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hX), div_eq_mul_inv, ← Real.exp_neg]
  congr 2; ring

/-- Convergence of $H_{a, n, X}(1)$ as $X \to +\infty$ for $a < 1$. -/
theorem tendsto_bombieriLagariasTruncTransform_one (a : ℝ) (n : ℕ) (ha : a < 1) :
    Tendsto (fun X : ℝ ↦ bombieriLagariasTruncTransform a n X 1) atTop
      (nhds (1 - (1 + (2 * (a : ℂ) - 1) / (1 - (a : ℂ))) ^ n)) := by
  obtain ⟨C, _, hC⟩ := exists_norm_truncTransform_one_sub_le a n ha
  have hzero : Tendsto (fun X : ℝ ↦ C * ((Real.log X) ^ n / X ^ (1 - a))) atTop (nhds 0) := by
    simpa using (tendsto_log_pow_div_rpow_atTop n (sub_pos.mpr ha)).const_mul C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with X hX
  simpa using hC X hX

/-! ### 4. Improper Laplace Transform and Uniform Convergence -/

private lemma integrableOn_pow_mul_exp_Iic {α : ℂ} (hα : 0 < α.re) (m : ℕ) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ m * Complex.exp (α * (x : ℂ))) (Iic 0) volume := by
  let δ : ℝ := α.re / 2
  have hδ : 0 < δ := half_pos hα
  have hdom : IntegrableOn (fun x : ℝ ↦ ((m.factorial : ℝ) / δ ^ m) * Real.exp (δ * x))
      (Iic 0) volume := (integrableOn_exp_mul_Iic hδ 0).const_mul _
  refine hdom.mono' (by fun_prop : Continuous fun x : ℝ ↦ _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
  have htaylor : (δ * (-x)) ^ m / (m.factorial : ℝ) ≤ Real.exp (δ * (-x)) :=
    Real.pow_div_factorial_le_exp (δ * (-x)) (mul_nonneg hδ.le (neg_nonneg.mpr hx)) m
  have hpow_le : (-x) ^ m ≤ ((m.factorial : ℝ) / δ ^ m) * Real.exp (δ * (-x)) := by
    have hmfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hδm : 0 < δ ^ m := pow_pos hδ m
    rw [mul_pow] at htaylor
    calc (-x) ^ m = ((m.factorial : ℝ) / δ ^ m) * ((δ ^ m * (-x) ^ m) / (m.factorial : ℝ)) := by
            field_simp [hmfac.ne', hδm.ne']
      _ ≤ ((m.factorial : ℝ) / δ ^ m) * Real.exp (δ * (-x)) :=
            mul_le_mul_of_nonneg_left htaylor (by positivity)
  have hnorm : ‖(x : ℂ) ^ m * Complex.exp (α * (x : ℂ))‖ = (-x) ^ m * Real.exp (α.re * x) := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hx, Complex.norm_exp]
    simp [Complex.mul_re]
  rw [hnorm]
  calc (-x) ^ m * Real.exp (α.re * x)
      ≤ ((m.factorial : ℝ) / δ ^ m) * Real.exp (δ * (-x)) * Real.exp (α.re * x) :=
        mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
    _ = ((m.factorial : ℝ) / δ ^ m) * Real.exp (δ * x) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp [δ]; ring

private lemma integrableOn_kernel_mul_exp_Iic {a : ℝ} {n : ℕ} {s : ℂ} (hs : a < s.re) :
    IntegrableOn
      (fun x : ℝ ↦ (bombieriLagariasKernel a n x : ℂ) * Complex.exp ((s - 1 / 2) * (x : ℂ)))
      (Iic 0) volume := by
  have hα : 0 < (s - (a : ℂ)).re := by simp [sub_pos.mpr hs]
  simp_rw [kernel_mul_exp_eq_sum]
  refine integrable_finsetSum _ fun l _ ↦ ?_
  have hconst : IntegrableOn (fun x : ℝ ↦
      ((n.choose l : ℂ) * (1 - 2 * (a : ℂ)) ^ l / ((l - 1).factorial : ℂ)) *
        ((x : ℂ) ^ (l - 1) * Complex.exp ((s - (a : ℂ)) * (x : ℂ)))) (Iic 0) volume :=
    (integrableOn_pow_mul_exp_Iic hα (l - 1)).const_mul _
  exact IntegrableOn.congr_fun hconst (fun x _ ↦ by ring) measurableSet_Iic

private lemma testFun_mul_exp_ae_eq_indicator (a : ℝ) (n : ℕ) (s : ℂ) :
    (fun x : ℝ ↦ (bombieriLagariasTestFun a n x : ℂ) * Complex.exp ((s - 1 / 2) * (x : ℂ)))
      =ᵐ[volume] (Iic (0 : ℝ)).indicator fun x : ℝ ↦
        (bombieriLagariasKernel a n x : ℂ) * Complex.exp ((s - 1 / 2) * (x : ℂ)) := by
  filter_upwards [show ∀ᵐ x : ℝ ∂volume, x ≠ 0 by rw [ae_iff]; simp] with x hx
  by_cases hlt : x < 0
  · rw [indicator_of_mem (mem_Iic.mpr hlt.le), bombieriLagariasTestFun_of_neg hlt]
  · have hpos : 0 < x := lt_of_le_of_ne (not_lt.mp hlt) hx.symm
    rw [indicator_of_notMem (by simp [not_le.mpr hpos]), bombieriLagariasTestFun_of_pos hpos]
    simp

/-- For $\mathrm{Re}(s) > a$, the integrand $f_{a, n}(x) e^{(s - 1/2)x}$ is integrable on
$\mathbb{R}$. -/
theorem integrable_bombieriLagariasTestFun_mul_exp {a : ℝ} {n : ℕ} {s : ℂ} (hs : a < s.re) :
    Integrable (fun x : ℝ ↦
      (bombieriLagariasTestFun a n x : ℂ) * Complex.exp ((s - 1 / 2) * (x : ℂ))) :=
  ((integrable_indicator_iff measurableSet_Iic).mpr (integrableOn_kernel_mul_exp_Iic hs)).congr
    (testFun_mul_exp_ae_eq_indicator a n s).symm

private lemma tendsto_truncTransform_rational {a : ℝ} {n : ℕ} {s : ℂ} (hs : a < s.re) :
    Tendsto (fun X : ℝ ↦ bombieriLagariasTruncTransform a n X s) atTop
      (nhds (1 - (1 + (2 * (a : ℂ) - 1) / (s - (a : ℂ))) ^ n)) := by
  obtain ⟨C, _, hC⟩ := exists_norm_truncTransform_sub_rational_le_of_le_re a n hs
  have hzero : Tendsto (fun X : ℝ ↦ C * ((Real.log X) ^ n / X ^ (s.re - a))) atTop (nhds 0) := by
    simpa using (tendsto_log_pow_div_rpow_atTop n (sub_pos.mpr hs)).const_mul C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with X hX
  simpa using hC X hX s le_rfl

/-- Evaluation of the improper Mellin–Laplace transform $H_{a, n}(s)$ on the half-plane
$\mathrm{Re}(s) > a$: $H_{a, n}(s) = 1 - \left(1 + \frac{2a - 1}{s - a}\right)^n$. -/
theorem bombieriLagariasTransform_eq {a : ℝ} {n : ℕ} {s : ℂ} (hs : a < s.re) :
    bombieriLagariasTransform a n s =
      1 - (1 + (2 * (a : ℂ) - 1) / (s - (a : ℂ))) ^ n := by
  have hEqIic : bombieriLagariasTransform a n s = ∫ x in Iic (0 : ℝ),
      (bombieriLagariasKernel a n x : ℂ) * Complex.exp ((s - 1 / 2) * (x : ℂ)) := by
    rw [bombieriLagariasTransform, weilTransform, ← integral_indicator measurableSet_Iic]
    exact integral_congr_ae (testFun_mul_exp_ae_eq_indicator a n s)
  have h_lim1 : Tendsto (fun X : ℝ ↦ bombieriLagariasTruncTransform a n X s) atTop
      (nhds (bombieriLagariasTransform a n s)) := by
    rw [hEqIic]
    refine (intervalIntegral_tendsto_integral_Iic 0 (integrableOn_kernel_mul_exp_Iic hs)
      (tendsto_neg_atTop_atBot.comp Real.tendsto_log_atTop)).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    exact (bombieriLagariasTruncTransform_eq_intervalIntegral hX).symm
  exact tendsto_nhds_unique h_lim1 (tendsto_truncTransform_rational hs)

/-- Pointwise convergence of `bombieriLagariasTruncTransform a n X s` to
`bombieriLagariasTransform a n s` as $X \to +\infty$ for $\mathrm{Re}(s) > a$. -/
theorem tendsto_bombieriLagariasTruncTransform {a : ℝ} {n : ℕ} {s : ℂ} (hs : a < s.re) :
    Tendsto (fun X : ℝ ↦ bombieriLagariasTruncTransform a n X s) atTop
      (nhds (bombieriLagariasTransform a n s)) := by
  rw [bombieriLagariasTransform_eq hs]
  exact tendsto_truncTransform_rational hs

/-- Uniform convergence of `bombieriLagariasTruncTransform` to `bombieriLagariasTransform` on
every closed right half-plane $\{s \in \mathbb{C} \mid \sigma \le \mathrm{Re}(s)\}$ with
$\sigma > a$. -/
theorem tendstoUniformlyOn_bombieriLagariasTruncTransform (a : ℝ) (n : ℕ) {σ : ℝ} (hσ : a < σ) :
    TendstoUniformlyOn (fun X s ↦ bombieriLagariasTruncTransform a n X s)
      (fun s ↦ bombieriLagariasTransform a n s) atTop {s : ℂ | σ ≤ s.re} := by
  obtain ⟨C, _, hC⟩ := exists_norm_truncTransform_sub_rational_le_of_le_re a n hσ
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hzero : Tendsto (fun X : ℝ ↦ C * ((Real.log X) ^ n / X ^ (σ - a))) atTop (nhds 0) := by
    simpa using (tendsto_log_pow_div_rpow_atTop n (sub_pos.mpr hσ)).const_mul C
  filter_upwards [eventually_ge_atTop (Real.exp 1), (tendsto_order.mp hzero).2 ε hε]
    with X hX hεX s hs
  rw [dist_comm, dist_eq_norm, bombieriLagariasTransform_eq (lt_of_lt_of_le hσ hs)]
  exact (hC X hX s hs).trans_lt hεX

/-! ### 5. Midpoint Normalization, Bounded Variation, and Barner Regularity -/

/-- A function $f : \mathbb{R} \to \mathbb{R}$ is midpoint-normalized (Weil–Barner normalization)
if at every $x \in \mathbb{R}$, both one-sided limits exist and
$f(x) = \frac{1}{2}(f(x^-) + f(x^+))$. -/
def IsMidpointNormalized (f : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, ∃ l r : ℝ,
    Tendsto f (nhdsWithin x (Iio x)) (nhds l) ∧
    Tendsto f (nhdsWithin x (Ioi x)) (nhds r) ∧
    f x = (l + r) / 2

lemma isMidpointNormalized_def (f : ℝ → ℝ) :
    IsMidpointNormalized f =
      ∀ x : ℝ, ∃ l r : ℝ,
        Tendsto f (nhdsWithin x (Iio x)) (nhds l) ∧
        Tendsto f (nhdsWithin x (Ioi x)) (nhds r) ∧
        f x = (l + r) / 2 := rfl

lemma isMidpointNormalized_iff (f : ℝ → ℝ) :
    IsMidpointNormalized f ↔
      ∀ x : ℝ, ∃ l r : ℝ,
        Tendsto f (nhdsWithin x (Iio x)) (nhds l) ∧
        Tendsto f (nhdsWithin x (Ioi x)) (nhds r) ∧
        f x = (l + r) / 2 := Iff.rfl

/-- Every continuous function on $\mathbb{R}$ is midpoint-normalized. -/
theorem isMidpointNormalized_of_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    IsMidpointNormalized f := fun x ↦
  ⟨f x, f x, hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
    hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, by ring⟩

/-- Negative non-vacuity witness: the indicator of $\{0\}$ is not midpoint-normalized. -/
theorem not_isMidpointNormalized_indicator_zero :
    ¬ IsMidpointNormalized (fun x : ℝ ↦ if x = 0 then (1 : ℝ) else 0) := by
  intro h; obtain ⟨l, r, hl, hr, hmid⟩ := h 0
  have hle : l = 0 := tendsto_nhds_unique hl <| tendsto_const_nhds.congr' (by
    filter_upwards [self_mem_nhdsWithin] with x hx; simp [ne_of_lt hx])
  have hre : r = 0 := tendsto_nhds_unique hr <| tendsto_const_nhds.congr' (by
    filter_upwards [self_mem_nhdsWithin] with x hx; simp [ne_of_gt hx])
  simp [hle, hre] at hmid

/-- The untruncated test function `bombieriLagariasTestFun a n` is midpoint-normalized. -/
theorem isMidpointNormalized_bombieriLagariasTestFun (a : ℝ) (n : ℕ) :
    IsMidpointNormalized (bombieriLagariasTestFun a n) := by
  intro x; have hcont := continuous_bombieriLagariasKernel a n
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · refine ⟨bombieriLagariasKernel a n x, bombieriLagariasKernel a n x, ?_, ?_, ?_⟩
    · refine (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (bombieriLagariasTestFun_of_neg (hy.trans hx)).symm
    · refine (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hx)] with y hy
      exact (bombieriLagariasTestFun_of_neg hy).symm
    · rw [bombieriLagariasTestFun_of_neg hx]; ring
  · refine ⟨bombieriLagariasKernel a n 0, 0, ?_, ?_, ?_⟩
    · refine (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (bombieriLagariasTestFun_of_neg hy).symm
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (bombieriLagariasTestFun_of_pos hy).symm
    · simp only [bombieriLagariasTestFun_eval_zero, bombieriLagariasKernel_eval_zero]; ring
  · refine ⟨0, 0, ?_, ?_, ?_⟩
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hx)] with y hy
      exact (bombieriLagariasTestFun_of_pos hy).symm
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (bombieriLagariasTestFun_of_pos (hx.trans hy)).symm
    · simp [bombieriLagariasTestFun_of_pos hx]

/-- The truncated test function `bombieriLagariasTruncTestFun a n X` is midpoint-normalized for
every $X > 1$. -/
theorem isMidpointNormalized_bombieriLagariasTruncTestFun (a : ℝ) (n : ℕ) {X : ℝ} (hX : 1 < X) :
    IsMidpointNormalized (bombieriLagariasTruncTestFun a n X) := by
  intro x; have hcont := continuous_bombieriLagariasKernel a n
  have hL : -Real.log X < 0 := neg_lt_zero.mpr (Real.log_pos hX)
  rcases lt_trichotomy x (-Real.log X) with hxL | rfl | hxL
  · refine ⟨0, 0, ?_, ?_, ?_⟩
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (bombieriLagariasTruncTestFun_eq_zero_of_lt_neg_log hX.le (hy.trans hxL)).symm
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hxL)] with y hy
      exact (bombieriLagariasTruncTestFun_eq_zero_of_lt_neg_log hX.le hy).symm
    · simp [bombieriLagariasTruncTestFun_eq_zero_of_lt_neg_log hX.le hxL]
  · refine ⟨0, bombieriLagariasKernel a n (-Real.log X), ?_, ?_, ?_⟩
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (bombieriLagariasTruncTestFun_eq_zero_of_lt_neg_log hX.le hy).symm
    · refine (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hL)] with y hy1 hy2
      exact (bombieriLagariasTruncTestFun_of_mem_Ioo hX hy1 hy2).symm
    · rw [bombieriLagariasTruncTestFun_at_neg_log hX]; ring
  · rcases lt_trichotomy x 0 with hx0 | rfl | hx0
    · refine ⟨bombieriLagariasKernel a n x, bombieriLagariasKernel a n x, ?_, ?_, ?_⟩
      · refine (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨hxL, hx0⟩)] with y hy
        exact (bombieriLagariasTruncTestFun_of_mem_Ioo hX hy.1 hy.2).symm
      · refine (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨hxL, hx0⟩)] with y hy
        exact (bombieriLagariasTruncTestFun_of_mem_Ioo hX hy.1 hy.2).symm
      · rw [bombieriLagariasTruncTestFun_of_mem_Ioo hX hxL hx0]; ring
    · refine ⟨bombieriLagariasKernel a n 0, 0, ?_, ?_, ?_⟩
      · refine (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hL)] with y hy1 hy2
        exact (bombieriLagariasTruncTestFun_of_mem_Ioo hX hy2 hy1).symm
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact (bombieriLagariasTruncTestFun_eq_zero_of_pos hy).symm
      · simp only [bombieriLagariasTruncTestFun_eval_zero, bombieriLagariasKernel_eval_zero]; ring
    · refine ⟨0, 0, ?_, ?_, ?_⟩
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hx0)] with y hy
        exact (bombieriLagariasTruncTestFun_eq_zero_of_pos hy).symm
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact (bombieriLagariasTruncTestFun_eq_zero_of_pos (hx0.trans hy)).symm
      · simp [bombieriLagariasTruncTestFun_eq_zero_of_pos hx0]

/-- Sharpness witness for `1 < X`: at $X = 1$, $a = 0$, $n = 1$, the truncated test function is
not midpoint-normalized. -/
theorem not_isMidpointNormalized_bombieriLagariasTruncTestFun_at_one :
    ¬ IsMidpointNormalized (bombieriLagariasTruncTestFun 0 1 1) := by
  intro h; obtain ⟨l, r, hl, hr, hmid⟩ := h 0
  have hle : l = 0 := tendsto_nhds_unique hl <| tendsto_const_nhds.congr' (by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (bombieriLagariasTruncTestFun_eq_zero_of_le_one le_rfl (ne_of_lt hx)).symm)
  have hre : r = 0 := tendsto_nhds_unique hr <| tendsto_const_nhds.congr' (by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (bombieriLagariasTruncTestFun_eq_zero_of_le_one le_rfl (ne_of_gt hx)).symm)
  simp only [hle, hre, bombieriLagariasTruncTestFun_eval_zero] at hmid
  norm_num at hmid

private lemma boundedVariationOn_of_contDiff_Icc {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (p q : ℝ) :
    BoundedVariationOn g (Icc p q) := by
  have hdiff : Differentiable ℝ g := hg.differentiable (by simp)
  have hcd : Continuous (deriv g) := hg.continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc p q) hcd.continuousOn
  let C : ℝ≥0 := Real.toNNReal (max M 0)
  have hlip : LipschitzOnWith C g (Icc p q) := by
    refine Convex.lipschitzOnWith_of_nnNorm_deriv_le (fun x _ ↦ hdiff x) ?_ (convex_Icc p q)
    intro x hx
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact (hM x hx).trans (le_trans (le_max_left M 0) (by simp [C]))
  exact hlip.comp_boundedVariationOn (mapsTo_id _) (BoundedVariationOn.id_Icc p q)

private lemma eVariationOn_Iic_lt_top_of_zero_Iio {h : ℝ → ℝ} {p : ℝ}
    (h0 : ∀ x : ℝ, x < p → h x = 0) : eVariationOn h (Iic p) < ⊤ := by
  have h1 := eVariationOn.eVariationOn_on_inter_Iic_eq_Iio_add_edist (f := h) (s := univ) (a := p)
    (l := (0 : ℝ)) (by simp [nhdsWithin_Iio_neBot]) (mem_univ p) (by
      simp only [univ_inter]
      exact tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with x hx; exact (h0 x hx).symm))
  simp only [univ_inter] at h1
  have hz : eVariationOn h (Iio p) = 0 :=
    (eVariationOn.eq_zero_iff h).mpr fun x hx y hy ↦ by simp [h0 x hx, h0 y hy]
  rw [h1, hz, zero_add]; exact edist_lt_top _ _

private lemma eVariationOn_Ici_lt_top_of_zero_Ioi {h : ℝ → ℝ} {q : ℝ}
    (h0 : ∀ x : ℝ, q < x → h x = 0) : eVariationOn h (Ici q) < ⊤ := by
  have h1 := eVariationOn.eVariationOn_on_inter_Ici_eq_Ioi_add_edist (f := h) (s := univ) (a := q)
    (l := (0 : ℝ)) (by simp [nhdsWithin_Ioi_neBot]) (mem_univ q) (by
      simp only [univ_inter]
      exact tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with x hx; exact (h0 x hx).symm))
  simp only [univ_inter] at h1
  have hz : eVariationOn h (Ioi q) = 0 :=
    (eVariationOn.eq_zero_iff h).mpr fun x hx y hy ↦ by simp [h0 x hx, h0 y hy]
  rw [h1, hz, zero_add]; exact edist_lt_top _ _

private lemma eVariationOn_univ_lt_top_of_eqOn_Ioo {h g : ℝ → ℝ} {p q : ℝ} (hpq : p < q)
    (hg : ContDiff ℝ 1 g) (h_out_left : ∀ x : ℝ, x < p → h x = 0)
    (h_out_right : ∀ x : ℝ, q < x → h x = 0) (h_in : ∀ x : ℝ, p < x → x < q → h x = g x) :
    eVariationOn h univ < ⊤ := by
  have hbv_g : BoundedVariationOn g (Icc p q) := boundedVariationOn_of_contDiff_Icc hg p q
  rw [← Iic_union_Ici (a := p), eVariationOn.union h isGreatest_Iic isLeast_Ici,
    ← Icc_union_Ici_eq_Ici hpq.le, eVariationOn.union h (isGreatest_Icc hpq.le) isLeast_Ici]
  refine ENNReal.add_lt_top.mpr ⟨eVariationOn_Iic_lt_top_of_zero_Iio h_out_left,
    ENNReal.add_lt_top.mpr ⟨?_, eVariationOn_Ici_lt_top_of_zero_Ioi h_out_right⟩⟩
  let m : ℝ := (p + q) / 2
  have hpm : p < m := by dsimp [m]; linarith
  have hmq : m < q := by dsimp [m]; linarith
  rw [← Icc_union_Icc_eq_Icc hpm.le hmq.le,
    eVariationOn.union h (isGreatest_Icc hpm.le) (isLeast_Icc hmq.le)]
  have hpm_lt : eVariationOn h (Icc p m) < ⊤ := by
    have hs1 : Iic m ∩ Ici p = Icc p m := by ext x; simp [and_comm]
    have hs2 : Iic m ∩ Ioi p = Ioc p m := by ext x; simp [and_comm]
    have heq := eVariationOn.eVariationOn_on_inter_Ici_eq_Ioi_add_edist (f := h) (s := Iic m)
      (a := p) (l := g p) (by rw [hs2]; exact left_nhdsWithin_Ioc_neBot hpm)
      (mem_Iic.mpr hpm.le) ((hg.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (by filter_upwards [self_mem_nhdsWithin] with x hx
            exact (h_in x hx.2 (lt_of_le_of_lt hx.1 hmq)).symm))
    rw [hs1, hs2] at heq; rw [heq]
    have hsub : eVariationOn h (Ioc p m) ≤ eVariationOn g (Icc p q) := by
      rw [eVariationOn.congr (s := Ioc p m) (fun x hx ↦ h_in x hx.1 (lt_of_le_of_lt hx.2 hmq))]
      exact eVariationOn.mono g (fun x hx ↦ ⟨hx.1.le, hx.2.trans hmq.le⟩)
    exact ENNReal.add_lt_top.mpr ⟨lt_of_le_of_lt hsub hbv_g.lt_top, edist_lt_top _ _⟩
  have hmq_lt : eVariationOn h (Icc m q) < ⊤ := by
    have heq := eVariationOn.eVariationOn_on_inter_Iic_eq_Iio_add_edist (f := h) (s := Ici m)
      (a := q) (l := g q) (right_nhdsWithin_Ico_neBot hmq) (mem_Ici.mpr hmq.le)
      ((hg.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (by filter_upwards [self_mem_nhdsWithin] with x hx
            exact (h_in x (lt_of_lt_of_le hpm hx.1) hx.2).symm))
    change eVariationOn h (Icc m q) = eVariationOn h (Ico m q) + edist (h q) (g q) at heq
    rw [heq]
    have hsub : eVariationOn h (Ico m q) ≤ eVariationOn g (Icc p q) := by
      rw [eVariationOn.congr (s := Ico m q) (fun x hx ↦ h_in x (lt_of_lt_of_le hpm hx.1) hx.2)]
      exact eVariationOn.mono g (fun x hx ↦ ⟨hpm.le.trans hx.1, hx.2.le⟩)
    exact ENNReal.add_lt_top.mpr ⟨lt_of_le_of_lt hsub hbv_g.lt_top, edist_lt_top _ _⟩
  exact ENNReal.add_lt_top.mpr ⟨hpm_lt, hmq_lt⟩

/-- Global total variation finiteness of $x \mapsto f_{n, a, X}(x) e^{r |x|}$ on $\mathbb{R}$,
for every real exponent $r \in \mathbb{R}$. -/
theorem eVariationOn_bombieriLagariasTruncTestFun_mul_exp_abs_lt_top (a : ℝ) (n : ℕ) (X r : ℝ) :
    eVariationOn (fun x : ℝ ↦ bombieriLagariasTruncTestFun a n X x * Real.exp (r * |x|))
      univ < ⊤ := by
  by_cases hX : 1 < X
  · let g : ℝ → ℝ := fun x ↦ bombieriLagariasKernel a n x * Real.exp (-r * x)
    have hg : ContDiff ℝ 1 g :=
      (contDiff_bombieriLagariasKernel a n 1).mul ((contDiff_const.mul contDiff_id).exp)
    refine eVariationOn_univ_lt_top_of_eqOn_Ioo (neg_lt_zero.mpr (Real.log_pos hX)) hg
      (fun x hx ↦ by simp [bombieriLagariasTruncTestFun_eq_zero_of_lt_neg_log hX.le hx])
      (fun x hx ↦ by simp [bombieriLagariasTruncTestFun_eq_zero_of_pos hx])
      (fun x hx1 hx2 ↦ by
        dsimp [g]; rw [bombieriLagariasTruncTestFun_of_mem_Ioo hX hx1 hx2, abs_of_neg hx2]
        ring_nf)
  · rw [← Iic_union_Ici (a := (0 : ℝ)), eVariationOn.union _ isGreatest_Iic isLeast_Ici]
    exact ENNReal.add_lt_top.mpr
      ⟨eVariationOn_Iic_lt_top_of_zero_Iio fun x hx ↦ by
          simp [bombieriLagariasTruncTestFun_eq_zero_of_le_one (not_lt.mp hX) (ne_of_lt hx)],
       eVariationOn_Ici_lt_top_of_zero_Ioi fun x hx ↦ by
          simp [bombieriLagariasTruncTestFun_eq_zero_of_le_one (not_lt.mp hX) (ne_of_gt hx)]⟩

/-- Global bounded variation of `bombieriLagariasTruncTestFun a n X` on `Set.univ`. -/
theorem boundedVariationOn_bombieriLagariasTruncTestFun_univ (a : ℝ) (n : ℕ) (X : ℝ) :
    BoundedVariationOn (bombieriLagariasTruncTestFun a n X) univ := by
  simpa [BoundedVariationOn] using
    (eVariationOn_bombieriLagariasTruncTestFun_mul_exp_abs_lt_top a n X 0).ne

/-- Bounded variation of `bombieriLagariasTruncTestFun a n X` on any closed interval `[c, d]`. -/
theorem boundedVariationOn_bombieriLagariasTruncTestFun (a : ℝ) (n : ℕ) (X c d : ℝ) :
    BoundedVariationOn (bombieriLagariasTruncTestFun a n X) (Icc c d) :=
  (boundedVariationOn_bombieriLagariasTruncTestFun_univ a n X).mono (subset_univ _)

/-- Barner's weighted total variation condition $V_{\mathbb{R}}(f_{n,a,X}(x) e^{(1/2 + b)|x|}) <
\infty$, valid for every $b \in \mathbb{R}$. -/
theorem eVariationOn_bombieriLagariasTruncTestFun_barner_lt_top (a : ℝ) (n : ℕ) (X b : ℝ) :
    eVariationOn (fun x : ℝ ↦
      bombieriLagariasTruncTestFun a n X x * Real.exp ((1 / 2 + b) * |x|)) univ < ⊤ :=
  eVariationOn_bombieriLagariasTruncTestFun_mul_exp_abs_lt_top a n X (1 / 2 + b)

/-- Existential form of Barner's weighted total variation condition: there exists $b > 0$ such
that $V_{\mathbb{R}}(f_{n,a,X}(x) e^{(1/2 + b)|x|}) < \infty$. -/
theorem exists_pos_eVariationOn_bombieriLagariasTruncTestFun_lt_top (a : ℝ) (n : ℕ) (X : ℝ) :
    ∃ b : ℝ, 0 < b ∧
      eVariationOn (fun x : ℝ ↦
        bombieriLagariasTruncTestFun a n X x * Real.exp ((1 / 2 + b) * |x|)) univ < ⊤ :=
  ⟨1, one_pos, eVariationOn_bombieriLagariasTruncTestFun_barner_lt_top a n X 1⟩

/-- Barner's third regularity condition at $x = 0$: for any phase frequency $c \in \mathbb{R}$ and
$X > 1$, $G(x) + G(-x) - 2 f_{n, a, X}(0) = O(|x|)$ as $x \to 0$. -/
theorem isBigO_bombieriLagariasTruncTestFun_symm_phase {a X c : ℝ} {n : ℕ} (hX : 1 < X) :
    (fun x : ℝ ↦
      (bombieriLagariasTruncTestFun a n X x : ℂ) * Complex.exp (Complex.I * ((c * x : ℝ) : ℂ)) +
      (bombieriLagariasTruncTestFun a n X (-x) : ℂ) *
        Complex.exp (Complex.I * ((c * (-x) : ℝ) : ℂ)) -
      2 * (bombieriLagariasTruncTestFun a n X 0 : ℂ)) =O[nhds 0] (fun x : ℝ ↦ |x|) := by
  let h : ℝ → ℂ := fun t ↦
    (bombieriLagariasKernel a n t : ℂ) * Complex.exp (Complex.I * ((c * t : ℝ) : ℂ))
  have hh_diff : DifferentiableAt ℝ h 0 := by
    have h1 : DifferentiableAt ℝ (fun t : ℝ ↦ (bombieriLagariasKernel a n t : ℂ)) 0 :=
      (differentiable_bombieriLagariasKernel a n 0).hasDerivAt.ofReal_comp.differentiableAt
    have h2 : DifferentiableAt ℝ (fun t : ℝ ↦ Complex.exp (Complex.I * ((c * t : ℝ) : ℂ))) 0 := by
      have hl : HasDerivAt (fun t : ℝ ↦ Complex.I * ((c * t : ℝ) : ℂ)) (Complex.I * (c : ℂ)) 0 := by
        have := ((hasDerivAt_id (0 : ℂ)).const_mul (Complex.I * (c : ℂ))).comp_ofReal
        convert this using 1
        · ext t; simp only [id_eq]; push_cast; ring
        · ring
      exact hl.cexp.differentiableAt
    exact h1.mul h2
  have htend : Tendsto (fun x : ℝ ↦ -|x|) (nhds (0 : ℝ)) (nhds (0 : ℝ)) := by
    have hc : Continuous (fun x : ℝ ↦ -|x|) := by fun_prop
    simpa using hc.tendsto (0 : ℝ)
  have hg_bigO : (fun x : ℝ ↦ h (-|x|) - h 0) =O[nhds 0] (fun x : ℝ ↦ |x|) :=
    ((by simpa using hh_diff.isBigO_sub : (fun t ↦ h t - h 0) =O[nhds 0] (fun t ↦ t)).comp_tendsto
      htend).trans (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ by simp))
  have hh0 : h 0 = 2 * (bombieriLagariasTruncTestFun a n X 0 : ℂ) := by
    simp only [h, bombieriLagariasKernel_eval_zero, bombieriLagariasTruncTestFun_eval_zero,
      mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one]
    push_cast; ring
  have hlogpos : 0 < Real.log X := Real.log_pos hX
  rw [← hh0]
  refine hg_bigO.congr' ?_ EventuallyEq.rfl
  filter_upwards [isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hlogpos, hlogpos⟩] with x hx
  rcases lt_trichotomy x 0 with hxn | rfl | hxp
  · have habs : -|x| = x := by rw [abs_of_neg hxn, neg_neg]
    simp only [habs, h]
    rw [bombieriLagariasTruncTestFun_of_mem_Ioo hX hx.1 hxn,
      bombieriLagariasTruncTestFun_eq_zero_of_pos (neg_pos.mpr hxn)]; simp
  · simp [h]; ring
  · have habs : -|x| = -x := by rw [abs_of_pos hxp]
    simp only [habs, h]
    rw [bombieriLagariasTruncTestFun_eq_zero_of_pos hxp,
      bombieriLagariasTruncTestFun_of_mem_Ioo hX (neg_lt_neg hx.2) (neg_lt_zero.mpr hxp)]; simp

/-! ### 6. Arithmetic Sum Identity -/

/-- General finite arithmetic sum identity for $X > 1$ and $g : \mathbb{N} \to \mathbb{C}$ with
$g(1) = 0$, explicitly tracking the midpoint weight $1/2$ when $X$ is an integer. -/
theorem sum_weighted_bombieriLagariasTruncTestFun_eq_general
    {a X : ℝ} {n : ℕ} (hX : 1 < X) (g : ℕ → ℂ) (hg1 : g 1 = 0) :
    ∑ k ∈ Finset.Icc 1 ⌊X⌋₊,
        g k / (Real.sqrt k : ℂ) * (bombieriLagariasTruncTestFun a n X (-Real.log k) : ℂ) =
      ∑ l ∈ Finset.Icc 1 n,
        (n.choose l : ℂ) * (-1 : ℂ) ^ (l - 1) / ((l - 1).factorial : ℂ) *
          (1 - 2 * (a : ℂ)) ^ l *
          ∑ k ∈ Finset.Icc 1 ⌊X⌋₊,
            (if (k : ℝ) = X then (1 / 2 : ℂ) else 1) *
              (g k / (((k : ℝ) ^ (1 - a) : ℝ) : ℂ)) * (Real.log k : ℂ) ^ (l - 1) := by
  have hXpos : 0 ≤ X := (zero_lt_one.trans hX).le
  have hterm : ∀ k ∈ Finset.Icc 1 ⌊X⌋₊,
      g k / (Real.sqrt k : ℂ) * (bombieriLagariasTruncTestFun a n X (-Real.log k) : ℂ) =
        ∑ l ∈ Finset.Icc 1 n,
          (n.choose l : ℂ) * (-1 : ℂ) ^ (l - 1) / ((l - 1).factorial : ℂ) *
            (1 - 2 * (a : ℂ)) ^ l *
            ((if (k : ℝ) = X then (1 / 2 : ℂ) else 1) *
              (g k / (((k : ℝ) ^ (1 - a) : ℝ) : ℂ)) * (Real.log k : ℂ) ^ (l - 1)) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkXle : (k : ℝ) ≤ X := (Nat.le_floor_iff hXpos).mp (Finset.mem_Icc.mp hk).2
    rcases eq_or_lt_of_le hk1 with rfl | hkgt
    · simp [hg1]
    · rw [show g k / (Real.sqrt k : ℂ) *
          (bombieriLagariasTruncTestFun a n X (-Real.log k) : ℂ) =
          g k * ((bombieriLagariasTruncTestFun a n X (-Real.log k) / Real.sqrt k : ℝ) : ℂ) by
        push_cast; ring]
      rcases eq_or_lt_of_le hkXle with hkeq | hklt
      · rw [bombieriLagariasTruncTestFun_at_neg_log_k_eq hkgt hkeq]
        simp only [hkeq, ↓reduceIte]; push_cast
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      · rw [bombieriLagariasTruncTestFun_at_neg_log_k hkgt hklt]
        simp only [hklt.ne, ↓reduceIte]; push_cast
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [← Finset.mul_sum]

/-- Exact finite arithmetic sum identity for non-integer $X > 1$ and $g(1) = 0$. -/
theorem sum_weighted_bombieriLagariasTruncTestFun_eq
    {a X : ℝ} {n : ℕ} (hX : 1 < X) (hX_nonint : ∀ k : ℕ, (k : ℝ) ≠ X)
    (g : ℕ → ℂ) (hg1 : g 1 = 0) :
    ∑ k ∈ Finset.Icc 1 ⌊X⌋₊,
        g k / (Real.sqrt k : ℂ) * (bombieriLagariasTruncTestFun a n X (-Real.log k) : ℂ) =
      ∑ l ∈ Finset.Icc 1 n,
        (n.choose l : ℂ) * (-1 : ℂ) ^ (l - 1) / ((l - 1).factorial : ℂ) *
          (1 - 2 * (a : ℂ)) ^ l *
          ∑ k ∈ Finset.Icc 1 ⌊X⌋₊,
            g k / (((k : ℝ) ^ (1 - a) : ℝ) : ℂ) * (Real.log k : ℂ) ^ (l - 1) := by
  rw [sum_weighted_bombieriLagariasTruncTestFun_eq_general hX g hg1]
  refine Finset.sum_congr rfl fun l _ ↦ congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
  simp [hX_nonint k]

/-- Full Weil explicit-formula arithmetic sum for any upper cutoff $N \ge \lfloor X \rfloor$ and
non-integer $X > 1$, with $h(1) = g(1) = 0$. -/
theorem sum_weil_arith_bombieriLagariasTruncTestFun_eq
    {a X : ℝ} {n N : ℕ} (hX : 1 < X) (hX_nonint : ∀ k : ℕ, (k : ℝ) ≠ X)
    (hN : ⌊X⌋₊ ≤ N) (h g : ℕ → ℂ) (hh1 : h 1 = 0) (hg1 : g 1 = 0) :
    ∑ k ∈ Finset.Icc 1 N,
        (h k / (Real.sqrt k : ℂ) * (bombieriLagariasTruncTestFun a n X (Real.log k) : ℂ) +
         g k / (Real.sqrt k : ℂ) * (bombieriLagariasTruncTestFun a n X (-Real.log k) : ℂ)) =
      ∑ l ∈ Finset.Icc 1 n,
        (n.choose l : ℂ) * (-1 : ℂ) ^ (l - 1) / ((l - 1).factorial : ℂ) *
          (1 - 2 * (a : ℂ)) ^ l *
          ∑ k ∈ Finset.Icc 1 ⌊X⌋₊,
            g k / (((k : ℝ) ^ (1 - a) : ℝ) : ℂ) * (Real.log k : ℂ) ^ (l - 1) := by
  calc
    ∑ k ∈ Finset.Icc 1 N,
        (h k / (Real.sqrt k : ℂ) * (bombieriLagariasTruncTestFun a n X (Real.log k) : ℂ) +
         g k / (Real.sqrt k : ℂ) * (bombieriLagariasTruncTestFun a n X (-Real.log k) : ℂ))
      = ∑ k ∈ Finset.Icc 1 N,
          g k / (Real.sqrt k : ℂ) * (bombieriLagariasTruncTestFun a n X (-Real.log k) : ℂ) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rcases eq_or_lt_of_le (Finset.mem_Icc.mp hk).1 with rfl | hkgt
        · simp [hh1, hg1]
        · simp [bombieriLagariasTruncTestFun_at_log_nat hkgt]
    _ = ∑ k ∈ Finset.Icc 1 ⌊X⌋₊,
          g k / (Real.sqrt k : ℂ) * (bombieriLagariasTruncTestFun a n X (-Real.log k) : ℂ) := by
        symm
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right hN) fun k hkN hkX ↦ ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hkN).1
        have hgt : X < (k : ℝ) := lt_of_not_ge fun hle ↦
          hkX (Finset.mem_Icc.mpr ⟨hk1, (Nat.le_floor_iff (zero_lt_one.trans hX).le).mpr hle⟩)
        have hneglog : -Real.log (k : ℝ) < -Real.log X :=
          neg_lt_neg (Real.log_lt_log (zero_lt_one.trans hX) hgt)
        simp [bombieriLagariasTruncTestFun_eq_zero_of_lt_neg_log hX.le hneglog]
    _ = _ := sum_weighted_bombieriLagariasTruncTestFun_eq hX hX_nonint g hg1

end SelbergClass
