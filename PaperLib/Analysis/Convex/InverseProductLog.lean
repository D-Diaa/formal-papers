/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joint Convexity of Inverse-Product Logarithmic Functions

This module establishes global first-order Taylor lower bounds and joint convexity for the
bivariate inverse-product logarithmic functions $(x, y) \mapsto \log(1 + 1 / (x y))$ and
$(x, y) \mapsto \log_b(1 + 1 / (x y))$ ($b > 1$) on the positive orthant $(0, \infty)^2$, together
with sharpness witnesses showing that joint convexity fails on all of $\mathbb{R}^2$ and that the
function is not jointly concave on $(0, \infty)^2$.

1. **First-order supporting hyperplane inequalities**: for all $x, y, x_0, y_0 > 0$, the
   linearization of $(x, y) \mapsto \log(1 + 1 / (x y))$ at $(x_0, y_0)$ is a global lower bound
   (`Convex.log_one_add_inv_mul_ge_taylor`), and scaling by $1 / \log b = \log_b e$ yields the
   corresponding base-$b$ supporting hyperplane bound for every $b > 1$
   (`Convex.logb_one_add_inv_mul_ge_taylor`).
2. **Joint convexity on $(0, \infty)^2$**: evaluating the supporting hyperplane inequality at a
   convex combination $r = a p + b' q$ in $(0, \infty)^2$ immediately establishes joint convexity of
   $(x, y) \mapsto \log(1 + 1 / (x y))$ (`Convex.convexOn_log_one_add_inv_mul`) and of
   $(x, y) \mapsto \log_b(1 + 1 / (x y))$ for $b > 1$ (`Convex.convexOn_logb_one_add_inv_mul`).
3. **Domain and concavity sharpness**: extending the domain from $(0, \infty)^2$ to
   $\mathbb{R}^2$ destroys convexity (`Convex.not_convexOn_univ_log_one_add_inv_mul`), and on
   $(0, \infty)^2$ the function is not concave (`Convex.not_concaveOn_log_one_add_inv_mul`).

## Main declarations

* Supporting hyperplane bounds: `Convex.log_one_add_inv_mul_ge_taylor`,
  `Convex.logb_one_add_inv_mul_ge_taylor`.
* Joint convexity on the positive orthant: `Convex.convexOn_log_one_add_inv_mul`,
  `Convex.convexOn_logb_one_add_inv_mul`.
* Sharpness counterexamples: `Convex.not_convexOn_univ_log_one_add_inv_mul`,
  `Convex.not_concaveOn_log_one_add_inv_mul`.
-/

public section

namespace Convex

/-! ### 1. First-Order Supporting Hyperplane Inequalities -/

/-- Global first-order Taylor lower bound for $(x, y) \mapsto \log(1 + 1 / (x y))$ on
$(0, \infty)^2$: for all $x, y, x_0, y_0 > 0$,
$\log(1 + 1 / (x_0 y_0)) - (x - x_0)/(x_0 + x_0^2 y_0) - (y - y_0)/(y_0 + y_0^2 x_0) \le
\log(1 + 1 / (x y))$. -/
theorem log_one_add_inv_mul_ge_taylor {x y x0 y0 : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hx0 : 0 < x0) (hy0 : 0 < y0) :
    Real.log (1 + 1 / (x0 * y0)) -
        (x - x0) / (x0 + x0 ^ 2 * y0) -
        (y - y0) / (y0 + y0 ^ 2 * x0) ≤
      Real.log (1 + 1 / (x * y)) := by
  set c : ℝ := x0 * y0
  have hc : 0 < c := mul_pos hx0 hy0
  have hc1 : 0 < c + 1 := by linarith
  set t : ℝ := Real.log (x / x0) + Real.log (y / y0)
  set s : ℝ := t / (c + 1)
  have hExpComb :
      1 ≤ (c / (c + 1)) * Real.exp s + (1 / (c + 1)) * Real.exp (-c * s) := by
    have h1 : s + 1 ≤ Real.exp s := Real.add_one_le_exp s
    have h2 : -c * s + 1 ≤ Real.exp (-c * s) := Real.add_one_le_exp (-c * s)
    have h3 : (c / (c + 1)) * (s + 1) + (1 / (c + 1)) * (-c * s + 1) = 1 := by
      field_simp [hc1.ne']
      ring
    calc
      1 = (c / (c + 1)) * (s + 1) + (1 / (c + 1)) * (-c * s + 1) := h3.symm
      _ ≤ (c / (c + 1)) * Real.exp s + (1 / (c + 1)) * Real.exp (-c * s) := by
        gcongr
  have hExpBound : Real.exp (-s) ≤ (c + Real.exp (-t)) / (c + 1) := by
    have hmul := mul_le_mul_of_nonneg_right hExpComb (Real.exp_pos (-s)).le
    rw [one_mul] at hmul
    have hRHS :
        ((c / (c + 1)) * Real.exp s + (1 / (c + 1)) * Real.exp (-c * s)) * Real.exp (-s) =
          (c + Real.exp (-t)) / (c + 1) := by
      have hs1 : Real.exp s * Real.exp (-s) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hs2 : Real.exp (-c * s) * Real.exp (-s) = Real.exp (-t) := by
        rw [← Real.exp_add]
        congr 1
        dsimp [s]
        field_simp [hc1.ne']
        ring
      calc
        ((c / (c + 1)) * Real.exp s + (1 / (c + 1)) * Real.exp (-c * s)) * Real.exp (-s)
          = (c / (c + 1)) * (Real.exp s * Real.exp (-s)) +
              (1 / (c + 1)) * (Real.exp (-c * s) * Real.exp (-s)) := by ring
        _ = (c / (c + 1)) * 1 + (1 / (c + 1)) * Real.exp (-t) := by rw [hs1, hs2]
        _ = (c + Real.exp (-t)) / (c + 1) := by ring
    exact hmul.trans_eq hRHS
  have hExpt : Real.exp (-t) = (x0 * y0) / (x * y) := by
    dsimp [t]
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg,
      Real.exp_log (div_pos hx hx0), Real.exp_log (div_pos hy hy0)]
    field_simp
  have hRatio :
      (c + Real.exp (-t)) / (c + 1) = (1 + 1 / (x * y)) / (1 + 1 / (x0 * y0)) := by
    rw [hExpt]
    dsimp [c]
    have hxy : x * y ≠ 0 := (mul_pos hx hy).ne'
    have hx0y0 : x0 * y0 ≠ 0 := (mul_pos hx0 hy0).ne'
    field_simp
  have hLogRatio :
      -s ≤ Real.log (1 + 1 / (x * y)) - Real.log (1 + 1 / (x0 * y0)) := by
    have hlog := Real.log_le_log (Real.exp_pos (-s)) hExpBound
    rw [Real.log_exp, hRatio,
      Real.log_div (by positivity) (by positivity)] at hlog
    exact hlog
  have hLogX : Real.log (x / x0) ≤ (x - x0) / x0 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hx hx0)
    have hEq : x / x0 - 1 = (x - x0) / x0 := by
      field_simp [hx0.ne']
    linarith
  have hLogY : Real.log (y / y0) ≤ (y - y0) / y0 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hy hy0)
    have hEq : y / y0 - 1 = (y - y0) / y0 := by
      field_simp [hy0.ne']
    linarith
  have hsLe :
      s ≤ (x - x0) / (x0 + x0 ^ 2 * y0) + (y - y0) / (y0 + y0 ^ 2 * x0) := by
    have hsum : t ≤ (x - x0) / x0 + (y - y0) / y0 := add_le_add hLogX hLogY
    have hdiv : s ≤ ((x - x0) / x0 + (y - y0) / y0) / (c + 1) :=
      div_le_div_of_nonneg_right hsum hc1.le
    have hAlg :
        ((x - x0) / x0 + (y - y0) / y0) / (c + 1) =
          (x - x0) / (x0 + x0 ^ 2 * y0) + (y - y0) / (y0 + y0 ^ 2 * x0) := by
      dsimp [c]
      have hd1 : x0 + x0 ^ 2 * y0 = x0 * (x0 * y0 + 1) := by ring
      have hd2 : y0 + y0 ^ 2 * x0 = y0 * (x0 * y0 + 1) := by ring
      rw [hd1, hd2, add_div, div_div, div_div]
    exact hdiv.trans_eq hAlg
  linarith

/-- Global first-order Taylor lower bound for $(x, y) \mapsto \log_b(1 + 1 / (x y))$ on
$(0, \infty)^2$ for any base $b > 1$. -/
theorem logb_one_add_inv_mul_ge_taylor {b x y x0 y0 : ℝ}
    (hb : 1 < b) (hx : 0 < x) (hy : 0 < y) (hx0 : 0 < x0) (hy0 : 0 < y0) :
    Real.logb b (1 + 1 / (x0 * y0)) -
        (Real.logb b (Real.exp 1) / (x0 + x0 ^ 2 * y0)) * (x - x0) -
        (Real.logb b (Real.exp 1) / (y0 + y0 ^ 2 * x0)) * (y - y0) ≤
      Real.logb b (1 + 1 / (x * y)) := by
  simp only [Real.logb, Real.log_exp]
  have hlogb : 0 < Real.log b := Real.log_pos hb
  have hln := log_one_add_inv_mul_ge_taylor hx hy hx0 hy0
  have hdiv := div_le_div_of_nonneg_right hln hlogb.le
  have hAlg :
      (Real.log (1 + 1 / (x0 * y0)) - (x - x0) / (x0 + x0 ^ 2 * y0) -
          (y - y0) / (y0 + y0 ^ 2 * x0)) /
        Real.log b =
      Real.log (1 + 1 / (x0 * y0)) / Real.log b -
        (1 / Real.log b / (x0 + x0 ^ 2 * y0)) * (x - x0) -
        (1 / Real.log b / (y0 + y0 ^ 2 * x0)) * (y - y0) := by
    ring
  linarith

/-! ### 2. Joint Convexity on the Positive Orthant -/

/-- The bivariate function $(x, y) \mapsto \log(1 + 1 / (x y))$ is jointly convex on the positive
orthant $(0, \infty)^2$. -/
theorem convexOn_log_one_add_inv_mul :
    ConvexOn ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))
      (fun p : ℝ × ℝ ↦ Real.log (1 + 1 / (p.1 * p.2))) := by
  refine ⟨(convex_Ioi (0 : ℝ)).prod (convex_Ioi (0 : ℝ)), fun p hp q hq a b ha hb hab ↦ ?_⟩
  rcases hp with ⟨hp1, hp2⟩
  rcases hq with ⟨hq1, hq2⟩
  set r : ℝ × ℝ := a • p + b • q
  have hr1 : 0 < r.1 := convex_Ioi (0 : ℝ) hp1 hq1 ha hb hab
  have hr2 : 0 < r.2 := convex_Ioi (0 : ℝ) hp2 hq2 ha hb hab
  have hLeP := log_one_add_inv_mul_ge_taylor hp1 hp2 hr1 hr2
  have hLeQ := log_one_add_inv_mul_ge_taylor hq1 hq2 hr1 hr2
  have hComb :
      a * (Real.log (1 + 1 / (r.1 * r.2)) -
          (p.1 - r.1) / (r.1 + r.1 ^ 2 * r.2) -
          (p.2 - r.2) / (r.2 + r.2 ^ 2 * r.1)) +
        b * (Real.log (1 + 1 / (r.1 * r.2)) -
          (q.1 - r.1) / (r.1 + r.1 ^ 2 * r.2) -
          (q.2 - r.2) / (r.2 + r.2 ^ 2 * r.1)) =
      Real.log (1 + 1 / (r.1 * r.2)) := by
    have hr1Eq : r.1 = a * p.1 + b * q.1 := rfl
    have hr2Eq : r.2 = a * p.2 + b * q.2 := rfl
    calc
      a * (Real.log (1 + 1 / (r.1 * r.2)) -
            (p.1 - r.1) / (r.1 + r.1 ^ 2 * r.2) -
            (p.2 - r.2) / (r.2 + r.2 ^ 2 * r.1)) +
          b * (Real.log (1 + 1 / (r.1 * r.2)) -
            (q.1 - r.1) / (r.1 + r.1 ^ 2 * r.2) -
            (q.2 - r.2) / (r.2 + r.2 ^ 2 * r.1))
        = (a + b) * Real.log (1 + 1 / (r.1 * r.2)) -
            ((a * p.1 + b * q.1) - (a + b) * r.1) / (r.1 + r.1 ^ 2 * r.2) -
            ((a * p.2 + b * q.2) - (a + b) * r.2) / (r.2 + r.2 ^ 2 * r.1) := by ring
      _ = Real.log (1 + 1 / (r.1 * r.2)) := by rw [hab, ← hr1Eq, ← hr2Eq]; ring
  have hMulP := mul_le_mul_of_nonneg_left hLeP ha
  have hMulQ := mul_le_mul_of_nonneg_left hLeQ hb
  simpa only [smul_eq_mul, r] using hComb.symm.trans_le (add_le_add hMulP hMulQ)

/-- For every base $b > 1$, the bivariate function $(x, y) \mapsto \log_b(1 + 1 / (x y))$ is
jointly convex on the positive orthant $(0, \infty)^2$. -/
theorem convexOn_logb_one_add_inv_mul {b : ℝ} (hb : 1 < b) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))
      (fun p : ℝ × ℝ ↦ Real.logb b (1 + 1 / (p.1 * p.2))) := by
  refine ⟨(convex_Ioi (0 : ℝ)).prod (convex_Ioi (0 : ℝ)), fun p hp q hq a c ha hc hac ↦ ?_⟩
  simp only [Real.logb, smul_eq_mul]
  have hlogb : 0 < Real.log b := Real.log_pos hb
  have hconv := convexOn_log_one_add_inv_mul.2 hp hq ha hc hac
  simp only [smul_eq_mul] at hconv
  have hdiv := div_le_div_of_nonneg_right hconv hlogb.le
  calc
    Real.log (1 + 1 / ((a * p.1 + c * q.1) * (a * p.2 + c * q.2))) / Real.log b
      ≤ (a * Real.log (1 + 1 / (p.1 * p.2)) + c * Real.log (1 + 1 / (q.1 * q.2))) /
          Real.log b := hdiv
    _ = a * (Real.log (1 + 1 / (p.1 * p.2)) / Real.log b) +
          c * (Real.log (1 + 1 / (q.1 * q.2)) / Real.log b) := by ring

/-! ### 3. Domain and Concavity Sharpness -/

/-- Joint convexity of $(x, y) \mapsto \log(1 + 1 / (x y))$ fails when the domain is enlarged from
$(0, \infty)^2$ to all of $\mathbb{R}^2$. -/
theorem not_convexOn_univ_log_one_add_inv_mul :
    ¬ ConvexOn ℝ Set.univ (fun p : ℝ × ℝ ↦ Real.log (1 + 1 / (p.1 * p.2))) := by
  intro hconv
  have h := hconv.2 (Set.mem_univ ((-3 : ℝ), (1 : ℝ))) (Set.mem_univ ((5 : ℝ), (1 : ℝ)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid :
      ((1 / 2 : ℝ) • ((-3 : ℝ), (1 : ℝ)) + (1 / 2 : ℝ) • ((5 : ℝ), (1 : ℝ))) = (1, 1) := by
    ext <;> norm_num
  rw [hmid] at h
  norm_num at h
  have hlog1 : Real.log (2 / 3) < Real.log 2 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have hlog2 : Real.log (6 / 5) < Real.log 2 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  linarith

/-- On $(0, \infty)^2$, the function $(x, y) \mapsto \log(1 + 1 / (x y))$ is not jointly
concave. -/
theorem not_concaveOn_log_one_add_inv_mul :
    ¬ ConcaveOn ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))
      (fun p : ℝ × ℝ ↦ Real.log (1 + 1 / (p.1 * p.2))) := by
  intro hconc
  have hp : ((1 : ℝ), (1 : ℝ)) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) :=
    ⟨by norm_num, by norm_num⟩
  have hq : ((1 : ℝ), (3 : ℝ)) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) :=
    ⟨by norm_num, by norm_num⟩
  have h := hconc.2 hp hq (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hmid :
      ((1 / 2 : ℝ) • ((1 : ℝ), (1 : ℝ)) + (1 / 2 : ℝ) • ((1 : ℝ), (3 : ℝ))) = (1, 2) := by
    ext <;> norm_num
  rw [hmid] at h
  norm_num at h
  have hsum : Real.log 2 + Real.log (4 / 3) = Real.log (8 / 3) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hsq : 2 * Real.log (3 / 2) = Real.log (9 / 4) := by
    have hpow := Real.log_pow (3 / 2 : ℝ) 2
    norm_num at hpow ⊢
    linarith
  have hlt : Real.log (9 / 4) < Real.log (8 / 3) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  linarith

end Convex
