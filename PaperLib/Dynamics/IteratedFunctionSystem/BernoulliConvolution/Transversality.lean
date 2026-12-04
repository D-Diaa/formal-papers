module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Field

/-!
# Power Series Transversality for Shifted Bernoulli Convolutions

This module develops deterministic $C^2$ regularity and $\alpha$-shift transversality estimates for
shifted real power series with coefficients in $[-1, 1]$, together with explicit rational
verification on three periodic-mask parameter windows covering $(1/2, 0.715) \supset
(1/2, 2^{-1/2}]$ (with individual window bounds valid symmetrically on $[-b', b']$, up to
$[-0.715, 0.715]$). All results are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Shifted power series and parameter derivatives**:
   `PaperLib.Dynamics.BernoulliConvolution.transversalitySeries`,
   `PaperLib.Dynamics.BernoulliConvolution.transversalitySeriesDeriv1`, and
   `PaperLib.Dynamics.BernoulliConvolution.transversalitySeriesDeriv2`, with termwise
   `HasDerivAt` differentiation on $(-1, 1)$ and uniform $C^0$, $C^1$, $C^2$ bounds
   $(1 - b')^{-1}$, $(1 - b')^{-2}$, and $2(1 - b')^{-3}$ on $[-b', b']$.
2. **$\alpha$-shift transversality criterion**:
   `PaperLib.Dynamics.BernoulliConvolution.transversality_of_alphaShift_sum_le`, showing that
   whenever $\sum_{n=0}^{\infty} \mathbf{1}_{q(n+1)} |1 - \alpha(n + 1)| {b'}^{n+1}
   \le 1 - \delta_1$ and $c_k = 0$ on $\{q = \mathrm{false}\}$, every $r \in [-b', b']$ satisfies
   $|\Phi(c, r)| + \alpha b' |\Phi'(c, r)| \ge \delta_1$.
3. **Exact periodic $\alpha$-shift evaluation, residue-class masks, and covering windows**:
   `PaperLib.Dynamics.BernoulliConvolution.sum_alphaShift_periodic_eq`, explicit transversality
   bounds for the unthinned mask `fun _ ↦ true` on $[-16/25, 16/25]$
   (`PaperLib.Dynamics.BernoulliConvolution.transversality_unthinned`),
   `PaperLib.Dynamics.BernoulliConvolution.mod3NeTwoMask` on $[-137/200, 137/200]$
   (`PaperLib.Dynamics.BernoulliConvolution.transversality_mod3NeTwo`), and
   `PaperLib.Dynamics.BernoulliConvolution.mod5ZeroTwoThreeMask` on $[-143/200, 143/200]$
   (`PaperLib.Dynamics.BernoulliConvolution.transversality_mod5ZeroTwoThree`), together with
   unified covering theorems up to $2^{-1/2}$
   (`PaperLib.Dynamics.BernoulliConvolution.exists_periodicMask_transversality_cover_Icc` and its
   extensions to $(1/2, 2^{-1/2}]$ below).

## Main definitions

- `PaperLib.Dynamics.BernoulliConvolution.transversalitySeries`,
  `PaperLib.Dynamics.BernoulliConvolution.transversalitySeriesDeriv1`,
  `PaperLib.Dynamics.BernoulliConvolution.transversalitySeriesDeriv2`.
- `PaperLib.Dynamics.BernoulliConvolution.mod3NeTwoMask`,
  `PaperLib.Dynamics.BernoulliConvolution.mod5ZeroTwoThreeMask`.

## Main results

- `PaperLib.Dynamics.BernoulliConvolution.hasDerivAt_transversalitySeries`,
  `PaperLib.Dynamics.BernoulliConvolution.hasDerivAt_transversalitySeriesDeriv1`,
  `PaperLib.Dynamics.BernoulliConvolution.abs_transversalitySeries_le`,
  `PaperLib.Dynamics.BernoulliConvolution.abs_transversalitySeriesDeriv1_le`,
  `PaperLib.Dynamics.BernoulliConvolution.abs_transversalitySeriesDeriv2_le`.
- `PaperLib.Dynamics.BernoulliConvolution.transversality_of_alphaShift_sum_le`,
  `PaperLib.Dynamics.BernoulliConvolution.sum_alphaShift_periodic_eq`.
- `PaperLib.Dynamics.BernoulliConvolution.transversality_unthinned`,
  `PaperLib.Dynamics.BernoulliConvolution.transversality_mod3NeTwo`,
  `PaperLib.Dynamics.BernoulliConvolution.transversality_mod5ZeroTwoThree`.
- `PaperLib.Dynamics.BernoulliConvolution.exists_periodicMask_transversality_cover_Icc`,
  and the two `(1/2, 2^{-1/2}]` covering theorems
  `PaperLib.Dynamics.BernoulliConvolution.exists_periodicMask_transversality_cover_Icc_inv_sqrt_two`
  and (pointwise):
`PaperLib.Dynamics.BernoulliConvolution.exists_periodicMask_transversality_of_mem_Ioc_inv_sqrt_two`.

## References

- B. Solomyak, *On the random series $\sum \pm \lambda^n$ (an Erdős problem)*,
  Ann. of Math. **142** (1995), no. 3, 611–625, doi:10.2307/2118556.
- Y. Peres and W. Schlag, *Smoothness of projections, Bernoulli convolutions, and the dimension
  of exceptions*, Duke Math. J. **102** (2000), no. 2, 193–251, doi:10.1215/s0012-7094-00-10222-0.
- Y. Peres, W. Schlag, and B. Solomyak, *Sixty years of Bernoulli convolutions*, in
  *Fractal Geometry and Stochastics II*, Progr. Probab. **46**, Birkhäuser, Basel, 2000,
  pp. 39–65, doi:10.1007/978-3-0348-8380-1_2.
-/

public section

open Filter Topology
open scoped BigOperators

namespace PaperLib.Dynamics.BernoulliConvolution

/-! ### Section 1: Shifted Power Series and Uniform $C^2$ Bounds -/

/-- Shifted power series $\Phi(c, r) = 1 + \sum_{n=0}^{\infty} c_{n+1} r^{n+1}$. -/
noncomputable def transversalitySeries (c : ℕ → ℝ) (r : ℝ) : ℝ :=
  1 + ∑' n : ℕ, c (n + 1) * r ^ (n + 1)

/-- Definitional equation for `PaperLib.Dynamics.BernoulliConvolution.transversalitySeries`. -/
lemma transversalitySeries_def (c : ℕ → ℝ) (r : ℝ) :
    transversalitySeries c r = 1 + ∑' n : ℕ, c (n + 1) * r ^ (n + 1) := by rfl

/-- First formal derivative $\Phi'(c, r) = \sum_{n=0}^{\infty} (n + 1) c_{n+1} r^n$. -/
noncomputable def transversalitySeriesDeriv1 (c : ℕ → ℝ) (r : ℝ) : ℝ :=
  ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * c (n + 1) * r ^ n

/-- Definitional equation for
`PaperLib.Dynamics.BernoulliConvolution.transversalitySeriesDeriv1`. -/
lemma transversalitySeriesDeriv1_def (c : ℕ → ℝ) (r : ℝ) :
    transversalitySeriesDeriv1 c r =
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * c (n + 1) * r ^ n := by rfl

/-- Second formal derivative
$\Phi''(c, r) = \sum_{n=0}^{\infty} (n + 2)(n + 1) c_{n+2} r^n$. -/
noncomputable def transversalitySeriesDeriv2 (c : ℕ → ℝ) (r : ℝ) : ℝ :=
  ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * c (n + 2) * r ^ n

/-- Definitional equation for
`PaperLib.Dynamics.BernoulliConvolution.transversalitySeriesDeriv2`. -/
lemma transversalitySeriesDeriv2_def (c : ℕ → ℝ) (r : ℝ) :
    transversalitySeriesDeriv2 c r =
      ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * c (n + 2) * r ^ n := by rfl

/-- Evaluation of `PaperLib.Dynamics.BernoulliConvolution.transversalitySeries` at $r = 0$. -/
@[simp]
lemma transversalitySeries_zero (c : ℕ → ℝ) : transversalitySeries c 0 = 1 := by
  simp [transversalitySeries_def]

/-- Evaluation of `PaperLib.Dynamics.BernoulliConvolution.transversalitySeries` on the zero
coefficient sequence. -/
@[simp]
lemma transversalitySeries_zero_coeff (r : ℝ) : transversalitySeries 0 r = 1 := by
  simp [transversalitySeries_def]

/-- Evaluation of `PaperLib.Dynamics.BernoulliConvolution.transversalitySeriesDeriv1` on the zero
coefficient sequence. -/
@[simp]
lemma transversalitySeriesDeriv1_zero_coeff (r : ℝ) :
    transversalitySeriesDeriv1 0 r = 0 := by
  simp [transversalitySeriesDeriv1_def]

/-- Evaluation of `PaperLib.Dynamics.BernoulliConvolution.transversalitySeriesDeriv2` on the zero
coefficient sequence. -/
@[simp]
lemma transversalitySeriesDeriv2_zero_coeff (r : ℝ) :
    transversalitySeriesDeriv2 0 r = 0 := by
  simp [transversalitySeriesDeriv2_def]

private lemma hasSum_succ_mul_geom {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * ρ ^ m) ((1 - ρ)⁻¹ ^ 2) := by
  have h := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1
    (by rwa [Real.norm_eq_abs, abs_of_nonneg hρ0])
  simpa [Nat.choose_one_right, one_div, inv_pow] using h

private lemma hasSum_succ_succ_mul_geom {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    HasSum (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * ρ ^ m)
      (2 * (1 - ρ)⁻¹ ^ 3) := by
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 2
    (by rwa [Real.norm_eq_abs, abs_of_nonneg hρ0])).mul_left 2
  convert h using 1
  · ext m
    have hnat : 2 * (m + 2).choose 2 = (m + 2) * (m + 1) := by
      rw [Nat.choose_two_right, show m + 2 - 1 = m + 1 by omega]
      have heven : 2 ∣ (m + 2) * (m + 1) := by
        rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
        · exact ⟨(2 * k + 3) * (k + 1), by ring⟩
      exact Nat.mul_div_cancel' heven
    have hreal : 2 * (((m + 2).choose 2 : ℕ) : ℝ) =
        ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [← hreal]; ring
  · rw [one_div, inv_pow]

/-- Summability of `PaperLib.Dynamics.BernoulliConvolution.transversalitySeries` terms for
$|r| < 1$ and $|c_k| \le 1$. -/
theorem summable_transversalitySeries {c : ℕ → ℝ} (hc : ∀ k, |c k| ≤ 1)
    {r : ℝ} (hr : |r| < 1) :
    Summable (fun n : ℕ ↦ c (n + 1) * r ^ (n + 1)) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (abs_nonneg r) hr).mul_left |r|)
    fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, pow_succ', mul_comm |r| (|r| ^ n)]
  exact mul_le_of_le_one_left (by positivity) (hc (n + 1))

/-- Summability of `PaperLib.Dynamics.BernoulliConvolution.transversalitySeriesDeriv1` terms for
$|r| < 1$ and $|c_k| \le 1$. -/
theorem summable_transversalitySeriesDeriv1 {c : ℕ → ℝ} (hc : ∀ k, |c k| ≤ 1)
    {r : ℝ} (hr : |r| < 1) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * c (n + 1) * r ^ n) := by
  refine Summable.of_norm_bounded (hasSum_succ_mul_geom (abs_nonneg r) hr).summable fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (Nat.cast_nonneg _) (hc (n + 1))) (by positivity)

/-- Summability of `PaperLib.Dynamics.BernoulliConvolution.transversalitySeriesDeriv2` terms for
$|r| < 1$ and $|c_k| \le 1$. -/
theorem summable_transversalitySeriesDeriv2 {c : ℕ → ℝ} (hc : ∀ k, |c k| ≤ 1)
    {r : ℝ} (hr : |r| < 1) :
    Summable (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * c (n + 2) * r ^ n) := by
  refine Summable.of_norm_bounded
    (hasSum_succ_succ_mul_geom (abs_nonneg r) hr).summable fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by positivity) (hc (n + 2))) (by positivity)

/-- Parameter differentiation of `PaperLib.Dynamics.BernoulliConvolution.transversalitySeries`
on $(-1, 1)$. -/
theorem hasDerivAt_transversalitySeries {c : ℕ → ℝ} (hc : ∀ k, |c k| ≤ 1)
    {r : ℝ} (hr : |r| < 1) :
    HasDerivAt (transversalitySeries c) (transversalitySeriesDeriv1 c r) r := by
  obtain ⟨ρ, hρ_gt, hρ_lt⟩ := exists_between hr
  have hρ0 : 0 ≤ ρ := (abs_nonneg r).trans hρ_gt.le
  have hρ_pos : 0 < ρ := (abs_nonneg r).trans_lt hρ_gt
  have hd_tail : HasDerivAt (fun t : ℝ ↦ ∑' n : ℕ, c (n + 1) * t ^ (n + 1))
      (transversalitySeriesDeriv1 c r) r := by
    rw [transversalitySeriesDeriv1_def]
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun n t ↦ c (n + 1) * t ^ (n + 1))
      (g' := fun n t ↦ ((n + 1 : ℕ) : ℝ) * c (n + 1) * t ^ n)
      (t := Set.Ioo (-ρ) ρ) (y₀ := (0 : ℝ))
      (hasSum_succ_mul_geom hρ0 hρ_lt).summable isOpen_Ioo isPreconnected_Ioo
      (fun n y _ ↦ ?_) (fun n y hy ↦ ?_) ⟨neg_lt_zero.mpr hρ_pos, hρ_pos⟩ ?_ (abs_lt.mp hρ_gt)
    · convert (hasDerivAt_pow (n + 1) y).const_mul (c (n + 1)) using 1
      push_cast; ring
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
      exact mul_le_mul (mul_le_of_le_one_right (Nat.cast_nonneg _) (hc (n + 1)))
        (pow_le_pow_left₀ (abs_nonneg y) (abs_lt.mpr hy).le n) (by positivity) (by positivity)
    · simp only [zero_pow (Nat.succ_ne_zero _), mul_zero]
      exact summable_zero
  rw [show transversalitySeries c = fun t : ℝ ↦ 1 + ∑' n : ℕ, c (n + 1) * t ^ (n + 1) from
    funext fun t ↦ transversalitySeries_def c t]
  exact hd_tail.const_add (1 : ℝ)

/-- Parameter differentiation of
`PaperLib.Dynamics.BernoulliConvolution.transversalitySeriesDeriv1` on $(-1, 1)$. -/
theorem hasDerivAt_transversalitySeriesDeriv1 {c : ℕ → ℝ} (hc : ∀ k, |c k| ≤ 1)
    {r : ℝ} (hr : |r| < 1) :
    HasDerivAt (transversalitySeriesDeriv1 c) (transversalitySeriesDeriv2 c r) r := by
  obtain ⟨ρ, hρ_gt, hρ_lt⟩ := exists_between hr
  have hρ0 : 0 ≤ ρ := (abs_nonneg r).trans hρ_gt.le
  have hρ_pos : 0 < ρ := (abs_nonneg r).trans_lt hρ_gt
  have hsplit : transversalitySeriesDeriv1 c =ᶠ[𝓝 r] fun t : ℝ ↦
      c 1 + ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * c (n + 2) * t ^ (n + 1) := by
    filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hr)] with t ht
    rw [transversalitySeriesDeriv1_def,
      (summable_transversalitySeriesDeriv1 hc (abs_lt.mpr ht)).tsum_eq_zero_add]
    simp only [Nat.zero_add, Nat.cast_one, one_mul, pow_zero, mul_one]
  have hd_tail : HasDerivAt
      (fun t : ℝ ↦ ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * c (n + 2) * t ^ (n + 1))
      (transversalitySeriesDeriv2 c r) r := by
    rw [transversalitySeriesDeriv2_def]
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun n t ↦ ((n + 2 : ℕ) : ℝ) * c (n + 2) * t ^ (n + 1))
      (g' := fun n t ↦ ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * c (n + 2) * t ^ n)
      (t := Set.Ioo (-ρ) ρ) (y₀ := (0 : ℝ))
      (hasSum_succ_succ_mul_geom hρ0 hρ_lt).summable isOpen_Ioo isPreconnected_Ioo
      (fun n y _ ↦ ?_) (fun n y hy ↦ ?_) ⟨neg_lt_zero.mpr hρ_pos, hρ_pos⟩ ?_ (abs_lt.mp hρ_gt)
    · convert (hasDerivAt_pow (n + 1) y).const_mul (((n + 2 : ℕ) : ℝ) * c (n + 2)) using 1
      push_cast; ring
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
      exact mul_le_mul (mul_le_of_le_one_right (by positivity) (hc (n + 2)))
        (pow_le_pow_left₀ (abs_nonneg y) (abs_lt.mpr hy).le n) (by positivity) (by positivity)
    · simp only [zero_pow (Nat.succ_ne_zero _), mul_zero]
      exact summable_zero
  exact (hd_tail.const_add (c 1)).congr_of_eventuallyEq hsplit

/-- Uniform bound $|\Phi(c, r)| \le (1 - b')^{-1}$ for $|r| \le b' < 1$. -/
theorem abs_transversalitySeries_le {c : ℕ → ℝ} (hc : ∀ k, |c k| ≤ 1)
    {r b' : ℝ} (hrb : |r| ≤ b') (hb1 : b' < 1) :
    |transversalitySeries c r| ≤ (1 - b')⁻¹ := by
  have hb0 : 0 ≤ b' := (abs_nonneg r).trans hrb
  have hsn : Summable (fun n : ℕ ↦ ‖c (n + 1) * r ^ (n + 1)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one hb0 hb1).comp_injective Nat.succ_injective)
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact (mul_le_of_le_one_left (pow_nonneg (abs_nonneg r) _) (hc (n + 1))).trans
      (pow_le_pow_left₀ (abs_nonneg r) hrb (n + 1))
  rw [transversalitySeries_def]
  have htail : |∑' n : ℕ, c (n + 1) * r ^ (n + 1)| ≤ ∑' n : ℕ, b' ^ (n + 1) := by
    rw [← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm hsn).trans ?_
    refine Summable.tsum_le_tsum (fun n ↦ ?_) hsn
      ((summable_geometric_of_lt_one hb0 hb1).comp_injective Nat.succ_injective)
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact (mul_le_of_le_one_left (pow_nonneg (abs_nonneg r) _) (hc (n + 1))).trans
      (pow_le_pow_left₀ (abs_nonneg r) hrb (n + 1))
  calc |1 + ∑' n : ℕ, c (n + 1) * r ^ (n + 1)|
      ≤ |1| + |∑' n : ℕ, c (n + 1) * r ^ (n + 1)| := abs_add_le _ _
    _ ≤ 1 + ∑' n : ℕ, b' ^ (n + 1) := by rw [abs_one]; linarith [htail]
    _ = 1 + b' * (1 - b')⁻¹ := by
        simp_rw [pow_succ', tsum_mul_left, tsum_geometric_of_lt_one hb0 hb1]
    _ = (1 - b')⁻¹ := by
        have h1b : 1 - b' ≠ 0 := (sub_pos.mpr hb1).ne'
        field_simp [h1b]; ring

/-- Uniform bound $|\Phi'(c, r)| \le (1 - b')^{-2}$ for $|r| \le b' < 1$. -/
theorem abs_transversalitySeriesDeriv1_le {c : ℕ → ℝ} (hc : ∀ k, |c k| ≤ 1)
    {r b' : ℝ} (hrb : |r| ≤ b') (hb1 : b' < 1) :
    |transversalitySeriesDeriv1 c r| ≤ (1 - b')⁻¹ ^ 2 := by
  have hb0 : 0 ≤ b' := (abs_nonneg r).trans hrb
  have hsn : Summable (fun n : ℕ ↦ ‖((n + 1 : ℕ) : ℝ) * c (n + 1) * r ^ n‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (hasSum_succ_mul_geom hb0 hb1).summable
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
    exact mul_le_mul (mul_le_of_le_one_right (Nat.cast_nonneg _) (hc (n + 1)))
      (pow_le_pow_left₀ (abs_nonneg r) hrb n) (by positivity) (by positivity)
  rw [transversalitySeriesDeriv1_def, ← Real.norm_eq_abs]
  calc ‖∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * c (n + 1) * r ^ n‖
      ≤ ∑' n : ℕ, ‖((n + 1 : ℕ) : ℝ) * c (n + 1) * r ^ n‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * b' ^ n := by
        refine Summable.tsum_le_tsum (fun n ↦ ?_) hsn (hasSum_succ_mul_geom hb0 hb1).summable
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
        exact mul_le_mul (mul_le_of_le_one_right (Nat.cast_nonneg _) (hc (n + 1)))
          (pow_le_pow_left₀ (abs_nonneg r) hrb n) (by positivity) (by positivity)
    _ = (1 - b')⁻¹ ^ 2 := (hasSum_succ_mul_geom hb0 hb1).tsum_eq

/-- Uniform bound $|\Phi''(c, r)| \le 2(1 - b')^{-3}$ for $|r| \le b' < 1$. -/
theorem abs_transversalitySeriesDeriv2_le {c : ℕ → ℝ} (hc : ∀ k, |c k| ≤ 1)
    {r b' : ℝ} (hrb : |r| ≤ b') (hb1 : b' < 1) :
    |transversalitySeriesDeriv2 c r| ≤ 2 * (1 - b')⁻¹ ^ 3 := by
  have hb0 : 0 ≤ b' := (abs_nonneg r).trans hrb
  have hsn : Summable
      (fun n : ℕ ↦ ‖((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * c (n + 2) * r ^ n‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (hasSum_succ_succ_mul_geom hb0 hb1).summable
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
    exact mul_le_mul (mul_le_of_le_one_right (by positivity) (hc (n + 2)))
      (pow_le_pow_left₀ (abs_nonneg r) hrb n) (by positivity) (by positivity)
  rw [transversalitySeriesDeriv2_def, ← Real.norm_eq_abs]
  calc ‖∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * c (n + 2) * r ^ n‖
      ≤ ∑' n : ℕ, ‖((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * c (n + 2) * r ^ n‖ :=
        norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * b' ^ n := by
        refine Summable.tsum_le_tsum (fun n ↦ ?_) hsn
          (hasSum_succ_succ_mul_geom hb0 hb1).summable
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
        exact mul_le_mul (mul_le_of_le_one_right (by positivity) (hc (n + 2)))
          (pow_le_pow_left₀ (abs_nonneg r) hrb n) (by positivity) (by positivity)
    _ = 2 * (1 - b')⁻¹ ^ 3 := (hasSum_succ_succ_mul_geom hb0 hb1).tsum_eq

/-! ### Section 2: Alpha-Shift Transversality Criterion and Periodic Evaluation -/

private lemma summable_alphaShift (q : ℕ → Bool) (α : ℝ) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    Summable (fun n : ℕ ↦
      if q (n + 1) then |1 - α * ((n + 1 : ℕ) : ℝ)| * b ^ (n + 1) else 0) := by
  have hmaj : Summable (fun n : ℕ ↦ b ^ n + |α| * (((n + 1 : ℕ) : ℝ) * b ^ n)) :=
    (summable_geometric_of_lt_one hb0 hb1).add
      ((hasSum_succ_mul_geom hb0 hb1).summable.mul_left |α|)
  refine Summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity) (fun n ↦ ?_) hmaj
  by_cases hq : q (n + 1)
  · simp only [hq, ↓reduceIte]
    have hpow : b ^ (n + 1) ≤ b ^ n := by
      rw [pow_succ']
      exact mul_le_of_le_one_left (pow_nonneg hb0 n) hb1.le
    calc |1 - α * ((n + 1 : ℕ) : ℝ)| * b ^ (n + 1)
        ≤ (1 + |α| * ((n + 1 : ℕ) : ℝ)) * b ^ n := by
          refine mul_le_mul ?_ hpow (pow_nonneg hb0 _) (by positivity)
          calc |1 - α * ((n + 1 : ℕ) : ℝ)|
              = |1 + -(α * ((n + 1 : ℕ) : ℝ))| := by ring_nf
            _ ≤ |1| + |-(α * ((n + 1 : ℕ) : ℝ))| := abs_add_le _ _
            _ = 1 + |α| * ((n + 1 : ℕ) : ℝ) := by
                rw [abs_one, abs_neg, abs_mul,
                  abs_of_nonneg (Nat.cast_nonneg (n + 1) : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))]
      _ = b ^ n + |α| * (((n + 1 : ℕ) : ℝ) * b ^ n) := by ring
  · simp only [hq, Bool.false_eq_true, ↓reduceIte]
    positivity

/-- **Alpha-Shift Transversality Criterion**: if $c_k \in [-1, 1]$ vanishes whenever $q(k) =
\mathrm{false}$ and $\sum_{n=0}^{\infty} \mathbf{1}_{q(n+1)} |1 - \alpha(n+1)| {b'}^{n+1} \le
1 - \delta_1$, then for every $r \in [-b', b']$,
$|\Phi(c, r)| + \alpha b' |\Phi'(c, r)| \ge \delta_1$. -/
theorem transversality_of_alphaShift_sum_le {q : ℕ → Bool} {c : ℕ → ℝ} (hc : ∀ k, |c k| ≤ 1)
    (hcq : ∀ k, q k = false → c k = 0) {α b' δ₁ : ℝ} (hα : 0 ≤ α) (hb1 : b' < 1)
    (hsum : (∑' n : ℕ, if q (n + 1) then |1 - α * ((n + 1 : ℕ) : ℝ)| * b' ^ (n + 1) else 0) ≤
      1 - δ₁)
    {r : ℝ} (hrb : |r| ≤ b') :
    δ₁ ≤ |transversalitySeries c r| + α * b' * |transversalitySeriesDeriv1 c r| := by
  have hb0 : 0 ≤ b' := (abs_nonneg r).trans hrb
  have hr1 : |r| < 1 := hrb.trans_lt hb1
  have hs1 := summable_transversalitySeries hc hr1
  have hs2 := (summable_transversalitySeriesDeriv1 hc hr1).mul_left (α * r)
  have hsub_sum : transversalitySeries c r - α * r * transversalitySeriesDeriv1 c r =
      1 + ∑' n : ℕ, (1 - α * ((n + 1 : ℕ) : ℝ)) * c (n + 1) * r ^ (n + 1) := by
    rw [transversalitySeries_def, transversalitySeriesDeriv1_def, ← tsum_mul_left]
    have heq_rhs : (∑' n : ℕ, α * r * (((n + 1 : ℕ) : ℝ) * c (n + 1) * r ^ n)) =
        ∑' n : ℕ, (α * ((n + 1 : ℕ) : ℝ)) * c (n + 1) * r ^ (n + 1) := by
      refine tsum_congr fun n ↦ ?_
      rw [pow_succ']
      ring
    have hs2' : Summable (fun n : ℕ ↦ (α * ((n + 1 : ℕ) : ℝ)) * c (n + 1) * r ^ (n + 1)) := by
      simpa only [pow_succ', mul_assoc, mul_left_comm, mul_comm] using hs2
    rw [heq_rhs, add_sub_assoc, ← hs1.tsum_sub hs2']
    congr 1
    refine tsum_congr fun n ↦ ?_
    ring
  have hs_shift := summable_alphaShift q α hb0 hb1
  have hs_term : Summable (fun n : ℕ ↦
      |(1 - α * ((n + 1 : ℕ) : ℝ)) * c (n + 1) * r ^ (n + 1)|) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hs_shift
    by_cases hq : q (n + 1)
    · simp only [hq, ↓reduceIte, abs_mul, abs_pow]
      exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (hc (n + 1)))
        (pow_le_pow_left₀ (abs_nonneg r) hrb (n + 1)) (by positivity) (abs_nonneg _)
    · have hqf : q (n + 1) = false := by cases h : q (n + 1) <;> simp_all
      simp [hq, hcq (n + 1) hqf]
  have htail_le : |∑' n : ℕ, (1 - α * ((n + 1 : ℕ) : ℝ)) * c (n + 1) * r ^ (n + 1)| ≤
      1 - δ₁ := by
    calc |∑' n : ℕ, (1 - α * ((n + 1 : ℕ) : ℝ)) * c (n + 1) * r ^ (n + 1)|
        = ‖∑' n : ℕ, (1 - α * ((n + 1 : ℕ) : ℝ)) * c (n + 1) * r ^ (n + 1)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∑' n : ℕ, ‖(1 - α * ((n + 1 : ℕ) : ℝ)) * c (n + 1) * r ^ (n + 1)‖ :=
          norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hs_term)
      _ = ∑' n : ℕ, |(1 - α * ((n + 1 : ℕ) : ℝ)) * c (n + 1) * r ^ (n + 1)| :=
          tsum_congr fun _ ↦ Real.norm_eq_abs _
      _ ≤ ∑' n : ℕ, if q (n + 1) then |1 - α * ((n + 1 : ℕ) : ℝ)| * b' ^ (n + 1) else 0 := by
          refine Summable.tsum_le_tsum (fun n ↦ ?_) hs_term hs_shift
          by_cases hq : q (n + 1)
          · simp only [hq, ↓reduceIte, abs_mul, abs_pow]
            exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (hc (n + 1)))
              (pow_le_pow_left₀ (abs_nonneg r) hrb (n + 1)) (by positivity) (abs_nonneg _)
          · have hqf : q (n + 1) = false := by cases h : q (n + 1) <;> simp_all
            simp [hq, hcq (n + 1) hqf]
      _ ≤ 1 - δ₁ := hsum
  have htri : |transversalitySeries c r - α * r * transversalitySeriesDeriv1 c r| ≤
      |transversalitySeries c r| + |α * r * transversalitySeriesDeriv1 c r| := abs_sub _ _
  have h1_eq : (1 : ℝ) = (transversalitySeries c r - α * r * transversalitySeriesDeriv1 c r) -
      ∑' n : ℕ, (1 - α * ((n + 1 : ℕ) : ℝ)) * c (n + 1) * r ^ (n + 1) := by
    rw [hsub_sum]; ring
  have h1_le : 1 ≤ |transversalitySeries c r| + α * |r| * |transversalitySeriesDeriv1 c r| +
      |∑' n : ℕ, (1 - α * ((n + 1 : ℕ) : ℝ)) * c (n + 1) * r ^ (n + 1)| := by
    calc (1 : ℝ)
        = |(transversalitySeries c r - α * r * transversalitySeriesDeriv1 c r) -
            ∑' n : ℕ, (1 - α * ((n + 1 : ℕ) : ℝ)) * c (n + 1) * r ^ (n + 1)| :=
          by rw [← h1_eq, abs_one]
      _ ≤ |transversalitySeries c r - α * r * transversalitySeriesDeriv1 c r| +
            |∑' n : ℕ, (1 - α * ((n + 1 : ℕ) : ℝ)) * c (n + 1) * r ^ (n + 1)| := abs_sub _ _
      _ ≤ |transversalitySeries c r| + α * |r| * |transversalitySeriesDeriv1 c r| +
            |∑' n : ℕ, (1 - α * ((n + 1 : ℕ) : ℝ)) * c (n + 1) * r ^ (n + 1)| := by
          have habs_mul : |α * r * transversalitySeriesDeriv1 c r| =
              α * |r| * |transversalitySeriesDeriv1 c r| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hα]
          linarith
  have hrb_mul : α * |r| * |transversalitySeriesDeriv1 c r| ≤
      α * b' * |transversalitySeriesDeriv1 c r| :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrb hα) (abs_nonneg _)
  linarith

private lemma sum_range_mul_mod_add (f : ℕ → ℝ) (N P : ℕ) :
    ∑ k ∈ Finset.range (N * P), f k =
      ∑ r ∈ Finset.range P, ∑ m ∈ Finset.range N, f (m * P + r) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    simp_rw [Finset.sum_range_succ, Finset.sum_add_distrib]

private lemma tsum_nat_mul_geom {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∑' m : ℕ, (m : ℝ) * ρ ^ m = ρ / (1 - ρ) ^ 2 := by
  have hs : Summable (fun m : ℕ ↦ (m : ℝ) * ρ ^ m) := by
    rw [← summable_nat_add_iff 1]
    have hmul := (hasSum_succ_mul_geom hρ0 hρ1).summable.mul_left ρ
    refine hmul.congr fun m ↦ ?_
    push_cast
    rw [pow_succ']
    ring
  rw [hs.tsum_eq_zero_add, Nat.cast_zero, zero_mul, zero_add]
  have heq : (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * ρ ^ (m + 1)) =
      fun m : ℕ ↦ ρ * (((m + 1 : ℕ) : ℝ) * ρ ^ m) := by
    ext m; rw [pow_succ']; ring
  rw [heq, tsum_mul_left, (hasSum_succ_mul_geom hρ0 hρ1).tsum_eq, inv_pow, div_eq_mul_inv]

/-- Exact closed-form evaluation of the periodic $\alpha$-shift series by splitting at $M = m_0 P$
where $\alpha (M + 1) \ge 1$. -/
theorem sum_alphaShift_periodic_eq {q : ℕ → Bool} {P m₀ : ℕ} (hP : 0 < P)
    (hper : ∀ n : ℕ, q (n + P) = q n) {α b : ℝ} (hα : 0 < α) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hM : 1 ≤ α * ((m₀ * P + 1 : ℕ) : ℝ)) :
    (∑' n : ℕ, if q (n + 1) then |1 - α * ((n + 1 : ℕ) : ℝ)| * b ^ (n + 1) else 0) =
      (∑ n ∈ Finset.range (m₀ * P),
        if q (n + 1) then |1 - α * ((n + 1 : ℕ) : ℝ)| * b ^ (n + 1) else 0) +
      ∑ r ∈ Finset.range P, if q (r + 1) then
        b ^ (m₀ * P + r + 1) * ((α * ((m₀ * P + r + 1 : ℕ) : ℝ) - 1) / (1 - b ^ P) +
          α * (P : ℝ) * b ^ P / (1 - b ^ P) ^ 2) else 0 := by
  let a : ℕ → ℝ := fun n ↦ if q (n + 1) then |1 - α * ((n + 1 : ℕ) : ℝ)| * b ^ (n + 1) else 0
  have ha_sum : Summable a := summable_alphaShift q α hb0 hb1
  let M : ℕ := m₀ * P
  rw [← ha_sum.sum_add_tsum_nat_add M]
  have hper_mul : ∀ t i : ℕ, q (i + t * P) = q i := fun t i ↦ by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.succ_mul, ← add_assoc, hper, ih]
  let g : ℕ → ℝ := fun k ↦ a (M + k)
  have hg_sum : Summable g := ha_sum.comp_injective (add_right_injective M)
  have htail_eq : ∀ r ∈ Finset.range P,
      Summable (fun m : ℕ ↦ g (m * P + r)) ∧
      (∑' m : ℕ, g (m * P + r)) = if q (r + 1) then
        b ^ (M + r + 1) * ((α * ((M + r + 1 : ℕ) : ℝ) - 1) / (1 - b ^ P) +
          α * (P : ℝ) * b ^ P / (1 - b ^ P) ^ 2) else 0 := by
    intro r _
    have hbP0 : 0 ≤ b ^ P := pow_nonneg hb0 P
    have hbP1 : b ^ P < 1 := pow_lt_one₀ hb0 hb1 hP.ne'
    have hq_eq : ∀ m : ℕ, q (M + (m * P + r) + 1) = q (r + 1) := fun m ↦ by
      rw [show M + (m * P + r) + 1 = (r + 1) + (m₀ + m) * P by dsimp [M]; ring]
      exact hper_mul (m₀ + m) (r + 1)
    have hge_one : ∀ m : ℕ, 1 ≤ α * ((M + (m * P + r) + 1 : ℕ) : ℝ) := fun m ↦ by
      refine hM.trans (mul_le_mul_of_nonneg_left ?_ hα.le)
      exact_mod_cast (show m₀ * P + 1 ≤ M + (m * P + r) + 1 by dsimp [M]; omega)
    by_cases hqr : q (r + 1)
    · have hterm_true : ∀ m : ℕ, g (m * P + r) =
          b ^ (M + r + 1) * ((α * ((M + r + 1 : ℕ) : ℝ) - 1) * (b ^ P) ^ m +
            (α * (P : ℝ)) * ((m : ℝ) * (b ^ P) ^ m)) := fun m ↦ by
        dsimp [g, a]
        rw [hq_eq m]
        simp only [hqr, ↓reduceIte]
        have hpos : α * ((M + (m * P + r) + 1 : ℕ) : ℝ) - 1 ≥ 0 := sub_nonneg.mpr (hge_one m)
        rw [show 1 - α * ((M + (m * P + r) + 1 : ℕ) : ℝ) =
            -(α * ((M + (m * P + r) + 1 : ℕ) : ℝ) - 1) by ring,
          abs_neg, abs_of_nonneg hpos]
        have hpow : b ^ (M + (m * P + r) + 1) = b ^ (M + r + 1) * (b ^ P) ^ m := by
          rw [show M + (m * P + r) + 1 = (M + r + 1) + P * m by ring, pow_add, pow_mul]
        rw [hpow]
        push_cast
        ring
      have hs_const : Summable (fun m : ℕ ↦ (α * ((M + r + 1 : ℕ) : ℝ) - 1) * (b ^ P) ^ m) :=
        (summable_geometric_of_lt_one hbP0 hbP1).mul_left _
      have hs_lin : Summable (fun m : ℕ ↦ (α * (P : ℝ)) * ((m : ℝ) * (b ^ P) ^ m)) := by
        have hlin : Summable (fun m : ℕ ↦ (m : ℝ) * (b ^ P) ^ m) := by
          rw [← summable_nat_add_iff 1]
          have hmul := (hasSum_succ_mul_geom hbP0 hbP1).summable.mul_left (b ^ P)
          refine hmul.congr fun m ↦ ?_
          push_cast
          rw [pow_succ']
          ring
        exact hlin.mul_left _
      have hs_tot : Summable (fun m : ℕ ↦ g (m * P + r)) :=
        ((hs_const.add hs_lin).mul_left _).congr fun m ↦ (hterm_true m).symm
      refine ⟨hs_tot, ?_⟩
      simp_rw [hterm_true]
      simp only [hqr, ↓reduceIte]
      rw [tsum_mul_left, hs_const.tsum_add hs_lin, tsum_mul_left, tsum_mul_left,
        tsum_geometric_of_lt_one hbP0 hbP1, tsum_nat_mul_geom hbP0 hbP1, div_eq_mul_inv]
      ring_nf
    · have hterm_false : ∀ m : ℕ, g (m * P + r) = 0 := fun m ↦ by
        dsimp [g, a]
        rw [hq_eq m]
        simp only [hqr, Bool.false_eq_true, ↓reduceIte]
      refine ⟨summable_zero.congr fun m ↦ (hterm_false m).symm, ?_⟩
      simp only [hterm_false, tsum_zero, hqr, Bool.false_eq_true, ↓reduceIte]
  have hlhs_t : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N * P), g k) atTop (𝓝 (∑' k : ℕ, g k)) :=
    hg_sum.hasSum.tendsto_sum_nat.comp
      (tendsto_atTop_atTop.mpr fun N₀ ↦ ⟨N₀, fun N hN ↦ by nlinarith⟩)
  have hrhs_t : Tendsto (fun N : ℕ ↦
        ∑ r ∈ Finset.range P, ∑ m ∈ Finset.range N, g (m * P + r)) atTop
      (𝓝 (∑ r ∈ Finset.range P, ∑' m : ℕ, g (m * P + r))) := by
    have ht_ind : ∀ s : Finset ℕ, (∀ r ∈ s, r ∈ Finset.range P) →
        Tendsto (fun N : ℕ ↦ ∑ r ∈ s, ∑ m ∈ Finset.range N, g (m * P + r)) atTop
          (𝓝 (∑ r ∈ s, ∑' m : ℕ, g (m * P + r))) := by
      intro s hs
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert r s hr ih =>
        simp_rw [Finset.sum_insert hr]
        exact (htail_eq r (hs r (Finset.mem_insert_self r s))).left.hasSum.tendsto_sum_nat.add
          (ih fun u hu ↦ hs u (Finset.mem_insert_of_mem hu))
    exact ht_ind (Finset.range P) fun _ h ↦ h
  have hsum_eq : (∑' k : ℕ, g k) = ∑ r ∈ Finset.range P, ∑' m : ℕ, g (m * P + r) := by
    refine tendsto_nhds_unique hlhs_t (hrhs_t.congr fun N ↦ ?_)
    exact (sum_range_mul_mod_add g N P).symm
  have htsum_tail : (∑' k : ℕ, a (k + M)) = ∑' k : ℕ, g k := by
    refine tsum_congr fun k ↦ ?_
    dsimp [g]
    rw [add_comm]
  rw [htsum_tail, hsum_eq]
  congr 1
  exact Finset.sum_congr rfl fun r hr ↦ (htail_eq r hr).right

/-! ### Section 3: Residue-Class Masks and Unified Covering Windows up to $2^{-1/2}$ -/

/-- Periodic Boolean mask of period $3$, active on $\{0, 1\} \pmod{3}$ (avoiding $2 \pmod{3}$). -/
@[expose]
def mod3NeTwoMask (n : ℕ) : Bool := decide (n % 3 ≠ 2)

/-- Definitional equation for `PaperLib.Dynamics.BernoulliConvolution.mod3NeTwoMask`. -/
lemma mod3NeTwoMask_def (n : ℕ) : mod3NeTwoMask n = decide (n % 3 ≠ 2) := by rfl

/-- Periodic Boolean mask of period $5$, active on $\{0, 2, 3\} \pmod{5}$. -/
@[expose]
def mod5ZeroTwoThreeMask (n : ℕ) : Bool := decide (n % 5 = 0 ∨ n % 5 = 2 ∨ n % 5 = 3)

/-- Definitional equation for
`PaperLib.Dynamics.BernoulliConvolution.mod5ZeroTwoThreeMask`. -/
lemma mod5ZeroTwoThreeMask_def (n : ℕ) :
    mod5ZeroTwoThreeMask n = decide (n % 5 = 0 ∨ n % 5 = 2 ∨ n % 5 = 3) := by rfl

/-- Period-$3$ invariance of `PaperLib.Dynamics.BernoulliConvolution.mod3NeTwoMask`. -/
@[simp]
lemma mod3NeTwoMask_periodic (n : ℕ) : mod3NeTwoMask (n + 3) = mod3NeTwoMask n := by
  simp [mod3NeTwoMask]

/-- Period-$5$ invariance of `PaperLib.Dynamics.BernoulliConvolution.mod5ZeroTwoThreeMask`. -/
@[simp]
lemma mod5ZeroTwoThreeMask_periodic (n : ℕ) :
    mod5ZeroTwoThreeMask (n + 5) = mod5ZeroTwoThreeMask n := by
  simp [mod5ZeroTwoThreeMask]

/-- Unbounded occurrence of active indices in `mod3NeTwoMask`. -/
lemma mod3NeTwoMask_infinite (N : ℕ) : ∃ j ≥ N, mod3NeTwoMask j = true := by
  refine ⟨3 * N, by omega, ?_⟩
  simp [mod3NeTwoMask]

/-- Unbounded occurrence of active indices in `mod5ZeroTwoThreeMask`. -/
lemma mod5ZeroTwoThreeMask_infinite (N : ℕ) : ∃ j ≥ N, mod5ZeroTwoThreeMask j = true := by
  refine ⟨5 * N, by omega, ?_⟩
  simp [mod5ZeroTwoThreeMask]

/-- Number of active residues per period in `mod3NeTwoMask`. -/
lemma card_filter_mod3NeTwoMask :
    ((Finset.range 3).filter (fun i ↦ mod3NeTwoMask i)).card = 2 := by decide

/-- Number of active residues per period in `mod5ZeroTwoThreeMask`. -/
lemma card_filter_mod5ZeroTwoThreeMask :
    ((Finset.range 5).filter (fun i ↦ mod5ZeroTwoThreeMask i)).card = 3 := by decide

/-- **Unthinned Transversality** on $[-16/25, 16/25]$ ($\alpha = 1/3$, $\delta_1 = 1/200$). -/
theorem transversality_unthinned {c : ℕ → ℝ} (hc : ∀ k, |c k| ≤ 1)
    {r : ℝ} (hrb : |r| ≤ 16 / 25) :
    (1 / 200 : ℝ) ≤ |transversalitySeries c r| +
      (1 / 3 : ℝ) * (16 / 25 : ℝ) * |transversalitySeriesDeriv1 c r| := by
  refine transversality_of_alphaShift_sum_le (q := fun _ : ℕ ↦ true) hc
    (fun _ h ↦ by simp at h) (by norm_num) (by norm_num) ?_ hrb
  rw [sum_alphaShift_periodic_eq (q := fun _ : ℕ ↦ true) (P := 1) (m₀ := 3) (by norm_num)
    (fun _ ↦ rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  simp only [↓reduceIte, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_one]
  norm_num

/-- **Modulo-$3$ Transversality** on $[-137/200, 137/200]$ ($\alpha = 1/3$, $\delta_1 = 1/20$),
valid for every shift $j$ with `mod3NeTwoMask j = true`. -/
theorem transversality_mod3NeTwo {j : ℕ} (hj : mod3NeTwoMask j = true) {c : ℕ → ℝ}
    (hc : ∀ k, |c k| ≤ 1) (hcq : ∀ k, mod3NeTwoMask (j + k) = false → c k = 0)
    {r : ℝ} (hrb : |r| ≤ 137 / 200) :
    (1 / 20 : ℝ) ≤ |transversalitySeries c r| +
      (1 / 3 : ℝ) * (137 / 200 : ℝ) * |transversalitySeriesDeriv1 c r| := by
  let q : ℕ → Bool := fun k ↦ mod3NeTwoMask (j + k)
  have hq_per : ∀ n : ℕ, q (n + 3) = q n := fun n ↦ by
    dsimp [q]
    rw [show j + (n + 3) = (j + n) + 3 by omega, mod3NeTwoMask_periodic]
  refine transversality_of_alphaShift_sum_le hc hcq (by norm_num) (by norm_num) ?_ hrb
  rw [sum_alphaShift_periodic_eq (q := q) (P := 3) (m₀ := 1) (by norm_num)
    hq_per (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have hmod : j % 3 = 0 ∨ j % 3 = 1 := by
    have hp : j % 3 ≠ 2 := by simpa [mod3NeTwoMask] using hj
    omega
  have hq_val : ∀ k : ℕ, q k = decide ((j % 3 + k) % 3 ≠ 2) := fun k ↦ by
    simp [q, mod3NeTwoMask, Nat.add_mod]
  rcases hmod with h0 | h1
  · simp only [hq_val, h0, zero_add, one_mul, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  · simp only [hq_val, h1, one_mul, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num

/-- **Modulo-$5$ Transversality** on $[-143/200, 143/200]$ ($\alpha = 1/5$, $\delta_1 = 1/20$),
valid for every shift $j$ with `mod5ZeroTwoThreeMask j = true`. -/
theorem transversality_mod5ZeroTwoThree {j : ℕ} (hj : mod5ZeroTwoThreeMask j = true) {c : ℕ → ℝ}
    (hc : ∀ k, |c k| ≤ 1) (hcq : ∀ k, mod5ZeroTwoThreeMask (j + k) = false → c k = 0)
    {r : ℝ} (hrb : |r| ≤ 143 / 200) :
    (1 / 20 : ℝ) ≤ |transversalitySeries c r| +
      (1 / 5 : ℝ) * (143 / 200 : ℝ) * |transversalitySeriesDeriv1 c r| := by
  let q : ℕ → Bool := fun k ↦ mod5ZeroTwoThreeMask (j + k)
  have hq_per : ∀ n : ℕ, q (n + 5) = q n := fun n ↦ by
    dsimp [q]
    rw [show j + (n + 5) = (j + n) + 5 by omega, mod5ZeroTwoThreeMask_periodic]
  refine transversality_of_alphaShift_sum_le hc hcq (by norm_num) (by norm_num) ?_ hrb
  rw [sum_alphaShift_periodic_eq (q := q) (P := 5) (m₀ := 1) (by norm_num)
    hq_per (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have hmod : j % 5 = 0 ∨ j % 5 = 2 ∨ j % 5 = 3 := by
    simpa [mod5ZeroTwoThreeMask] using hj
  have hq_val : ∀ k : ℕ, q k = decide ((j % 5 + k) % 5 = 0 ∨ (j % 5 + k) % 5 = 2 ∨
      (j % 5 + k) % 5 = 3) := fun k ↦ by
    simp [q, mod5ZeroTwoThreeMask, Nat.add_mod]
  rcases hmod with h0 | h2 | h3
  · simp only [hq_val, h0, zero_add, one_mul, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  · simp only [hq_val, h2, one_mul, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num
  · simp only [hq_val, h3, one_mul, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num

private lemma two_rpow_neg_div_le {K P : ℕ} {θ : ℝ} (hP : P ≠ 0) (hθ : 0 ≤ θ)
    (hpow : 1 ≤ (2 : ℝ) ^ K * θ ^ P) :
    (2 : ℝ) ^ (-(K : ℝ) / (P : ℝ)) ≤ θ := by
  by_contra hlt
  have hlt' : θ ^ P < ((2 : ℝ) ^ (-(K : ℝ) / (P : ℝ))) ^ P :=
    pow_lt_pow_left₀ (not_le.mp hlt) hθ hP
  have hPr : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP
  rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul zero_le_two,
    div_mul_cancel₀ _ hPr, Real.rpow_neg zero_le_two, Real.rpow_natCast] at hlt'
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  have hmul : (2 : ℝ) ^ K * θ ^ P < (2 : ℝ) ^ K * ((2 : ℝ) ^ K)⁻¹ :=
    mul_lt_mul_of_pos_left hlt' h2pow_pos
  rw [mul_inv_cancel₀ h2pow_pos.ne'] at hmul
  linarith

private lemma inv_sqrt_two_lt : (Real.sqrt 2)⁻¹ < 143 / 200 := by
  have hinv_sq : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt zero_le_two]
    norm_num
  by_contra h
  have hle : (143 / 200 : ℝ) ≤ (Real.sqrt 2)⁻¹ := not_lt.mp h
  have hsq_le : (143 / 200 : ℝ) ^ 2 ≤ ((Real.sqrt 2)⁻¹) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hle 2
  rw [hinv_sq] at hsq_le
  norm_num at hsq_le

/-- Unified periodic-mask transversality covering of every compact subinterval
$[a, b] \subset (1/2, 143/200)$. -/
theorem exists_periodicMask_transversality_cover_Icc {a b : ℝ} (ha : 1 / 2 < a)
    (_hab : a ≤ b) (hb : b < 143 / 200) :
    ∃ (m : ℕ) (subA subB : Fin m → ℝ) (p : Fin m → ℕ → Bool) (P K : Fin m → ℕ)
      (θ a' b' δ₁ κ : Fin m → ℝ),
      0 < m ∧
      Set.Icc a b ⊆ ⋃ i : Fin m, Set.Icc (subA i) (subB i) ∧
      ∀ i : Fin m,
        0 < P i ∧
        K i = ((Finset.range (P i)).filter (fun k ↦ p i k)).card ∧
        (∀ n : ℕ, p i (n + P i) = p i n) ∧
        (∀ N : ℕ, ∃ j ≥ N, p i j = true) ∧
        (2 : ℝ) ^ (-(K i : ℝ) / (P i : ℝ)) ≤ θ i ∧
        θ i < a' i ∧ a' i < subA i ∧ subA i ≤ subB i ∧ subB i < b' i ∧ b' i < 1 ∧
        0 < δ₁ i ∧ 0 < κ i ∧
        (∀ (j : ℕ), p i j = true → ∀ (c : ℕ → ℝ), (∀ k, |c k| ≤ 1) →
          (∀ k, p i (j + k) = false → c k = 0) →
          ∀ r ∈ Set.Icc (a' i) (b' i),
            δ₁ i ≤ |transversalitySeries c r| + κ i * |transversalitySeriesDeriv1 c r|) := by
  let a₀ : ℝ := min a (638 / 1000)
  let a'₀ : ℝ := (1 / 2 + a₀) / 2
  let b₂ : ℝ := max (680 / 1000) b
  have ha₀_gt : (1 / 2 : ℝ) < a₀ := lt_min ha (by norm_num)
  have ha₀_le : a₀ ≤ 638 / 1000 := min_le_right _ _
  have hb₂_ge : (680 / 1000 : ℝ) ≤ b₂ := le_max_left _ _
  have hb₂_lt : b₂ < 143 / 200 := max_lt (by norm_num) hb
  refine ⟨3,
    ![a₀, 638 / 1000, 680 / 1000],
    ![638 / 1000, 680 / 1000, b₂],
    ![fun _ ↦ true, mod3NeTwoMask, mod5ZeroTwoThreeMask],
    ![1, 3, 5],
    ![1, 2, 3],
    ![1 / 2, 63 / 100, 66 / 100],
    ![a'₀, 635 / 1000, 670 / 1000],
    ![16 / 25, 137 / 200, 143 / 200],
    ![1 / 200, 1 / 20, 1 / 20],
    ![(1 / 3 : ℝ) * (16 / 25), (1 / 3 : ℝ) * (137 / 200), (1 / 5 : ℝ) * (143 / 200)],
    by norm_num, ?_, ?_⟩
  · intro r ⟨hra, hrb⟩
    refine Set.mem_iUnion.mpr ?_
    by_cases hr1 : r ≤ 638 / 1000
    · exact ⟨0, ⟨(min_le_left a (638 / 1000)).trans hra, hr1⟩⟩
    · have hr1' : 638 / 1000 ≤ r := (not_le.mp hr1).le
      by_cases hr2 : r ≤ 680 / 1000
      · exact ⟨1, ⟨hr1', hr2⟩⟩
      · exact ⟨2, ⟨(not_le.mp hr2).le, hrb.trans (le_max_right _ _)⟩⟩
  · intro i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by
      rcases i with ⟨val, hval⟩
      simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two]
      omega
    rcases hi with rfl | rfl | rfl
    · refine ⟨one_pos, by decide, fun _ ↦ rfl, fun N ↦ ⟨N, le_rfl, rfl⟩,
        two_rpow_neg_div_le (K := 1) (P := 1) one_ne_zero (by norm_num) (by norm_num),
        by dsimp [a'₀]; linarith, by dsimp [a'₀]; linarith, ha₀_le, by norm_num, by norm_num,
        by norm_num, by norm_num, fun _ _ c hc _ r ⟨hra, hrb⟩ ↦
          transversality_unthinned hc (abs_le.mpr ⟨by dsimp [a'₀] at hra; linarith, hrb⟩)⟩
    · refine ⟨by norm_num, card_filter_mod3NeTwoMask.symm, mod3NeTwoMask_periodic,
        mod3NeTwoMask_infinite,
        two_rpow_neg_div_le (K := 2) (P := 3) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
        fun j hj c hc hcq r ⟨hra, hrb⟩ ↦ by
          dsimp at hra
          exact transversality_mod3NeTwo hj hc hcq (abs_le.mpr ⟨by linarith, hrb⟩)⟩
    · refine ⟨by norm_num, card_filter_mod5ZeroTwoThreeMask.symm, mod5ZeroTwoThreeMask_periodic,
        mod5ZeroTwoThreeMask_infinite,
        two_rpow_neg_div_le (K := 3) (P := 5) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num, hb₂_ge, hb₂_lt, by norm_num, by norm_num, by norm_num,
        fun j hj c hc hcq r ⟨hra, hrb⟩ ↦ by
          dsimp at hra
          exact transversality_mod5ZeroTwoThree hj hc hcq (abs_le.mpr ⟨by linarith, hrb⟩)⟩

/-- Unified periodic-mask transversality covering of every compact subinterval
$[a, b] \subseteq (1/2, 2^{-1/2}]$. -/
theorem exists_periodicMask_transversality_cover_Icc_inv_sqrt_two {a b : ℝ}
    (ha : 1 / 2 < a) (hab : a ≤ b) (hb : b ≤ (Real.sqrt 2)⁻¹) :
    ∃ (m : ℕ) (subA subB : Fin m → ℝ) (p : Fin m → ℕ → Bool) (P K : Fin m → ℕ)
      (θ a' b' δ₁ κ : Fin m → ℝ),
      0 < m ∧
      Set.Icc a b ⊆ ⋃ i : Fin m, Set.Icc (subA i) (subB i) ∧
      ∀ i : Fin m,
        0 < P i ∧
        K i = ((Finset.range (P i)).filter (fun k ↦ p i k)).card ∧
        (∀ n : ℕ, p i (n + P i) = p i n) ∧
        (∀ N : ℕ, ∃ j ≥ N, p i j = true) ∧
        (2 : ℝ) ^ (-(K i : ℝ) / (P i : ℝ)) ≤ θ i ∧
        θ i < a' i ∧ a' i < subA i ∧ subA i ≤ subB i ∧ subB i < b' i ∧ b' i < 1 ∧
        0 < δ₁ i ∧ 0 < κ i ∧
        (∀ (j : ℕ), p i j = true → ∀ (c : ℕ → ℝ), (∀ k, |c k| ≤ 1) →
          (∀ k, p i (j + k) = false → c k = 0) →
          ∀ r ∈ Set.Icc (a' i) (b' i),
            δ₁ i ≤ |transversalitySeries c r| + κ i * |transversalitySeriesDeriv1 c r|) :=
  exists_periodicMask_transversality_cover_Icc ha hab (hb.trans_lt inv_sqrt_two_lt)

/-- Pointwise periodic-mask transversality neighborhood around any $r_0 \in (1/2, 2^{-1/2}]$. -/
theorem exists_periodicMask_transversality_of_mem_Ioc_inv_sqrt_two {r₀ : ℝ}
    (hr₀ : r₀ ∈ Set.Ioc (1 / 2 : ℝ) (Real.sqrt 2)⁻¹) :
    ∃ (p : ℕ → Bool) (P K : ℕ) (θ a' b' δ₁ κ : ℝ),
      0 < P ∧
      K = ((Finset.range P).filter (fun k ↦ p k)).card ∧
      (∀ n : ℕ, p (n + P) = p n) ∧
      (∀ N : ℕ, ∃ j ≥ N, p j = true) ∧
      (2 : ℝ) ^ (-(K : ℝ) / (P : ℝ)) ≤ θ ∧
      θ < a' ∧ r₀ ∈ Set.Ioo a' b' ∧ b' < 1 ∧
      0 < δ₁ ∧ 0 < κ ∧
      (∀ (j : ℕ), p j = true → ∀ (c : ℕ → ℝ), (∀ k, |c k| ≤ 1) →
        (∀ k, p (j + k) = false → c k = 0) →
        ∀ r ∈ Set.Icc a' b',
          δ₁ ≤ |transversalitySeries c r| + κ * |transversalitySeriesDeriv1 c r|) := by
  obtain ⟨m, subA, subB, p, P, K, θ, a', b', δ₁, κ, _, hcov, hwin⟩ :=
    exists_periodicMask_transversality_cover_Icc_inv_sqrt_two hr₀.left le_rfl hr₀.right
  have hr₀_mem : r₀ ∈ ⋃ i : Fin m, Set.Icc (subA i) (subB i) := hcov ⟨le_rfl, le_rfl⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hr₀_mem
  obtain ⟨hP, hK, hper, hinf, hθ, hθa, ha'sub, _, hsubb', hb'1, hδ, hκ, htrans⟩ := hwin i
  exact ⟨p i, P i, K i, θ i, a' i, b' i, δ₁ i, κ i,
    hP, hK, hper, hinf, hθ, hθa, ⟨ha'sub.trans_le hi.left, hi.right.trans_lt hsubb'⟩,
    hb'1, hδ, hκ, htrans⟩

/-! ### Non-Vacuity Checks -/

example : |transversalitySeries (fun k : ℕ ↦ (-1 : ℝ) ^ k) (-1 / 2)| ≤ (1 - (1 / 2 : ℝ))⁻¹ :=
  abs_transversalitySeries_le (fun k ↦ by rw [abs_pow, abs_neg, abs_one, one_pow])
    (by norm_num) (by norm_num)

example : (1 / 20 : ℝ) ≤
    |transversalitySeries (fun k ↦ if mod3NeTwoMask (1 + k) then (-1 : ℝ) else 0) (-1 / 2)| +
    (1 / 3 : ℝ) * (137 / 200 : ℝ) *
      |transversalitySeriesDeriv1
        (fun k ↦ if mod3NeTwoMask (1 + k) then (-1 : ℝ) else 0) (-1 / 2)| :=
  transversality_mod3NeTwo (j := 1) (by decide)
    (fun k ↦ by split_ifs <;> norm_num)
    (fun k hk ↦ by simp [hk])
    (by norm_num)

example : ∃ (m : ℕ) (subA subB : Fin m → ℝ) (p : Fin m → ℕ → Bool) (P K : Fin m → ℕ)
    (θ a' b' δ₁ κ : Fin m → ℝ),
    0 < m ∧
    Set.Icc (3 / 5 : ℝ) (Real.sqrt 2)⁻¹ ⊆ ⋃ i : Fin m, Set.Icc (subA i) (subB i) ∧
    ∀ i : Fin m,
      0 < P i ∧
      K i = ((Finset.range (P i)).filter (fun k ↦ p i k)).card ∧
      (∀ n : ℕ, p i (n + P i) = p i n) ∧
      (∀ N : ℕ, ∃ j ≥ N, p i j = true) ∧
      (2 : ℝ) ^ (-(K i : ℝ) / (P i : ℝ)) ≤ θ i ∧
      θ i < a' i ∧ a' i < subA i ∧ subA i ≤ subB i ∧ subB i < b' i ∧ b' i < 1 ∧
      0 < δ₁ i ∧ 0 < κ i ∧
      (∀ (j : ℕ), p i j = true → ∀ (c : ℕ → ℝ), (∀ k, |c k| ≤ 1) →
        (∀ k, p i (j + k) = false → c k = 0) →
        ∀ r ∈ Set.Icc (a' i) (b' i),
          δ₁ i ≤ |transversalitySeries c r| + κ i * |transversalitySeriesDeriv1 c r|) :=
  exists_periodicMask_transversality_cover_Icc_inv_sqrt_two (by norm_num)
    ((le_inv_comm₀ (by norm_num) (Real.sqrt_pos.mpr zero_lt_two)).mpr
      ((Real.sqrt_le_left (by norm_num)).mpr (by norm_num)))
    le_rfl

end PaperLib.Dynamics.BernoulliConvolution
