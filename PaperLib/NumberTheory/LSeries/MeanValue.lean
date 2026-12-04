module

public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.PSeriesComplex
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Mean-Value Theorem for Absolutely Convergent Dirichlet Series

This module develops the classical $L^2$ mean-value theory for an absolutely convergent Dirichlet
series $L(a, \sigma_0 + i t)$ along vertical lines $\mathrm{Re}(s) = \sigma_0$:

1. **Mean-square value functional (`LSeries.meanSquareValue`)**:
   $\mathcal{M}(a, \sigma_0) := \sum_{n=0}^{\infty} \|t_a(\sigma_0, n)\|^2 =
   \sum_{n=1}^{\infty} \|a(n)\|^2 n^{-2\sigma_0}$, together with its defining equations,
   nonnegativity, summability from `LSeriesSummable`, strict positivity characterization
   ($\exists n \ge 1, a(n) \ne 0$), vanishing at $a = 0$, and exact evaluation
   $\mathcal{M}(1, 2) = \mathrm{Re}(\zeta(4)) = \pi^4 / 90 > 0$.
2. **Vertical uniform convergence and continuity**:
   under `LSeriesSummable a (σ₀ : ℂ)`, the partial sums
   $\sum_{n < N} t_a(\sigma_0 + i t, n)$ converge uniformly on $\mathbb{R}$ to
   $t \mapsto L(a, \sigma_0 + i t)$, which is continuous on $\mathbb{R}$.
3. **Classical Mean-Value Theorem (`LSeries.tendsto_avg_integral_norm_LSeries_sq`)**:
   under `LSeriesSummable a (σ₀ : ℂ)`,
   $$\frac{1}{T} \int_0^T \|L(a, \sigma_0 + i t)\|^2\,dt \longrightarrow
     \mathcal{M}(a, \sigma_0) \qquad (T \to \infty).$$
4. **Scaled averages, geometric means, and Fubini box-integral formula**:
   scaled asymptotic limits along $(0, (x / \mathcal{M}(a, \sigma_0))\,\tau]$, geometric-mean
   asymptotics for finite families indexed by `Fin M` ($1 \le M$), and the Fubini product
   identity equating $\prod_{m} \int_0^B g_m(t)\,dt$ with the set integral over the box
   $[0, B]^M$ (`Set.pi Set.univ (fun _ ↦ Set.Ioc 0 B)`).

## Main declarations

- `LSeries.meanSquareValue`, `LSeries.meanSquareValue_def`, `LSeries.meanSquareValue_apply`,
  `LSeries.meanSquareValue_nonneg`, `LSeries.meanSquareValue_congr`,
  `LSeries.summable_norm_term_sq_of_LSeriesSummable`, `LSeries.meanSquareValue_pos_iff`,
  `LSeries.meanSquareValue_zero`, `LSeries.meanSquareValue_one_two_eq_re_riemannZeta_four`,
  `LSeries.meanSquareValue_one_two`, `LSeries.meanSquareValue_one_two_pos`
- `LSeries.tendstoUniformly_partialSum_LSeries_vertical`,
  `LSeries.continuous_LSeries_vertical_of_LSeriesSummable`
- `LSeries.tendsto_avg_integral_norm_LSeries_sq`
- `LSeries.tendsto_avg_integral_norm_LSeries_sq_scaled`,
  `LSeries.tendsto_geomMean_avg_integral_norm_LSeries_sq`,
  `LSeries.prod_integral_eq_setIntegral_pi`
-/

@[expose] public section

open Complex Filter Finset MeasureTheory
open scoped Topology

namespace LSeries

/-! ### 1. Mean-Square Value Functional -/

/-- The mean-square value $\sum_{n=0}^{\infty} \|t_a(\sigma_0, n)\|^2$ of a Dirichlet series
$L(a, s)$ along the vertical line $\mathrm{Re}(s) = \sigma_0$. -/
noncomputable def meanSquareValue (a : ℕ → ℂ) (σ₀ : ℝ) : ℝ :=
  ∑' n : ℕ, ‖LSeries.term a (σ₀ : ℂ) n‖ ^ 2

/-- Definitional unfolding of `LSeries.meanSquareValue`. -/
theorem meanSquareValue_def (a : ℕ → ℂ) (σ₀ : ℝ) :
    meanSquareValue a σ₀ = ∑' n : ℕ, ‖LSeries.term a (σ₀ : ℂ) n‖ ^ 2 :=
  rfl

/-- Pointwise evaluation formula for `LSeries.meanSquareValue`. -/
@[simp, grind =]
theorem meanSquareValue_apply (a : ℕ → ℂ) (σ₀ : ℝ) :
    meanSquareValue a σ₀ = ∑' n : ℕ, ‖LSeries.term a (σ₀ : ℂ) n‖ ^ 2 :=
  rfl

/-- `LSeries.meanSquareValue` is always nonnegative. -/
theorem meanSquareValue_nonneg (a : ℕ → ℂ) (σ₀ : ℝ) : 0 ≤ meanSquareValue a σ₀ :=
  tsum_nonneg fun _ ↦ sq_nonneg _

/-- `LSeries.meanSquareValue` depends only on the coefficients $a(n)$ for $n \ne 0$. -/
theorem meanSquareValue_congr {a b : ℕ → ℂ} (h : ∀ {n}, n ≠ 0 → a n = b n) (σ₀ : ℝ) :
    meanSquareValue a σ₀ = meanSquareValue b σ₀ := by
  rw [meanSquareValue_def, meanSquareValue_def]
  exact tsum_congr fun n ↦ by rw [LSeries.term_congr h (σ₀ : ℂ) n]

/-- Absolute convergence of $L(a, \sigma_0)$ implies summability of the squared term norms
$\|t_a(\sigma_0, n)\|^2$. -/
theorem summable_norm_term_sq_of_LSeriesSummable {a : ℕ → ℂ} {σ₀ : ℝ}
    (ha : LSeriesSummable a (σ₀ : ℂ)) :
    Summable fun n : ℕ ↦ ‖LSeries.term a (σ₀ : ℂ) n‖ ^ 2 := by
  have hnorm : Summable fun n : ℕ ↦ ‖LSeries.term a (σ₀ : ℂ) n‖ := ha.norm
  have hev : ∀ᶠ n : ℕ in atTop, ‖LSeries.term a (σ₀ : ℂ) n‖ ≤ 1 :=
    hnorm.tendsto_atTop_zero.eventually (eventually_le_nhds zero_lt_one)
  refine Summable.of_norm_bounded_eventually_nat hnorm ?_
  filter_upwards [hev] with n hn
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_of_le_one_left (norm_nonneg _) hn

/-- When $L(a, \sigma_0)$ converges absolutely, `LSeries.meanSquareValue a σ₀` is strictly
positive if and only if at least one coefficient $a(n)$ ($n \ge 1$) is nonzero. -/
theorem meanSquareValue_pos_iff {a : ℕ → ℂ} {σ₀ : ℝ} (ha : LSeriesSummable a (σ₀ : ℂ)) :
    0 < meanSquareValue a σ₀ ↔ ∃ n ≥ 1, a n ≠ 0 := by
  have hsq : Summable fun n : ℕ ↦ ‖LSeries.term a (σ₀ : ℂ) n‖ ^ 2 :=
    summable_norm_term_sq_of_LSeriesSummable ha
  rw [meanSquareValue_def]
  constructor
  · intro hpos
    by_contra! hzero
    have hterm : ∀ n : ℕ, ‖LSeries.term a (σ₀ : ℂ) n‖ ^ 2 = 0 := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · simp [LSeries.term_of_ne_zero hn0, hzero n (Nat.one_le_iff_ne_zero.mpr hn0)]
    simp [hterm] at hpos
  · rintro ⟨n, hn1, han⟩
    have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn1
    refine hsq.tsum_pos (fun _ ↦ sq_nonneg _) n (sq_pos_of_pos ?_)
    rw [LSeries.norm_term_eq, ite_eq_right hn0, Complex.ofReal_re]
    exact div_pos (norm_pos_iff.mpr han) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) σ₀)

/-- The mean-square value of the zero coefficient sequence vanishes identically. -/
theorem meanSquareValue_zero (σ₀ : ℝ) : meanSquareValue 0 σ₀ = 0 := by
  simp [LSeries.term_def]

/-- For the constant-one sequence at $\sigma_0 = 2$, `meanSquareValue (fun _ ↦ 1) 2` equals
$(\zeta(4)).\mathrm{re}$. -/
theorem meanSquareValue_one_two_eq_re_riemannZeta_four :
    meanSquareValue (fun _ ↦ 1) 2 = (riemannZeta 4).re := by
  have hre : (1 : ℝ) < (4 : ℂ).re := by norm_num
  rw [meanSquareValue_def, zeta_eq_tsum_one_div_nat_cpow hre]
  have hsum : Summable fun n : ℕ ↦ (1 : ℂ) / (n : ℂ) ^ (4 : ℂ) := by
    simpa only [one_div] using Complex.summable_one_div_nat_cpow.mpr hre
  rw [Complex.re_tsum hsum]
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Complex.zero_cpow (by norm_num : (4 : ℂ) ≠ 0)]
  · have hleft : ‖LSeries.term (fun _ ↦ 1) ((2 : ℝ) : ℂ) n‖ ^ 2 = 1 / (n : ℝ) ^ 4 := by
      rw [LSeries.norm_term_eq, ite_eq_right hn, norm_one, Complex.ofReal_re,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow, one_pow,
        ← pow_mul, show 2 * 2 = 4 by norm_num]
    have hright : ((1 : ℂ) / (n : ℂ) ^ (4 : ℂ)).re = 1 / (n : ℝ) ^ 4 := by
      rw [show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast,
        show (1 : ℂ) / (n : ℂ) ^ 4 = ((1 / (n : ℝ) ^ 4 : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_re]
    exact hleft.trans hright.symm

/-- Exact closed-form evaluation `meanSquareValue (fun _ ↦ 1) 2 = Real.pi ^ 4 / 90`. -/
theorem meanSquareValue_one_two :
    meanSquareValue (fun _ ↦ 1) 2 = Real.pi ^ 4 / 90 := by
  rw [meanSquareValue_one_two_eq_re_riemannZeta_four, riemannZeta_four]
  norm_cast

/-- Strict positivity `0 < meanSquareValue (fun _ ↦ 1) 2`. -/
theorem meanSquareValue_one_two_pos : 0 < meanSquareValue (fun _ ↦ 1) 2 := by
  rw [meanSquareValue_one_two]
  positivity

/-! ### 2. Vertical Uniform Convergence and Continuity -/

private lemma norm_term_vertical (a : ℕ → ℂ) (σ₀ t : ℝ) (n : ℕ) :
    ‖LSeries.term a ((σ₀ : ℂ) + (t : ℂ) * I) n‖ = ‖LSeries.term a (σ₀ : ℂ) n‖ := by
  simp [LSeries.norm_term_eq]

private lemma continuous_term_vertical (a : ℕ → ℂ) (σ₀ : ℝ) (n : ℕ) :
    Continuous fun t : ℝ ↦ LSeries.term a ((σ₀ : ℂ) + (t : ℂ) * I) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using continuous_const
  · have hpos : (0 : ℝ) < (n : ℂ).re := by simpa using Nat.pos_of_ne_zero hn
    have hcont : Continuous fun t : ℝ ↦ (n : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I) :=
      Continuous.cpow continuous_const (by fun_prop) fun _ ↦ Or.inl hpos
    have hne_cpow : ∀ t : ℝ, (n : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I) ≠ 0 := fun t ↦
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hn))
    have hdiv : Continuous fun t : ℝ ↦ a n / (n : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I) :=
      continuous_const.div hcont hne_cpow
    simpa only [LSeries.term_of_ne_zero hn] using hdiv

/-- When $L(a, \sigma_0)$ converges absolutely, the Dirichlet partial sums
$t \mapsto \sum_{n < N} t_a(\sigma_0 + i t, n)$ converge uniformly on $\mathbb{R}$ to
$t \mapsto L(a, \sigma_0 + i t)$. -/
theorem tendstoUniformly_partialSum_LSeries_vertical {a : ℕ → ℂ} {σ₀ : ℝ}
    (ha : LSeriesSummable a (σ₀ : ℂ)) :
    TendstoUniformly
      (fun (N : ℕ) (t : ℝ) ↦
        ∑ n ∈ Finset.range N, LSeries.term a ((σ₀ : ℂ) + (t : ℂ) * I) n)
      (fun t : ℝ ↦ LSeries a ((σ₀ : ℂ) + (t : ℂ) * I)) atTop := by
  simpa only [LSeries] using
    tendstoUniformly_tsum_nat ha.norm fun n t ↦ (norm_term_vertical a σ₀ t n).le

/-- When $L(a, \sigma_0)$ converges absolutely, $t \mapsto L(a, \sigma_0 + i t)$ is continuous
on $\mathbb{R}$. -/
theorem continuous_LSeries_vertical_of_LSeriesSummable {a : ℕ → ℂ} {σ₀ : ℝ}
    (ha : LSeriesSummable a (σ₀ : ℂ)) :
    Continuous fun t : ℝ ↦ LSeries a ((σ₀ : ℂ) + (t : ℂ) * I) := by
  refine (tendstoUniformly_partialSum_LSeries_vertical ha).continuous
    (Frequently.of_forall fun N ↦ ?_)
  exact continuous_finsetSum _ fun n _ ↦ continuous_term_vertical a σ₀ n

/-! ### 3. Classical Mean-Value Theorem -/

private lemma term_vertical_eq_mul_cexp (a : ℕ → ℂ) (σ₀ t : ℝ) (n : ℕ) :
    LSeries.term a ((σ₀ : ℂ) + (t : ℂ) * I) n =
      LSeries.term a (σ₀ : ℂ) n * Complex.exp (-((Real.log n : ℂ) * I) * (t : ℂ)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn,
      Complex.cpow_add _ _ hne, div_mul_eq_div_div, div_eq_mul_inv (a n / (n : ℂ) ^ (σ₀ : ℂ))]
    congr 1
    rw [← Complex.cpow_neg, Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log hpos.le]
    congr 1
    ring

private lemma term_vertical_mul_conj (a : ℕ → ℂ) (σ₀ t : ℝ) (m n : ℕ) :
    LSeries.term a ((σ₀ : ℂ) + (t : ℂ) * I) m *
        starRingEnd ℂ (LSeries.term a ((σ₀ : ℂ) + (t : ℂ) * I) n) =
      (LSeries.term a (σ₀ : ℂ) m * starRingEnd ℂ (LSeries.term a (σ₀ : ℂ) n)) *
        Complex.exp ((((Real.log n - Real.log m : ℝ) : ℂ) * I) * (t : ℂ)) := by
  rw [term_vertical_eq_mul_cexp a σ₀ t m, term_vertical_eq_mul_cexp a σ₀ t n, map_mul,
    ← Complex.exp_conj]
  have hconj :
      starRingEnd ℂ (-((Real.log n : ℂ) * I) * (t : ℂ)) = ((Real.log n : ℂ) * I) * (t : ℂ) := by
    simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hconj]
  calc
    (LSeries.term a (σ₀ : ℂ) m * Complex.exp (-((Real.log m : ℂ) * I) * (t : ℂ))) *
        (starRingEnd ℂ (LSeries.term a (σ₀ : ℂ) n) *
          Complex.exp (((Real.log n : ℂ) * I) * (t : ℂ)))
        = (LSeries.term a (σ₀ : ℂ) m * starRingEnd ℂ (LSeries.term a (σ₀ : ℂ) n)) *
            (Complex.exp (-((Real.log m : ℂ) * I) * (t : ℂ)) *
              Complex.exp (((Real.log n : ℂ) * I) * (t : ℂ))) := by ring
    _ = (LSeries.term a (σ₀ : ℂ) m * starRingEnd ℂ (LSeries.term a (σ₀ : ℂ) n)) *
          Complex.exp ((((Real.log n - Real.log m : ℝ) : ℂ) * I) * (t : ℂ)) := by
        rw [← Complex.exp_add]
        congr 2
        push_cast
        ring

private lemma tendsto_avg_integral_cexp_ofReal_mul_I {r : ℝ} (hr : r ≠ 0) :
    Tendsto
      (fun T : ℝ ↦ (∫ t in (0 : ℝ)..T, Complex.exp (((r : ℂ) * I) * (t : ℂ))) / (T : ℂ))
      atTop (𝓝 0) := by
  have hω : (r : ℂ) * I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr) I_ne_zero
  have hzero : Tendsto (fun T : ℝ ↦ (2 / ‖(r : ℂ) * I‖) * T⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := 2 / ‖(r : ℂ) * I‖)).mul
      tendsto_inv_atTop_zero
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [integral_exp_mul_complex hω, Complex.ofReal_zero, mul_zero, Complex.exp_zero, norm_div,
    norm_div, Complex.norm_real, Real.norm_of_nonneg hT.le, div_eq_mul_inv (‖_‖ / _),
    mul_comm (‖_‖ / ‖_‖), mul_comm (2 / ‖(r : ℂ) * I‖)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hT.le)
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  calc
    ‖Complex.exp (((r : ℂ) * I) * (T : ℂ)) - 1‖
        ≤ ‖Complex.exp (((r : ℂ) * I) * (T : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by
        rw [show ((r : ℂ) * I) * (T : ℂ) = ((r * T : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, norm_one]
        norm_num

private lemma tendsto_avg_integral_term_mul_conj (a : ℕ → ℂ) (σ₀ : ℝ) (m n : ℕ) :
    Tendsto
      (fun T : ℝ ↦
        (∫ t in (0 : ℝ)..T,
          LSeries.term a ((σ₀ : ℂ) + (t : ℂ) * I) m *
            starRingEnd ℂ (LSeries.term a ((σ₀ : ℂ) + (t : ℂ) * I) n)) / (T : ℂ))
      atTop
      (𝓝 (if m = n then ((‖LSeries.term a (σ₀ : ℂ) n‖ ^ 2 : ℝ) : ℂ) else 0)) := by
  have hrewrite :
      (fun T : ℝ ↦
        (∫ t in (0 : ℝ)..T,
          LSeries.term a ((σ₀ : ℂ) + (t : ℂ) * I) m *
            starRingEnd ℂ (LSeries.term a ((σ₀ : ℂ) + (t : ℂ) * I) n)) / (T : ℂ)) =
        fun T : ℝ ↦
          (LSeries.term a (σ₀ : ℂ) m * starRingEnd ℂ (LSeries.term a (σ₀ : ℂ) n)) *
            ((∫ t in (0 : ℝ)..T,
              Complex.exp ((((Real.log n - Real.log m : ℝ) : ℂ) * I) * (t : ℂ))) / (T : ℂ)) := by
    ext T
    simp_rw [term_vertical_mul_conj, intervalIntegral.integral_const_mul, mul_div_assoc]
  rw [hrewrite]
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte, sub_self, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
    rw [div_self hTc, mul_one]
  · rw [ite_eq_right hmn]
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hlog : Real.log n - Real.log m ≠ 0 := by
      intro h
      apply hmn
      exact Nat.cast_injective (Real.log_injOn_pos hnpos hmpos (sub_eq_zero.mp h)).symm
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_avg_integral_cexp_ofReal_mul_I hlog)

private lemma tendsto_avg_integral_norm_partialSum_sq (a : ℕ → ℂ) (σ₀ : ℝ) (N : ℕ) :
    Tendsto
      (fun T : ℝ ↦
        (∫ t in (0 : ℝ)..T,
          ‖∑ n ∈ Finset.range N, LSeries.term a ((σ₀ : ℂ) + (t : ℂ) * I) n‖ ^ 2) / T)
      atTop (𝓝 (∑ n ∈ Finset.range N, ‖LSeries.term a (σ₀ : ℂ) n‖ ^ 2)) := by
  have hcomplex :
      Tendsto
        (fun T : ℝ ↦
          ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
            (∫ t in (0 : ℝ)..T,
              LSeries.term a ((σ₀ : ℂ) + (t : ℂ) * I) m *
                starRingEnd ℂ (LSeries.term a ((σ₀ : ℂ) + (t : ℂ) * I) n)) / (T : ℂ))
        atTop
        (𝓝 (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          if m = n then ((‖LSeries.term a (σ₀ : ℂ) n‖ ^ 2 : ℝ) : ℂ) else 0)) := by
    refine tendsto_finsetSum _ fun m _ ↦ tendsto_finsetSum _ fun n _ ↦
      tendsto_avg_integral_term_mul_conj a σ₀ m n
  have hlim :
      (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
        if m = n then ((‖LSeries.term a (σ₀ : ℂ) n‖ ^ 2 : ℝ) : ℂ) else 0).re =
        ∑ n ∈ Finset.range N, ‖LSeries.term a (σ₀ : ℂ) n‖ ^ 2 := by
    simp only [Complex.re_sum, apply_ite Complex.re, Complex.ofReal_re, Complex.zero_re]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    simp only [Finset.sum_ite_eq, hm, ↓reduceIte]
  have hfun :
      (fun T : ℝ ↦
        (∫ t in (0 : ℝ)..T,
          ‖∑ n ∈ Finset.range N, LSeries.term a ((σ₀ : ℂ) + (t : ℂ) * I) n‖ ^ 2) / T) =
        fun T : ℝ ↦
          (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
            (∫ t in (0 : ℝ)..T,
              LSeries.term a ((σ₀ : ℂ) + (t : ℂ) * I) m *
                starRingEnd ℂ (LSeries.term a ((σ₀ : ℂ) + (t : ℂ) * I) n)) / (T : ℂ)).re := by
    ext T
    have hcont : ∀ m n : ℕ, Continuous fun t : ℝ ↦
        LSeries.term a ((σ₀ : ℂ) + (t : ℂ) * I) m *
          starRingEnd ℂ (LSeries.term a ((σ₀ : ℂ) + (t : ℂ) * I) n) := fun m n ↦
      (continuous_term_vertical a σ₀ m).mul (Complex.continuous_conj.comp
        (continuous_term_vertical a σ₀ n))
    have hprod_sum : ∀ t : ℝ,
        ((‖∑ n ∈ Finset.range N, LSeries.term a ((σ₀ : ℂ) + (t : ℂ) * I) n‖ ^ 2 : ℝ) : ℂ) =
          ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
            LSeries.term a ((σ₀ : ℂ) + (t : ℂ) * I) m *
              starRingEnd ℂ (LSeries.term a ((σ₀ : ℂ) + (t : ℂ) * I) n) := by
      intro t
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
    have hint1 : ∀ m ∈ Finset.range N, IntervalIntegrable
        (fun t : ℝ ↦ ∑ n ∈ Finset.range N,
          LSeries.term a ((σ₀ : ℂ) + (t : ℂ) * I) m *
            starRingEnd ℂ (LSeries.term a ((σ₀ : ℂ) + (t : ℂ) * I) n))
        volume 0 T := fun m _ ↦
      (continuous_finsetSum _ fun n _ ↦ hcont m n).intervalIntegrable 0 T
    have hint2 : ∀ m n : ℕ, IntervalIntegrable
        (fun t : ℝ ↦
          LSeries.term a ((σ₀ : ℂ) + (t : ℂ) * I) m *
            starRingEnd ℂ (LSeries.term a ((σ₀ : ℂ) + (t : ℂ) * I) n))
        volume 0 T := fun m n ↦ (hcont m n).intervalIntegrable 0 T
    have heq :
        ((∫ t in (0 : ℝ)..T,
            ‖∑ n ∈ Finset.range N, LSeries.term a ((σ₀ : ℂ) + (t : ℂ) * I) n‖ ^ 2 : ℝ) : ℂ) /
            (T : ℂ) =
          ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
            (∫ t in (0 : ℝ)..T,
              LSeries.term a ((σ₀ : ℂ) + (t : ℂ) * I) m *
                starRingEnd ℂ (LSeries.term a ((σ₀ : ℂ) + (t : ℂ) * I) n)) / (T : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      simp_rw [hprod_sum]
      rw [intervalIntegral.integral_finsetSum hint1, Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum (fun n _ ↦ hint2 m n), Finset.sum_div]
    have hre := congrArg Complex.re heq
    rw [← Complex.ofReal_div, Complex.ofReal_re] at hre
    exact hre
  rw [hfun, ← hlim]
  exact Complex.continuous_re.continuousAt.tendsto.comp hcomplex

/-- **Classical Mean-Value Theorem for Dirichlet series**: if $L(a, \sigma_0)$ converges
absolutely, then
$$\frac{1}{T} \int_0^T \|L(a, \sigma_0 + i t)\|^2\,dt \longrightarrow
  \mathcal{M}(a, \sigma_0) \qquad (T \to \infty).$$ -/
theorem tendsto_avg_integral_norm_LSeries_sq {a : ℕ → ℂ} {σ₀ : ℝ}
    (ha : LSeriesSummable a (σ₀ : ℂ)) :
    Tendsto
      (fun T : ℝ ↦ (∫ t in (0 : ℝ)..T, ‖LSeries a ((σ₀ : ℂ) + (t : ℂ) * I)‖ ^ 2) / T)
      atTop (𝓝 (meanSquareValue a σ₀)) := by
  let f : ℝ → ℂ := fun t ↦ LSeries a ((σ₀ : ℂ) + (t : ℂ) * I)
  let S : ℕ → ℝ → ℂ := fun N t ↦ ∑ n ∈ Finset.range N, LSeries.term a ((σ₀ : ℂ) + (t : ℂ) * I) n
  let B : ℝ := ∑' n : ℕ, ‖LSeries.term a (σ₀ : ℂ) n‖
  have hB_nonneg : 0 ≤ B := tsum_nonneg fun _ ↦ norm_nonneg _
  have hf_bound : ∀ t : ℝ, ‖f t‖ ≤ B := fun t ↦ by
    have hsumm : Summable fun n : ℕ ↦ ‖LSeries.term a ((σ₀ : ℂ) + (t : ℂ) * I) n‖ := by
      simpa only [norm_term_vertical] using ha.norm
    calc
      ‖f t‖ ≤ ∑' n : ℕ, ‖LSeries.term a ((σ₀ : ℂ) + (t : ℂ) * I) n‖ :=
        norm_tsum_le_tsum_norm hsumm
      _ = B := tsum_congr fun n ↦ norm_term_vertical a σ₀ t n
  have hS_bound : ∀ N : ℕ, ∀ t : ℝ, ‖S N t‖ ≤ B := fun N t ↦ by
    calc
      ‖S N t‖ ≤ ∑ n ∈ Finset.range N, ‖LSeries.term a ((σ₀ : ℂ) + (t : ℂ) * I) n‖ :=
        norm_sum_le _ _
      _ = ∑ n ∈ Finset.range N, ‖LSeries.term a (σ₀ : ℂ) n‖ :=
        Finset.sum_congr rfl fun n _ ↦ norm_term_vertical a σ₀ t n
      _ ≤ B := ha.norm.sum_le_tsum _ fun _ _ ↦ norm_nonneg _
  have hf_cont : Continuous f := continuous_LSeries_vertical_of_LSeriesSummable ha
  have hS_cont : ∀ N : ℕ, Continuous (S N) := fun N ↦
    continuous_finsetSum _ fun n _ ↦ continuous_term_vertical a σ₀ n
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  have hB1 : 0 < 2 * B + 1 := by positivity
  have hδ : 0 < (ε / 3) / (2 * B + 1) := div_pos hε3 hB1
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((Metric.tendstoUniformly_iff.mp (tendstoUniformly_partialSum_LSeries_vertical ha)) _ hδ)
  have hM_tend : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, ‖LSeries.term a (σ₀ : ℂ) n‖ ^ 2)
      atTop (𝓝 (meanSquareValue a σ₀)) := by
    rw [meanSquareValue_def]
    exact (summable_norm_term_sq_of_LSeriesSummable ha).hasSum.tendsto_sum_nat
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hM_tend (ε / 3) hε3
  let N := max N₁ N₂
  have hS_unif : ∀ t : ℝ, ‖f t - S N t‖ < (ε / 3) / (2 * B + 1) := fun t ↦ by
    simpa only [dist_eq_norm, norm_sub_rev] using hN₁ N (le_max_left N₁ N₂) t
  have hM_err : |∑ n ∈ Finset.range N, ‖LSeries.term a (σ₀ : ℂ) n‖ ^ 2 - meanSquareValue a σ₀| <
      ε / 3 := by
    simpa only [Real.dist_eq] using hN₂ N (le_max_right N₁ N₂)
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp
    (tendsto_avg_integral_norm_partialSum_sq a σ₀ N) (ε / 3) hε3
  refine ⟨max T₁ 1, fun T hT ↦ ?_⟩
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_right T₁ 1).trans hT)
  have hT_err :
      |(∫ t in (0 : ℝ)..T, ‖S N t‖ ^ 2) / T -
        ∑ n ∈ Finset.range N, ‖LSeries.term a (σ₀ : ℂ) n‖ ^ 2| < ε / 3 := by
    simpa only [Real.dist_eq] using hT₁ T ((le_max_left T₁ 1).trans hT)
  have hint_f : IntervalIntegrable (fun t : ℝ ↦ ‖f t‖ ^ 2) volume 0 T :=
    (hf_cont.norm.pow 2).intervalIntegrable 0 T
  have hint_S : IntervalIntegrable (fun t : ℝ ↦ ‖S N t‖ ^ 2) volume 0 T :=
    ((hS_cont N).norm.pow 2).intervalIntegrable 0 T
  have hpt : ∀ t : ℝ, |‖f t‖ ^ 2 - ‖S N t‖ ^ 2| ≤ ε / 3 := fun t ↦ by
    have hdiff : |‖f t‖ ^ 2 - ‖S N t‖ ^ 2| = |‖f t‖ - ‖S N t‖| * (‖f t‖ + ‖S N t‖) := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm]
    have hsum_le : ‖f t‖ + ‖S N t‖ ≤ 2 * B + 1 := by linarith [hf_bound t, hS_bound N t]
    rw [hdiff]
    calc
      |‖f t‖ - ‖S N t‖| * (‖f t‖ + ‖S N t‖)
          ≤ ‖f t - S N t‖ * (2 * B + 1) :=
            mul_le_mul (abs_norm_sub_norm_le _ _) hsum_le
              (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
      _ ≤ ((ε / 3) / (2 * B + 1)) * (2 * B + 1) :=
            mul_le_mul_of_nonneg_right (hS_unif t).le hB1.le
      _ = ε / 3 := div_mul_cancel₀ _ hB1.ne'
  have hint_err :
      |(∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2) / T - (∫ t in (0 : ℝ)..T, ‖S N t‖ ^ 2) / T| ≤ ε / 3 := by
    rw [← sub_div, ← intervalIntegral.integral_sub hint_f hint_S, abs_div,
      abs_of_pos hTpos, div_le_iff₀ hTpos]
    calc
      |∫ t in (0 : ℝ)..T, (‖f t‖ ^ 2 - ‖S N t‖ ^ 2)|
          ≤ ∫ t in (0 : ℝ)..T, |‖f t‖ ^ 2 - ‖S N t‖ ^ 2| :=
            intervalIntegral.abs_integral_le_integral_abs hTpos.le
      _ ≤ ∫ _t in (0 : ℝ)..T, (ε / 3) :=
            intervalIntegral.integral_mono_on hTpos.le (hint_f.sub hint_S).abs
              intervalIntegrable_const fun t _ ↦ hpt t
      _ = (ε / 3) * T := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  rw [Real.dist_eq]
  calc
    |(∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2) / T - meanSquareValue a σ₀|
        ≤ |(∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2) / T - (∫ t in (0 : ℝ)..T, ‖S N t‖ ^ 2) / T| +
          |(∫ t in (0 : ℝ)..T, ‖S N t‖ ^ 2) / T -
            ∑ n ∈ Finset.range N, ‖LSeries.term a (σ₀ : ℂ) n‖ ^ 2| +
          |∑ n ∈ Finset.range N, ‖LSeries.term a (σ₀ : ℂ) n‖ ^ 2 - meanSquareValue a σ₀| := by
            linarith [abs_sub_le ((∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2) / T)
              ((∫ t in (0 : ℝ)..T, ‖S N t‖ ^ 2) / T) (meanSquareValue a σ₀),
              abs_sub_le ((∫ t in (0 : ℝ)..T, ‖S N t‖ ^ 2) / T)
                (∑ n ∈ Finset.range N, ‖LSeries.term a (σ₀ : ℂ) n‖ ^ 2) (meanSquareValue a σ₀)]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-! ### 4. Scaled Averages, Geometric Means, and Fubini Box-Integral Formula -/

/-- Scaled mean-square asymptotic: for $x > 0$ and $\mathcal{M}(a, \sigma_0) > 0$,
$$\frac{1}{\tau} \int_0^{(x / \mathcal{M}(a, \sigma_0))\,\tau} \|L(a, \sigma_0 + i t)\|^2\,dt
  \longrightarrow x \qquad (\tau \to \infty).$$ -/
theorem tendsto_avg_integral_norm_LSeries_sq_scaled {a : ℕ → ℂ} {σ₀ x : ℝ}
    (ha : LSeriesSummable a (σ₀ : ℂ)) (hpos : 0 < meanSquareValue a σ₀) (hx : 0 < x) :
    Tendsto
      (fun τ : ℝ ↦
        (1 / τ) *
          ∫ t in (0 : ℝ)..(x / meanSquareValue a σ₀ * τ),
            ‖LSeries a ((σ₀ : ℂ) + (t : ℂ) * I)‖ ^ 2)
      atTop (𝓝 x) := by
  let c : ℝ := x / meanSquareValue a σ₀
  have hc_pos : 0 < c := div_pos hx hpos
  have hbase :
      Tendsto
        (fun τ : ℝ ↦
          c * ((∫ t in (0 : ℝ)..(c * τ), ‖LSeries a ((σ₀ : ℂ) + (t : ℂ) * I)‖ ^ 2) / (c * τ)))
        atTop (𝓝 (c * meanSquareValue a σ₀)) :=
    tendsto_const_nhds.mul
      ((tendsto_avg_integral_norm_LSeries_sq ha).comp
        (Tendsto.const_mul_atTop hc_pos tendsto_id))
  have hlim : c * meanSquareValue a σ₀ = x := div_mul_cancel₀ x hpos.ne'
  rw [hlim] at hbase
  refine hbase.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ _hτ
  rw [← mul_div_assoc, mul_div_mul_left _ _ hc_pos.ne', div_eq_mul_inv, one_div, mul_comm]

/-- Geometric-mean asymptotic for finite families of absolutely convergent Dirichlet series:
for $1 \le M$, $a_m$, $\sigma_{0, m}$ with $\mathcal{M}(a_m, \sigma_{0, m}) > 0$,
$P := \bigl(\prod_{m} \mathcal{M}(a_m, \sigma_{0, m})\bigr)^{1 / M}$, and $x > 0$,
$$\frac{1}{\tau} \prod_{m \in \mathrm{Fin}\,M}
  \left(\int_0^{(x / P)\,\tau} \|L(a_m, \sigma_{0, m} + i t)\|^2\,dt\right)^{1 / M}
  \longrightarrow x \qquad (\tau \to \infty).$$ -/
theorem tendsto_geomMean_avg_integral_norm_LSeries_sq {M : ℕ} (hM : 1 ≤ M)
    {a : Fin M → ℕ → ℂ} {σ₀ : Fin M → ℝ}
    (ha : ∀ m : Fin M, LSeriesSummable (a m) (σ₀ m))
    (hpos : ∀ m : Fin M, 0 < meanSquareValue (a m) (σ₀ m)) {x : ℝ} (hx : 0 < x) :
    let P : ℝ := (∏ m : Fin M, meanSquareValue (a m) (σ₀ m)) ^ ((1 : ℝ) / (M : ℝ))
    Tendsto
      (fun τ : ℝ ↦
        (1 / τ) *
          ∏ m : Fin M,
            (∫ t in (0 : ℝ)..((x / P) * τ),
              ‖LSeries (a m) ((σ₀ m : ℂ) + (t : ℂ) * I)‖ ^ 2) ^ ((1 : ℝ) / (M : ℝ)))
      atTop (𝓝 x) := by
  intro P
  have hM0 : M ≠ 0 := by omega
  have hprod_pos : 0 < ∏ m : Fin M, meanSquareValue (a m) (σ₀ m) :=
    Finset.prod_pos fun m _ ↦ hpos m
  have hP_pos : 0 < P := Real.rpow_pos_of_pos hprod_pos _
  have hc_pos : 0 < x / P := div_pos hx hP_pos
  have hfac : ∀ m : Fin M,
      Tendsto
        (fun τ : ℝ ↦
          ((1 / τ) *
            ∫ t in (0 : ℝ)..((x / P) * τ),
              ‖LSeries (a m) ((σ₀ m : ℂ) + (t : ℂ) * I)‖ ^ 2) ^ ((1 : ℝ) / (M : ℝ)))
        atTop (𝓝 (((x / P) * meanSquareValue (a m) (σ₀ m)) ^ ((1 : ℝ) / (M : ℝ)))) := by
    intro m
    have hinner :
        Tendsto
          (fun τ : ℝ ↦
            (1 / τ) *
              ∫ t in (0 : ℝ)..((x / P) * τ),
                ‖LSeries (a m) ((σ₀ m : ℂ) + (t : ℂ) * I)‖ ^ 2)
          atTop (𝓝 ((x / P) * meanSquareValue (a m) (σ₀ m))) := by
      simpa only [mul_div_cancel_right₀ (x / P) (hpos m).ne'] using
        tendsto_avg_integral_norm_LSeries_sq_scaled (ha m) (hpos m) (mul_pos hc_pos (hpos m))
    exact hinner.rpow_const (Or.inl (mul_pos hc_pos (hpos m)).ne')
  have hprod :
      Tendsto
        (fun τ : ℝ ↦
          ∏ m : Fin M,
            ((1 / τ) *
              ∫ t in (0 : ℝ)..((x / P) * τ),
                ‖LSeries (a m) ((σ₀ m : ℂ) + (t : ℂ) * I)‖ ^ 2) ^ ((1 : ℝ) / (M : ℝ)))
        atTop
        (𝓝 (∏ m : Fin M, ((x / P) * meanSquareValue (a m) (σ₀ m)) ^ ((1 : ℝ) / (M : ℝ)))) :=
    tendsto_finsetProd _ fun m _ ↦ hfac m
  have hlim :
      ∏ m : Fin M, ((x / P) * meanSquareValue (a m) (σ₀ m)) ^ ((1 : ℝ) / (M : ℝ)) = x := by
    calc
      ∏ m : Fin M, ((x / P) * meanSquareValue (a m) (σ₀ m)) ^ ((1 : ℝ) / (M : ℝ))
          = ∏ m : Fin M,
              ((x / P) ^ ((1 : ℝ) / (M : ℝ)) *
                (meanSquareValue (a m) (σ₀ m)) ^ ((1 : ℝ) / (M : ℝ))) :=
            Finset.prod_congr rfl fun m _ ↦ Real.mul_rpow hc_pos.le (hpos m).le
      _ = (∏ _m : Fin M, (x / P) ^ ((1 : ℝ) / (M : ℝ))) *
            (∏ m : Fin M, (meanSquareValue (a m) (σ₀ m)) ^ ((1 : ℝ) / (M : ℝ))) :=
          Finset.prod_mul_distrib
      _ = (((x / P) ^ ((M : ℝ)⁻¹)) ^ M) *
            ((∏ m : Fin M, meanSquareValue (a m) (σ₀ m)) ^ ((1 : ℝ) / (M : ℝ))) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div,
            Real.finsetProd_rpow Finset.univ (fun m ↦ meanSquareValue (a m) (σ₀ m))
              (fun m _ ↦ (hpos m).le)]
      _ = (x / P) * P := by
          rw [Real.rpow_inv_natCast_pow hc_pos.le hM0]
      _ = x := div_mul_cancel₀ x hP_pos.ne'
  rw [hlim] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
  have hτ_inv_nonneg : 0 ≤ 1 / τ := by positivity
  have hint_nonneg : ∀ m : Fin M,
      0 ≤ ∫ t in (0 : ℝ)..((x / P) * τ),
        ‖LSeries (a m) ((σ₀ m : ℂ) + (t : ℂ) * I)‖ ^ 2 := fun m ↦
    intervalIntegral.integral_nonneg (mul_pos hc_pos hτ).le fun _ _ ↦ sq_nonneg _
  have hpow_tau : (∏ _m : Fin M, (1 / τ) ^ ((1 : ℝ) / (M : ℝ))) = 1 / τ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp only [one_div]
    exact Real.rpow_inv_natCast_pow (inv_nonneg.mpr hτ.le) hM0
  calc
    ∏ m : Fin M,
        ((1 / τ) *
          ∫ t in (0 : ℝ)..((x / P) * τ),
            ‖LSeries (a m) ((σ₀ m : ℂ) + (t : ℂ) * I)‖ ^ 2) ^ ((1 : ℝ) / (M : ℝ))
        = ∏ m : Fin M,
            ((1 / τ) ^ ((1 : ℝ) / (M : ℝ)) *
              (∫ t in (0 : ℝ)..((x / P) * τ),
                ‖LSeries (a m) ((σ₀ m : ℂ) + (t : ℂ) * I)‖ ^ 2) ^ ((1 : ℝ) / (M : ℝ))) :=
          Finset.prod_congr rfl fun m _ ↦ Real.mul_rpow hτ_inv_nonneg (hint_nonneg m)
    _ = (∏ _m : Fin M, (1 / τ) ^ ((1 : ℝ) / (M : ℝ))) *
          ∏ m : Fin M,
            (∫ t in (0 : ℝ)..((x / P) * τ),
              ‖LSeries (a m) ((σ₀ m : ℂ) + (t : ℂ) * I)‖ ^ 2) ^ ((1 : ℝ) / (M : ℝ)) :=
        Finset.prod_mul_distrib
    _ = (1 / τ) *
          ∏ m : Fin M,
            (∫ t in (0 : ℝ)..((x / P) * τ),
              ‖LSeries (a m) ((σ₀ m : ℂ) + (t : ℂ) * I)‖ ^ 2) ^ ((1 : ℝ) / (M : ℝ)) := by
          rw [hpow_tau]

private lemma integral_fin_nat_prod_eq_prod_of_integrable {M : ℕ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] {g : Fin M → ℝ → ℝ} (hg : ∀ m : Fin M, Integrable (g m) μ) :
    ∫ t : Fin M → ℝ, ∏ m : Fin M, g m (t m) ∂(Measure.pi fun _ ↦ μ) =
      ∏ m : Fin M, ∫ t : ℝ, g m t ∂μ := by
  induction M with
  | zero => simp [measureReal_def]
  | succ M ih =>
      have hprod_int :
          Integrable (fun x : Fin M → ℝ ↦ ∏ m : Fin M, g m.succ (x m))
            (Measure.pi fun _ : Fin M ↦ μ) :=
        Integrable.fin_nat_prod (𝕜 := ℝ) (μ := fun _ : Fin M ↦ μ) fun m ↦ hg m.succ
      have hmp :=
        (measurePreserving_piFinSuccAbove (fun _ : Fin (M + 1) ↦ μ) 0).symm
      calc
        ∫ t : Fin (M + 1) → ℝ, ∏ m : Fin (M + 1), g m (t m) ∂(Measure.pi fun _ ↦ μ)
            = ∫ x : ℝ × (Fin M → ℝ), g 0 x.1 * ∏ m : Fin M, g m.succ (x.2 m)
                ∂(μ.prod (Measure.pi fun _ : Fin M ↦ μ)) := by
              rw [← hmp.integral_comp']
              congr 1 with x
              simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.prod_univ_succ]
        _ = (∫ x : ℝ, g 0 x ∂μ) *
              ∫ x : Fin M → ℝ, ∏ m : Fin M, g m.succ (x m) ∂(Measure.pi fun _ ↦ μ) := by
              simpa using integral_prod_bilin (ContinuousLinearMap.mul ℝ ℝ) (hg 0) hprod_int
        _ = (∫ x : ℝ, g 0 x ∂μ) * ∏ m : Fin M, ∫ t : ℝ, g m.succ t ∂μ := by
              rw [ih fun m ↦ hg m.succ]
        _ = ∏ m : Fin (M + 1), ∫ t : ℝ, g m t ∂μ := by
              rw [Fin.prod_univ_succ (fun m : Fin (M + 1) ↦ ∫ t : ℝ, g m t ∂μ)]

/-- **Fubini box-integral formula** on `Fin M → ℝ`: for continuous functions $g_m : \mathbb{R}
\to \mathbb{R}$ and $B \ge 0$,
$$\prod_{m \in \mathrm{Fin}\,M} \int_0^B g_m(t)\,dt =
  \int_{t \in (0, B]^M} \prod_{m \in \mathrm{Fin}\,M} g_m(t_m)\,dt.$$ -/
theorem prod_integral_eq_setIntegral_pi {M : ℕ} {g : Fin M → ℝ → ℝ}
    (hg : ∀ m : Fin M, Continuous (g m)) {B : ℝ} (hB : 0 ≤ B) :
    ∏ m : Fin M, ∫ t in (0 : ℝ)..B, g m t =
      ∫ t : Fin M → ℝ in Set.pi Set.univ (fun _ ↦ Set.Ioc 0 B), ∏ m : Fin M, g m (t m) := by
  have hint : ∀ m : Fin M, Integrable (g m) ((volume : Measure ℝ).restrict (Set.Ioc 0 B)) :=
    fun m ↦ (hg m).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hfin : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Ioc 0 B)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  simp_rw [intervalIntegral.integral_of_le hB]
  rw [MeasureTheory.volume_pi,
    Measure.restrict_pi_pi (μ := fun _ : Fin M ↦ (volume : Measure ℝ)) (fun _ ↦ Set.Ioc 0 B),
    integral_fin_nat_prod_eq_prod_of_integrable hint]

end LSeries
