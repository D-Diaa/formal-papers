module

public import PaperLib.NumberTheory.SelbergDelange.HankelContour
public import PaperLib.NumberTheory.SelbergDelange.RieszPerron
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.LSeries.Basic

import PaperLib.NumberTheory.SelbergDelange.KeyholeTransfer
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Complex-Order Keyhole Contour Transfer and Uniform Hankel Expansion

This module provides reusable analytic-number-theoretic building blocks for complex-order
Selberg--Delange expansions:

1. **Complex $m$-fold Riesz means and Perron integral** (`PaperLib.rieszMeanC`,
   `PaperLib.rieszMeanC_eq_perronIntegral`): extends
   `ArithmeticFunction.rieszMean_eq_perronIntegral` to complex-valued sequences
   $f \colon \mathbb{N} \to \mathbb{C}$ satisfying `LSeriesSummable f c` at $c > 1$.
2. **Complex-order keyhole-to-Hankel contour shift**
   (`PaperLib.complex_keyhole_hankel_contour_shift`): extends `Complex.keyhole_hankel_contour_shift`
   from positive real orders $\beta > 0$ to arbitrary complex orders $\alpha \in \mathbb{C}$ by
   analytic continuation in $\alpha$.
3. **Uniform Hankel singularity expansion**
   (`PaperLib.uniform_norm_hankelSingularityIntegral_sub_sum_le`): gives explicit remainder bounds
   on `Complex.hankelSingularityIntegral` uniform in $\|z\| \le B$, Taylor remainder constant
   $M_J$, and variable keyhole radius $\rho$.

## Main declarations

- `PaperLib.rieszMeanC`, `PaperLib.rieszMeanC_zero`, `PaperLib.rieszMeanC_succ`,
  `PaperLib.rieszMeanC_re`, `PaperLib.rieszMeanC_im`, `PaperLib.rieszMeanC_one_eq_sum`,
  `PaperLib.rieszMeanC_eq_perronIntegral`
- `PaperLib.complex_keyhole_hankel_contour_shift`
- `PaperLib.uniform_norm_hankelSingularityIntegral_sub_sum_le`

## References

- G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, 3rd ed.,
  Graduate Studies in Mathematics **163**, American Mathematical Society, Providence, RI, 2015,
  Chapter II.5 (The Selberg--Delange method), pp. 279--303. ISBN: 978-0-8218-9854-3.
- D. Koukoulopoulos, *The Distribution of Prime Numbers*, Graduate Studies in Mathematics **203**,
  American Mathematical Society, Providence, RI, 2019, Chapter 13 (The Selberg--Delange method),
  pp. 129--143. ISBN: 978-1-4704-4754-0.
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real Interval

namespace PaperLib

/-! ### 1. Complex Riesz Means and General Perron Formula -/

/-- The $k$-fold iterated Riesz mean of a complex arithmetic function $f \colon \mathbb{N} \to
\mathbb{C}$, defined recursively by $R_0(f; x) = \sum_{1 \le n \le x} f(n)$ and
$R_{k + 1}(f; x) = \int_0^x R_k(f; t)\, dt$. -/
noncomputable def rieszMeanC (f : ℕ → ℂ) : ℕ → ℝ → ℂ
  | 0, x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n
  | k + 1, x => ∫ t in (0 : ℝ)..x, rieszMeanC f k t

/-- Base case $k = 0$ of `PaperLib.rieszMeanC`. -/
@[simp]
theorem rieszMeanC_zero (f : ℕ → ℂ) (x : ℝ) :
    rieszMeanC f 0 x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n := by
  rfl

/-- Recursive step of `PaperLib.rieszMeanC`. -/
theorem rieszMeanC_succ (f : ℕ → ℂ) (k : ℕ) (x : ℝ) :
    rieszMeanC f (k + 1) x = ∫ t in (0 : ℝ)..x, rieszMeanC f k t := by
  rfl

private lemma rieszMeanC_integrable_of_bound (f : ℕ → ℂ) (k : ℕ) (a b : ℝ) :
    IntervalIntegrable (rieszMeanC f k) volume a b := by
  induction k generalizing a b with
  | zero =>
    have hmeas : Measurable (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) := by
      have hfloor : Measurable (fun x : ℝ ↦ ⌊x⌋₊) := Nat.floor_mono.measurable
      exact (measurable_from_nat (f := fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, f n)).comp hfloor
    let M : ℝ := ∑ n ∈ Finset.Icc 1 ⌊max a b⌋₊, ‖f n‖
    have hbd : ∀ x ∈ Set.uIcc a b, ‖rieszMeanC f 0 x‖ ≤ M := fun x hx ↦ by
      rw [rieszMeanC_zero]
      have hxle : ⌊x⌋₊ ≤ ⌊max a b⌋₊ := Nat.floor_mono ((Set.mem_uIcc.mp hx).elim
        (fun h ↦ h.2.trans (le_max_right a b)) (fun h ↦ h.2.trans (le_max_left a b)))
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right hxle) fun _ _ _ ↦ norm_nonneg _)
    refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := M))
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
    exact hbd x (Set.uIoc_subset_uIcc hx)
  | succ k ih =>
    have hcont : Continuous (rieszMeanC f (k + 1)) :=
      intervalIntegral.continuous_primitive (fun u v ↦ ih u v) 0
    exact hcont.intervalIntegrable a b

/-- The real part of `rieszMeanC f k x` equals
`ArithmeticFunction.rieszMean (fun n ↦ (f n).re) k x`. -/
theorem rieszMeanC_re (f : ℕ → ℂ) (k : ℕ) (x : ℝ) :
    (rieszMeanC f k x).re = ArithmeticFunction.rieszMean (fun n ↦ (f n).re) k x := by
  induction k generalizing x with
  | zero =>
    simp [rieszMeanC_zero, ArithmeticFunction.rieszMean_zero]
  | succ k ih =>
    rw [rieszMeanC_succ, ArithmeticFunction.rieszMean_succ]
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm (rieszMeanC_integrable_of_bound f k 0 x)
    simpa [ih] using hcomm.symm

/-- The imaginary part of `rieszMeanC f k x` equals
`ArithmeticFunction.rieszMean (fun n ↦ (f n).im) k x`. -/
theorem rieszMeanC_im (f : ℕ → ℂ) (k : ℕ) (x : ℝ) :
    (rieszMeanC f k x).im = ArithmeticFunction.rieszMean (fun n ↦ (f n).im) k x := by
  induction k generalizing x with
  | zero =>
    simp [rieszMeanC_zero, ArithmeticFunction.rieszMean_zero]
  | succ k ih =>
    rw [rieszMeanC_succ, ArithmeticFunction.rieszMean_succ]
    have hcomm := Complex.imCLM.intervalIntegral_comp_comm (rieszMeanC_integrable_of_bound f k 0 x)
    simpa [ih] using hcomm.symm

/-- Explicit sum representation of the first complex Riesz mean for $x \ge 0$. -/
theorem rieszMeanC_one_eq_sum (f : ℕ → ℂ) {x : ℝ} (hx : 0 ≤ x) :
    rieszMeanC f 1 x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * ((x - (n : ℝ) : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [rieszMeanC_re, ArithmeticFunction.rieszMean_one_eq_sum _ hx]
    simp [Complex.mul_re]
  · rw [rieszMeanC_im, ArithmeticFunction.rieszMean_one_eq_sum _ hx]
    simp [Complex.mul_im]

private lemma integrable_inv_sq_add_sq {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ ↦ (c ^ 2 + t ^ 2)⁻¹) := by
  have hcomp : Integrable (fun t : ℝ ↦ (1 + (c⁻¹ * t) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hc.ne')
  refine (hcomp.const_mul (c ^ 2)⁻¹).congr (Eventually.of_forall fun t ↦ ?_)
  have hc0 : c ≠ 0 := hc.ne'
  field_simp

private lemma norm_sq_add_sq_le_norm_mul {c : ℝ} (hc : 0 < c) (t : ℝ) :
    c ^ 2 + t ^ 2 ≤ ‖((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)‖ := by
  rw [norm_mul]
  have h1 : ‖(c : ℂ) + t * I‖ = Real.sqrt (c ^ 2 + t ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]
  have h2 : Real.sqrt (c ^ 2 + t ^ 2) ≤ ‖(c : ℂ) + t * I + 1‖ := by
    rw [Complex.norm_def, Complex.normSq_apply]
    refine Real.sqrt_le_sqrt ?_
    simp [sq]; nlinarith
  calc c ^ 2 + t ^ 2
    _ = Real.sqrt (c ^ 2 + t ^ 2) * Real.sqrt (c ^ 2 + t ^ 2) :=
        (Real.mul_self_sqrt (by positivity)).symm
    _ ≤ ‖(c : ℂ) + t * I‖ * ‖(c : ℂ) + t * I + 1‖ := by rw [h1]; gcongr

private lemma norm_prod_range_ge {c : ℝ} (hc : 0 < c) (k : ℕ) (hk : 1 ≤ k) (t : ℝ) :
    c ^ 2 + t ^ 2 ≤ ‖∏ j ∈ Finset.range (k + 1), (((c : ℂ) + t * I) + (j : ℂ))‖ := by
  induction k, hk using Nat.le_induction with
  | base =>
    simpa [Finset.prod_range_succ] using norm_sq_add_sq_le_norm_mul hc t
  | succ k hk ih =>
    rw [Finset.prod_range_succ, norm_mul]
    have hge1 : 1 ≤ ‖((c : ℂ) + t * I) + ((k + 1 : ℕ) : ℂ)‖ := by
      have hre : 1 ≤ (((c : ℂ) + t * I) + ((k + 1 : ℕ) : ℂ)).re := by
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          add_zero, natCast_re, Nat.cast_add, Nat.cast_one, one_re]
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
      exact hre.trans (le_abs_self _ |>.trans (Complex.abs_re_le_norm _))
    exact ih.trans (le_mul_of_one_le_right (norm_nonneg _) hge1)

private lemma perron_single_term_one {n : ℕ} (hn : n ≠ 0) {c x : ℝ} (hc : 1 < c) (hx : 0 < x) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, (n : ℂ) ^ (-((c : ℂ) + t * I)) *
          (x : ℂ) ^ (((c : ℂ) + t * I) + 1) /
          (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) =
      if n ∈ Finset.Icc 1 ⌊x⌋₊ then ((x - (n : ℝ) : ℝ) : ℂ) else 0 := by
  let δ : ℕ → ℝ := fun m ↦ if m = n then 1 else 0
  have hδ : ∀ m, |δ m| ≤ 1 := fun m ↦ by dsimp only [δ]; split_ifs <;> norm_num
  have hP := ArithmeticFunction.rieszMean_eq_perronIntegral (f := δ) zero_le_one hδ le_rfl hc hx
  have hL : ∀ s : ℂ, LSeries (fun m ↦ (δ m : ℂ)) s = (n : ℂ) ^ (-s) := fun s ↦ by
    rw [LSeries, tsum_eq_single n]
    · simp [LSeries.term_of_ne_zero hn, δ, Complex.cpow_neg, div_eq_mul_inv]
    · intro m hm; simp [LSeries.term, δ, hm]
  have hprod2 : ∀ t : ℝ,
      ∏ j ∈ Finset.range 2, (((c : ℂ) + t * I) + (j : ℂ)) =
        ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1) := fun t ↦ by
    simp [Finset.prod_range_succ]
  simp_rw [hL, hprod2, Nat.cast_one] at hP
  rw [← hP, ArithmeticFunction.rieszMean_one_eq_sum δ hx.le]
  by_cases hmem : n ∈ Finset.Icc 1 ⌊x⌋₊
  · simp only [hmem, ↓reduceIte]
    rw [Finset.sum_eq_single n]
    · simp [δ]
    · intro m _ hm; simp [δ, hm]
    · intro h; exact absurd hmem h
  · simp only [hmem, ↓reduceIte]
    rw [Finset.sum_eq_zero]
    · simp
    · intro m hm; have hmn : m ≠ n := fun h ↦ hmem (h ▸ hm); simp [δ, hmn]

private lemma continuous_LSeries_vertical_of_summable {f : ℕ → ℂ} {c : ℝ}
    (hf : LSeriesSummable f (c : ℂ)) :
    Continuous (fun t : ℝ ↦ LSeries f ((c : ℂ) + t * I)) := by
  refine continuous_tsum (fun n ↦ ?_) hf.norm (fun n t ↦ ?_)
  · by_cases hn : n = 0
    · simp only [LSeries.term, hn, ↓reduceIte]; exact continuous_const
    · simp_rw [LSeries.term_of_ne_zero hn]
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      refine continuous_const.div (Continuous.const_cpow (by fun_prop) (Or.inl hn0)) fun t ↦ ?_
      exact fun h ↦ hn0 ((Complex.cpow_eq_zero_iff _ _).mp h).1
  · exact LSeries.norm_term_le_of_re_le_re f (by simp) n

private lemma rieszMeanC_one_eq_perronIntegral {f : ℕ → ℂ} {c x : ℝ}
    (hc : 1 < c) (hf : LSeriesSummable f (c : ℂ)) (hx : 0 < x) :
    rieszMeanC f 1 x =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, LSeries f ((c : ℂ) + t * I) *
          (x : ℂ) ^ (((c : ℂ) + t * I) + 1) /
          (∏ j ∈ Finset.range 2, (((c : ℂ) + t * I) + (j : ℂ))) := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  let F : ℕ → ℝ → ℂ := fun n t ↦
    LSeries.term f ((c : ℂ) + t * I) n * (x : ℂ) ^ (((c : ℂ) + t * I) + 1) /
      (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))
  have hF_norm : ∀ n : ℕ, ∀ t : ℝ,
      ‖F n t‖ ≤ (‖LSeries.term f (c : ℂ) n‖ * x ^ (c + 1)) * (c ^ 2 + t ^ 2)⁻¹ := fun n t ↦ by
    dsimp only [F]
    rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, one_re, div_eq_mul_inv]
    have h1 : ‖LSeries.term f ((c : ℂ) + t * I) n‖ ≤ ‖LSeries.term f (c : ℂ) n‖ :=
      LSeries.norm_term_le_of_re_le_re f (by simp) n
    have h2 : ‖((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)‖⁻¹ ≤ (c ^ 2 + t ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (norm_sq_add_sq_le_norm_mul hc0 t)
    exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) h2 (by positivity)
      (by positivity)
  have hF_int : ∀ n : ℕ, Integrable (F n) := fun n ↦ by
    have hcont : Continuous (F n) := by
      dsimp only [F]
      have hterm : Continuous (fun t : ℝ ↦ LSeries.term f ((c : ℂ) + t * I) n) := by
        by_cases hn : n = 0
        · simp only [LSeries.term, hn, ↓reduceIte]; exact continuous_const
        · simp_rw [LSeries.term_of_ne_zero hn]
          have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
          refine continuous_const.div (Continuous.const_cpow (by fun_prop) (Or.inl hn0)) fun t ↦ ?_
          exact fun h ↦ hn0 ((Complex.cpow_eq_zero_iff _ _).mp h).1
      refine (hterm.mul (Continuous.const_cpow (by fun_prop)
        (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne')))).div (by fun_prop) fun t ↦ ?_
      exact norm_ne_zero_iff.mp ((by positivity : 0 < c ^ 2 + t ^ 2).trans_le
        (norm_sq_add_sq_le_norm_mul hc0 t)).ne'
    exact ((integrable_inv_sq_add_sq hc0).const_mul _).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall (hF_norm n))
  have hsum_norm : Summable (fun n : ℕ ↦ ∫ t : ℝ, ‖F n t‖) := by
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((hf.norm.mul_right (x ^ (c + 1))).mul_right (∫ t : ℝ, (c ^ 2 + t ^ 2)⁻¹))
    calc ∫ t : ℝ, ‖F n t‖
      _ ≤ ∫ t : ℝ, (‖LSeries.term f (c : ℂ) n‖ * x ^ (c + 1)) * (c ^ 2 + t ^ 2)⁻¹ :=
          integral_mono (hF_int n).norm ((integrable_inv_sq_add_sq hc0).const_mul _) (hF_norm n)
      _ = ‖LSeries.term f (c : ℂ) n‖ * x ^ (c + 1) * ∫ t : ℝ, (c ^ 2 + t ^ 2)⁻¹ :=
          integral_const_mul _ _
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hsum_norm
  have hrhs_tsum : ∀ t : ℝ, (∑' n : ℕ, F n t) =
      LSeries f ((c : ℂ) + t * I) * (x : ℂ) ^ (((c : ℂ) + t * I) + 1) /
        (∏ j ∈ Finset.range 2, (((c : ℂ) + t * I) + (j : ℂ))) := fun t ↦ by
    have hprod2 : ∏ j ∈ Finset.range 2, (((c : ℂ) + t * I) + (j : ℂ)) =
        ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1) := by
      simp [Finset.prod_range_succ]
    rw [hprod2, LSeries]; simp_rw [F, mul_div_assoc, tsum_mul_right]
  simp_rw [← hrhs_tsum]
  rw [← hswap, ← tsum_mul_left, rieszMeanC_one_eq_sum f hx.le]
  have hlhs_term : ∀ n : ℕ, ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, F n t =
      if n ∈ Finset.Icc 1 ⌊x⌋₊ then f n * ((x - (n : ℝ) : ℝ) : ℂ) else 0 := fun n ↦ by
    by_cases hn : n = 0
    · subst hn; simp [F, LSeries.term]
    · have hFeq : ∀ t : ℝ, F n t = f n * ((n : ℂ) ^ (-((c : ℂ) + t * I)) *
          (x : ℂ) ^ (((c : ℂ) + t * I) + 1) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))) :=
        fun t ↦ by
          dsimp only [F]
          rw [LSeries.term_of_ne_zero hn, Complex.cpow_neg]; ring
      simp_rw [hFeq]
      rw [integral_const_mul, mul_left_comm, perron_single_term_one hn hc hx]
      split_ifs <;> simp
  simp_rw [hlhs_term]
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊) (fun n hn ↦ by simp [hn])]
  exact Finset.sum_congr rfl fun n hn ↦ by simp [hn]

/-- Exact $k$-fold Riesz--Perron vertical integral formula for any complex arithmetic function
$f \colon \mathbb{N} \to \mathbb{C}$ whose Dirichlet series converges absolutely at $c > 1$. -/
theorem rieszMeanC_eq_perronIntegral {f : ℕ → ℂ} {k : ℕ} (hk : 1 ≤ k) {c x : ℝ}
    (hc : 1 < c) (hf : LSeriesSummable f (c : ℂ)) (hx : 0 < x) :
    rieszMeanC f k x =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, LSeries f ((c : ℂ) + t * I) *
          (x : ℂ) ^ (((c : ℂ) + t * I) + (k : ℂ)) /
          (∏ j ∈ Finset.range (k + 1), (((c : ℂ) + t * I) + (j : ℂ))) := by
  induction k, hk using Nat.le_induction generalizing x with
  | base => simpa using rieszMeanC_one_eq_perronIntegral hc hf hx
  | succ k hk ih =>
    have hc0 : 0 < c := zero_lt_one.trans hc
    rw [rieszMeanC_succ]
    let G : ℝ → ℝ → ℂ := fun y t ↦
      LSeries f ((c : ℂ) + t * I) * (y : ℂ) ^ (((c : ℂ) + t * I) + (k : ℂ)) /
        (∏ j ∈ Finset.range (k + 1), (((c : ℂ) + t * I) + (j : ℂ)))
    have hcongr : (∫ y in (0 : ℝ)..x, rieszMeanC f k y) =
        ∫ y in (0 : ℝ)..x, ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, G y t := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [Set.uIoc_of_le hx.le]
      exact Eventually.of_forall fun y hy ↦ ih hy.1
    rw [hcongr, intervalIntegral.integral_const_mul]
    congr 1
    let M_L : ℝ := ∑' n : ℕ, ‖LSeries.term f (c : ℂ) n‖
    have hML_nonneg : 0 ≤ M_L := tsum_nonneg fun _ ↦ norm_nonneg _
    have hL_bd : ∀ t : ℝ, ‖LSeries f ((c : ℂ) + t * I)‖ ≤ M_L := fun t ↦ by
      rw [LSeries]
      exact (norm_tsum_le_tsum_norm (hf.of_re_le_re (by simp)).norm).trans
        (hf.of_re_le_re (by simp) |>.norm.tsum_le_tsum
          (fun n ↦ LSeries.norm_term_le_of_re_le_re f (by simp) n) hf.norm)
    have hmeas_prod : (volume.restrict (Set.uIoc 0 x)).prod (volume : Measure ℝ) =
        ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict (Set.uIoc 0 x ×ˢ Set.univ) := by
      rw [Measure.restrict_prod_eq_prod_univ]
    have hG_meas : AEStronglyMeasurable (Function.uncurry G)
        ((volume.restrict (Set.uIoc 0 x)).prod volume) := by
      have hcont : ContinuousOn (Function.uncurry G) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
        have hL : ContinuousOn (fun p : ℝ × ℝ ↦ LSeries f ((c : ℂ) + p.2 * I))
            (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
          ((continuous_LSeries_vertical_of_summable hf).comp continuous_snd).continuousOn
        have hpow : ContinuousOn (fun p : ℝ × ℝ ↦
            (p.1 : ℂ) ^ (((c : ℂ) + p.2 * I) + (k : ℂ))) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
          refine ContinuousOn.cpow (Complex.continuous_ofReal.comp continuous_fst).continuousOn
            (by fun_prop) fun p hp ↦ Or.inl ?_
          simpa using hp.1
        have hden : ContinuousOn (fun p : ℝ × ℝ ↦
            ∏ j ∈ Finset.range (k + 1), (((c : ℂ) + p.2 * I) + (j : ℂ)))
            (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
          have hcont_den : Continuous (fun t : ℝ ↦
              ∏ j ∈ Finset.range (k + 1), (((c : ℂ) + t * I) + (j : ℂ))) := by
            fun_prop
          exact (hcont_den.comp continuous_snd).continuousOn
        refine (hL.mul hpow).div hden fun p _ ↦ ?_
        exact norm_ne_zero_iff.mp ((by positivity : 0 < c ^ 2 + p.2 ^ 2).trans_le
          (norm_prod_range_ge hc0 k hk p.2)).ne'
      rw [hmeas_prod]
      exact (hcont.mono (Set.prod_mono (by rw [Set.uIoc_of_le hx.le]; exact Set.Ioc_subset_Ioi_self)
        Set.Subset.rfl)).aestronglyMeasurable (measurableSet_uIoc.prod MeasurableSet.univ)
    have hG_int : Integrable (Function.uncurry G)
        ((volume.restrict (Set.uIoc 0 x)).prod volume) := by
      have hdom : Integrable (fun p : ℝ × ℝ ↦ (M_L * x ^ (c + (k : ℝ))) * (c ^ 2 + p.2 ^ 2)⁻¹)
          ((volume.restrict (Set.uIoc 0 x)).prod volume) := by
        have h1 : Integrable (fun _ : ℝ ↦ M_L * x ^ (c + (k : ℝ)))
            (volume.restrict (Set.uIoc 0 x)) :=
          integrableOn_const (hs := measure_Ioc_lt_top.ne)
        exact h1.mul_prod (integrable_inv_sq_add_sq hc0)
      refine hdom.mono' hG_meas ?_
      rw [hmeas_prod, ae_restrict_iff' (measurableSet_uIoc.prod MeasurableSet.univ)]
      refine Eventually.of_forall fun p hp ↦ ?_
      rw [Set.uIoc_of_le hx.le] at hp
      have hy0 : 0 < p.1 := hp.1.1
      have hyx : p.1 ≤ x := hp.1.2
      dsimp only [Function.uncurry, G]
      rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, natCast_re, div_eq_mul_inv]
      have hpow_le : p.1 ^ (c + (k : ℝ)) ≤ x ^ (c + (k : ℝ)) :=
        Real.rpow_le_rpow hy0.le hyx (by positivity)
      have hden_le : ‖∏ j ∈ Finset.range (k + 1), (((c : ℂ) + p.2 * I) + (j : ℂ))‖⁻¹ ≤
          (c ^ 2 + p.2 ^ 2)⁻¹ := inv_anti₀ (by positivity) (norm_prod_range_ge hc0 k hk p.2)
      exact mul_le_mul (mul_le_mul (hL_bd p.2) hpow_le (by positivity) hML_nonneg) hden_le
        (by positivity) (by positivity)
    rw [intervalIntegral.integral_of_le hx.le]
    have hfub := MeasureTheory.integral_integral_swap (f := G)
      (by rwa [Set.uIoc_of_le hx.le] at hG_int)
    rw [hfub]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    have hinner : (∫ y in Set.Ioc 0 x, G y t) =
        LSeries f ((c : ℂ) + t * I) /
          (∏ j ∈ Finset.range (k + 1), (((c : ℂ) + t * I) + (j : ℂ))) *
        ∫ y in (0 : ℝ)..x, (y : ℂ) ^ (((c : ℂ) + t * I) + (k : ℂ)) := by
      rw [← intervalIntegral.integral_of_le hx.le, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      dsimp only [G]; ring
    dsimp only
    rw [hinner]
    have hpow_int : (∫ y in (0 : ℝ)..x, (y : ℂ) ^ (((c : ℂ) + t * I) + (k : ℂ))) =
        (x : ℂ) ^ (((c : ℂ) + t * I) + ((k + 1 : ℕ) : ℂ)) /
          (((c : ℂ) + t * I) + ((k + 1 : ℕ) : ℂ)) := by
      have hre : -1 < (((c : ℂ) + t * I) + (k : ℂ)).re := by simp; linarith
      have hint := integral_cpow (a := 0) (b := x)
        (r := ((c : ℂ) + t * I) + (k : ℂ)) (Or.inl hre)
      have hzero : ((0 : ℝ) : ℂ) ^ (((c : ℂ) + t * I) + (k : ℂ) + 1) = 0 := by
        rw [ofReal_zero, Complex.zero_cpow]
        intro h; have := congr_arg Complex.re h; simp at this; linarith
      rw [hzero, sub_zero] at hint
      convert hint using 2 <;> push_cast <;> ring
    rw [hpow_int, Finset.prod_range_succ _ (k + 1), div_mul_div_comm]

/-! ### 2. Complex-Order Keyhole-to-Hankel Contour Shift via Analytic Continuation -/

private lemma differentiable_intervalIntegral_mul_cexp {a b : ℝ} {F L : ℝ → ℂ}
    (hF : AEStronglyMeasurable F (volume.restrict (Set.uIoc a b)))
    (hL : AEStronglyMeasurable L (volume.restrict (Set.uIoc a b)))
    (MF ML : ℝ) (hMF : 0 ≤ MF)
    (hFbd : ∀ t ∈ Set.uIcc a b, ‖F t‖ ≤ MF)
    (hLbd : ∀ t ∈ Set.uIcc a b, ‖L t‖ ≤ ML) :
    Differentiable ℂ (fun α : ℂ ↦ ∫ t in a..b, F t * Complex.exp (-α * L t)) := by
  intro α₀
  have hhas : HasDerivAt (fun α : ℂ ↦ ∫ t in a..b, F t * Complex.exp (-α * L t))
      (∫ t in a..b, F t * (Complex.exp (-α₀ * L t) * (-L t))) α₀ := by
    let B : ℝ := MF * Real.exp ((‖α₀‖ + 1) * ML) * ML
    have hexp_meas : ∀ α : ℂ, AEStronglyMeasurable (fun t ↦ Complex.exp (-α * L t))
        (volume.restrict (Set.uIoc a b)) := fun α ↦
      Complex.continuous_exp.comp_aestronglyMeasurable (aestronglyMeasurable_const.mul hL)
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun α t ↦ F t * Complex.exp (-α * L t))
      (F' := fun α t ↦ F t * (Complex.exp (-α * L t) * (-L t)))
      (s := Metric.ball α₀ 1) (bound := fun _ ↦ B)
      (Metric.ball_mem_nhds α₀ zero_lt_one) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
    · exact Eventually.of_forall fun α ↦ hF.mul (hexp_meas α)
    · have hbound0 : ∀ᵐ t ∂volume.restrict (Set.uIoc a b),
          ‖F t * Complex.exp (-α₀ * L t)‖ ≤ MF * Real.exp (‖α₀‖ * ML) := by
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
        have hFt := hFbd t (Set.uIoc_subset_uIcc ht)
        have hLt := hLbd t (Set.uIoc_subset_uIcc ht)
        rw [norm_mul, Complex.norm_exp]
        have hre : (-α₀ * L t).re ≤ ‖α₀‖ * ML := by
          calc (-α₀ * L t).re ≤ ‖-α₀ * L t‖ := Complex.re_le_norm _
            _ = ‖α₀‖ * ‖L t‖ := by rw [norm_mul, norm_neg]
            _ ≤ ‖α₀‖ * ML := mul_le_mul_of_nonneg_left hLt (norm_nonneg _)
        exact mul_le_mul hFt (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le hMF
      exact (intervalIntegrable_const (c := MF * Real.exp (‖α₀‖ * ML))).mono_fun'
        (hF.mul (hexp_meas α₀)) hbound0
    · exact hF.mul ((hexp_meas α₀).mul hL.neg)
    · refine Eventually.of_forall fun t ht α hα ↦ ?_
      have hFt := hFbd t (Set.uIoc_subset_uIcc ht)
      have hLt := hLbd t (Set.uIoc_subset_uIcc ht)
      have hα_le : ‖α‖ ≤ ‖α₀‖ + 1 := by
        have hd : ‖α - α₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hα
        linarith [norm_sub_norm_le α α₀]
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_exp, ← mul_assoc]
      have hre : (-α * L t).re ≤ (‖α₀‖ + 1) * ML := by
        calc (-α * L t).re ≤ ‖-α * L t‖ := Complex.re_le_norm _
          _ = ‖α‖ * ‖L t‖ := by rw [norm_mul, norm_neg]
          _ ≤ (‖α₀‖ + 1) * ML := mul_le_mul hα_le hLt (norm_nonneg _) (by positivity)
      exact mul_le_mul (mul_le_mul hFt (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le hMF)
        hLt (norm_nonneg _) (by positivity)
    · refine Eventually.of_forall fun t _ α _ ↦ ?_
      have hd1 : HasDerivAt (fun w : ℂ ↦ -w * L t) (-L t) α := by
        simpa using ((hasDerivAt_id α).neg).mul_const (L t)
      exact hd1.cexp.const_mul (F t)
  exact hhas.differentiableAt

private lemma eq_zero_of_differentiable_eq_zero_posReal {Φ : ℂ → ℂ}
    (hΦ : Differentiable ℂ Φ) (hpos : ∀ β : ℝ, 0 < β → Φ (β : ℂ) = 0) :
    ∀ α : ℂ, Φ α = 0 := by
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), Φ z = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin] at hU
    obtain ⟨V, hVopen, h1V, hVU⟩ := hU
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hVopen 1 h1V
    let z : ℂ := ((1 + δ / 2 : ℝ) : ℂ)
    refine ⟨z, hVU ⟨hball ?_, ?_⟩, hpos (1 + δ / 2) (by linarith)⟩
    · rw [Metric.mem_ball, dist_eq_norm,
        show z - 1 = ((δ / 2 : ℝ) : ℂ) by dsimp [z]; push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    · intro h; have := congr_arg Complex.re h; simp [z] at this; linarith
  have hEq := (hΦ.differentiableOn.analyticOnNhd
    isOpen_univ).eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (Set.mem_univ 1) hfreq
  exact fun α ↦ hEq (Set.mem_univ α)

/-- Complex-order keyhole-to-Hankel contour shift: extends `Complex.keyhole_hankel_contour_shift`
from positive real orders $\beta > 0$ to arbitrary complex orders $\alpha \in \mathbb{C}$. -/
theorem complex_keyhole_hankel_contour_shift
    {H : ℂ → ℂ} {α : ℂ} {ρ r c T x : ℝ}
    (hr₀ : 0 < r) (hrρ : 2 * r < ρ) (hc1 : 1 + r < c) (hc2 : c < 5 / 2)
    (hρ_half : 2 * ρ < 1) (hT : 1 < T) (hx : 1 < x) (hr_eq : r = (Real.log x)⁻¹)
    (hH_diff : DifferentiableOn ℂ H
      (Set.Ioo (1 - 2 * ρ) (5 / 2) ×ℂ Set.Ioo (-(T + 1)) (T + 1))) :
    let g : ℂ → ℂ := fun s ↦ H s * (s - 1) ^ (-α) * (x : ℂ) ^ (s - 1)
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in -T..T, g ((c : ℂ) + t * I)) =
      Complex.hankelSingularityIntegral ρ H α x +
        (2 * (Real.pi : ℂ) * I)⁻¹ * (∫ σ in (1 - ρ)..c, g ((σ : ℂ) + T * I)) -
        (2 * (Real.pi : ℂ) * I)⁻¹ * (∫ σ in (1 - ρ)..c, g ((σ : ℂ) - T * I)) +
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in -T..T, g (((1 - ρ : ℝ) : ℂ) + t * I)) := by
  intro g
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hρ0 : 0 < ρ := by linarith
  let U : Set ℂ := Set.Ioo (1 - 2 * ρ) (5 / 2) ×ℂ Set.Ioo (-(T + 1)) (T + 1)
  let K : Set ℂ := Set.Icc (1 - ρ) c ×ℂ Set.Icc (-T) T
  have hKU : K ⊆ U := fun s hs ↦
    ⟨⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩,
      ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩⟩
  obtain ⟨M_H_raw, hMH⟩ := (isCompact_Icc.reProdIm isCompact_Icc).bddAbove_image
    (hH_diff.continuousOn.mono hKU).norm
  let M_H : ℝ := max M_H_raw 0
  have hMH_nn : 0 ≤ M_H := le_max_right _ _
  have hH_K : ∀ s ∈ K, ‖H s‖ ≤ M_H := fun s hs ↦ (hMH ⟨s, hs, rfl⟩).trans (le_max_left _ _)
  -- Helper: any integral `α ↦ ∫ t in a..b, H(γ t) * (γ t - 1)^(-α) * x^(γ t - 1)` where
  -- `γ t ∈ K` and `0 < d ≤ ‖γ t - 1‖ ≤ D` is entire in `α`.
  have hpath_diff : ∀ (a b : ℝ) (γ : ℝ → ℂ) (d D : ℝ), 0 < d → d ≤ D →
      Continuous γ → (∀ t ∈ Set.uIcc a b, γ t ∈ K) →
      (∀ t ∈ Set.uIcc a b, d ≤ ‖γ t - 1‖ ∧ ‖γ t - 1‖ ≤ D) →
      Differentiable ℂ (fun w : ℂ ↦
        ∫ t in a..b, H (γ t) * (γ t - 1) ^ (-w) * (x : ℂ) ^ (γ t - 1)) := by
    intro a b γ d D hd hdD hγcont hγK hγnorm
    have hlog_bd : ∀ t ∈ Set.uIcc a b, ‖Complex.log (γ t - 1)‖ ≤
        max |Real.log d| |Real.log D| + Real.pi := fun t ht ↦ by
      have hlo : d ≤ ‖γ t - 1‖ := (hγnorm t ht).1
      have hhi : ‖γ t - 1‖ ≤ D := (hγnorm t ht).2
      have hpos : 0 < ‖γ t - 1‖ := hd.trans_le hlo
      have hre : |Real.log ‖γ t - 1‖| ≤ max |Real.log d| |Real.log D| := by
        rw [abs_le]
        have h1 := Real.log_le_log hd hlo
        have h2 := Real.log_le_log hpos hhi
        exact ⟨by linarith [neg_abs_le (Real.log d), le_max_left |Real.log d| |Real.log D|],
          by linarith [le_abs_self (Real.log D), le_max_right |Real.log d| |Real.log D|]⟩
      calc ‖Complex.log (γ t - 1)‖
        _ ≤ |(Complex.log (γ t - 1)).re| + |(Complex.log (γ t - 1)).im| :=
            Complex.norm_le_abs_re_add_abs_im _
        _ = |Real.log ‖γ t - 1‖| + |(γ t - 1).arg| := by rw [Complex.log_re, Complex.log_im]
        _ ≤ max |Real.log d| |Real.log D| + Real.pi := add_le_add hre (Complex.abs_arg_le_pi _)
    have hF_cont : ContinuousOn (fun t ↦ H (γ t) * (x : ℂ) ^ (γ t - 1)) (Set.uIcc a b) := by
      refine ((hH_diff.continuousOn.mono hKU).comp hγcont.continuousOn hγK).mul ?_
      exact (Continuous.const_cpow (hγcont.sub continuous_const)
        (Or.inl (Complex.ofReal_ne_zero.mpr hx0.ne'))).continuousOn
    have hL_meas : AEStronglyMeasurable (fun t ↦ Complex.log (γ t - 1))
        (volume.restrict (Set.uIoc a b)) :=
      (Complex.measurable_log.comp (hγcont.measurable.sub measurable_const)).aestronglyMeasurable
    have hF_bd : ∀ t ∈ Set.uIcc a b,
        ‖H (γ t) * (x : ℂ) ^ (γ t - 1)‖ ≤ M_H * x ^ (c - 1) := fun t ht ↦ by
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      have hre : (γ t - 1).re ≤ c - 1 := by simpa using (hγK t ht).1.2
      exact mul_le_mul (hH_K _ (hγK t ht))
        (Real.rpow_le_rpow_of_exponent_le hx.le hre) (by positivity) hMH_nn
    have heq : (fun w : ℂ ↦ ∫ t in a..b, H (γ t) * (γ t - 1) ^ (-w) * (x : ℂ) ^ (γ t - 1)) =
        fun w : ℂ ↦ ∫ t in a..b, (H (γ t) * (x : ℂ) ^ (γ t - 1)) *
          Complex.exp (-w * Complex.log (γ t - 1)) := by
      ext w
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      have hne : γ t - 1 ≠ 0 := norm_pos_iff.mp (hd.trans_le (hγnorm t ht).1)
      rw [Complex.cpow_def_of_ne_zero hne, mul_comm (Complex.log (γ t - 1)) (-w)]; ring
    rw [heq]
    exact differentiable_intervalIntegral_mul_cexp
      ((hF_cont.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
      hL_meas (M_H * x ^ (c - 1)) (max |Real.log d| |Real.log D| + Real.pi)
      (by positivity) hF_bd hlog_bd
  -- 1. Right vertical integral
  have hd_right : Differentiable ℂ (fun w : ℂ ↦
      ∫ t in -T..T, H ((c : ℂ) + t * I) * (((c : ℂ) + t * I) - 1) ^ (-w) *
        (x : ℂ) ^ (((c : ℂ) + t * I) - 1)) :=
    hpath_diff (-T) T (fun t ↦ (c : ℂ) + t * I) (c - 1) (c - 1 + T) (by linarith) (by linarith)
      (by fun_prop) (fun t ht ↦ by
        rw [Set.uIcc_of_le (by linarith)] at ht
        exact ⟨⟨by simp; linarith, by simp⟩, ⟨by simp; linarith [ht.1], by simp; linarith [ht.2]⟩⟩)
      (fun t ht ↦ by
        rw [Set.uIcc_of_le (by linarith)] at ht
        refine ⟨?_, ?_⟩
        · have hre : (((c : ℂ) + t * I) - 1).re = c - 1 := by simp
          calc c - 1 = |(((c : ℂ) + t * I) - 1).re| := by rw [hre, abs_of_pos (by linarith)]
            _ ≤ ‖((c : ℂ) + t * I) - 1‖ := Complex.abs_re_le_norm _
        · calc ‖((c : ℂ) + t * I) - 1‖
            _ ≤ |(((c : ℂ) + t * I) - 1).re| + |(((c : ℂ) + t * I) - 1).im| :=
                Complex.norm_le_abs_re_add_abs_im _
            _ = (c - 1) + |t| := by simp [abs_of_pos (by linarith : 0 < c - 1)]
            _ ≤ c - 1 + T := by linarith [abs_le.mpr ht])
  -- 2. Top horizontal integral
  have hd_top : Differentiable ℂ (fun w : ℂ ↦
      ∫ σ in (1 - ρ)..c, H ((σ : ℂ) + T * I) * (((σ : ℂ) + T * I) - 1) ^ (-w) *
        (x : ℂ) ^ (((σ : ℂ) + T * I) - 1)) :=
    hpath_diff (1 - ρ) c (fun σ ↦ (σ : ℂ) + T * I) T (max ρ (c - 1) + T) (by linarith)
      (by linarith [le_max_left ρ (c - 1)]) (by fun_prop)
      (fun σ hσ ↦ by
        rw [Set.uIcc_of_le (by linarith)] at hσ
        exact ⟨⟨by simp; linarith [hσ.1], by simp; linarith [hσ.2]⟩,
          ⟨by simp; linarith, by simp⟩⟩)
      (fun σ hσ ↦ by
        rw [Set.uIcc_of_le (by linarith)] at hσ
        refine ⟨?_, ?_⟩
        · have him : (((σ : ℂ) + T * I) - 1).im = T := by simp
          calc T = |(((σ : ℂ) + T * I) - 1).im| := by rw [him, abs_of_pos (by linarith)]
            _ ≤ ‖((σ : ℂ) + T * I) - 1‖ := Complex.abs_im_le_norm _
        · calc ‖((σ : ℂ) + T * I) - 1‖
            _ ≤ |(((σ : ℂ) + T * I) - 1).re| + |(((σ : ℂ) + T * I) - 1).im| :=
                Complex.norm_le_abs_re_add_abs_im _
            _ = |σ - 1| + T := by simp [abs_of_pos (by linarith : 0 < T)]
            _ ≤ max ρ (c - 1) + T := by
                have : |σ - 1| ≤ max ρ (c - 1) := abs_le.mpr
                  ⟨by linarith [hσ.1, le_max_left ρ (c - 1)],
                   by linarith [hσ.2, le_max_right ρ (c - 1)]⟩
                linarith)
  -- 3. Bottom horizontal integral
  have hd_bot : Differentiable ℂ (fun w : ℂ ↦
      ∫ σ in (1 - ρ)..c, H ((σ : ℂ) - T * I) * (((σ : ℂ) - T * I) - 1) ^ (-w) *
        (x : ℂ) ^ (((σ : ℂ) - T * I) - 1)) :=
    hpath_diff (1 - ρ) c (fun σ ↦ (σ : ℂ) - T * I) T (max ρ (c - 1) + T) (by linarith)
      (by linarith [le_max_left ρ (c - 1)]) (by fun_prop)
      (fun σ hσ ↦ by
        rw [Set.uIcc_of_le (by linarith)] at hσ
        exact ⟨⟨by simp; linarith [hσ.1], by simp; linarith [hσ.2]⟩,
          ⟨by simp, by simp; linarith⟩⟩)
      (fun σ hσ ↦ by
        rw [Set.uIcc_of_le (by linarith)] at hσ
        refine ⟨?_, ?_⟩
        · have him : (((σ : ℂ) - T * I) - 1).im = -T := by simp
          calc T = |(((σ : ℂ) - T * I) - 1).im| := by rw [him, abs_neg, abs_of_pos (by linarith)]
            _ ≤ ‖((σ : ℂ) - T * I) - 1‖ := Complex.abs_im_le_norm _
        · calc ‖((σ : ℂ) - T * I) - 1‖
            _ ≤ |(((σ : ℂ) - T * I) - 1).re| + |(((σ : ℂ) - T * I) - 1).im| :=
                Complex.norm_le_abs_re_add_abs_im _
            _ = |σ - 1| + T := by simp [abs_of_pos (by linarith : 0 < T)]
            _ ≤ max ρ (c - 1) + T := by
                have : |σ - 1| ≤ max ρ (c - 1) := abs_le.mpr
                  ⟨by linarith [hσ.1, le_max_left ρ (c - 1)],
                   by linarith [hσ.2, le_max_right ρ (c - 1)]⟩
                linarith)
  -- 4. Left vertical integral
  have hd_left : Differentiable ℂ (fun w : ℂ ↦
      ∫ t in -T..T, H (((1 - ρ : ℝ) : ℂ) + t * I) *
        ((((1 - ρ : ℝ) : ℂ) + t * I) - 1) ^ (-w) *
        (x : ℂ) ^ ((((1 - ρ : ℝ) : ℂ) + t * I) - 1)) :=
    hpath_diff (-T) T (fun t ↦ ((1 - ρ : ℝ) : ℂ) + t * I) ρ (ρ + T) hρ0 (by linarith)
      (by fun_prop) (fun t ht ↦ by
        rw [Set.uIcc_of_le (by linarith)] at ht
        exact ⟨⟨by simp, by simp; linarith⟩, ⟨by simp; linarith [ht.1], by simp; linarith [ht.2]⟩⟩)
      (fun t ht ↦ by
        rw [Set.uIcc_of_le (by linarith)] at ht
        refine ⟨?_, ?_⟩
        · have hre : ((((1 - ρ : ℝ) : ℂ) + t * I) - 1).re = -ρ := by simp
          calc ρ = |((((1 - ρ : ℝ) : ℂ) + t * I) - 1).re| := by
                rw [hre, abs_neg, abs_of_pos hρ0]
            _ ≤ ‖(((1 - ρ : ℝ) : ℂ) + t * I) - 1‖ := Complex.abs_re_le_norm _
        · calc ‖(((1 - ρ : ℝ) : ℂ) + t * I) - 1‖
            _ ≤ |((((1 - ρ : ℝ) : ℂ) + t * I) - 1).re| +
                |((((1 - ρ : ℝ) : ℂ) + t * I) - 1).im| :=
                Complex.norm_le_abs_re_add_abs_im _
            _ = ρ + |t| := by simp [abs_of_pos hρ0]
            _ ≤ ρ + T := by linarith [abs_le.mpr ht])
  -- 5. Hankel singularity integral is entire in `w`
  have hd_hankel : Differentiable ℂ (fun w : ℂ ↦ Complex.hankelSingularityIntegral ρ H w x) := by
    have hrx : (Real.log x)⁻¹ = r := hr_eq.symm
    have h1 : Differentiable ℂ (fun w : ℂ ↦
        ∫ u in r..ρ, H (1 - u) * (u : ℂ) ^ (-w) * (x : ℂ) ^ (-(u : ℂ))) := by
      have heq : (fun w : ℂ ↦ ∫ u in r..ρ, H (1 - u) * (u : ℂ) ^ (-w) * (x : ℂ) ^ (-(u : ℂ))) =
          fun w : ℂ ↦ ∫ u in r..ρ, (H (1 - u) * (x : ℂ) ^ (-(u : ℂ))) *
            Complex.exp (-w * (Real.log u : ℂ)) := by
        ext w
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le (by linarith)] at hu
        have hu0 : 0 < u := hr₀.trans_le hu.1
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu0.ne'),
          ← Complex.ofReal_log hu0.le, mul_comm ((Real.log u : ℂ)) (-w)]; ring
      rw [heq]
      have hFcont : ContinuousOn (fun u : ℝ ↦ H (1 - (u : ℂ)) * (x : ℂ) ^ (-(u : ℂ)))
          (Set.Icc r ρ) := by
        refine ((hH_diff.continuousOn.mono hKU).comp (by fun_prop) fun u hu ↦
          ⟨⟨by simp; linarith [hu.2], by simp; linarith [hu.1]⟩,
            ⟨by simp; linarith, by simp; linarith⟩⟩).mul ?_
        exact (Continuous.const_cpow (by fun_prop)
          (Or.inl (Complex.ofReal_ne_zero.mpr hx0.ne'))).continuousOn
      have hLcont : ContinuousOn (fun u : ℝ ↦ (Real.log u : ℂ)) (Set.Icc r ρ) :=
        Complex.continuous_ofReal.continuousOn.comp
          (Real.continuousOn_log.mono fun u hu ↦ (hr₀.trans_le hu.1).ne') (Set.mapsTo_univ _ _)
      have hsub1 : Set.uIoc r ρ ⊆ Set.Icc r ρ := by
        rw [Set.uIoc_of_le (by linarith)]; exact Set.Ioc_subset_Icc_self
      refine differentiable_intervalIntegral_mul_cexp
        ((hFcont.mono hsub1).aestronglyMeasurable measurableSet_uIoc)
        ((hLcont.mono hsub1).aestronglyMeasurable measurableSet_uIoc)
        M_H (max |Real.log r| |Real.log ρ|) hMH_nn ?_ ?_
      · intro u hu
        rw [Set.uIcc_of_le (by linarith)] at hu
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
        have hre : (-(u : ℂ)).re = -u := by simp
        rw [hre]
        have hxle : x ^ (-u) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx.le (by linarith [hu.1])
        have hHu : ‖H (1 - (u : ℂ))‖ ≤ M_H :=
          hH_K _ ⟨⟨by simp; linarith [hu.2], by simp; linarith [hu.1]⟩,
            ⟨by simp; linarith, by simp; linarith⟩⟩
        calc ‖H (1 - (u : ℂ))‖ * x ^ (-u) ≤ M_H * 1 :=
              mul_le_mul hHu hxle (by positivity) hMH_nn
          _ = M_H := mul_one _
      · intro u hu
        rw [Set.uIcc_of_le (by linarith)] at hu
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
        have h1' := Real.log_le_log hr₀ hu.1
        have h2' := Real.log_le_log (hr₀.trans_le hu.1) hu.2
        exact ⟨by linarith [neg_abs_le (Real.log r), le_max_left |Real.log r| |Real.log ρ|],
          by linarith [le_abs_self (Real.log ρ), le_max_right |Real.log r| |Real.log ρ|]⟩
    have h2 : Differentiable ℂ (fun w : ℂ ↦
        ∫ θ in -Real.pi..Real.pi,
          H (1 + (r : ℂ) * Complex.exp (I * θ)) *
            (x : ℂ) ^ ((r : ℂ) * Complex.exp (I * θ)) * Complex.exp (I * (1 - w) * θ)) := by
      have heq : (fun w : ℂ ↦ ∫ θ in -Real.pi..Real.pi,
            H (1 + (r : ℂ) * Complex.exp (I * θ)) *
              (x : ℂ) ^ ((r : ℂ) * Complex.exp (I * θ)) * Complex.exp (I * (1 - w) * θ)) =
          fun w : ℂ ↦ ∫ θ in -Real.pi..Real.pi,
            (H (1 + (r : ℂ) * Complex.exp (I * θ)) *
              (x : ℂ) ^ ((r : ℂ) * Complex.exp (I * θ)) * Complex.exp (I * θ)) *
            Complex.exp (-w * (I * θ)) := by
        ext w
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        have hexp_eq : Complex.exp (I * (1 - w) * θ) =
            Complex.exp (I * θ) * Complex.exp (-w * (I * θ)) := by
          rw [← Complex.exp_add]; congr 1; ring
        rw [hexp_eq]; ring
      rw [heq]
      have hKθ_all : ∀ θ : ℝ, (1 : ℂ) + (r : ℂ) * Complex.exp (I * θ) ∈ K := fun θ ↦ by
        have hn : ‖(r : ℂ) * Complex.exp (I * θ)‖ = r := by
          rw [norm_mul, Complex.norm_of_nonneg hr₀.le, mul_comm I,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        have hre := abs_le.mp ((Complex.abs_re_le_norm _).trans_eq hn)
        have him := abs_le.mp ((Complex.abs_im_le_norm _).trans_eq hn)
        exact ⟨⟨by simp only [add_re, one_re]; linarith [hre.1],
                by simp only [add_re, one_re]; linarith [hre.2]⟩,
               ⟨by simp only [add_im, one_im, zero_add]; linarith [him.1],
                by simp only [add_im, one_im, zero_add]; linarith [him.2]⟩⟩
      have hFcont : ContinuousOn (fun θ : ℝ ↦
          H (1 + (r : ℂ) * Complex.exp (I * θ)) *
            (x : ℂ) ^ ((r : ℂ) * Complex.exp (I * θ)) * Complex.exp (I * θ))
          (Set.Icc (-Real.pi) Real.pi) := by
        refine (((hH_diff.continuousOn.mono hKU).comp (by fun_prop) fun θ _ ↦ hKθ_all θ).mul
          (Continuous.const_cpow (by fun_prop)
            (Or.inl (Complex.ofReal_ne_zero.mpr hx0.ne'))).continuousOn).mul (by fun_prop)
      have hsub2 : Set.uIoc (-Real.pi) Real.pi ⊆ Set.Icc (-Real.pi) Real.pi := by
        rw [Set.uIoc_of_le (by linarith [Real.pi_pos])]; exact Set.Ioc_subset_Icc_self
      refine differentiable_intervalIntegral_mul_cexp
        ((hFcont.mono hsub2).aestronglyMeasurable measurableSet_uIoc)
        (by fun_prop : Continuous fun θ : ℝ ↦ I * (θ : ℂ)).aestronglyMeasurable
        (M_H * x ^ r) Real.pi (by positivity) ?_ ?_
      · intro θ _
        have hn : ‖(r : ℂ) * Complex.exp (I * θ)‖ = r := by
          rw [norm_mul, Complex.norm_of_nonneg hr₀.le, mul_comm I,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        have hre := abs_le.mp ((Complex.abs_re_le_norm _).trans_eq hn)
        have hexp_norm : ‖Complex.exp (I * (θ : ℂ))‖ = 1 := by
          rw [mul_comm I (θ : ℂ), Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, hexp_norm, mul_one]
        exact mul_le_mul (hH_K _ (hKθ_all θ)) (Real.rpow_le_rpow_of_exponent_le hx.le hre.2)
          (by positivity) hMH_nn
      · intro θ hθ
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact abs_le.mpr hθ
    have hform : (fun w : ℂ ↦ Complex.hankelSingularityIntegral ρ H w x) = fun w : ℂ ↦
        Complex.sin (Real.pi * w) / Real.pi *
          (∫ u in r..ρ, H (1 - u) * (u : ℂ) ^ (-w) * (x : ℂ) ^ (-(u : ℂ))) +
        (r : ℂ) ^ (1 - w) / (2 * Real.pi) *
          (∫ θ in -Real.pi..Real.pi,
            H (1 + (r : ℂ) * Complex.exp (I * θ)) *
              (x : ℂ) ^ ((r : ℂ) * Complex.exp (I * θ)) * Complex.exp (I * (1 - w) * θ)) := by
      ext w; simp [Complex.hankelSingularityIntegral_def, hrx]
    rw [hform]
    have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀.ne'
    have hcpow : Differentiable ℂ (fun w : ℂ ↦ (r : ℂ) ^ (1 - w)) :=
      (differentiable_const (1 : ℂ) |>.sub differentiable_id).const_cpow (Or.inl hrne)
    have hsin_d : Differentiable ℂ (fun w : ℂ ↦ Complex.sin ((Real.pi : ℂ) * w) / Real.pi) :=
      ((differentiable_const (Real.pi : ℂ) |>.mul differentiable_id).csin).div_const _
    exact (hsin_d.mul h1).add ((hcpow.div_const _).mul h2)
  -- Apply identity theorem to Φ(w) := LHS(w) - RHS(w)
  let Φ : ℂ → ℂ := fun w ↦
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ t in -T..T, H ((c : ℂ) + t * I) * (((c : ℂ) + t * I) - 1) ^ (-w) *
        (x : ℂ) ^ (((c : ℂ) + t * I) - 1)) -
    (Complex.hankelSingularityIntegral ρ H w x +
      (2 * (Real.pi : ℂ) * I)⁻¹ *
        (∫ σ in (1 - ρ)..c, H ((σ : ℂ) + T * I) * (((σ : ℂ) + T * I) - 1) ^ (-w) *
          (x : ℂ) ^ (((σ : ℂ) + T * I) - 1)) -
      (2 * (Real.pi : ℂ) * I)⁻¹ *
        (∫ σ in (1 - ρ)..c, H ((σ : ℂ) - T * I) * (((σ : ℂ) - T * I) - 1) ^ (-w) *
          (x : ℂ) ^ (((σ : ℂ) - T * I) - 1)) +
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t in -T..T, H (((1 - ρ : ℝ) : ℂ) + t * I) *
          ((((1 - ρ : ℝ) : ℂ) + t * I) - 1) ^ (-w) *
          (x : ℂ) ^ ((((1 - ρ : ℝ) : ℂ) + t * I) - 1)))
  have hΦ_diff : Differentiable ℂ Φ :=
    (hd_right.const_mul _).sub
      (((hd_hankel.add (hd_top.const_mul _)).sub (hd_bot.const_mul _)).add
        (hd_left.const_mul _))
  have hΦ_pos : ∀ β : ℝ, 0 < β → Φ (β : ℂ) = 0 := fun β hβ ↦ by
    dsimp only [Φ]
    rw [Complex.keyhole_hankel_contour_shift hβ hr₀ hrρ hc1 hc2 hρ_half hT hx hr_eq hH_diff,
      sub_self]
  exact sub_eq_zero.mp (eq_zero_of_differentiable_eq_zero_posReal hΦ_diff hΦ_pos α)

/-! ### 3. Uniform Hankel Singularity Expansion -/

private lemma hankelSingularityIntegral_add_aux {ρ : ℝ} (hρ : 0 < ρ) {H₁ H₂ : ℂ → ℂ}
    (h₁ : ContinuousOn H₁ (Metric.closedBall 1 ρ)) (h₂ : ContinuousOn H₂ (Metric.closedBall 1 ρ))
    (z : ℂ) {x : ℝ} (hx : Real.exp (1 / ρ) < x) :
    Complex.hankelSingularityIntegral ρ (fun s ↦ H₁ s + H₂ s) z x =
      Complex.hankelSingularityIntegral ρ H₁ z x + Complex.hankelSingularityIntegral ρ H₂ z x := by
  have hx0 : 0 < x := (Real.exp_pos _).trans hx
  have hL_gt : 1 / ρ < Real.log x := by
    rwa [← Real.log_exp (1 / ρ), Real.log_lt_log_iff (Real.exp_pos _) hx0]
  have hL_pos : 0 < Real.log x := (one_div_pos.mpr hρ).trans hL_gt
  have hrx_le : (Real.log x)⁻¹ ≤ ρ := by
    rw [inv_le_comm₀ hL_pos hρ]; exact one_div ρ ▸ hL_gt.le
  have hrx_pos : 0 < (Real.log x)⁻¹ := inv_pos.mpr hL_pos
  have hint_ray : ∀ {F : ℂ → ℂ}, ContinuousOn F (Metric.closedBall 1 ρ) →
      IntervalIntegrable (fun u : ℝ ↦ F (1 - u) * (u : ℂ) ^ (-z) * (x : ℂ) ^ (-(u : ℂ)))
        volume (Real.log x)⁻¹ ρ := fun hF ↦ by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hrx_le]
    refine ((hF.comp (by fun_prop) fun u hu ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (hrx_pos.le.trans hu.1)]
      exact hu.2).mul ?_).mul ?_
    · exact (Complex.continuous_ofReal.continuousOn.cpow continuousOn_const fun u hu ↦
        Or.inl (by simpa using hrx_pos.trans_le hu.1))
    · exact (Continuous.const_cpow (by fun_prop)
        (Or.inl (Complex.ofReal_ne_zero.mpr hx0.ne'))).continuousOn
  have hint_circ : ∀ {F : ℂ → ℂ}, ContinuousOn F (Metric.closedBall 1 ρ) →
      IntervalIntegrable (fun θ : ℝ ↦ F (1 + (((Real.log x)⁻¹ : ℝ) : ℂ) * Complex.exp (I * θ)) *
        (x : ℂ) ^ ((((Real.log x)⁻¹ : ℝ) : ℂ) * Complex.exp (I * θ)) *
          Complex.exp (I * (1 - z) * θ)) volume (-Real.pi) Real.pi := fun hF ↦ by
    refine ContinuousOn.intervalIntegrable ?_
    refine ((hF.comp (by fun_prop) fun θ _ ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
        Complex.norm_of_nonneg hrx_pos.le, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hrx_le).mul ?_).mul (by fun_prop)
    exact (Continuous.const_cpow (by fun_prop)
      (Or.inl (Complex.ofReal_ne_zero.mpr hx0.ne'))).continuousOn
  simp only [Complex.hankelSingularityIntegral_def, add_mul]
  rw [intervalIntegral.integral_add (hint_ray h₁) (hint_ray h₂),
    intervalIntegral.integral_add (hint_circ h₁) (hint_circ h₂)]
  ring

private lemma hankelSingularityIntegral_sum_add_aux {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) (a : ℕ → ℂ)
    {R : ℂ → ℂ} (hR : ContinuousOn R (Metric.closedBall 1 ρ)) (z : ℂ) {x : ℝ}
    (hx : Real.exp (1 / ρ) < x) :
    Complex.hankelSingularityIntegral ρ (fun s ↦ (∑ k ∈ Finset.range n, a k * (s - 1) ^ k) + R s)
        z x =
      (∑ k ∈ Finset.range n,
        a k * Complex.hankelSingularityIntegral ρ (fun s ↦ (s - 1) ^ k) z x) +
        Complex.hankelSingularityIntegral ρ R z x := by
  rw [hankelSingularityIntegral_add_aux hρ (by fun_prop) hR z hx]; congr 1
  induction n with
  | zero => simp [Complex.hankelSingularityIntegral_def]
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    rw [hankelSingularityIntegral_add_aux hρ (by fun_prop) (by fun_prop) z hx, ih]; congr 1
    rw [Complex.hankelSingularityIntegral_def, Complex.hankelSingularityIntegral_def]
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul]; ring

private lemma norm_taylor_remainder_closedBall_le {ρ M_J : ℝ} {N : ℕ} (hρ : 0 < ρ)
    {H : ℂ → ℂ} (hH : AnalyticOnNhd ℂ H (Metric.closedBall (1 : ℂ) ρ))
    (hderiv : ∀ w ∈ Metric.closedBall (1 : ℂ) ρ, ‖iteratedDeriv (N + 1) H w‖ ≤ M_J)
    {s : ℂ} (hs : s ∈ Metric.closedBall (1 : ℂ) ρ) :
    ‖H s - ∑ k ∈ Finset.range (N + 1),
        iteratedDeriv k H 1 / (k.factorial : ℂ) * (s - 1) ^ k‖ ≤
      M_J / (N.factorial : ℝ) * ‖s - 1‖ ^ (N + 1) := by
  have hconv : Convex ℝ (Metric.closedBall (1 : ℂ) ρ) := convex_closedBall 1 ρ
  have h1 : (1 : ℂ) ∈ Metric.closedBall (1 : ℂ) ρ := Metric.mem_closedBall_self hρ.le
  -- Parameterize the segment γ(t) = 1 + t • (s - 1) on [0, 1] and use real Taylor theorem
  let γ : ℝ → ℂ := fun t ↦ 1 + (t : ℂ) * (s - 1)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.closedBall (1 : ℂ) ρ := fun t ht ↦ by
    have hsmul : (1 - t) • (1 : ℂ) + t • s = γ t := by
      simp only [γ, Complex.real_smul]; push_cast; ring
    rw [← hsmul]
    exact hconv h1 hs (by linarith [ht.2]) ht.1 (by ring)
  have hγ_deriv : ∀ k : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin k (H ∘ γ) (Set.Icc 0 1) t =
        iteratedDeriv k H (γ t) * (s - 1) ^ k := by
    intro k
    induction k with
    | zero => intro t _; simp [γ]
    | succ k ih =>
      intro t ht
      rw [iteratedDerivWithin_succ,
        derivWithin_congr (fun u hu ↦ ih u hu) (ih t ht)]
      have hHdiff : DifferentiableAt ℂ (iteratedDeriv k H) (γ t) := by
        have hc : ContDiffAt ℂ ((k + 1 : ℕ) : WithTop ℕ∞) H (γ t) :=
          (hH (γ t) (hγ_mem t ht)).contDiffAt
        have hd := hc.differentiableWithinAt_iteratedDerivWithin
          (m := k) (Nat.cast_lt.mpr k.lt_succ_self) (by simp [uniqueDiffOn_univ])
        rw [differentiableWithinAt_univ] at hd
        simpa only [iteratedDerivWithin_univ] using hd
      have hstep : HasDerivAt (fun u : ℝ ↦ iteratedDeriv k H (γ u) * (s - 1) ^ k)
          ((deriv (iteratedDeriv k H) (γ t) * (s - 1)) * (s - 1) ^ k) t := by
        have hγd : HasDerivAt γ (s - 1) t := by
          have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
          simpa [γ] using (h1.mul_const (s - 1)).const_add 1
        have hc : HasDerivAt (fun u : ℝ ↦ iteratedDeriv k H (γ u))
            (deriv (iteratedDeriv k H) (γ t) * (s - 1)) t := by
          simpa [Function.comp_def, smul_eq_mul, mul_comm] using
            (hHdiff.hasDerivAt.scomp t hγd)
        exact hc.mul_const ((s - 1) ^ k)
      have huniq : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) t :=
        uniqueDiffOn_Icc_zero_one t ht
      rw [hstep.hasDerivWithinAt.derivWithin huniq, ← iteratedDeriv_succ, pow_succ]; ring
  have hcont : ContDiffOn ℝ (N + 1) (H ∘ γ) (Set.Icc 0 1) := by
    have hH_smooth : ContDiffOn ℝ (N + 1) H (Metric.closedBall (1 : ℂ) ρ) :=
      ((hH.contDiffOn_of_completeSpace (n := (N + 1 : ℕ))).restrict_scalars ℝ)
    have hγ_smooth : ContDiffOn ℝ (N + 1) γ (Set.Icc 0 1) := by
      have : ContDiff ℝ (N + 1) γ :=
        contDiff_const.add ((Complex.ofRealCLM.contDiff.of_le le_top).mul contDiff_const)
      exact this.contDiffOn
    exact hH_smooth.comp hγ_smooth hγ_mem
  have hsub := taylor_mean_remainder_bound (f := H ∘ γ) (a := 0) (b := 1) (x := 1) (n := N)
    (C := M_J * ‖s - 1‖ ^ (N + 1)) hcont ⟨zero_le_one, le_rfl⟩ fun t ht ↦ by
      rw [hγ_deriv (N + 1) t ht, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (hderiv (γ t) (hγ_mem t ht)) (by positivity)
  have hγ1 : (H ∘ γ) 1 = H s := by simp [γ]
  have hpoly : ∀ n : ℕ, taylorWithinEval (H ∘ γ) n (Set.Icc 0 1) 0 1 =
      ∑ k ∈ Finset.range (n + 1), iteratedDeriv k H 1 / (k.factorial : ℂ) * (s - 1) ^ k := by
    intro n
    induction n with
    | zero =>
      simp [taylorWithinEval, taylorWithin, taylorCoeffWithin, γ]
    | succ n ih =>
      rw [taylorWithinEval_succ, ih, Finset.sum_range_succ _ (n + 1),
        hγ_deriv (n + 1) 0 ⟨le_rfl, zero_le_one⟩]
      congr 1
      simp only [sub_zero, one_pow, mul_one, γ, ofReal_zero, zero_mul, add_zero, Complex.real_smul,
        Nat.factorial_succ, div_eq_mul_inv]
      push_cast
      ring
  rw [hγ1, hpoly N] at hsub
  refine hsub.trans_eq ?_
  rw [sub_zero, one_pow, mul_one, mul_div_right_comm]

/-- Uniform Selberg--Delange Hankel singularity expansion with explicit dependence on
`‖z‖ ≤ B`, the $(N + 1)$-st derivative bound `M_J` on `closedBall 1 ρ`, the Taylor coefficients
at $1$, and the exponential truncation factor `exp(-(ρ * log x) / 2)`. -/
theorem uniform_norm_hankelSingularityIntegral_sub_sum_le (B : ℝ) (hB : 0 ≤ B) (N : ℕ) :
    ∃ C_rem C_trunc : ℝ, 0 < C_rem ∧ 0 < C_trunc ∧
      ∀ {ρ M_J : ℝ} {H : ℂ → ℂ} {z : ℂ} {x : ℝ},
        0 < ρ → 0 ≤ M_J → ‖z‖ ≤ B →
        AnalyticOnNhd ℂ H (Metric.closedBall (1 : ℂ) ρ) →
        (∀ w ∈ Metric.closedBall (1 : ℂ) ρ, ‖iteratedDeriv (N + 1) H w‖ ≤ M_J) →
        max 2 (Real.exp (2 / ρ)) ≤ x →
        ‖Complex.hankelSingularityIntegral ρ H z x -
            (Real.log x : ℂ) ^ (z - 1) *
              ∑ k ∈ Finset.range (N + 1),
                iteratedDeriv k H 1 / ((k.factorial : ℂ) * Complex.Gamma (z - k)) *
                  ((Real.log x : ℂ) ^ k)⁻¹‖ ≤
          C_rem * M_J * (Real.log x) ^ (z.re - (N : ℝ) - 2) +
            C_trunc * Real.exp (-(ρ * Real.log x) / 2) *
              ∑ k ∈ Finset.range (N + 1),
                (‖iteratedDeriv k H 1‖ / (k.factorial : ℝ)) *
                  (Real.log x) ^ (z.re - 1 - (k : ℝ)) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    Complex.exists_norm_inv_Gamma_sub_hankelTruncIntegral_le (B + N) (by positivity)
  let I_tail : ℝ := ∫ t in Set.Ici (1 : ℝ), Real.exp (-t) * t ^ ((N : ℝ) + 1 + B)
  have hItail_nn : 0 ≤ I_tail := setIntegral_nonneg measurableSet_Ici fun t ht ↦
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (zero_le_one.trans ht) _)
  let C_rem : ℝ := (Real.exp (Real.pi * B) / Real.pi * I_tail +
    Real.exp (1 + (1 + B) * Real.pi)) / (N.factorial : ℝ) + 1
  refine ⟨C_rem, C₁, by positivity, hC₁_pos, fun {ρ M_J H z x} hρ hMJ hzB hH hderiv hx ↦ ?_⟩
  have hx_gt : Real.exp (1 / ρ) < x :=
    (Real.exp_lt_exp.mpr (div_lt_div_of_pos_right one_lt_two hρ)).trans_le
      ((le_max_right _ _).trans hx)
  have hx0 : 0 < x := (Real.exp_pos _).trans hx_gt
  have hL_gt : 1 / ρ < Real.log x := by
    rwa [← Real.log_exp (1 / ρ), Real.log_lt_log_iff (Real.exp_pos _) hx0]
  have hL_pos : 0 < Real.log x := (one_div_pos.mpr hρ).trans hL_gt
  have hrx_le : (Real.log x)⁻¹ ≤ ρ := by
    rw [inv_le_comm₀ hL_pos hρ]; exact one_div ρ ▸ hL_gt.le
  have h1ρL : 1 ≤ ρ * Real.log x := by linarith [(div_lt_iff₀' hρ).mp hL_gt]
  set L : ℝ := Real.log x with hL_def
  have hL_ne : L ≠ 0 := hL_pos.ne'
  have hLc_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL_ne
  let a : ℕ → ℂ := fun k ↦ iteratedDeriv k H 1 / (k.factorial : ℂ)
  let R : ℂ → ℂ := fun s ↦ H s - ∑ k ∈ Finset.range (N + 1), a k * (s - 1) ^ k
  have hH_decomp : ∀ s, H s = (∑ k ∈ Finset.range (N + 1), a k * (s - 1) ^ k) + R s :=
    fun s ↦ by dsimp only [R]; ring
  have hR_cont : ContinuousOn R (Metric.closedBall 1 ρ) :=
    hH.continuousOn.sub (by fun_prop)
  have hR_bd : ∀ s ∈ Metric.closedBall (1 : ℂ) ρ,
      ‖R s‖ ≤ (M_J / (N.factorial : ℝ)) * ‖s - 1‖ ^ (N + 1) := fun s hs ↦
    norm_taylor_remainder_closedBall_le hρ hH hderiv hs
  have hdecomp := funext hH_decomp ▸
    hankelSingularityIntegral_sum_add_aux hρ (N + 1) a hR_cont z hx_gt
  rw [hdecomp, Finset.mul_sum, add_sub_right_comm, ← Finset.sum_sub_distrib]
  -- Bound the polynomial truncation part
  have hpoly : ‖∑ k ∈ Finset.range (N + 1),
      (a k * Complex.hankelSingularityIntegral ρ (fun s ↦ (s - 1) ^ k) z x -
        (L : ℂ) ^ (z - 1) *
          (iteratedDeriv k H 1 / ((k.factorial : ℂ) * Complex.Gamma (z - k)) *
            ((L : ℂ) ^ k)⁻¹))‖ ≤
      C₁ * Real.exp (-(ρ * L) / 2) *
        ∑ k ∈ Finset.range (N + 1),
          (‖iteratedDeriv k H 1‖ / (k.factorial : ℝ)) * L ^ (z.re - 1 - (k : ℝ)) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    have hL_pow : (L : ℂ) ^ (z - 1) * ((L : ℂ) ^ k)⁻¹ = (L : ℂ) ^ (z - 1 - k) := by
      rw [← Complex.cpow_natCast (L : ℂ) k, ← Complex.cpow_neg, ← Complex.cpow_add _ _ hLc_ne]
      congr 1
    have hterm_eq : a k * Complex.hankelSingularityIntegral ρ (fun s ↦ (s - 1) ^ k) z x -
        (L : ℂ) ^ (z - 1) *
          (iteratedDeriv k H 1 / ((k.factorial : ℂ) * Complex.Gamma (z - k)) *
            ((L : ℂ) ^ k)⁻¹) =
        a k * (L : ℂ) ^ (z - 1 - k) *
          (Complex.hankelTruncIntegral 1 (ρ * L) (z - k) - (Complex.Gamma (z - k))⁻¹) := by
      rw [Complex.hankelSingularityIntegral_sub_one_pow hρ k z hx_gt, div_mul_eq_div_div,
        div_eq_mul_inv _ (Complex.Gamma (z - k))]
      dsimp only [a]
      linear_combination -(iteratedDeriv k H 1 / (k.factorial : ℂ) *
        (Complex.Gamma (z - k))⁻¹) * hL_pow
    rw [hterm_eq, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hL_pos,
      show (z - 1 - (k : ℂ)).re = z.re - 1 - k by simp]
    have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hzk : ‖z - k‖ ≤ B + N := by
      calc ‖z - k‖ ≤ ‖z‖ + ‖(k : ℂ)‖ := norm_sub_le z (k : ℂ)
        _ = ‖z‖ + (k : ℝ) := by rw [Complex.norm_natCast]
        _ ≤ B + N := add_le_add hzB (Nat.cast_le.mpr hk_le)
    have htr : ‖Complex.hankelTruncIntegral 1 (ρ * L) (z - k) - (Complex.Gamma (z - k))⁻¹‖ ≤
        C₁ * Real.exp (-(ρ * L) / 2) := by
      rw [norm_sub_rev]; exact hC₁ (z - k) hzk 1 (ρ * L) zero_lt_one h1ρL h1ρL
    have hak : ‖a k‖ = ‖iteratedDeriv k H 1‖ / (k.factorial : ℝ) := by
      dsimp only [a]; rw [norm_div, Complex.norm_natCast]
    rw [hak]
    calc (‖iteratedDeriv k H 1‖ / (k.factorial : ℝ)) * L ^ (z.re - 1 - k) *
          ‖Complex.hankelTruncIntegral 1 (ρ * L) (z - k) - (Complex.Gamma (z - k))⁻¹‖
      _ ≤ (‖iteratedDeriv k H 1‖ / (k.factorial : ℝ)) * L ^ (z.re - 1 - k) *
          (C₁ * Real.exp (-(ρ * L) / 2)) := by gcongr
      _ = C₁ * Real.exp (-(ρ * L) / 2) *
          ((‖iteratedDeriv k H 1‖ / (k.factorial : ℝ)) * L ^ (z.re - 1 - k)) := by ring
  -- Bound the remainder integral `hankelSingularityIntegral ρ R z x`
  have hrem : ‖Complex.hankelSingularityIntegral ρ R z x‖ ≤
      C_rem * M_J * L ^ (z.re - (N : ℝ) - 2) := by
    let M₀ : ℝ := M_J / (N.factorial : ℝ)
    have hM₀_nn : 0 ≤ M₀ := by positivity
    have hrx_pos : 0 < L⁻¹ := inv_pos.mpr hL_pos
    set s_exp : ℝ := (N : ℝ) + 1 - z.re
    have hsin_le : ‖Complex.sin (Real.pi * z)‖ ≤ Real.exp (Real.pi * B) := by
      rw [Complex.sin]
      have h1 : ‖Complex.exp (-(Real.pi * z) * I)‖ ≤ Real.exp (Real.pi * B) := by
        rw [Complex.norm_exp]
        refine Real.exp_le_exp.mpr ?_
        calc (-(Real.pi * z) * I).re ≤ ‖-(Real.pi * z) * I‖ := Complex.re_le_norm _
          _ = Real.pi * ‖z‖ := by simp [abs_of_pos Real.pi_pos]
          _ ≤ Real.pi * B := mul_le_mul_of_nonneg_left hzB Real.pi_pos.le
      have h2 : ‖Complex.exp (Real.pi * z * I)‖ ≤ Real.exp (Real.pi * B) := by
        rw [Complex.norm_exp]
        refine Real.exp_le_exp.mpr ?_
        calc (Real.pi * z * I).re ≤ ‖Real.pi * z * I‖ := Complex.re_le_norm _
          _ = Real.pi * ‖z‖ := by simp [abs_of_pos Real.pi_pos]
          _ ≤ Real.pi * B := mul_le_mul_of_nonneg_left hzB Real.pi_pos.le
      rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
      calc ‖Complex.exp (-(Real.pi * z) * I) - Complex.exp (Real.pi * z * I)‖ / 2
        _ ≤ (‖Complex.exp (-(Real.pi * z) * I)‖ + ‖Complex.exp (Real.pi * z * I)‖) / 2 :=
            div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num)
        _ ≤ (Real.exp (Real.pi * B) + Real.exp (Real.pi * B)) / 2 := by linarith
        _ = Real.exp (Real.pi * B) := by ring
    have hray : ‖Complex.sin (Real.pi * z) / Real.pi *
        (∫ u in L⁻¹..ρ, R (1 - u) * (u : ℂ) ^ (-z) * (x : ℂ) ^ (-(u : ℂ)))‖ ≤
        M₀ * (Real.exp (Real.pi * B) / Real.pi * I_tail) * L ^ (z.re - (N : ℝ) - 2) := by
      rw [norm_mul, norm_div, Complex.norm_of_nonneg Real.pi_pos.le]
      have hint_bd : ‖∫ u in L⁻¹..ρ, R (1 - u) * (u : ℂ) ^ (-z) * (x : ℂ) ^ (-(u : ℂ))‖ ≤
          M₀ * I_tail * L ^ (z.re - (N : ℝ) - 2) := by
        refine (intervalIntegral.norm_integral_le_of_norm_le hrx_le
          (g := fun u ↦ M₀ * (Real.exp (-(L * u)) * u ^ s_exp))
          (Eventually.of_forall fun u hu ↦ ?_) ?_).trans ?_
        · have hu_pos : 0 < u := hrx_pos.trans hu.1
          have hRu : ‖R (1 - u)‖ ≤ M₀ * u ^ (N + 1) := by
            simpa [sub_sub_cancel_left, norm_neg, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos hu_pos] using hR_bd (1 - u) (by
                rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg,
                  Complex.norm_real, Real.norm_of_nonneg hu_pos.le]
                exact hu.2)
          have hxu : ‖(x : ℂ) ^ (-(u : ℂ))‖ = Real.exp (-(L * u)) := by
            rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, neg_re, ofReal_re,
              Real.rpow_def_of_pos hx0, ← hL_def]; ring_nf
          have hu_pow : (u ^ (N + 1) : ℝ) * u ^ (-z.re) = u ^ s_exp := by
            rw [← Real.rpow_natCast u (N + 1), ← Real.rpow_add hu_pos]
            dsimp only [s_exp]; push_cast; ring_nf
          rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos, neg_re, hxu]
          exact (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hRu (Real.rpow_nonneg hu_pos.le _))
            (Real.exp_pos _).le).trans_eq (by rw [← hu_pow]; ring)
        · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hrx_le]
          exact (ContinuousOn.integrableOn_Icc (continuousOn_const.mul
            ((Continuous.continuousOn (by fun_prop)).mul
              (continuousOn_id.rpow_const fun _ hu ↦ Or.inl (hrx_pos.trans_le hu.1).ne')))).mono_set
            Ioc_subset_Icc_self
        · rw [intervalIntegral.integral_const_mul]
          have h_sub := intervalIntegral.integral_comp_mul_left
            (fun t : ℝ ↦ Real.exp (-t) * t ^ s_exp) hL_ne (a := L⁻¹) (b := ρ)
          rw [mul_inv_cancel₀ hL_ne, mul_comm L ρ, smul_eq_mul] at h_sub
          have h_eq : (∫ u in L⁻¹..ρ, Real.exp (-(L * u)) * u ^ s_exp) =
              L ^ (z.re - (N : ℝ) - 2) * ∫ t in (1 : ℝ)..(ρ * L), Real.exp (-t) * t ^ s_exp := by
            trans L ^ (-s_exp) * ∫ u in L⁻¹..ρ, Real.exp (-(L * u)) * (L * u) ^ s_exp
            · rw [← intervalIntegral.integral_const_mul]
              refine intervalIntegral.integral_congr fun u hu ↦ ?_
              rw [Set.uIcc_of_le hrx_le] at hu
              have hL0 : L ^ (-s_exp) * L ^ s_exp = 1 := by
                rw [← Real.rpow_add hL_pos, neg_add_cancel, Real.rpow_zero]
              rw [Real.mul_rpow hL_pos.le (hrx_pos.trans_le hu.1).le]
              linear_combination -(Real.exp (-(L * u)) * u ^ s_exp) * hL0
            · rw [h_sub, ← mul_assoc]; congr 1
              rw [← Real.rpow_neg_one L, ← Real.rpow_add hL_pos]; dsimp only [s_exp]; congr 1; ring
          have hI_dom : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ ((N : ℝ) + 1 + B))
              (Set.Ici 1) := by
            have h1 := Complex.integrableOn_exp_neg_mul_cpow_Ici zero_lt_one
              (-(((N : ℝ) + 1 + B : ℝ) : ℂ))
            exact IntegrableOn.congr_fun h1.norm (fun t ht ↦ by
              have ht0 : 0 < t := zero_lt_one.trans_le ht
              rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, neg_neg,
                Complex.norm_cpow_eq_rpow_re_of_pos ht0, ofReal_re]) measurableSet_Ici
          have h_le_tail : (∫ t in (1 : ℝ)..(ρ * L), Real.exp (-t) * t ^ s_exp) ≤ I_tail := by
            rw [intervalIntegral.integral_of_le h1ρL]
            have hmono1 : (∫ t in Set.Ioc 1 (ρ * L), Real.exp (-t) * t ^ s_exp) ≤
                ∫ t in Set.Ioc 1 (ρ * L), Real.exp (-t) * t ^ ((N : ℝ) + 1 + B) := by
              refine setIntegral_mono_on ?_
                (hI_dom.mono_set (fun t ht ↦ ht.1.le)) measurableSet_Ioc fun t ht ↦ ?_
              · have hcont_rpow : ContinuousOn (fun t : ℝ ↦ Real.exp (-t) * t ^ s_exp)
                    (Set.Icc 1 (ρ * L)) :=
                  (Continuous.continuousOn (by fun_prop)).mul
                    (continuousOn_id.rpow_const fun u hu ↦ Or.inl (zero_lt_one.trans_le hu.1).ne')
                exact hcont_rpow.integrableOn_Icc.mono_set Ioc_subset_Icc_self
              · refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht.1.le ?_)
                  (Real.exp_pos _).le
                have := Complex.abs_re_le_norm z
                linarith [neg_abs_le z.re]
            exact hmono1.trans (setIntegral_mono_set hI_dom
              (by filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
                  exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (zero_le_one.trans ht) _))
              (Eventually.of_forall fun t (ht : t ∈ Set.Ioc 1 (ρ * L)) ↦ ht.1.le))
          rw [h_eq]
          exact (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h_le_tail (Real.rpow_nonneg hL_pos.le _)) hM₀_nn).trans_eq
            (by ring)
      calc ‖Complex.sin (Real.pi * z)‖ / Real.pi *
            ‖∫ u in L⁻¹..ρ, R (1 - u) * (u : ℂ) ^ (-z) * (x : ℂ) ^ (-(u : ℂ))‖
        _ ≤ (Real.exp (Real.pi * B) / Real.pi) * (M₀ * I_tail * L ^ (z.re - (N : ℝ) - 2)) :=
            mul_le_mul (div_le_div_of_nonneg_right hsin_le Real.pi_pos.le) hint_bd (norm_nonneg _)
              (by positivity)
        _ = M₀ * (Real.exp (Real.pi * B) / Real.pi * I_tail) * L ^ (z.re - (N : ℝ) - 2) := by ring
    have hcirc : ‖((L⁻¹ : ℝ) : ℂ) ^ (1 - z) / (2 * Real.pi) *
        (∫ θ in -Real.pi..Real.pi,
          R (1 + ((L⁻¹ : ℝ) : ℂ) * Complex.exp (I * θ)) *
            (x : ℂ) ^ (((L⁻¹ : ℝ) : ℂ) * Complex.exp (I * θ)) *
            Complex.exp (I * (1 - z) * θ))‖ ≤
        M₀ * Real.exp (1 + (1 + B) * Real.pi) * L ^ (z.re - (N : ℝ) - 2) := by
      have h2pi_norm : ‖(2 * (Real.pi : ℂ))‖ = 2 * Real.pi := by
        rw [norm_mul, Complex.norm_ofNat, Complex.norm_of_nonneg Real.pi_pos.le]
      rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hrx_pos, h2pi_norm]
      have hint_c : ‖∫ θ in -Real.pi..Real.pi,
          R (1 + ((L⁻¹ : ℝ) : ℂ) * Complex.exp (I * θ)) *
            (x : ℂ) ^ (((L⁻¹ : ℝ) : ℂ) * Complex.exp (I * θ)) *
            Complex.exp (I * (1 - z) * θ)‖ ≤
          M₀ * (L⁻¹) ^ (N + 1) * Real.exp (1 + (1 + B) * Real.pi) * (2 * Real.pi) := by
        refine (intervalIntegral.norm_integral_le_of_norm_le_const
          (C := M₀ * (L⁻¹) ^ (N + 1) * Real.exp (1 + (1 + B) * Real.pi))
          fun θ hθ ↦ ?_).trans_eq ?_
        · rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hθ
          have hnorm_sub : ‖(1 : ℂ) + ((L⁻¹ : ℝ) : ℂ) * Complex.exp (I * θ) - 1‖ = L⁻¹ := by
            rw [add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hrx_pos.le,
              mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]
          have hmem_c : (1 : ℂ) + ((L⁻¹ : ℝ) : ℂ) * Complex.exp (I * θ) ∈
              Metric.closedBall (1 : ℂ) ρ := by
            rw [Metric.mem_closedBall, dist_eq_norm, hnorm_sub]; exact hrx_le
          have hRθ : ‖R (1 + ((L⁻¹ : ℝ) : ℂ) * Complex.exp (I * θ))‖ ≤ M₀ * (L⁻¹) ^ (N + 1) :=
            (hR_bd _ hmem_c).trans_eq (by rw [hnorm_sub])
          have hxθ : (x : ℂ) ^ (((L⁻¹ : ℝ) : ℂ) * Complex.exp (I * θ)) =
              Complex.exp (Complex.exp (I * θ)) := by
            rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx0.ne'),
              ← Complex.ofReal_log hx0.le, ← hL_def, ← mul_assoc, ← ofReal_mul,
              mul_inv_cancel₀ hL_ne, ofReal_one, one_mul]
          have hexp1 : ‖Complex.exp (Complex.exp (I * θ))‖ ≤ Real.exp 1 := by
            rw [Complex.norm_exp]
            refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans_eq ?_)
            rw [mul_comm I, Complex.norm_exp_ofReal_mul_I]
          have hexp2 : ‖Complex.exp (I * (1 - z) * θ)‖ ≤ Real.exp ((1 + B) * Real.pi) := by
            rw [Complex.norm_exp]
            refine Real.exp_le_exp.mpr ?_
            calc (I * (1 - z) * θ).re ≤ ‖I * (1 - z) * θ‖ := Complex.re_le_norm _
              _ = ‖1 - z‖ * |θ| := by
                  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                    Real.norm_eq_abs]
              _ ≤ (1 + B) * Real.pi := mul_le_mul ((norm_sub_le 1 z).trans (by simp [hzB]))
                  (abs_le.mpr ⟨hθ.1.le, hθ.2⟩) (abs_nonneg _) (by positivity)
          rw [hxθ, norm_mul, norm_mul]
          calc ‖R (1 + ((L⁻¹ : ℝ) : ℂ) * Complex.exp (I * θ))‖ *
                ‖Complex.exp (Complex.exp (I * θ))‖ * ‖Complex.exp (I * (1 - z) * θ)‖
            _ ≤ (M₀ * (L⁻¹) ^ (N + 1)) * Real.exp 1 * Real.exp ((1 + B) * Real.pi) :=
                mul_le_mul (mul_le_mul hRθ hexp1 (norm_nonneg _) (by positivity)) hexp2
                  (norm_nonneg _) (by positivity)
            _ = M₀ * (L⁻¹) ^ (N + 1) * Real.exp (1 + (1 + B) * Real.pi) := by
                rw [Real.exp_add]; ring
        · rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, abs_of_pos (by positivity)]
      have hL_rpow : (L⁻¹) ^ (1 - z).re * (L⁻¹) ^ (N + 1) = L ^ (z.re - (N : ℝ) - 2) := by
        rw [sub_re, one_re, Real.inv_rpow hL_pos.le, ← Real.rpow_neg hL_pos.le, inv_pow,
          ← Real.rpow_natCast L (N + 1), ← Real.rpow_neg hL_pos.le, ← Real.rpow_add hL_pos]
        congr 1; push_cast; ring
      have hpi2 : (0 : ℝ) < 2 * Real.pi := by positivity
      calc (L⁻¹) ^ (1 - z).re / (2 * Real.pi) *
            ‖∫ θ in -Real.pi..Real.pi,
              R (1 + ((L⁻¹ : ℝ) : ℂ) * Complex.exp (I * θ)) *
                (x : ℂ) ^ (((L⁻¹ : ℝ) : ℂ) * Complex.exp (I * θ)) *
                Complex.exp (I * (1 - z) * θ)‖
        _ ≤ (L⁻¹) ^ (1 - z).re / (2 * Real.pi) *
            (M₀ * (L⁻¹) ^ (N + 1) * Real.exp (1 + (1 + B) * Real.pi) * (2 * Real.pi)) :=
            mul_le_mul_of_nonneg_left hint_c (by positivity)
        _ = M₀ * Real.exp (1 + (1 + B) * Real.pi) * ((L⁻¹) ^ (1 - z).re * (L⁻¹) ^ (N + 1)) := by
            field_simp [hpi2.ne']
        _ = M₀ * Real.exp (1 + (1 + B) * Real.pi) * L ^ (z.re - (N : ℝ) - 2) := by rw [hL_rpow]
    rw [Complex.hankelSingularityIntegral_def, ← hL_def]
    calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ M₀ * (Real.exp (Real.pi * B) / Real.pi * I_tail) * L ^ (z.re - (N : ℝ) - 2) +
          M₀ * Real.exp (1 + (1 + B) * Real.pi) * L ^ (z.re - (N : ℝ) - 2) := add_le_add hray hcirc
      _ ≤ C_rem * M_J * L ^ (z.re - (N : ℝ) - 2) := by
          have hLnn : 0 ≤ L ^ (z.re - (N : ℝ) - 2) := Real.rpow_nonneg hL_pos.le _
          have hsum_eq :
              M₀ * (Real.exp (Real.pi * B) / Real.pi * I_tail) * L ^ (z.re - (N : ℝ) - 2) +
                M₀ * Real.exp (1 + (1 + B) * Real.pi) * L ^ (z.re - (N : ℝ) - 2) =
              ((Real.exp (Real.pi * B) / Real.pi * I_tail +
                Real.exp (1 + (1 + B) * Real.pi)) / (N.factorial : ℝ)) *
                M_J * L ^ (z.re - (N : ℝ) - 2) := by
            dsimp only [M₀]; ring
          rw [hsum_eq]
          dsimp only [C_rem]
          nlinarith [mul_nonneg hMJ hLnn]
  exact (norm_add_le _ _).trans (by linarith)

end PaperLib
