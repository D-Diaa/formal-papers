module

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Probability.GaussianTail.TaylorBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Moments.Basic
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Gaussian Lattice Sums, Coverage Ratios, and Isotropic Ball Tails

This module provides reusable analytic bounds for discrete Gaussian lattice sums and isotropic
Gaussian ball complements:

1. **1D unimodal sum-integral comparison**: for a continuous nonnegative function $f \colon
   \mathbb{R} \to \mathbb{R}$ unimodal at $x_0$ (monotone on $(-\infty, x_0]$ and antitone on
   $[x_0, \infty)$), lattice spacing $\Delta > 0$, and integer endpoints $a \le b$, the Riemann
   sum $\Delta \sum_{k=a}^b f(y_0 + k\Delta)$ differs from the interval integral
   $\int_{y_0 + a\Delta}^{y_0 + b\Delta} f(t)\,\mathrm{d}t$ by at most $\Delta f(x_0)$.
2. **1D Gaussian lattice sums**: for `gaussianLatticeSum1D`, we derive the exact interval integral
   identity in terms of `gaussianQ`, the two-sided error bound with amplitude
   $\Delta \sqrt{\beta / (2\pi)}$, the global upper bound, and the padded interior lower bound.
3. **$d$-dimensional Gaussian lattice sums and log-ratio bounds**: for `gaussianLatticeSum` on
   `EuclideanSpace ℝ (Fin d)`, we prove exact coordinatewise factorization, global upper bounds,
   padded interior lower bounds, and the sharp logarithmic ratio bound
   $\log(S(z_1)/S(z_2)) \le 5 d (\sqrt{\beta \Delta^2 / \pi} +
   e^{-9/2} / (N_p \sqrt{\pi \beta \Delta^2}))$ under $\beta\Delta^2 \le 1$ and
   $N_p \ge 3 / \sqrt{\beta\Delta^2}$.
4. **Laurent–Massart chi-squared upper tail and isotropic Gaussian ball complement**: via the
   exact standard-normal squared MGF $\int e^{t x^2}\,\mathrm{d}\mathcal{N}(0, 1) =
   (1 - 2t)^{-1/2}$ and the elementary logarithmic bound $-\frac{1}{2}\log(1 - 2t) - t \le
   t^2 / (1 - 2t)$ on $[0, 1/2)$, we prove the Laurent–Massart tail inequality on `Fin d → ℝ`
   and `EuclideanSpace ℝ (Fin d)`, and deduce the isotropic ball-complement tail bound
   $\mathbb{P}(\|X\| > \frac{3}{4} r) \le e^{-\beta r^2 / 32}$ whenever $d \le \beta r^2 / 4$.
5. **Non-vacuity witnesses**: explicit $d = 1$ witnesses realizing the lattice coverage ratio and
   the Laurent–Massart tail bound.

## Main declarations

- `ProbabilityTheory.sum_mul_le_intervalIntegral_add_of_unimodal`,
  `ProbabilityTheory.intervalIntegral_le_sum_mul_add_of_unimodal`,
  `ProbabilityTheory.abs_mul_sum_sub_intervalIntegral_le_of_unimodal`: 1D unimodal sum-integral
  comparison.
- `ProbabilityTheory.gaussianLatticeSum1D`, `ProbabilityTheory.gaussianLatticeSum1D_def`,
  `ProbabilityTheory.gaussianLatticeSum1D_nonneg`, `ProbabilityTheory.gaussianLatticeSum1D_pos`,
  `ProbabilityTheory.intervalIntegral_gaussianDensity1D`,
  `ProbabilityTheory.abs_mul_gaussianLatticeSum1D_sub_le`,
  `ProbabilityTheory.mul_gaussianLatticeSum1D_le`,
  `ProbabilityTheory.le_mul_gaussianLatticeSum1D_of_mem_padded`: 1D Gaussian lattice sum API and
  error/coverage bounds.
- `ProbabilityTheory.gaussianLatticeSum`, `ProbabilityTheory.gaussianLatticeSum_def`,
  `ProbabilityTheory.gaussianLatticeSum_eq_prod`,
  `ProbabilityTheory.gaussianLatticeSum_nonneg`, `ProbabilityTheory.gaussianLatticeSum_pos`,
  `ProbabilityTheory.pow_mul_gaussianLatticeSum_le`,
  `ProbabilityTheory.gaussianLatticeSum_le`,
  `ProbabilityTheory.le_pow_mul_gaussianLatticeSum_of_mem_padded`,
  `ProbabilityTheory.log_gaussianLatticeSum_div_le`: $d$-dimensional Gaussian lattice sum
  factorization, upper/lower coverage bounds, and logarithmic ratio bound.
- `ProbabilityTheory.integral_exp_mul_sq_stdGaussianReal`,
  `ProbabilityTheory.neg_half_mul_log_one_sub_two_mul_sub_le`,
  `ProbabilityTheory.measureReal_sum_sq_ge_laurent_massart`,
  `ProbabilityTheory.measureReal_euclideanSpace_norm_sq_ge_laurent_massart`,
  `ProbabilityTheory.gaussian_compl_ball_ge_le_exp_neg_div_32`,
  `ProbabilityTheory.gaussian_compl_ball_le_exp_neg_div_32`,
  `ProbabilityTheory.gaussian_euclideanSpace_compl_ball_le_exp_neg_div_32`: Laurent–Massart
  chi-squared upper tail and isotropic Gaussian ball-complement bounds.
- `ProbabilityTheory.gaussianLatticeSum_dim_one_witness`,
  `ProbabilityTheory.laurent_massart_dim_one_witness`: explicit $d = 1$ non-vacuity witnesses.
-/

public section

noncomputable section

open MeasureTheory Real Set Finset
open scoped BigOperators NNReal

namespace ProbabilityTheory

/-! ### 1D unimodal sum-integral comparison -/

section UnimodalSumIntegral

private lemma sum_Icc_int_eq_range (g : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc a b, g k =
      ∑ j ∈ Finset.range ((b - a).toNat + 1), g (a + (j : ℤ)) := by
  refine Finset.sum_bij (fun k _ ↦ (k - a).toNat) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    omega
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_Icc] at hk₁ hk₂
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    refine ⟨a + (j : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    congr 1
    omega

private lemma integral_Icc_steps {f : ℝ → ℝ} (hf : Continuous f) (y₀ Δ : ℝ)
    (a : ℤ) (n : ℕ) :
    (∫ t in (y₀ + (a : ℝ) * Δ)..(y₀ + ((a + (n : ℤ) : ℤ) : ℝ) * Δ), f t) =
      ∑ j ∈ Finset.range n,
        ∫ t in (y₀ + ((a + (j : ℤ) : ℤ) : ℝ) * Δ)..
          (y₀ + ((a + ((j + 1 : ℕ) : ℤ) : ℤ) : ℝ) * Δ), f t := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm

private lemma min_endpoints_le_step_integral {f : ℝ → ℝ} (hf : Continuous f)
    {x₀ : ℝ} (hmono : MonotoneOn f (Iic x₀)) (hanti : AntitoneOn f (Ici x₀))
    {u v : ℝ} (huv : u ≤ v) :
    (v - u) * min (f u) (f v) ≤ ∫ t in u..v, f t := by
  have hle : ∀ t ∈ Icc u v, min (f u) (f v) ≤ f t := fun t ht ↦ by
    rcases le_total t x₀ with htx | hxt
    · exact (min_le_left _ _).trans (hmono (ht.1.trans htx) htx ht.1)
    · exact (min_le_right _ _).trans (hanti hxt (hxt.trans ht.2) ht.2)
  have h := intervalIntegral.integral_mono_on huv
    (intervalIntegrable_const (μ := volume)) (hf.intervalIntegrable u v) hle
  simpa [intervalIntegral.integral_const, smul_eq_mul] using h

private lemma unimodal_le_peak {f : ℝ → ℝ} {x₀ : ℝ}
    (hmono : MonotoneOn f (Iic x₀)) (hanti : AntitoneOn f (Ici x₀)) (t : ℝ) :
    f t ≤ f x₀ := by
  rcases le_total t x₀ with htx | hxt
  · exact hmono htx le_rfl htx
  · exact hanti le_rfl hxt hxt

private lemma range_eq_union_Ico {m n : ℕ} (h : m ≤ n) :
    Finset.range n = Finset.range m ∪ Finset.Ico m n := by
  ext x
  simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
  omega

private lemma unimodal_sum_upper_step {f : ℝ → ℝ} (hf : Continuous f)
    {x₀ : ℝ} (hmono : MonotoneOn f (Iic x₀)) (hanti : AntitoneOn f (Ici x₀))
    (y₀ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (a : ℤ) (n : ℕ) :
    Δ * ∑ j ∈ Finset.range (n + 1), f (y₀ + ((a + (j : ℤ) : ℤ) : ℝ) * Δ) ≤
      (∫ t in (y₀ + (a : ℝ) * Δ)..(y₀ + ((a + (n : ℤ) : ℤ) : ℝ) * Δ), f t) +
        Δ * f x₀ := by
  let p : ℕ → ℝ := fun j ↦ y₀ + ((a + (j : ℤ) : ℤ) : ℝ) * Δ
  have hp_step (j : ℕ) : p (j + 1) - p j = Δ := by dsimp only [p]; push_cast; ring
  have hp_le (j : ℕ) : p j ≤ p (j + 1) := by linarith [hp_step j]
  have hp_mono {i j : ℕ} (hij : i ≤ j) : p i ≤ p j := by
    dsimp only [p]; push_cast
    have hij' : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
    nlinarith
  rw [integral_Icc_steps hf y₀ Δ a n]
  have hmono_int : ∀ k, p (k + 1) ≤ x₀ → Δ * f (p k) ≤ ∫ t in p k..p (k + 1), f t := by
    intro k hk
    have h := intervalIntegral.integral_mono_on (hp_le k)
      (intervalIntegrable_const (μ := volume)) (hf.intervalIntegrable _ _)
      fun t ht ↦ hmono ((hp_le k).trans hk) (ht.2.trans hk) ht.1
    simpa [intervalIntegral.integral_const, smul_eq_mul, hp_step k] using h
  have hanti_int : ∀ k, x₀ ≤ p k → Δ * f (p (k + 1)) ≤ ∫ t in p k..p (k + 1), f t := by
    intro k hk
    have h := intervalIntegral.integral_mono_on (hp_le k)
      (intervalIntegrable_const (μ := volume)) (hf.intervalIntegrable _ _)
      fun t ht ↦ hanti (hk.trans ht.1) (hk.trans (hp_le k)) ht.2
    simpa [intervalIntegral.integral_const, smul_eq_mul, hp_step k] using h
  by_cases h0 : x₀ < p 0
  · rw [Finset.sum_range_succ']
    have hsum : Δ * ∑ k ∈ Finset.range n, f (p (k + 1)) ≤
        ∑ k ∈ Finset.range n, ∫ t in p k..p (k + 1), f t := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ hanti_int k (h0.le.trans (hp_mono (Nat.zero_le k)))
    have hfirst : Δ * f (p 0) ≤ Δ * f x₀ :=
      mul_le_mul_of_nonneg_left (unimodal_le_peak hmono hanti (p 0)) hΔ.le
    linarith [mul_add Δ (∑ k ∈ Finset.range n, f (p (k + 1))) (f (p 0))]
  · push Not at h0
    set S : Finset ℕ := (Finset.range (n + 1)).filter (fun j ↦ p j ≤ x₀)
    have hS : S.Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos n), h0⟩⟩
    set m : ℕ := S.max' hS
    have hm_mem : m ∈ S := Finset.max'_mem S hS
    have hm_le_n : m ≤ n :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1)
    have hpm : p m ≤ x₀ := (Finset.mem_filter.mp hm_mem).2
    have hp_gt : ∀ j, m < j → j ≤ n → x₀ < p j := by
      intro j hmj hjn
      by_contra hle; push Not at hle
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩
      exact absurd (Finset.le_max' S j hjS) (by omega)
    rcases eq_or_lt_of_le hm_le_n with hm_eq | hm_lt_n
    · rw [← hm_eq, Finset.sum_range_succ]
      have hsum : Δ * ∑ k ∈ Finset.range m, f (p k) ≤
          ∑ k ∈ Finset.range m, ∫ t in p k..p (k + 1), f t := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k hk ↦
          hmono_int k ((hp_mono (Finset.mem_range.mp hk)).trans hpm)
      have hlast : Δ * f (p m) ≤ Δ * f x₀ :=
        mul_le_mul_of_nonneg_left (unimodal_le_peak hmono hanti (p m)) hΔ.le
      linarith [mul_add Δ (∑ k ∈ Finset.range m, f (p k)) (f (p m))]
    · have hLHS : ∑ j ∈ Finset.range (n + 1), f (p j) =
          (∑ k ∈ Finset.range m, f (p k)) + (f (p m) + f (p (m + 1))) +
            ∑ k ∈ Finset.Ico (m + 1) n, f (p (k + 1)) := by
        have hdisj : Disjoint (Finset.range (m + 2)) (Finset.Ico (m + 2) (n + 1)) :=
          Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
            rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega
        rw [range_eq_union_Ico (by omega : m + 2 ≤ n + 1), Finset.sum_union hdisj,
          Finset.sum_range_succ, Finset.sum_range_succ]
        have hshift : ∑ j ∈ Finset.Ico (m + 2) (n + 1), f (p j) =
            ∑ k ∈ Finset.Ico (m + 1) n, f (p (k + 1)) := by
          refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
          · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Ico] at hj₁ hj₂; omega
          · intro k hk; rw [Finset.mem_Ico] at hk
            exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro j hj; rw [Finset.mem_Ico] at hj; congr 2; omega
        rw [hshift]; ring
      have hRHS : ∑ k ∈ Finset.range n, (∫ t in p k..p (k + 1), f t) =
          (∑ k ∈ Finset.range m, ∫ t in p k..p (k + 1), f t) +
            (∫ t in p m..p (m + 1), f t) +
            ∑ k ∈ Finset.Ico (m + 1) n, ∫ t in p k..p (k + 1), f t := by
        have hdisj : Disjoint (Finset.range (m + 1)) (Finset.Ico (m + 1) n) :=
          Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
            rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega
        rw [range_eq_union_Ico (by omega : m + 1 ≤ n), Finset.sum_union hdisj,
          Finset.sum_range_succ]
      rw [hLHS, hRHS]
      have hleft : Δ * ∑ k ∈ Finset.range m, f (p k) ≤
          ∑ k ∈ Finset.range m, ∫ t in p k..p (k + 1), f t := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k hk ↦
          hmono_int k ((hp_mono (Finset.mem_range.mp hk)).trans hpm)
      have hmid : Δ * (f (p m) + f (p (m + 1))) ≤
          (∫ t in p m..p (m + 1), f t) + Δ * f x₀ := by
        have hmin := min_endpoints_le_step_integral hf hmono hanti (hp_le m)
        rw [hp_step m] at hmin
        have hmax : max (f (p m)) (f (p (m + 1))) ≤ f x₀ :=
          max_le (unimodal_le_peak hmono hanti (p m)) (unimodal_le_peak hmono hanti (p (m + 1)))
        have hsum_mm : f (p m) + f (p (m + 1)) =
            min (f (p m)) (f (p (m + 1))) + max (f (p m)) (f (p (m + 1))) :=
          (min_add_max _ _).symm
        nlinarith
      have hright : Δ * ∑ k ∈ Finset.Ico (m + 1) n, f (p (k + 1)) ≤
          ∑ k ∈ Finset.Ico (m + 1) n, ∫ t in p k..p (k + 1), f t := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk ↦ hanti_int k ?_
        rw [Finset.mem_Ico] at hk
        exact (hp_gt k (by omega) (by omega)).le
      linarith

private lemma unimodal_integral_upper_step {f : ℝ → ℝ} (hf : Continuous f)
    (hf_nn : ∀ t, 0 ≤ f t) {x₀ : ℝ}
    (hmono : MonotoneOn f (Iic x₀)) (hanti : AntitoneOn f (Ici x₀))
    (y₀ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (a : ℤ) (n : ℕ) :
    (∫ t in (y₀ + (a : ℝ) * Δ)..(y₀ + ((a + (n : ℤ) : ℤ) : ℝ) * Δ), f t) ≤
      Δ * (∑ j ∈ Finset.range (n + 1), f (y₀ + ((a + (j : ℤ) : ℤ) : ℝ) * Δ)) +
        Δ * f x₀ := by
  let p : ℕ → ℝ := fun j ↦ y₀ + ((a + (j : ℤ) : ℤ) : ℝ) * Δ
  have hp_step (j : ℕ) : p (j + 1) - p j = Δ := by dsimp only [p]; push_cast; ring
  have hp_le (j : ℕ) : p j ≤ p (j + 1) := by linarith [hp_step j]
  have hp_mono {i j : ℕ} (hij : i ≤ j) : p i ≤ p j := by
    dsimp only [p]; push_cast
    have hij' : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
    nlinarith
  rw [integral_Icc_steps hf y₀ Δ a n]
  have hmono_ub : ∀ k, p (k + 1) ≤ x₀ →
      (∫ t in p k..p (k + 1), f t) ≤ Δ * f (p (k + 1)) := by
    intro k hk
    have h := intervalIntegral.integral_mono_on (hp_le k) (hf.intervalIntegrable _ _)
      (intervalIntegrable_const (μ := volume)) fun t ht ↦ hmono (ht.2.trans hk) hk ht.2
    simpa [intervalIntegral.integral_const, smul_eq_mul, hp_step k] using h
  have hanti_ub : ∀ k, x₀ ≤ p k → (∫ t in p k..p (k + 1), f t) ≤ Δ * f (p k) := by
    intro k hk
    have h := intervalIntegral.integral_mono_on (hp_le k) (hf.intervalIntegrable _ _)
      (intervalIntegrable_const (μ := volume)) fun t ht ↦ hanti hk (hk.trans ht.1) ht.1
    simpa [intervalIntegral.integral_const, smul_eq_mul, hp_step k] using h
  have hpeak_ub : ∀ k, (∫ t in p k..p (k + 1), f t) ≤ Δ * f x₀ := by
    intro k
    have h := intervalIntegral.integral_mono_on (hp_le k) (hf.intervalIntegrable _ _)
      (intervalIntegrable_const (μ := volume)) fun t _ ↦ unimodal_le_peak hmono hanti t
    simpa [intervalIntegral.integral_const, smul_eq_mul, hp_step k] using h
  by_cases h0 : x₀ < p 0
  · have hsum : ∑ k ∈ Finset.range n, (∫ t in p k..p (k + 1), f t) ≤
        Δ * ∑ k ∈ Finset.range n, f (p k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ hanti_ub k (h0.le.trans (hp_mono (Nat.zero_le k)))
    rw [Finset.sum_range_succ]
    have hfn : 0 ≤ Δ * f (p n) := mul_nonneg hΔ.le (hf_nn _)
    have hfx : 0 ≤ Δ * f x₀ := mul_nonneg hΔ.le (hf_nn _)
    linarith [mul_add Δ (∑ k ∈ Finset.range n, f (p k)) (f (p n))]
  · push Not at h0
    set S : Finset ℕ := (Finset.range (n + 1)).filter (fun j ↦ p j ≤ x₀)
    have hS : S.Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos n), h0⟩⟩
    set m : ℕ := S.max' hS
    have hm_mem : m ∈ S := Finset.max'_mem S hS
    have hm_le_n : m ≤ n :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1)
    have hpm : p m ≤ x₀ := (Finset.mem_filter.mp hm_mem).2
    have hp_gt : ∀ j, m < j → j ≤ n → x₀ < p j := by
      intro j hmj hjn
      by_contra hle; push Not at hle
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩
      exact absurd (Finset.le_max' S j hjS) (by omega)
    rcases eq_or_lt_of_le hm_le_n with hm_eq | hm_lt_n
    · rw [← hm_eq]
      have hsum : ∑ k ∈ Finset.range m, (∫ t in p k..p (k + 1), f t) ≤
          Δ * ∑ k ∈ Finset.range m, f (p (k + 1)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k hk ↦
          hmono_ub k ((hp_mono (Finset.mem_range.mp hk)).trans hpm)
      rw [Finset.sum_range_succ']
      have hf0 : 0 ≤ Δ * f (p 0) := mul_nonneg hΔ.le (hf_nn _)
      have hfx : 0 ≤ Δ * f x₀ := mul_nonneg hΔ.le (hf_nn _)
      linarith [mul_add Δ (∑ k ∈ Finset.range m, f (p (k + 1))) (f (p 0))]
    · have hLHS : ∑ k ∈ Finset.range n, (∫ t in p k..p (k + 1), f t) =
          (∑ k ∈ Finset.range m, ∫ t in p k..p (k + 1), f t) +
            (∫ t in p m..p (m + 1), f t) +
            ∑ k ∈ Finset.Ico (m + 1) n, ∫ t in p k..p (k + 1), f t := by
        have hdisj : Disjoint (Finset.range (m + 1)) (Finset.Ico (m + 1) n) :=
          Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
            rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega
        rw [range_eq_union_Ico (by omega : m + 1 ≤ n), Finset.sum_union hdisj,
          Finset.sum_range_succ]
      have hleft : ∑ k ∈ Finset.range m, (∫ t in p k..p (k + 1), f t) ≤
          Δ * ∑ k ∈ Finset.range m, f (p (k + 1)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k hk ↦
          hmono_ub k ((hp_mono (Finset.mem_range.mp hk)).trans hpm)
      have hmid : (∫ t in p m..p (m + 1), f t) ≤ Δ * f x₀ := hpeak_ub m
      have hright : ∑ k ∈ Finset.Ico (m + 1) n, (∫ t in p k..p (k + 1), f t) ≤
          Δ * ∑ k ∈ Finset.Ico (m + 1) n, f (p k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk ↦ hanti_ub k ?_
        rw [Finset.mem_Ico] at hk
        exact (hp_gt k (by omega) (by omega)).le
      have hsum_eq : (∑ k ∈ Finset.range m, f (p (k + 1))) +
          ∑ k ∈ Finset.Ico (m + 1) n, f (p k) ≤ ∑ j ∈ Finset.range (n + 1), f (p j) := by
        have hshift : ∑ k ∈ Finset.range m, f (p (k + 1)) =
            ∑ j ∈ Finset.Ico 1 (m + 1), f (p j) := by
          refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Ico]; omega
          · intro k₁ _ k₂ _ h; omega
          · intro j hj; rw [Finset.mem_Ico] at hj
            exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
          · intro _ _; rfl
        rw [hshift]
        have hdisj : Disjoint (Finset.Ico 1 (m + 1)) (Finset.Ico (m + 1) n) :=
          Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
            rw [Finset.mem_Ico] at hx1 hx2; omega
        rw [← Finset.sum_union hdisj]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ ↦ hf_nn (p j)
        intro j hj
        rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ico] at hj
        rw [Finset.mem_range]; omega
      rw [hLHS]; nlinarith

/-- Upper Riemann-sum bound for a continuous unimodal function on a uniform 1D grid:
$\Delta \sum_{k=a}^b f(y_0 + k\Delta) \le \int_{y_0 + a\Delta}^{y_0 + b\Delta} f(t)\,\mathrm{d}t
+ \Delta f(x_0)$. -/
theorem sum_mul_le_intervalIntegral_add_of_unimodal {f : ℝ → ℝ} (hf : Continuous f)
    {x₀ : ℝ} (hmono : MonotoneOn f (Iic x₀)) (hanti : AntitoneOn f (Ici x₀))
    (y₀ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) {a b : ℤ} (hab : a ≤ b) :
    Δ * ∑ k ∈ Finset.Icc a b, f (y₀ + (k : ℝ) * Δ) ≤
      (∫ t in (y₀ + (a : ℝ) * Δ)..(y₀ + (b : ℝ) * Δ), f t) + Δ * f x₀ := by
  rw [sum_Icc_int_eq_range (fun k ↦ f (y₀ + (k : ℝ) * Δ)) hab]
  have h := unimodal_sum_upper_step hf hmono hanti y₀ hΔ a (b - a).toNat
  have hba : a + ((b - a).toNat : ℤ) = b := by omega
  simpa only [hba] using h

/-- Lower Riemann-sum bound for a continuous nonnegative unimodal function on a uniform 1D grid:
$\int_{y_0 + a\Delta}^{y_0 + b\Delta} f(t)\,\mathrm{d}t \le
\Delta \sum_{k=a}^b f(y_0 + k\Delta) + \Delta f(x_0)$. -/
theorem intervalIntegral_le_sum_mul_add_of_unimodal {f : ℝ → ℝ} (hf : Continuous f)
    (hf_nn : ∀ t, 0 ≤ f t) {x₀ : ℝ}
    (hmono : MonotoneOn f (Iic x₀)) (hanti : AntitoneOn f (Ici x₀))
    (y₀ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) {a b : ℤ} (hab : a ≤ b) :
    (∫ t in (y₀ + (a : ℝ) * Δ)..(y₀ + (b : ℝ) * Δ), f t) ≤
      Δ * (∑ k ∈ Finset.Icc a b, f (y₀ + (k : ℝ) * Δ)) + Δ * f x₀ := by
  rw [sum_Icc_int_eq_range (fun k ↦ f (y₀ + (k : ℝ) * Δ)) hab]
  have h := unimodal_integral_upper_step hf hf_nn hmono hanti y₀ hΔ a (b - a).toNat
  have hba : a + ((b - a).toNat : ℤ) = b := by omega
  simpa only [hba] using h

/-- Two-sided Riemann-sum comparison for a continuous nonnegative unimodal function on a uniform
1D grid: $|\Delta \sum_{k=a}^b f(y_0 + k\Delta) -
\int_{y_0 + a\Delta}^{y_0 + b\Delta} f(t)\,\mathrm{d}t| \le \Delta f(x_0)$. -/
theorem abs_mul_sum_sub_intervalIntegral_le_of_unimodal {f : ℝ → ℝ} (hf : Continuous f)
    (hf_nn : ∀ t, 0 ≤ f t) {x₀ : ℝ}
    (hmono : MonotoneOn f (Iic x₀)) (hanti : AntitoneOn f (Ici x₀))
    (y₀ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) {a b : ℤ} (hab : a ≤ b) :
    |Δ * ∑ k ∈ Finset.Icc a b, f (y₀ + (k : ℝ) * Δ) -
        ∫ t in (y₀ + (a : ℝ) * Δ)..(y₀ + (b : ℝ) * Δ), f t| ≤ Δ * f x₀ := by
  rw [abs_le]
  have h1 := sum_mul_le_intervalIntegral_add_of_unimodal hf hmono hanti y₀ hΔ hab
  have h2 := intervalIntegral_le_sum_mul_add_of_unimodal hf hf_nn hmono hanti y₀ hΔ hab
  constructor <;> linarith

end UnimodalSumIntegral

/-! ### 1D Gaussian lattice sum and error bounds -/

section GaussianLattice1D

/-- One-dimensional normalized Gaussian lattice sum with inverse variance $\beta$, spacing
$\Delta$, evaluation point $z$, offset $y_0$, and integer index endpoints $a, b$:
$\sum_{k=a}^b \sqrt{\beta / (2\pi)} \exp(-\frac{\beta}{2}(z - (y_0 + k\Delta))^2)$. -/
def gaussianLatticeSum1D (β Δ z y₀ : ℝ) (a b : ℤ) : ℝ :=
  ∑ k ∈ Finset.Icc a b,
    Real.sqrt (β / (2 * Real.pi)) * Real.exp (-(β / 2) * (z - (y₀ + (k : ℝ) * Δ)) ^ 2)

/-- Defining finite-sum formula for `ProbabilityTheory.gaussianLatticeSum1D`. -/
theorem gaussianLatticeSum1D_def (β Δ z y₀ : ℝ) (a b : ℤ) :
    gaussianLatticeSum1D β Δ z y₀ a b =
      ∑ k ∈ Finset.Icc a b,
        Real.sqrt (β / (2 * Real.pi)) *
          Real.exp (-(β / 2) * (z - (y₀ + (k : ℝ) * Δ)) ^ 2) := by
  rfl

/-- Every term of `ProbabilityTheory.gaussianLatticeSum1D` is nonnegative, so the sum is
nonnegative. -/
theorem gaussianLatticeSum1D_nonneg (β Δ z y₀ : ℝ) (a b : ℤ) :
    0 ≤ gaussianLatticeSum1D β Δ z y₀ a b := by
  rw [gaussianLatticeSum1D_def]
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- For $\beta > 0$ and $a \le b$, `ProbabilityTheory.gaussianLatticeSum1D` is strictly
positive. -/
theorem gaussianLatticeSum1D_pos {β : ℝ} (hβ : 0 < β) (Δ z y₀ : ℝ)
    {a b : ℤ} (hab : a ≤ b) :
    0 < gaussianLatticeSum1D β Δ z y₀ a b := by
  rw [gaussianLatticeSum1D_def]
  exact Finset.sum_pos (fun _ _ ↦ by positivity) ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩⟩

/-- Exact interval integral of the 1D Gaussian density
$t \mapsto \sqrt{\beta / (2\pi)} \exp(-\frac{\beta}{2}(z - t)^2)$ over $[u, v]$ in terms of
`ProbabilityTheory.gaussianQ`:
$\int_u^v \sqrt{\beta/(2\pi)} e^{-\beta(z-t)^2/2}\,\mathrm{d}t =
1 - Q(\sqrt{\beta}(v - z)) - Q(\sqrt{\beta}(z - u))$. -/
theorem intervalIntegral_gaussianDensity1D {β : ℝ} (hβ : 0 < β) (z u v : ℝ) :
    (∫ t in u..v, Real.sqrt (β / (2 * Real.pi)) * Real.exp (-(β / 2) * (z - t) ^ 2)) =
      1 - gaussianQ (Real.sqrt β * (v - z)) - gaussianQ (Real.sqrt β * (z - u)) := by
  let vvar : ℝ≥0 := ⟨β⁻¹, inv_nonneg.mpr hβ.le⟩
  have hpdf : ∀ t : ℝ,
      Real.sqrt (β / (2 * Real.pi)) * Real.exp (-(β / 2) * (z - t) ^ 2) =
        gaussianPDFReal z vvar t := fun t ↦ by
    rw [gaussianPDFReal]
    have hcoeff :
        Real.sqrt (β / (2 * Real.pi)) = (Real.sqrt (2 * Real.pi * (vvar : ℝ)))⁻¹ := by
      have hval : (vvar : ℝ) = β⁻¹ := rfl
      rw [hval, ← Real.sqrt_inv]
      congr 1; field_simp [hβ.ne', Real.pi_pos.ne']
    have hexp : -(β / 2) * (z - t) ^ 2 = -(t - z) ^ 2 / (2 * (vvar : ℝ)) := by
      have hval : (vvar : ℝ) = β⁻¹ := rfl
      rw [hval]; field_simp [hβ.ne']; ring
    rw [hcoeff, hexp]
  simp_rw [hpdf]
  rw [TauCeti.Probability.intervalIntegral_gaussianPDFReal z u v]
  have hsqrt : Real.sqrt (2 * (vvar : ℝ)) = Real.sqrt 2 / Real.sqrt β := by
    have hval : (vvar : ℝ) = β⁻¹ := rfl
    rw [hval, ← div_eq_mul_inv, Real.sqrt_div zero_le_two]
  have harg1 : (v - z) / Real.sqrt (2 * (vvar : ℝ)) = Real.sqrt β * (v - z) / Real.sqrt 2 := by
    rw [hsqrt]; field_simp [(Real.sqrt_pos.mpr hβ).ne', (Real.sqrt_pos.mpr two_pos).ne']
  have harg2 : (u - z) / Real.sqrt (2 * (vvar : ℝ)) =
      -(Real.sqrt β * (z - u) / Real.sqrt 2) := by
    rw [hsqrt]; field_simp [(Real.sqrt_pos.mpr hβ).ne', (Real.sqrt_pos.mpr two_pos).ne']; ring
  rw [harg1, harg2, TauCeti.Real.erf_neg,
    gaussianQ_eq_erfc_div_two, gaussianQ_eq_erfc_div_two,
    TauCeti.Real.erfc_def, TauCeti.Real.erfc_def]
  ring

/-- Two-sided error bound comparing the scaled 1D Gaussian lattice sum
$\Delta \cdot \mathrm{gaussianLatticeSum1D}$ with the exact Gaussian integral over
$[y_0 + a\Delta, y_0 + b\Delta]$: the discrepancy is at most $\Delta \sqrt{\beta / (2\pi)}$. -/
theorem abs_mul_gaussianLatticeSum1D_sub_le {β Δ : ℝ} (hβ : 0 < β) (hΔ : 0 < Δ)
    (z y₀ : ℝ) {a b : ℤ} (hab : a ≤ b) :
    |Δ * gaussianLatticeSum1D β Δ z y₀ a b -
        (1 - gaussianQ (Real.sqrt β * (y₀ + (b : ℝ) * Δ - z)) -
          gaussianQ (Real.sqrt β * (z - (y₀ + (a : ℝ) * Δ))))| ≤
      Δ * Real.sqrt (β / (2 * Real.pi)) := by
  let f : ℝ → ℝ := fun t ↦
    Real.sqrt (β / (2 * Real.pi)) * Real.exp (-(β / 2) * (z - t) ^ 2)
  have hf_cont : Continuous f := by fun_prop
  have hf_nn : ∀ t, 0 ≤ f t := fun t ↦ by positivity
  have hmono : MonotoneOn f (Iic z) := by
    intro t₁ ht₁ t₂ ht₂ h12
    dsimp only [f]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
    have hsq : (z - t₂) ^ 2 ≤ (z - t₁) ^ 2 := by nlinarith [ht₁.out, ht₂.out]
    nlinarith
  have hanti : AntitoneOn f (Ici z) := by
    intro t₁ ht₁ t₂ ht₂ h12
    dsimp only [f]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
    have hsq : (z - t₁) ^ 2 ≤ (z - t₂) ^ 2 := by nlinarith [ht₁.out, ht₂.out]
    nlinarith
  have hfz : f z = Real.sqrt (β / (2 * Real.pi)) := by simp [f]
  have hbound := abs_mul_sum_sub_intervalIntegral_le_of_unimodal hf_cont hf_nn hmono hanti
    y₀ hΔ hab
  rw [hfz, intervalIntegral_gaussianDensity1D hβ z _ _] at hbound
  simpa only [gaussianLatticeSum1D_def] using hbound

private lemma mul_sqrt_div_two_pi {β Δ : ℝ} (hΔ : 0 < Δ) :
    Δ * Real.sqrt (β / (2 * Real.pi)) = Real.sqrt (β * Δ ^ 2 / (2 * Real.pi)) := by
  have hsq : Δ = Real.sqrt (Δ ^ 2) := (Real.sqrt_sq hΔ.le).symm
  conv_lhs => rw [hsq]
  rw [← Real.sqrt_mul (sq_nonneg Δ)]
  congr 1; ring

/-- Global upper bound on the scaled 1D Gaussian lattice sum: for $\beta > 0$, $\Delta > 0$, and
$a \le b$, $\Delta \cdot \mathrm{gaussianLatticeSum1D}(\beta, \Delta, z, y_0, a, b) \le
1 + \sqrt{\beta \Delta^2 / (2\pi)}$. -/
theorem mul_gaussianLatticeSum1D_le {β Δ : ℝ} (hβ : 0 < β) (hΔ : 0 < Δ)
    (z y₀ : ℝ) {a b : ℤ} (hab : a ≤ b) :
    Δ * gaussianLatticeSum1D β Δ z y₀ a b ≤ 1 + Real.sqrt (β * Δ ^ 2 / (2 * Real.pi)) := by
  have herr := (abs_le.mp (abs_mul_gaussianLatticeSum1D_sub_le hβ hΔ z y₀ hab)).2
  have hq1 : 0 ≤ gaussianQ (Real.sqrt β * (y₀ + (b : ℝ) * Δ - z)) := gaussianQ_nonneg _
  have hq2 : 0 ≤ gaussianQ (Real.sqrt β * (z - (y₀ + (a : ℝ) * Δ))) := gaussianQ_nonneg _
  rw [mul_sqrt_div_two_pi hΔ] at herr
  linarith

/-- Padded interior lower bound on the scaled 1D Gaussian lattice sum: whenever $z$ lies in the
$N_p$-padded interior interval $[y_0 + (a + N_p)\Delta, y_0 + (b - N_p)\Delta]$,
$1 - \sqrt{\beta \Delta^2 / (2\pi)} - 2 Q(N_p \sqrt{\beta \Delta^2}) \le
\Delta \cdot \mathrm{gaussianLatticeSum1D}(\beta, \Delta, z, y_0, a, b)$. -/
theorem le_mul_gaussianLatticeSum1D_of_mem_padded {β Δ Np : ℝ} (hβ : 0 < β) (hΔ : 0 < Δ)
    (z y₀ : ℝ) {a b : ℤ} (hab : a ≤ b)
    (hlo : y₀ + ((a : ℝ) + Np) * Δ ≤ z) (hhi : z ≤ y₀ + ((b : ℝ) - Np) * Δ) :
    1 - Real.sqrt (β * Δ ^ 2 / (2 * Real.pi)) - 2 * gaussianQ (Np * Real.sqrt (β * Δ ^ 2)) ≤
      Δ * gaussianLatticeSum1D β Δ z y₀ a b := by
  have herr := (abs_le.mp (abs_mul_gaussianLatticeSum1D_sub_le hβ hΔ z y₀ hab)).1
  have hs : Real.sqrt (β * Δ ^ 2) = Real.sqrt β * Δ := by
    rw [Real.sqrt_mul hβ.le, Real.sqrt_sq hΔ.le]
  have harg1 : Np * Real.sqrt (β * Δ ^ 2) ≤ Real.sqrt β * (y₀ + (b : ℝ) * Δ - z) := by
    rw [hs]
    have hdiff : Np * Δ ≤ y₀ + (b : ℝ) * Δ - z := by linarith
    nlinarith [Real.sqrt_nonneg β]
  have harg2 : Np * Real.sqrt (β * Δ ^ 2) ≤ Real.sqrt β * (z - (y₀ + (a : ℝ) * Δ)) := by
    rw [hs]
    have hdiff : Np * Δ ≤ z - (y₀ + (a : ℝ) * Δ) := by linarith
    nlinarith [Real.sqrt_nonneg β]
  have hq1 : gaussianQ (Real.sqrt β * (y₀ + (b : ℝ) * Δ - z)) ≤
      gaussianQ (Np * Real.sqrt (β * Δ ^ 2)) := antitone_gaussianQ harg1
  have hq2 : gaussianQ (Real.sqrt β * (z - (y₀ + (a : ℝ) * Δ))) ≤
      gaussianQ (Np * Real.sqrt (β * Δ ^ 2)) := antitone_gaussianQ harg2
  rw [mul_sqrt_div_two_pi hΔ] at herr
  linarith

end GaussianLattice1D

/-! ### Multi-dimensional Gaussian lattice sums and coverage ratio bounds -/

section GaussianLatticeMultiD

/-- $d$-dimensional normalized Gaussian lattice sum over the integer box
$\prod_{i=1}^d [a_i, b_i] \cap \mathbb{Z}^d$ with inverse variance $\beta$, spacing $\Delta$,
origin shift $y_0 \in \mathbb{R}^d$, evaluated at $z \in \mathbb{R}^d$:
$\sum_{k \in \prod [a_i, b_i]} (\beta / (2\pi))^{d/2}
\exp(-\frac{\beta}{2}\|z - (y_0 + \Delta k)\|_2^2)$. -/
def gaussianLatticeSum {d : ℕ} (β Δ : ℝ) (y₀ : EuclideanSpace ℝ (Fin d))
    (a b : Fin d → ℤ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.Icc (a i) (b i)),
    (β / (2 * Real.pi)) ^ ((d : ℝ) / 2) *
      Real.exp (-(β / 2) * ‖z - (y₀ + Δ • (WithLp.toLp 2 fun i ↦ (k i : ℝ)))‖ ^ 2)

/-- Defining finite-sum formula for `ProbabilityTheory.gaussianLatticeSum`. -/
theorem gaussianLatticeSum_def {d : ℕ} (β Δ : ℝ) (y₀ : EuclideanSpace ℝ (Fin d))
    (a b : Fin d → ℤ) (z : EuclideanSpace ℝ (Fin d)) :
    gaussianLatticeSum β Δ y₀ a b z =
      ∑ k ∈ Fintype.piFinset (fun i ↦ Finset.Icc (a i) (b i)),
        (β / (2 * Real.pi)) ^ ((d : ℝ) / 2) *
          Real.exp (-(β / 2) *
            ‖z - (y₀ + Δ • (WithLp.toLp 2 fun i ↦ (k i : ℝ)))‖ ^ 2) := by
  rfl

/-- Exact coordinatewise factorization of the $d$-dimensional Gaussian lattice sum into the
product of $d$ one-dimensional Gaussian lattice sums (for $\beta \ge 0$). -/
theorem gaussianLatticeSum_eq_prod {d : ℕ} {β : ℝ} (hβ : 0 ≤ β) (Δ : ℝ)
    (y₀ : EuclideanSpace ℝ (Fin d)) (a b : Fin d → ℤ) (z : EuclideanSpace ℝ (Fin d)) :
    gaussianLatticeSum β Δ y₀ a b z =
      ∏ i : Fin d, gaussianLatticeSum1D β Δ (z i) (y₀ i) (a i) (b i) := by
  rw [gaussianLatticeSum_def]
  simp_rw [gaussianLatticeSum1D_def]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, ← Finset.mul_sum]
  have hpow : (β / (2 * Real.pi)) ^ ((d : ℝ) / 2) = Real.sqrt (β / (2 * Real.pi)) ^ d := by
    have hnn : 0 ≤ β / (2 * Real.pi) := by positivity
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hnn]
    congr 1; ring
  have hnorm : ‖z - (y₀ + Δ • (WithLp.toLp 2 fun i ↦ (k i : ℝ)))‖ ^ 2 =
      ∑ i : Fin d, (z i - (y₀ i + (k i : ℝ) * Δ)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hpow, hnorm]

/-- For $\beta \ge 0$, `ProbabilityTheory.gaussianLatticeSum` is nonnegative. -/
theorem gaussianLatticeSum_nonneg {d : ℕ} {β : ℝ} (hβ : 0 ≤ β) (Δ : ℝ)
    (y₀ : EuclideanSpace ℝ (Fin d)) (a b : Fin d → ℤ) (z : EuclideanSpace ℝ (Fin d)) :
    0 ≤ gaussianLatticeSum β Δ y₀ a b z := by
  rw [gaussianLatticeSum_eq_prod hβ]
  exact Finset.prod_nonneg fun i _ ↦ gaussianLatticeSum1D_nonneg β Δ (z i) (y₀ i) (a i) (b i)

/-- For $\beta > 0$ and $a_i \le b_i$ for all $i$, `ProbabilityTheory.gaussianLatticeSum` is
strictly positive. -/
theorem gaussianLatticeSum_pos {d : ℕ} {β : ℝ} (hβ : 0 < β) (Δ : ℝ)
    (y₀ : EuclideanSpace ℝ (Fin d)) {a b : Fin d → ℤ} (hab : ∀ i, a i ≤ b i)
    (z : EuclideanSpace ℝ (Fin d)) :
    0 < gaussianLatticeSum β Δ y₀ a b z := by
  rw [gaussianLatticeSum_eq_prod hβ.le]
  exact Finset.prod_pos fun i _ ↦ gaussianLatticeSum1D_pos hβ Δ (z i) (y₀ i) (hab i)

/-- Upper coverage bound for the scaled $d$-dimensional Gaussian lattice sum:
$\Delta^d \cdot S(z) \le (1 + \sqrt{\beta \Delta^2 / (2\pi)})^d$. -/
theorem pow_mul_gaussianLatticeSum_le {d : ℕ} {β Δ : ℝ} (hβ : 0 < β) (hΔ : 0 < Δ)
    (y₀ : EuclideanSpace ℝ (Fin d)) {a b : Fin d → ℤ} (hab : ∀ i, a i ≤ b i)
    (z : EuclideanSpace ℝ (Fin d)) :
    Δ ^ d * gaussianLatticeSum β Δ y₀ a b z ≤
      (1 + Real.sqrt (β * Δ ^ 2 / (2 * Real.pi))) ^ d := by
  rw [gaussianLatticeSum_eq_prod hβ.le]
  have hprod : Δ ^ d * ∏ i : Fin d, gaussianLatticeSum1D β Δ (z i) (y₀ i) (a i) (b i) =
      ∏ i : Fin d, (Δ * gaussianLatticeSum1D β Δ (z i) (y₀ i) (a i) (b i)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod]
  calc
    ∏ i : Fin d, (Δ * gaussianLatticeSum1D β Δ (z i) (y₀ i) (a i) (b i))
      ≤ ∏ _i : Fin d, (1 + Real.sqrt (β * Δ ^ 2 / (2 * Real.pi))) :=
        Finset.prod_le_prod₀
          (fun i _ ↦
            mul_nonneg hΔ.le (gaussianLatticeSum1D_nonneg β Δ (z i) (y₀ i) (a i) (b i)))
          (fun i _ ↦ mul_gaussianLatticeSum1D_le hβ hΔ (z i) (y₀ i) (hab i))
    _ = (1 + Real.sqrt (β * Δ ^ 2 / (2 * Real.pi))) ^ d := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Normalized upper coverage bound for the $d$-dimensional Gaussian lattice sum:
$S(z) \le (\Delta^d)^{-1} (1 + \sqrt{\beta \Delta^2 / (2\pi)})^d$. -/
theorem gaussianLatticeSum_le {d : ℕ} {β Δ : ℝ} (hβ : 0 < β) (hΔ : 0 < Δ)
    (y₀ : EuclideanSpace ℝ (Fin d)) {a b : Fin d → ℤ} (hab : ∀ i, a i ≤ b i)
    (z : EuclideanSpace ℝ (Fin d)) :
    gaussianLatticeSum β Δ y₀ a b z ≤
      (Δ ^ d)⁻¹ * (1 + Real.sqrt (β * Δ ^ 2 / (2 * Real.pi))) ^ d := by
  have h := pow_mul_gaussianLatticeSum_le hβ hΔ y₀ hab z
  rw [← div_eq_inv_mul, le_div_iff₀' (pow_pos hΔ d)]
  exact h

/-- Padded interior lower coverage bound for the scaled $d$-dimensional Gaussian lattice sum:
if $z_i \in [y_{0,i} + (a_i + N_p)\Delta, y_{0,i} + (b_i - N_p)\Delta]$ for all $i$ and the 1D
lower base $c = 1 - \sqrt{\beta\Delta^2/(2\pi)} - 2Q(N_p\sqrt{\beta\Delta^2})$ is nonnegative,
then $c^d \le \Delta^d \cdot S(z)$. -/
theorem le_pow_mul_gaussianLatticeSum_of_mem_padded {d : ℕ} {β Δ Np : ℝ} (hβ : 0 < β)
    (hΔ : 0 < Δ) (y₀ : EuclideanSpace ℝ (Fin d)) {a b : Fin d → ℤ}
    (hab : ∀ i, a i ≤ b i) (z : EuclideanSpace ℝ (Fin d))
    (hlo : ∀ i, y₀ i + ((a i : ℝ) + Np) * Δ ≤ z i)
    (hhi : ∀ i, z i ≤ y₀ i + ((b i : ℝ) - Np) * Δ)
    (hbase : 0 ≤ 1 - Real.sqrt (β * Δ ^ 2 / (2 * Real.pi)) -
      2 * gaussianQ (Np * Real.sqrt (β * Δ ^ 2))) :
    (1 - Real.sqrt (β * Δ ^ 2 / (2 * Real.pi)) -
        2 * gaussianQ (Np * Real.sqrt (β * Δ ^ 2))) ^ d ≤
      Δ ^ d * gaussianLatticeSum β Δ y₀ a b z := by
  rw [gaussianLatticeSum_eq_prod hβ.le]
  have hprod : Δ ^ d * ∏ i : Fin d, gaussianLatticeSum1D β Δ (z i) (y₀ i) (a i) (b i) =
      ∏ i : Fin d, (Δ * gaussianLatticeSum1D β Δ (z i) (y₀ i) (a i) (b i)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod]
  calc
    (1 - Real.sqrt (β * Δ ^ 2 / (2 * Real.pi)) -
        2 * gaussianQ (Np * Real.sqrt (β * Δ ^ 2))) ^ d
      = ∏ _i : Fin d, (1 - Real.sqrt (β * Δ ^ 2 / (2 * Real.pi)) -
          2 * gaussianQ (Np * Real.sqrt (β * Δ ^ 2))) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∏ i : Fin d, (Δ * gaussianLatticeSum1D β Δ (z i) (y₀ i) (a i) (b i)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ hbase)
          (fun i _ ↦ le_mul_gaussianLatticeSum1D_of_mem_padded hβ hΔ (z i) (y₀ i) (hab i)
            (hlo i) (hhi i))

private lemma one_sub_lattice_err_ge_half {s M : ℝ} (hs1 : s ≤ 1) (hM : 3 ≤ M) :
    (1 / 2 : ℝ) ≤ 1 - s / Real.sqrt (2 * Real.pi) - 2 * gaussianQ M := by
  have h2pi_gt : (2.5 : ℝ) < Real.sqrt (2 * Real.pi) :=
    lt_trans (by norm_num) Real.sqrt_two_pi_gt
  have hA : s / Real.sqrt (2 * Real.pi) ≤ 2 / 5 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hT : 2 * gaussianQ M ≤ 1 / 10 := by
    have hch := gaussianQ_le_half_mul_exp_neg_sq_div_two (by linarith : (0 : ℝ) ≤ M)
    have hM2 : (9 / 2 : ℝ) ≤ M ^ 2 / 2 := by nlinarith
    have hexp_le : Real.exp (-M ^ 2 / 2) ≤ Real.exp (-(9 / 2 : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hexp92 : Real.exp (-(9 / 2 : ℝ)) ≤ 1 / 10 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have hq := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 2)
      linarith
    linarith
  linarith

/-- Sharp logarithmic coverage-ratio bound for padded $d$-dimensional Gaussian lattices: under
$\beta > 0$, $\Delta > 0$, $\beta\Delta^2 \le 1$, and $N_p \ge 3 / \sqrt{\beta\Delta^2}$, for
any $z_1 \in \mathbb{R}^d$ and any $z_2$ in the $N_p$-padded interior box
$\prod_i [y_{0,i} + (a_i + N_p)\Delta, y_{0,i} + (b_i - N_p)\Delta]$,
$\log(S(z_1) / S(z_2)) \le 5 d (\sqrt{\beta\Delta^2 / \pi} +
e^{-9/2} / (N_p \sqrt{\pi \beta \Delta^2}))$. -/
theorem log_gaussianLatticeSum_div_le {d : ℕ} {β Δ Np : ℝ} (hβ : 0 < β) (hΔ : 0 < Δ)
    (hβΔ : β * Δ ^ 2 ≤ 1) (hNp : 3 / Real.sqrt (β * Δ ^ 2) ≤ Np)
    (y₀ : EuclideanSpace ℝ (Fin d)) {a b : Fin d → ℤ} (hab : ∀ i, a i ≤ b i)
    (z₁ z₂ : EuclideanSpace ℝ (Fin d))
    (hlo : ∀ i, y₀ i + ((a i : ℝ) + Np) * Δ ≤ z₂ i)
    (hhi : ∀ i, z₂ i ≤ y₀ i + ((b i : ℝ) - Np) * Δ) :
    Real.log (gaussianLatticeSum β Δ y₀ a b z₁ / gaussianLatticeSum β Δ y₀ a b z₂) ≤
      5 * (d : ℝ) * (Real.sqrt (β * Δ ^ 2 / Real.pi) +
        Real.exp (-9 / 2) / (Np * Real.sqrt (Real.pi * β * Δ ^ 2))) := by
  set s : ℝ := Real.sqrt (β * Δ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_le : s ≤ 1 := Real.sqrt_le_one.mpr hβΔ
  set M : ℝ := Np * s
  have hM : 3 ≤ M := by dsimp only [M]; rwa [div_le_iff₀ hs_pos] at hNp
  have hM_pos : 0 < M := by linarith
  have hNp_pos : 0 < Np := pos_of_mul_pos_left hM_pos hs_pos.le
  set A : ℝ := Real.sqrt (β * Δ ^ 2 / (2 * Real.pi))
  have hA_eq : A = s / Real.sqrt (2 * Real.pi) := by
    dsimp only [A, s]; rw [Real.sqrt_div (by positivity)]
  set T : ℝ := 2 * gaussianQ M
  have hbase_half : (1 / 2 : ℝ) ≤ 1 - A - T := by
    rw [hA_eq]; exact one_sub_lattice_err_ge_half hs_le hM
  have hbase_pos : 0 < 1 - A - T := by linarith
  have hS1_pos : 0 < gaussianLatticeSum β Δ y₀ a b z₁ :=
    gaussianLatticeSum_pos hβ Δ y₀ hab z₁
  have hS2_pos : 0 < gaussianLatticeSum β Δ y₀ a b z₂ :=
    gaussianLatticeSum_pos hβ Δ y₀ hab z₂
  have hub := pow_mul_gaussianLatticeSum_le hβ hΔ y₀ hab z₁
  have hlb := le_pow_mul_gaussianLatticeSum_of_mem_padded hβ hΔ y₀ hab z₂ hlo hhi hbase_pos.le
  have hratio : gaussianLatticeSum β Δ y₀ a b z₁ / gaussianLatticeSum β Δ y₀ a b z₂ ≤
      ((1 + A) / (1 - A - T)) ^ d := by
    rw [div_pow, div_le_div_iff₀ hS2_pos (pow_pos hbase_pos d)]
    have hmul : Δ ^ d * (gaussianLatticeSum β Δ y₀ a b z₁ * (1 - A - T) ^ d) ≤
        Δ ^ d * ((1 + A) ^ d * gaussianLatticeSum β Δ y₀ a b z₂) := by
      calc
        Δ ^ d * (gaussianLatticeSum β Δ y₀ a b z₁ * (1 - A - T) ^ d)
          = (Δ ^ d * gaussianLatticeSum β Δ y₀ a b z₁) * (1 - A - T) ^ d := by ring
        _ ≤ (1 + A) ^ d * (Δ ^ d * gaussianLatticeSum β Δ y₀ a b z₂) :=
            mul_le_mul hub hlb (pow_nonneg hbase_pos.le d) (pow_nonneg (by positivity) d)
        _ = Δ ^ d * ((1 + A) ^ d * gaussianLatticeSum β Δ y₀ a b z₂) := by ring
    exact le_of_mul_le_mul_left hmul (pow_pos hΔ d)
  have hlog_le :
      Real.log (gaussianLatticeSum β Δ y₀ a b z₁ / gaussianLatticeSum β Δ y₀ a b z₂) ≤
        (d : ℝ) * Real.log ((1 + A) / (1 - A - T)) := by
    calc
      Real.log (gaussianLatticeSum β Δ y₀ a b z₁ / gaussianLatticeSum β Δ y₀ a b z₂)
        ≤ Real.log (((1 + A) / (1 - A - T)) ^ d) :=
          Real.log_le_log (div_pos hS1_pos hS2_pos) hratio
      _ = (d : ℝ) * Real.log ((1 + A) / (1 - A - T)) := Real.log_pow _ d
  have hlog1 : Real.log ((1 + A) / (1 - A - T)) ≤ (2 * A + T) / (1 - A - T) := by
    have hrew : (1 + A) / (1 - A - T) = 1 + (2 * A + T) / (1 - A - T) := by
      field_simp [hbase_pos.ne']; ring
    rw [hrew]
    have harg_pos : 0 < 1 + (2 * A + T) / (1 - A - T) := by
      rw [← hrew]; exact div_pos (by positivity) hbase_pos
    linarith [Real.log_le_sub_one_of_pos harg_pos]
  have h2AT_nn : 0 ≤ 2 * A + T := by
    have hT_nn : 0 ≤ T := mul_nonneg zero_le_two (gaussianQ_nonneg M)
    positivity
  have hdiv_half : (2 * A + T) / (1 - A - T) ≤ 2 * (2 * A + T) := by
    rw [div_le_iff₀ hbase_pos]; nlinarith
  have hA_bound : 4 * A ≤ 5 * Real.sqrt (β * Δ ^ 2 / Real.pi) := by
    have hA2 : A = Real.sqrt (β * Δ ^ 2 / Real.pi) / Real.sqrt 2 := by
      dsimp only [A]; rw [← Real.sqrt_div (by positivity)]; congr 1; ring
    rw [hA2]
    have hsq2 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
    rw [show 4 * (Real.sqrt (β * Δ ^ 2 / Real.pi) / Real.sqrt 2) =
        4 / Real.sqrt 2 * Real.sqrt (β * Δ ^ 2 / Real.pi) by ring]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    rw [div_le_iff₀ (Real.sqrt_pos.mpr two_pos)]; nlinarith
  have hT_bound : 2 * T ≤ 5 * (Real.exp (-9 / 2) / (Np * Real.sqrt (Real.pi * β * Δ ^ 2))) := by
    have hgordon : M * gaussianQ M < gaussianPDFReal 0 1 M := mul_gaussianQ_lt_gaussianPDFReal M
    have hpdf : gaussianPDFReal 0 1 M =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-M ^ 2 / 2) := by
      rw [gaussianPDFReal]; simp only [NNReal.coe_one, mul_one, sub_zero]
    have hq_le : gaussianQ M ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-M ^ 2 / 2) / M := by
      rw [le_div_iff₀ hM_pos, mul_comm, ← hpdf]; exact hgordon.le
    have hexp_le : Real.exp (-M ^ 2 / 2) ≤ Real.exp (-9 / 2) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h2T : 2 * T ≤ 4 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-9 / 2) / M) := by
      dsimp only [T]
      have h1 : 4 * gaussianQ M ≤
          4 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-M ^ 2 / 2) / M) :=
        mul_le_mul_of_nonneg_left hq_le (by norm_num)
      have h2 : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-M ^ 2 / 2) / M ≤
          (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-9 / 2) / M :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp_le (by positivity)) hM_pos.le
      linarith
    have hden_eq : Real.sqrt (2 * Real.pi) * M =
        Real.sqrt 2 * (Np * Real.sqrt (Real.pi * β * Δ ^ 2)) := by
      dsimp only [M, s]
      rw [Real.sqrt_mul zero_le_two, show Real.pi * β * Δ ^ 2 = Real.pi * (β * Δ ^ 2) by ring,
        Real.sqrt_mul Real.pi_pos.le]
      ring
    have hrew : 4 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-9 / 2) / M) =
        (4 / Real.sqrt 2) * (Real.exp (-9 / 2) / (Np * Real.sqrt (Real.pi * β * Δ ^ 2))) := by
      have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have h2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      have hden_ne : Np * Real.sqrt (Real.pi * β * Δ ^ 2) ≠ 0 := by positivity
      calc
        4 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-9 / 2) / M)
          = 4 * Real.exp (-9 / 2) / (Real.sqrt (2 * Real.pi) * M) := by
              field_simp [hpi_ne, hM_pos.ne']
        _ = 4 * Real.exp (-9 / 2) / (Real.sqrt 2 * (Np * Real.sqrt (Real.pi * β * Δ ^ 2))) := by
              rw [hden_eq]
        _ = (4 / Real.sqrt 2) * (Real.exp (-9 / 2) / (Np * Real.sqrt (Real.pi * β * Δ ^ 2))) := by
              field_simp [h2_ne, hden_ne]
    rw [hrew] at h2T
    have h45 : 4 / Real.sqrt 2 ≤ (5 : ℝ) := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr two_pos)]
      have hsq2 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
      nlinarith
    exact h2T.trans (mul_le_mul_of_nonneg_right h45 (by positivity))
  have hstep : Real.log ((1 + A) / (1 - A - T)) ≤
      5 * (Real.sqrt (β * Δ ^ 2 / Real.pi) +
        Real.exp (-9 / 2) / (Np * Real.sqrt (Real.pi * β * Δ ^ 2))) := by
    linarith
  calc
    Real.log (gaussianLatticeSum β Δ y₀ a b z₁ / gaussianLatticeSum β Δ y₀ a b z₂)
      ≤ (d : ℝ) * Real.log ((1 + A) / (1 - A - T)) := hlog_le
    _ ≤ (d : ℝ) * (5 * (Real.sqrt (β * Δ ^ 2 / Real.pi) +
          Real.exp (-9 / 2) / (Np * Real.sqrt (Real.pi * β * Δ ^ 2)))) :=
        mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg d)
    _ = 5 * (d : ℝ) * (Real.sqrt (β * Δ ^ 2 / Real.pi) +
          Real.exp (-9 / 2) / (Np * Real.sqrt (Real.pi * β * Δ ^ 2))) := by ring

end GaussianLatticeMultiD

/-! ### Laurent–Massart chi-squared upper tail and isotropic Gaussian ball complements -/

section LaurentMassart

/-- Exact exponential moment of the square of a standard normal variable: for $t < 1/2$,
$\int e^{t x^2}\,\mathrm{d}\mathcal{N}(0, 1)(x) = 1 / \sqrt{1 - 2t}$. -/
theorem integral_exp_mul_sq_stdGaussianReal {t : ℝ} (ht : t < 1 / 2) :
    (∫ x : ℝ, Real.exp (t * x ^ 2) ∂gaussianReal 0 1) = 1 / Real.sqrt (1 - 2 * t) := by
  have hmgf := TauCeti.Probability.mgf_sq_gaussianReal_one (m := 0) (t := t) (by linarith)
  simp only [mgf, zero_pow two_ne_zero, zero_mul, zero_div, Real.exp_zero, mul_one] at hmgf
  rw [hmgf]
  have hb : 0 < 1 - 2 * t := by linarith
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hb.le, ← Real.sqrt_eq_rpow,
    one_div]

/-- Elementary logarithmic-rational inequality underlying the Laurent–Massart bound: for every
$t \in [0, 1/2)$, $-\frac{1}{2} \log(1 - 2t) - t \le \frac{t^2}{1 - 2t}$. -/
theorem neg_half_mul_log_one_sub_two_mul_sub_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1 / 2) :
    -(1 / 2 : ℝ) * Real.log (1 - 2 * t) - t ≤ t ^ 2 / (1 - 2 * t) := by
  let g : ℝ → ℝ := fun u ↦ u ^ 2 / (1 - 2 * u) + u + (1 / 2) * Real.log (1 - 2 * u)
  have hg0 : g 0 = 0 := by simp [g]
  have hderiv : ∀ u ∈ Ico (0 : ℝ) (1 / 2),
      HasDerivAt g (2 * u ^ 2 / (1 - 2 * u) ^ 2) u := by
    intro u hu
    have h12u : 0 < 1 - 2 * u := by linarith [hu.2]
    have hd_den : HasDerivAt (fun v : ℝ ↦ 1 - 2 * v) (-2) u := by
      simpa using ((hasDerivAt_id u).const_mul 2).const_sub (1 : ℝ)
    have hd_num : HasDerivAt (fun v : ℝ ↦ v ^ 2) (2 * u) u := by
      simpa using hasDerivAt_pow 2 u
    have hd_q : HasDerivAt (fun v : ℝ ↦ v ^ 2 / (1 - 2 * v))
        ((2 * u * (1 - 2 * u) - u ^ 2 * (-2)) / (1 - 2 * u) ^ 2) u :=
      hd_num.div hd_den h12u.ne'
    have hd_log : HasDerivAt (fun v : ℝ ↦ (1 / 2) * Real.log (1 - 2 * v))
        ((1 / 2) * ((-2) / (1 - 2 * u))) u :=
      (hd_den.log h12u.ne').const_mul (1 / 2)
    refine ((hd_q.add (hasDerivAt_id u)).add hd_log).congr_deriv ?_
    field_simp [h12u.ne']; ring
  have hmono : MonotoneOn g (Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
    · exact fun u hu ↦ (hderiv u ⟨hu.1, hu.2.trans_lt ht1⟩).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      exact (hderiv u ⟨hu.1.le, hu.2.trans ht1⟩).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      rw [(hderiv u ⟨hu.1.le, hu.2.trans ht1⟩).deriv]
      positivity
  have hgt : 0 ≤ g t := by
    rw [← hg0]
    exact hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  dsimp only [g] at hgt
  linarith

/-- **Laurent–Massart upper tail inequality for $\chi^2_d$** on `Fin d → ℝ`: for $d$ i.i.d.
standard normal coordinates and every $x \ge 0$,
$\mathbb{P}(\sum_{i=1}^d Z_i^2 \ge d + 2\sqrt{dx} + 2x) \le e^{-x}$. -/
theorem measureReal_sum_sq_ge_laurent_massart (d : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).real
        {v : Fin d → ℝ |
          (d : ℝ) + 2 * Real.sqrt ((d : ℝ) * x) + 2 * x ≤ ∑ i : Fin d, v i ^ 2} ≤
      Real.exp (-x) := by
  let μ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp only [neg_zero, Real.exp_zero]
    exact measureReal_le_one
  · rcases eq_or_ne d 0 with rfl | hd_ne
    · have hempty : {v : Fin 0 → ℝ |
          ((0 : ℕ) : ℝ) + 2 * Real.sqrt (((0 : ℕ) : ℝ) * x) + 2 * x ≤
            ∑ i : Fin 0, v i ^ 2} = ∅ := by
        ext v
        simp only [Nat.cast_zero, zero_mul, Real.sqrt_zero, mul_zero, zero_add,
          Finset.univ_eq_empty, Finset.sum_empty, Set.mem_ofPred_eq, mem_empty_iff_false,
          iff_false, not_le]
        linarith
      rw [hempty, measureReal_empty]
      exact (Real.exp_pos _).le
    · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd_ne)
      set s : ℝ := Real.sqrt ((d : ℝ) * x)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos hd_pos hx_pos)
      set t : ℝ := x / (s + 2 * x)
      have ht_pos : 0 < t := div_pos hx_pos (by positivity)
      have ht_lt : t < 1 / 2 := by
        dsimp only [t]; rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith
      have h12t : 1 - 2 * t = s / (s + 2 * x) := by
        dsimp only [t]
        have hden : s + 2 * x ≠ 0 := by positivity
        field_simp [hden]; ring
      have h12t_pos : 0 < 1 - 2 * t := by linarith
      set u : ℝ := (d : ℝ) + 2 * s + 2 * x
      have hint :
          Integrable (fun v : Fin d → ℝ ↦ Real.exp (t * ∑ i : Fin d, v i ^ 2)) μ := by
        have hmem := (TauCeti.Probability.mem_integrableExpSet_sum_mul_sq_pi_gaussianReal_iff
          (fun _ : Fin d ↦ (1 : ℝ)) t).mpr (fun _ ↦ by linarith)
        simpa [integrableExpSet, μ] using hmem
      have hmgf_eq : mgf (fun v : Fin d → ℝ ↦ ∑ i : Fin d, v i ^ 2) μ t =
          Real.exp (-(d : ℝ) / 2 * Real.log (1 - 2 * t)) := by
        have hm := TauCeti.Probability.mgf_sum_mul_sq_pi_gaussianReal
          (w := fun _ : Fin d ↦ (1 : ℝ)) (t := t) (fun _ ↦ by linarith)
        simp only [one_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hm
        rw [hm, ← Real.rpow_natCast, ← Real.rpow_mul h12t_pos.le,
          Real.rpow_def_of_pos h12t_pos]
        congr 1; ring
      have hmarkov : μ.real {v : Fin d → ℝ | u ≤ ∑ i : Fin d, v i ^ 2} ≤
          Real.exp (-t * u) * mgf (fun v : Fin d → ℝ ↦ ∑ i : Fin d, v i ^ 2) μ t :=
        measure_ge_le_exp_mul_mgf u ht_pos.le hint
      rw [hmgf_eq, ← Real.exp_add] at hmarkov
      refine hmarkov.trans (Real.exp_le_exp.mpr ?_)
      have hlog := neg_half_mul_log_one_sub_two_mul_sub_le ht_pos.le ht_lt
      have hdlog : -(d : ℝ) / 2 * Real.log (1 - 2 * t) - (d : ℝ) * t ≤
          (d : ℝ) * (t ^ 2 / (1 - 2 * t)) := by
        have h := mul_le_mul_of_nonneg_left hlog hd_pos.le
        linarith
      have hquad : (d : ℝ) * (t ^ 2 / (1 - 2 * t)) - t * (2 * s + 2 * x) = -x := by
        have hden : s + 2 * x ≠ 0 := by positivity
        have hssq : s ^ 2 = (d : ℝ) * x := Real.sq_sqrt (by positivity)
        rw [h12t]
        dsimp only [t]
        field_simp [hden, hs_pos.ne']
        linear_combination -hssq
      linarith

/-- **Laurent–Massart upper tail inequality** on `EuclideanSpace ℝ (Fin d)` equipped with the
standard isotropic Gaussian law `Measure.map (WithLp.equiv 2 _).symm (Measure.pi _)`. -/
theorem measureReal_euclideanSpace_norm_sq_ge_laurent_massart (d : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ((Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map
        (WithLp.equiv 2 (Fin d → ℝ)).symm).real
        {v : EuclideanSpace ℝ (Fin d) |
          (d : ℝ) + 2 * Real.sqrt ((d : ℝ) * x) + 2 * x ≤ ‖v‖ ^ 2} ≤
      Real.exp (-x) := by
  let e := (WithLp.equiv 2 (Fin d → ℝ)).symm
  have he_meas : Measurable e := WithLp.measurable_toLp 2 (Fin d → ℝ)
  have hset_meas : MeasurableSet {v : EuclideanSpace ℝ (Fin d) |
      (d : ℝ) + 2 * Real.sqrt ((d : ℝ) * x) + 2 * x ≤ ‖v‖ ^ 2} :=
    measurableSet_le measurable_const (continuous_norm.pow 2).measurable
  rw [Measure.real, Measure.map_apply he_meas hset_meas]
  have hpre : e ⁻¹' {v : EuclideanSpace ℝ (Fin d) |
        (d : ℝ) + 2 * Real.sqrt ((d : ℝ) * x) + 2 * x ≤ ‖v‖ ^ 2} =
      {v : Fin d → ℝ |
        (d : ℝ) + 2 * Real.sqrt ((d : ℝ) * x) + 2 * x ≤ ∑ i : Fin d, v i ^ 2} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, e]
    rw [EuclideanSpace.norm_sq_eq]
    have hnorm : ∀ i : Fin d,
        ‖((WithLp.equiv 2 (Fin d → ℝ)).symm v) i‖ ^ 2 = v i ^ 2 := fun i ↦ by
      rw [Real.norm_eq_abs, sq_abs]; rfl
    simp_rw [hnorm]
  rw [hpre]
  exact measureReal_sum_sq_ge_laurent_massart d hx

private lemma isotropic_ball_threshold_algebra {d : ℕ} {β r : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (hd : (d : ℝ) ≤ β * r ^ 2 / 4) :
    (d : ℝ) + 2 * Real.sqrt ((d : ℝ) * (β * r ^ 2 / 32)) + 2 * (β * r ^ 2 / 32) ≤
      (9 / 16 : ℝ) * (β * r ^ 2) := by
  set x : ℝ := β * r ^ 2 / 32
  have hx : 0 < x := by positivity
  have hd8 : (d : ℝ) ≤ 8 * x := by dsimp only [x]; linarith
  have hsq : Real.sqrt ((d : ℝ) * x) ≤ 4 * x := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith⟩
  dsimp only [x] at hd8 hsq ⊢
  linarith

/-- Isotropic Gaussian ball-complement tail bound (non-strict inequality) on `Fin d → ℝ`: for
$\beta > 0$, $r > 0$, and $d \le \beta r^2 / 4$, under $\mathcal{N}(0, \beta^{-1} I_d)$,
$\mathbb{P}(\sqrt{\sum_{i=1}^d X_i^2} \ge \frac{3}{4} r) \le e^{-\beta r^2 / 32}$. -/
theorem gaussian_compl_ball_ge_le_exp_neg_div_32 (d : ℕ) {β r : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (hd : (d : ℝ) ≤ β * r ^ 2 / 4) :
    (Measure.pi fun _ : Fin d ↦ gaussianReal 0 ⟨β⁻¹, inv_nonneg.mpr hβ.le⟩).real
        {v : Fin d → ℝ | (3 / 4 : ℝ) * r ≤ Real.sqrt (∑ i : Fin d, v i ^ 2)} ≤
      Real.exp (-(β * r ^ 2) / 32) := by
  let vvar : ℝ≥0 := ⟨β⁻¹, inv_nonneg.mpr hβ.le⟩
  let σ : ℝ := Real.sqrt (vvar : ℝ)
  have hσ_sq : σ ^ 2 = β⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hβ.le)
  have hv : gaussianReal 0 vvar = (gaussianReal (0 : ℝ) 1).map (σ * ·) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.coe_injective (Real.sq_sqrt vvar.coe_nonneg).symm
  have hpi : (Measure.pi fun _ : Fin d ↦ gaussianReal (0 : ℝ) vvar) =
      (Measure.pi fun _ : Fin d ↦ gaussianReal (0 : ℝ) 1).map (fun y i ↦ σ * y i) := by
    have : ∀ _ : Fin d, SigmaFinite ((gaussianReal (0 : ℝ) 1).map (σ * ·)) := fun _ ↦ by
      rw [← hv]; infer_instance
    simp only [hv]
    exact (Measure.pi_map_pi fun _ ↦ (measurable_const_mul σ).aemeasurable).symm
  have hmap_meas : Measurable (fun (y : Fin d → ℝ) i ↦ σ * y i) :=
    Measurable.of_eval fun i ↦ (measurable_const_mul σ).comp (measurable_pi_apply i)
  have hset_meas : MeasurableSet
      {v : Fin d → ℝ | (3 / 4 : ℝ) * r ≤ Real.sqrt (∑ i : Fin d, v i ^ 2)} :=
    measurableSet_le measurable_const (by fun_prop)
  rw [hpi, Measure.real, Measure.map_apply hmap_meas hset_meas]
  have hsub : (fun (y : Fin d → ℝ) i ↦ σ * y i) ⁻¹'
        {v : Fin d → ℝ | (3 / 4 : ℝ) * r ≤ Real.sqrt (∑ i : Fin d, v i ^ 2)} ⊆
      {y : Fin d → ℝ |
        (d : ℝ) + 2 * Real.sqrt ((d : ℝ) * (β * r ^ 2 / 32)) + 2 * (β * r ^ 2 / 32) ≤
          ∑ i : Fin d, y i ^ 2} := by
    intro y hy
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hy ⊢
    have hsum_nn : 0 ≤ ∑ i : Fin d, (σ * y i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hsq : ((3 / 4 : ℝ) * r) ^ 2 ≤ ∑ i : Fin d, (σ * y i) ^ 2 := by
      rwa [Real.le_sqrt (by positivity) hsum_nn] at hy
    have hfactor : ∑ i : Fin d, (σ * y i) ^ 2 = β⁻¹ * ∑ i : Fin d, y i ^ 2 := by
      simp_rw [mul_pow, hσ_sq, ← Finset.mul_sum]
    rw [hfactor] at hsq
    have hscaled : (9 / 16 : ℝ) * (β * r ^ 2) ≤ ∑ i : Fin d, y i ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hsq hβ.le
      rw [← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul] at hmul
      linarith
    exact (isotropic_ball_threshold_algebra hβ hr hd).trans hscaled
  have hmono := measureReal_mono (μ := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) hsub
  rw [Measure.real] at hmono
  have hlm := measureReal_sum_sq_ge_laurent_massart d (x := β * r ^ 2 / 32) (by positivity)
  rw [Measure.real] at hlm
  rw [show -(β * r ^ 2) / 32 = -(β * r ^ 2 / 32) by ring]
  exact hmono.trans hlm

/-- Isotropic Gaussian ball-complement tail bound (strict inequality) on `Fin d → ℝ`: for
$\beta > 0$, $r > 0$, and $d \le \beta r^2 / 4$, under $\mathcal{N}(0, \beta^{-1} I_d)$,
$\mathbb{P}(\sqrt{\sum_{i=1}^d X_i^2} > \frac{3}{4} r) \le e^{-\beta r^2 / 32}$. -/
theorem gaussian_compl_ball_le_exp_neg_div_32 (d : ℕ) {β r : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (hd : (d : ℝ) ≤ β * r ^ 2 / 4) :
    (Measure.pi fun _ : Fin d ↦ gaussianReal 0 ⟨β⁻¹, inv_nonneg.mpr hβ.le⟩).real
        {v : Fin d → ℝ | (3 / 4 : ℝ) * r < Real.sqrt (∑ i : Fin d, v i ^ 2)} ≤
      Real.exp (-(β * r ^ 2) / 32) := by
  let vvar : ℝ≥0 := ⟨β⁻¹, inv_nonneg.mpr hβ.le⟩
  have hsub : {v : Fin d → ℝ | (3 / 4 : ℝ) * r < Real.sqrt (∑ i : Fin d, v i ^ 2)} ⊆
      {v : Fin d → ℝ | (3 / 4 : ℝ) * r ≤ Real.sqrt (∑ i : Fin d, v i ^ 2)} :=
    fun _ hv ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hv))
  have hmono := measureReal_mono (μ := Measure.pi fun _ : Fin d ↦ gaussianReal 0 vvar) hsub
  exact hmono.trans (gaussian_compl_ball_ge_le_exp_neg_div_32 d hβ hr hd)

/-- Isotropic Gaussian ball-complement tail bound on `EuclideanSpace ℝ (Fin d)`: for
$\beta > 0$, $r > 0$, and $d \le \beta r^2 / 4$, under the pushed-forward law
$\mathcal{N}(0, \beta^{-1} I_d)$ on `EuclideanSpace ℝ (Fin d)`,
$\mathbb{P}(\|X\|_2 > \frac{3}{4} r) \le e^{-\beta r^2 / 32}$. -/
theorem gaussian_euclideanSpace_compl_ball_le_exp_neg_div_32 (d : ℕ) {β r : ℝ} (hβ : 0 < β)
    (hr : 0 < r) (hd : (d : ℝ) ≤ β * r ^ 2 / 4) :
    ((Measure.pi fun _ : Fin d ↦ gaussianReal 0 ⟨β⁻¹, inv_nonneg.mpr hβ.le⟩).map
        (WithLp.equiv 2 (Fin d → ℝ)).symm).real
        {v : EuclideanSpace ℝ (Fin d) | (3 / 4 : ℝ) * r < ‖v‖} ≤
      Real.exp (-(β * r ^ 2) / 32) := by
  let e := (WithLp.equiv 2 (Fin d → ℝ)).symm
  have he_meas : Measurable e := WithLp.measurable_toLp 2 (Fin d → ℝ)
  have hset_meas : MeasurableSet {v : EuclideanSpace ℝ (Fin d) | (3 / 4 : ℝ) * r < ‖v‖} :=
    measurableSet_lt measurable_const continuous_norm.measurable
  rw [Measure.real, Measure.map_apply he_meas hset_meas]
  have hpre : e ⁻¹' {v : EuclideanSpace ℝ (Fin d) | (3 / 4 : ℝ) * r < ‖v‖} =
      {v : Fin d → ℝ | (3 / 4 : ℝ) * r < Real.sqrt (∑ i : Fin d, v i ^ 2)} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, e]
    rw [EuclideanSpace.norm_eq]
    have hnorm : ∀ i : Fin d,
        ‖((WithLp.equiv 2 (Fin d → ℝ)).symm v) i‖ ^ 2 = v i ^ 2 := fun i ↦ by
      rw [Real.norm_eq_abs, sq_abs]; rfl
    simp_rw [hnorm]
  rw [hpre]
  exact gaussian_compl_ball_le_exp_neg_div_32 d hβ hr hd

end LaurentMassart

/-! ### Explicit $d = 1$ non-vacuity witnesses -/

section Witnesses

/-- Explicit $d = 1$ non-vacuity witness for `ProbabilityTheory.log_gaussianLatticeSum_div_le`
with $\beta = 1$, $\Delta = 1$, $N_p = 3$, box $[-4, 4]$, $y_0 = 0$, $z_1 = 0$, and $z_2 = 1/2$. -/
theorem gaussianLatticeSum_dim_one_witness :
    Real.log (gaussianLatticeSum 1 1 (0 : EuclideanSpace ℝ (Fin 1)) (fun _ ↦ -4) (fun _ ↦ 4)
        (0 : EuclideanSpace ℝ (Fin 1)) /
      gaussianLatticeSum 1 1 (0 : EuclideanSpace ℝ (Fin 1)) (fun _ ↦ -4) (fun _ ↦ 4)
        (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 / 2 : ℝ))) ≤
      5 * (1 : ℝ) * (Real.sqrt (1 * 1 ^ 2 / Real.pi) +
        Real.exp (-9 / 2) / (3 * Real.sqrt (Real.pi * 1 * 1 ^ 2))) := by
  have h := log_gaussianLatticeSum_div_le (d := 1) (β := 1) (Δ := 1) (Np := 3)
    one_pos one_pos (by norm_num) (by norm_num)
    (0 : EuclideanSpace ℝ (Fin 1)) (a := fun _ ↦ -4) (b := fun _ ↦ 4)
    (fun _ ↦ by norm_num)
    (0 : EuclideanSpace ℝ (Fin 1)) (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 / 2 : ℝ))
    (fun _ ↦ by simp only [PiLp.zero_apply]; norm_num)
    (fun _ ↦ by simp only [PiLp.zero_apply]; norm_num)
  simpa only [Nat.cast_one] using h

/-- Explicit $d = 1$ non-vacuity witness for
`ProbabilityTheory.measureReal_sum_sq_ge_laurent_massart` and
`ProbabilityTheory.gaussian_compl_ball_le_exp_neg_div_32` at $\beta = 1$, $r = 2$, $x = 1$. -/
theorem laurent_massart_dim_one_witness :
    (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1).real
        {v : Fin 1 → ℝ | (5 : ℝ) ≤ ∑ i : Fin 1, v i ^ 2} ≤ Real.exp (-1) ∧
    (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 ⟨(1 : ℝ)⁻¹, by norm_num⟩).real
        {v : Fin 1 → ℝ | (3 / 2 : ℝ) < Real.sqrt (∑ i : Fin 1, v i ^ 2)} ≤
      Real.exp (-1 / 8) := by
  constructor
  · have h := measureReal_sum_sq_ge_laurent_massart 1 (x := 1) zero_le_one
    have hval : ((1 : ℕ) : ℝ) + 2 * Real.sqrt (((1 : ℕ) : ℝ) * 1) + 2 * 1 = 5 := by norm_num
    rwa [hval] at h
  · have h := gaussian_compl_ball_le_exp_neg_div_32 1 (β := 1) (r := 2)
      one_pos two_pos (by norm_num)
    simpa only [show (3 / 4 : ℝ) * 2 = 3 / 2 by norm_num,
      show -(1 * (2 : ℝ) ^ 2) / 32 = -1 / 8 by norm_num] using h

end Witnesses

end ProbabilityTheory

end
