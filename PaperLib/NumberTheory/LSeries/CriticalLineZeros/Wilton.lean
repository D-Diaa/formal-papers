module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Wilton's Truncated Fourier Bound and Log-Shifted Dirichlet Series

This module establishes two reusable analytic tools for $1$-periodic cusp-type Fourier series on
the upper half-plane $\mathbb{H}$ and entire continuations of log-shifted Dirichlet series:

1. **Wilton's truncated Fourier series bound**: for arbitrary decay exponent $\kappa > 0$ and any
   $1$-periodic Fourier series $f(w) = \sum_{n=1}^{\infty} a(n) e^{2\pi i n w}$ satisfying
   $\lVert f(w) \rVert \le A / (\mathrm{Im}\,w)^{\kappa/2}$ on $\mathbb{H}$, the finite partial
   sums `wiltonPartialSum` approximate $\mathbf{1}_{\mathrm{Im}\,w > 1/(2\pi M)} f(w)$ uniformly
   with error $O(e^{-2\pi (\mathrm{Im}\,w)(M+1)} M^{\kappa/2} \log M)$, together with
   subexponential Fourier coefficient majorants and $\lambda$-scaled corollaries at
   $w = z / \lambda$.
2. **Log-shifted Dirichlet series entire continuation**: for an entire function $L$ represented on
   $\mathrm{Re}(s) > \sigma_0$ by $\sum_{n=1}^{\infty} a(n) n^{-s}$ with $a(n) = 0$ for $n < c$,
   the shifted series $L^\star(s) = c^s L(s) - a(c)$ and the horizontal ray integral
   $L_1(s) = c^{-s} \int_0^\infty L^\star(s + u)\,\mathrm{d}u$ yield an entire continuation of
   $\sum_{n \ge c+1} \frac{a(n)}{\log(n/c)} n^{-s}$ preserving polynomial growth on vertical
   strips and satisfying a vertical contour antiderivative identity.

## Main declarations

- `PaperLib.CriticalLineZeros.wiltonPartialSum`: finite Fourier partial sum
  $\sum_{m=1}^M a(m) e^{2\pi i m w}$, with `wiltonPartialSum_def`, `wiltonPartialSum_zero`,
  `wiltonPartialSum_succ`, and `wiltonPartialSum_const_one` API lemmas.
- `PaperLib.CriticalLineZeros.norm_exp_two_pi_I_mul_uhp`: norm identity
  $\lVert e^{2\pi i m w} \rVert = e^{-2\pi m\,\mathrm{Im}\,w}$ on $\mathbb{H}$.
- `PaperLib.CriticalLineZeros.wilton_coeff_majorant`: subexponential Fourier coefficient bound
  $\lVert a(n + 1) \rVert r^{n + 1} \le B (\sqrt{r})^{n + 1}$ for $0 < r < 1$.
- `PaperLib.CriticalLineZeros.exists_wilton_bound`,
  `PaperLib.CriticalLineZeros.exists_wilton_bound_scaled`: Wilton's uniform truncated Fourier
  series error bound $O(e^{-2\pi (\mathrm{Im}\,w)(M+1)} M^{\kappa/2} \log M)$ and its
  $\lambda$-scaled version.
- `PaperLib.CriticalLineZeros.shiftedDirichlet`,
  `PaperLib.CriticalLineZeros.logShiftedDirichlet`: shifted and log-shifted Dirichlet series
  $L^\star(s) = c^s L(s) - a(c)$ and
  $L_1(s) = c^{-s} \int_0^\infty L^\star(s + u)\,\mathrm{d}u$, with `shiftedDirichlet_def` and
  `logShiftedDirichlet_def`.
- `PaperLib.CriticalLineZeros.differentiable_logShiftedDirichlet`,
  `PaperLib.CriticalLineZeros.hasSum_logShiftedDirichlet`,
  `PaperLib.CriticalLineZeros.integral_shiftedDirichlet_vertical`,
  `PaperLib.CriticalLineZeros.exists_logShiftedDirichlet_vertical_bound`: entire continuation,
  Dirichlet series representation for $\mathrm{Re}(s) > \sigma_0$, vertical contour
  antiderivative identity, and vertical-strip polynomial growth preservation.
-/

public section

open Complex Filter MeasureTheory Set
open scoped Topology UpperHalfPlane

namespace PaperLib.CriticalLineZeros

/-! ### Part 1: Wilton's truncated Fourier series bound -/

/-- Finite Fourier partial sum $\sum_{m=1}^M a(m) e^{2\pi i m w}$ on the upper half-plane. -/
@[expose]
noncomputable def wiltonPartialSum (a : ℕ → ℂ) (M : ℕ) (w : ℍ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 M, a m * Complex.exp (2 * Real.pi * Complex.I * m * w)

/-- Definitional unfolding of `wiltonPartialSum`. -/
theorem wiltonPartialSum_def (a : ℕ → ℂ) (M : ℕ) (w : ℍ) :
    wiltonPartialSum a M w =
      ∑ m ∈ Finset.Icc 1 M, a m * Complex.exp (2 * Real.pi * Complex.I * m * w) :=
  rfl

/-- At `M = 0`, `wiltonPartialSum` vanishes. -/
@[simp, grind =]
theorem wiltonPartialSum_zero (a : ℕ → ℂ) (w : ℍ) : wiltonPartialSum a 0 w = 0 := by
  simp [wiltonPartialSum_def]

/-- Recurrence step for `wiltonPartialSum`. -/
@[simp, grind =]
theorem wiltonPartialSum_succ (a : ℕ → ℂ) (M : ℕ) (w : ℍ) :
    wiltonPartialSum a (M + 1) w =
      wiltonPartialSum a M w +
        a (M + 1) * Complex.exp (2 * Real.pi * Complex.I * (M + 1 : ℕ) * w) := by
  rw [wiltonPartialSum_def, wiltonPartialSum_def, Finset.sum_Icc_succ_top (Nat.le_add_left 1 M)]

/-- Evaluation of `wiltonPartialSum` at `M = 1` with unit coefficients. -/
theorem wiltonPartialSum_const_one (w : ℍ) :
    wiltonPartialSum (fun _ ↦ 1) 1 w = Complex.exp (2 * Real.pi * Complex.I * w) := by
  simp

private lemma integral_circle_zpow (r : ℝ) (j : ℤ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ j =
      if j = 0 then (2 * Real.pi : ℂ) else 0 := by
  have hfn : ∀ θ : ℝ, ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ j =
      (r : ℂ) ^ j * Complex.exp (j * Complex.I * θ) := fun θ ↦ by
    rw [mul_zpow, ← Complex.exp_int_mul]; congr 2; ring
  simp_rw [hfn, intervalIntegral.integral_const_mul]
  split_ifs with hj
  · simp [hj]
  · have hc : (j : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hj) Complex.I_ne_zero
    have h := integral_exp_mul_complex (a := 0) (b := 2 * Real.pi) hc
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_mul,
      Complex.ofReal_ofNat] at h
    rw [h, show (j : ℂ) * Complex.I * (2 * Real.pi : ℂ) = j * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, sub_self, zero_div, mul_zero]

/-- Norm of the $m$-th Fourier exponential $e^{2\pi i m w}$ on the upper half-plane $\mathbb{H}$. -/
theorem norm_exp_two_pi_I_mul_uhp (m : ℕ) (w : ℍ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * m * w)‖ = Real.exp (-(2 * Real.pi * m * w.im)) := by
  rw [Complex.norm_exp]; congr 1
  rw [← Complex.re_add_im w]
  simp [mul_add]

private lemma wilton_circle_im (θ β : ℝ) (M : ℕ) :
    ((θ / (2 * Real.pi) : ℂ) + Complex.I * (β / (2 * Real.pi * M))).im =
      β / (2 * Real.pi * M) := by
  have heq : (θ / (2 * Real.pi) : ℂ) + Complex.I * (β / (2 * Real.pi * M)) =
      ((θ / (2 * Real.pi) : ℝ) : ℂ) + Complex.I * ((β / (2 * Real.pi * M) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [heq, Complex.add_im, Complex.mul_im]
  simp only [Complex.ofReal_im, Complex.ofReal_re, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add]

private lemma exp_two_pi_I_mul_circle_point (θ β : ℝ) {M : ℕ} (hM : 0 < M) :
    Complex.exp (2 * Real.pi * Complex.I *
      ((θ / (2 * Real.pi) : ℂ) + Complex.I * (β / (2 * Real.pi * M)))) =
      Real.exp (-β / M) * Complex.exp (Complex.I * θ) := by
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by norm_cast; positivity
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have h1 : 2 * Real.pi * Complex.I *
      ((θ / (2 * Real.pi) : ℂ) + Complex.I * (β / (2 * Real.pi * M))) =
      (-β / M : ℂ) + Complex.I * θ := by
    calc 2 * Real.pi * Complex.I * ((θ / (2 * Real.pi) : ℂ) + Complex.I * (β / (2 * Real.pi * M)))
        = Complex.I * θ * ((2 * Real.pi : ℂ) / (2 * Real.pi)) +
            (Complex.I ^ 2) * (β / M) * ((2 * Real.pi : ℂ) / (2 * Real.pi)) := by
              field_simp [hpi, hM']
      _ = (-β / M : ℂ) + Complex.I * θ := by rw [div_self hpi, Complex.I_sq]; ring
  rw [h1, Complex.exp_add]; congr 1; norm_cast

/-- Subexponential Fourier coefficient majorant for a $1$-periodic series converging on
$\mathbb{H}$: for every $0 < r < 1$, there exists $B \ge 0$ such that
$\lVert a(n + 1) \rVert r^{n + 1} \le B (\sqrt{r})^{n + 1}$ for all $n \in \mathbb{N}$. -/
theorem wilton_coeff_majorant (a : ℕ → ℂ) (f : ℍ → ℂ)
    (hf_sum : ∀ w : ℍ,
      HasSum (fun n : ℕ ↦ a (n + 1) * Complex.exp (2 * Real.pi * Complex.I * (n + 1) * w)) (f w))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ‖a (n + 1)‖ * r ^ (n + 1) ≤ B * (Real.sqrt r) ^ (n + 1) := by
  have hy : 0 < -Real.log r / (4 * Real.pi) :=
    div_pos (neg_pos.mpr (Real.log_neg hr0 hr1)) (by positivity)
  let w₀ : ℍ := ⟨Complex.I * ((-Real.log r / (4 * Real.pi) : ℝ) : ℂ), by
    rw [Complex.mul_im]
    simpa only [Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, Complex.ofReal_re]
      using hy⟩
  have hterm : ∀ n : ℕ, ‖a (n + 1) * Complex.exp (2 * Real.pi * Complex.I * (n + 1) * w₀)‖ =
      ‖a (n + 1)‖ * (Real.sqrt r) ^ (n + 1) := fun n ↦ by
    have hexp := norm_exp_two_pi_I_mul_uhp (n + 1) w₀
    push_cast at hexp
    rw [norm_mul, hexp]; congr 1
    have hw₀ : w₀.im = -Real.log r / (4 * Real.pi) := by
      change (Complex.I * ((-Real.log r / (4 * Real.pi) : ℝ) : ℂ)).im = _
      rw [Complex.mul_im]
      simp only [Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, Complex.ofReal_re]
    rw [hw₀, show -(2 * Real.pi * ((n : ℝ) + 1) * (-Real.log r / (4 * Real.pi))) =
      (n + 1 : ℕ) * ((1 / 2 : ℝ) * Real.log r) by push_cast; field_simp; ring,
      Real.exp_nat_mul, mul_comm (1 / 2 : ℝ), Real.exp_mul, Real.exp_log hr0, Real.sqrt_eq_rpow]
  have h_tend : Tendsto (fun n : ℕ ↦ ‖a (n + 1)‖ * (Real.sqrt r) ^ (n + 1)) atTop (𝓝 0) := by
    simpa only [hterm, norm_zero] using (hf_sum w₀).summable.tendsto_atTop_zero.norm
  obtain ⟨B, hB⟩ := h_tend.bddAbove_range
  refine ⟨max B 0, le_max_right _ _, fun n ↦ ?_⟩
  have hn : ‖a (n + 1)‖ * (Real.sqrt r) ^ (n + 1) ≤ max B 0 := (hB ⟨n, rfl⟩).trans (le_max_left _ _)
  calc ‖a (n + 1)‖ * r ^ (n + 1)
      = (‖a (n + 1)‖ * (Real.sqrt r) ^ (n + 1)) * (Real.sqrt r) ^ (n + 1) := by
          rw [mul_assoc, ← mul_pow, Real.mul_self_sqrt hr0.le]
    _ ≤ max B 0 * (Real.sqrt r) ^ (n + 1) := by gcongr

private lemma wilton_cauchy_geom {q : ℂ} {r : ℝ} (M n : ℕ) (hq0 : q ≠ 0) (hr0 : 0 < r)
    (hrq : r ≠ ‖q‖) :
    let ζ : ℝ → ℂ := fun θ ↦ r * Complex.exp (Complex.I * θ)
    ((1 : ℂ) / (2 * Real.pi)) *
        ∫ θ in (0 : ℝ)..2 * Real.pi, (q ^ (M + 1) / (ζ θ ^ M * (ζ θ - q))) * ζ θ ^ (n + 1) =
      if ‖q‖ < r then (if M ≤ n then q ^ (n + 1) else 0)
      else (if n < M then -(q ^ (n + 1)) else 0) := by
  intro ζ
  have hζ_norm : ∀ θ : ℝ, ‖ζ θ‖ = r := fun θ ↦ by simp [ζ, Complex.norm_exp, abs_of_pos hr0]
  have hζ_ne : ∀ θ : ℝ, ζ θ ≠ 0 := fun θ ↦ norm_ne_zero_iff.mp ((hζ_norm θ).symm ▸ hr0.ne')
  have hζ_sub_q_ne : ∀ θ : ℝ, ζ θ - q ≠ 0 := fun θ heq ↦
    hrq ((hζ_norm θ).symm.trans (congrArg norm (sub_eq_zero.mp heq)))
  have hζ_cont : Continuous ζ := by fun_prop
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 := by norm_cast; positivity
  have h_swap : ∀ (c : ℕ → ℂ) (e : ℕ → ℤ) (C ρ : ℝ), 0 ≤ ρ → ρ < 1 →
      (∀ k θ, ‖c k * ζ θ ^ e k‖ ≤ C * ρ ^ k) →
      ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (∑' k : ℕ, c k * ζ θ ^ e k) =
        ∑' k : ℕ, if e k = 0 then (2 * Real.pi : ℂ) * c k else 0 :=
    fun c e C ρ hρ0 hρ1 hle ↦ by
      have hint : ∀ k : ℕ, Integrable (fun θ ↦ c k * ζ θ ^ e k)
          (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := fun k ↦
        ((continuous_const.mul (hζ_cont.zpow₀ _ fun θ ↦ Or.inl (hζ_ne θ))).intervalIntegrable
          0 (2 * Real.pi)).1
      have hnorm : Summable fun k : ℕ ↦
          ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖c k * ζ θ ^ e k‖ := by
        refine ((summable_geometric_of_lt_one hρ0 hρ1).mul_left ((2 * Real.pi) * C)).of_nonneg_of_le
          (fun _ ↦ setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _) fun k ↦ ?_
        calc ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖c k * ζ θ ^ e k‖
            ≤ ∫ _ in Set.Ioc (0 : ℝ) (2 * Real.pi), C * ρ ^ k :=
              setIntegral_mono_on (hint k).norm
                (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
                fun θ _ ↦ hle k θ
          _ = (2 * Real.pi) * C * ρ ^ k := by
              simp [Real.volume_real_Ioc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]; ring
      rw [← integral_tsum_of_summable_integral_norm hint hnorm]
      refine tsum_congr fun k ↦ ?_
      rw [← intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_const_mul,
        show ζ = fun θ : ℝ ↦ (r : ℂ) * Complex.exp (Complex.I * θ) from rfl,
        integral_circle_zpow r (e k)]
      split_ifs <;> ring
  rw [intervalIntegral.integral_of_le (by positivity)]
  by_cases hlt : ‖q‖ < r
  · simp only [ite_eq_left_iff.mpr fun h ↦ (h hlt).elim]
    have h_sum : ∀ θ : ℝ, HasSum (fun k : ℕ ↦ q ^ (M + 1 + k) * ζ θ ^ ((n : ℤ) - M - k))
        ((q ^ (M + 1) / (ζ θ ^ M * (ζ θ - q))) * ζ θ ^ (n + 1)) := fun θ ↦ by
      have hqζ : ‖q / ζ θ‖ < 1 := by rw [norm_div, hζ_norm θ, div_lt_one hr0]; exact hlt
      have hg := (hasSum_geometric_of_norm_lt_one hqζ).mul_left (q ^ (M + 1) * ζ θ ^ ((n : ℤ) - M))
      have hval : q ^ (M + 1) * ζ θ ^ ((n : ℤ) - M) * (1 - q / ζ θ)⁻¹ =
          (q ^ (M + 1) / (ζ θ ^ M * (ζ θ - q))) * ζ θ ^ (n + 1) := by
        rw [show (1 : ℂ) - q / ζ θ = (ζ θ - q) / ζ θ by field_simp [hζ_ne θ], inv_div,
          show (ζ θ) ^ ((n : ℤ) - M) = (ζ θ) ^ (n + 1) / ((ζ θ) ^ M * ζ θ) by
            rw [show ((n : ℤ) - M) = (n + 1 : ℤ) - (M + 1 : ℤ) by omega, zpow_sub₀ (hζ_ne θ)]
            norm_cast]
        field_simp [hζ_ne θ, hζ_sub_q_ne θ]
      refine hval ▸ hg.congr_fun fun k ↦ ?_
      rw [div_pow, pow_add, sub_eq_add_neg, zpow_add₀ (hζ_ne θ), zpow_neg, zpow_natCast]; ring
    rw [setIntegral_congr_fun measurableSet_Ioc (fun θ _ ↦ (h_sum θ).tsum_eq.symm),
      h_swap (fun k ↦ q ^ (M + 1 + k)) (fun k ↦ (n : ℤ) - M - k)
        (‖q‖ ^ (M + 1) * r ^ ((n : ℤ) - M)) (‖q‖ / r) (by positivity) ((div_lt_one hr0).mpr hlt)
        fun k θ ↦ le_of_eq (by
          rw [norm_mul, norm_pow, norm_zpow, hζ_norm θ, pow_add, sub_eq_add_neg,
            zpow_add₀ hr0.ne', zpow_neg, zpow_natCast, div_pow]; ring)]
    split_ifs with hMn
    · simp_rw [show ∀ k : ℕ, ((n : ℤ) - M - k = 0) ↔ k = n - M from fun k ↦ by omega, tsum_ite_eq,
        show M + 1 + (n - M) = n + 1 by omega]; field_simp [hpi_ne]
    · simp [show ∀ k : ℕ, (n : ℤ) - M - k ≠ 0 from fun k ↦ by omega]
  · simp only [ite_eq_right_iff.mpr fun h ↦ (hlt h).elim]
    have hr_lt_q : r < ‖q‖ := lt_of_le_of_ne (le_of_not_gt hlt) hrq
    have h_sum : ∀ θ : ℝ, HasSum (fun k : ℕ ↦ -(q ^ ((M : ℤ) - k)) * ζ θ ^ ((n : ℤ) + 1 + k - M))
        ((q ^ (M + 1) / (ζ θ ^ M * (ζ θ - q))) * ζ θ ^ (n + 1)) := fun θ ↦ by
      have hζq : ‖ζ θ / q‖ < 1 := by rw [norm_div, hζ_norm θ, div_lt_one hq_pos]; exact hr_lt_q
      have hg := (hasSum_geometric_of_norm_lt_one hζq).mul_left
        (-(q ^ (M : ℤ)) * ζ θ ^ ((n : ℤ) + 1 - M))
      have hval : -(q ^ (M : ℤ)) * ζ θ ^ ((n : ℤ) + 1 - M) * (1 - ζ θ / q)⁻¹ =
          (q ^ (M + 1) / (ζ θ ^ M * (ζ θ - q))) * ζ θ ^ (n + 1) := by
        rw [show (1 : ℂ) - ζ θ / q = -(ζ θ - q) / q by field_simp [hq0]; ring, inv_div,
          show (ζ θ) ^ ((n : ℤ) + 1 - M) = (ζ θ) ^ (n + 1) / (ζ θ) ^ M by
            rw [zpow_sub₀ (hζ_ne θ)]; norm_cast]
        rw [zpow_natCast, pow_succ q M]; field_simp [hq0, hζ_ne θ, hζ_sub_q_ne θ]
      refine hval ▸ hg.congr_fun fun k ↦ ?_
      rw [div_pow, zpow_sub₀ hq0, zpow_natCast, zpow_natCast,
        show ((n : ℤ) + 1 + k - M) = ((n : ℤ) + 1 - M) + k by omega,
        zpow_add₀ (hζ_ne θ), zpow_natCast]; ring
    rw [setIntegral_congr_fun measurableSet_Ioc (fun θ _ ↦ (h_sum θ).tsum_eq.symm),
      h_swap (fun k ↦ -(q ^ ((M : ℤ) - k))) (fun k ↦ (n : ℤ) + 1 + k - M)
        (‖q‖ ^ (M : ℤ) * r ^ ((n : ℤ) + 1 - M)) (r / ‖q‖) (by positivity)
        ((div_lt_one hq_pos).mpr hr_lt_q) fun k θ ↦ le_of_eq (by
          rw [norm_mul, norm_neg, norm_zpow, norm_zpow, hζ_norm θ, sub_eq_add_neg,
            zpow_add₀ hq_pos.ne', zpow_neg, zpow_natCast,
            show ((n : ℤ) + 1 + k - M) = ((n : ℤ) + 1 - M) + k by omega,
            zpow_add₀ hr0.ne', zpow_natCast, div_pow]; simp only [zpow_natCast]; ring)]
    split_ifs with hnM
    · simp_rw [show ∀ k : ℕ, ((n : ℤ) + 1 + k - M = 0) ↔ k = M - 1 - n from fun k ↦ by omega,
        tsum_ite_eq, show (M : ℤ) - ↑(M - 1 - n) = (n + 1 : ℕ) by omega, zpow_natCast]
      field_simp [hpi_ne]
    · simp [show ∀ k : ℕ, (n : ℤ) + 1 + k - M ≠ 0 from fun k ↦ by omega]

private lemma wilton_beta_spec {M : ℕ} (hM : 0 < M) (w : ℍ) :
    let β : ℝ := if 1 / (2 * Real.pi * M) < w.im then 1 / 2 else 3 / 2
    let r : ℝ := Real.exp (-β / M)
    let q : ℂ := Complex.exp (2 * Real.pi * Complex.I * w)
    (0 < β ∧ 1 / 2 ≤ β ∧ β ≤ 3 / 2) ∧ r < 1 ∧ (‖q‖ < r ↔ 1 / (2 * Real.pi * M) < w.im) ∧
      r ≠ ‖q‖ ∧ 1 / (2 * (M : ℝ)) ≤ |β / M - 2 * Real.pi * w.im| := by
  intro β r q
  have hM_pos : (0 : ℝ) < M := by positivity
  have hβ_bounds : 0 < β ∧ 1 / 2 ≤ β ∧ β ≤ 3 / 2 := by dsimp [β]; split_ifs <;> norm_num
  have hr1 : r < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hβ_bounds.1) hM_pos)
  have hq_norm : ‖q‖ = Real.exp (-(2 * Real.pi * w.im)) := by
    simpa [q] using norm_exp_two_pi_I_mul_uhp 1 w
  have h2M : 0 < 1 / (2 * (M : ℝ)) := by positivity
  have hM_half : 1 / (M : ℝ) = 2 * (1 / (2 * (M : ℝ))) := by ring
  have h_iff : ‖q‖ < r ↔ 1 / (2 * Real.pi * M) < w.im := by
    rw [hq_norm, Real.exp_lt_exp]; dsimp [r, β]; split_ifs with hlt
    · have h1 : 1 / (M : ℝ) < 2 * Real.pi * w.im :=
        (div_lt_iff₀ hM_pos).mpr (by linarith [(div_lt_iff₀ (by positivity)).mp hlt])
      have : -(1 / 2 : ℝ) / M = -(1 / (2 * (M : ℝ))) := by ring
      exact iff_of_true (by linarith) hlt
    · have h1 : 2 * Real.pi * w.im ≤ 1 / (M : ℝ) :=
        (le_div_iff₀ hM_pos).mpr (by linarith [(le_div_iff₀ (by positivity)).mp (le_of_not_gt hlt)])
      have : -(3 / 2 : ℝ) / M = -3 * (1 / (2 * (M : ℝ))) := by ring
      exact iff_of_false (by linarith) hlt
  have hη : 1 / (2 * (M : ℝ)) ≤ |β / M - 2 * Real.pi * w.im| := by
    by_cases hlt : 1 / (2 * Real.pi * M) < w.im
    · have h1 : 1 / (M : ℝ) < 2 * Real.pi * w.im :=
        (div_lt_iff₀ hM_pos).mpr (by linarith [(div_lt_iff₀ (by positivity)).mp hlt])
      have hβ_eq : β = 1 / 2 := ite_eq_left_iff.mpr fun h ↦ (h hlt).elim
      have : (1 / 2 : ℝ) / M = 1 / (2 * (M : ℝ)) := by ring
      rw [hβ_eq, abs_of_neg (by linarith)]; linarith
    · have h1 : 2 * Real.pi * w.im ≤ 1 / (M : ℝ) :=
        (le_div_iff₀ hM_pos).mpr (by linarith [(le_div_iff₀ (by positivity)).mp (le_of_not_gt hlt)])
      have hβ_eq : β = 3 / 2 := ite_eq_right_iff.mpr fun h ↦ (hlt h).elim
      have : (3 / 2 : ℝ) / M = 3 * (1 / (2 * (M : ℝ))) := by ring
      rw [hβ_eq, abs_of_nonneg (by linarith)]; linarith
  have hrq : r ≠ ‖q‖ := fun heq ↦ by
    have : β / M - 2 * Real.pi * w.im = 0 := by
      have hlog := congrArg Real.log heq
      rw [hq_norm, Real.log_exp, Real.log_exp, neg_div] at hlog; linarith
    rw [this, abs_zero] at hη; linarith
  exact ⟨hβ_bounds, hr1, h_iff, hrq, hη⟩

private lemma wilton_integral_eval (a : ℕ → ℂ) (f : ℍ → ℂ)
    (hf_sum : ∀ w : ℍ,
      HasSum (fun n : ℕ ↦ a (n + 1) * Complex.exp (2 * Real.pi * Complex.I * (n + 1) * w)) (f w))
    (M : ℕ) (hM : 2 ≤ M) (w : ℍ) :
    let β : ℝ := if 1 / (2 * Real.pi * M) < w.im then 1 / 2 else 3 / 2
    let q : ℂ := Complex.exp (2 * Real.pi * Complex.I * w)
    let ζ : ℝ → ℂ := fun θ ↦ Real.exp (-β / M) * Complex.exp (Complex.I * θ)
    let wθ : ℝ → ℍ := fun θ ↦
      ⟨(θ / (2 * Real.pi) : ℂ) + Complex.I * (β / (2 * Real.pi * M)), by
        rw [wilton_circle_im θ β M]; positivity⟩
    ((1 : ℂ) / (2 * Real.pi)) *
        ∫ θ in (0 : ℝ)..2 * Real.pi, (q ^ (M + 1) / (ζ θ ^ M * (ζ θ - q))) * f (wθ θ) =
      (if 1 / (2 * Real.pi * M) < w.im then f w else 0) - wiltonPartialSum a M w := by
  intro β q ζ wθ
  set r : ℝ := Real.exp (-β / M)
  have hr0 : 0 < r := Real.exp_pos _
  obtain ⟨-, hr1, h_lt_iff, hrq, -⟩ := wilton_beta_spec (by omega : 0 < M) w
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have hζ_norm : ∀ θ : ℝ, ‖ζ θ‖ = r := fun θ ↦ by simp [ζ, r, Complex.norm_exp]
  have hζ_ne : ∀ θ : ℝ, ζ θ ≠ 0 := fun θ ↦ norm_ne_zero_iff.mp ((hζ_norm θ).symm ▸ hr0.ne')
  have hζ_sub_q_norm : ∀ θ : ℝ, |r - ‖q‖| ≤ ‖ζ θ - q‖ := fun θ ↦ by
    simpa [hζ_norm θ] using abs_norm_sub_norm_le (ζ θ) q
  have hζ_sub_q_ne : ∀ θ : ℝ, ζ θ - q ≠ 0 := fun θ ↦
    norm_ne_zero_iff.mp (lt_of_lt_of_le (abs_sub_pos.mpr hrq) (hζ_sub_q_norm θ)).ne'
  obtain ⟨B, -, hB⟩ := wilton_coeff_majorant a f hf_sum hr0 hr1
  have h_sr1 : Real.sqrt r < 1 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1), one_pow]; exact hr1
  have h_fwθ : ∀ θ : ℝ, HasSum (fun n : ℕ ↦ a (n + 1) * ζ θ ^ (n + 1)) (f (wθ θ)) := fun θ ↦ by
    refine (hf_sum (wθ θ)).congr_fun fun n ↦ ?_
    rw [show 2 * Real.pi * Complex.I * (↑n + 1) * (wθ θ : ℂ) =
      (n + 1 : ℕ) * (2 * Real.pi * Complex.I * (wθ θ : ℂ)) by push_cast; ring,
      Complex.exp_nat_mul, exp_two_pi_I_mul_circle_point θ β (by omega)]
  let ker : ℝ → ℂ := fun θ ↦ q ^ (M + 1) / (ζ θ ^ M * (ζ θ - q))
  let Cker : ℝ := ‖q‖ ^ (M + 1) / (r ^ M * |r - ‖q‖|)
  have hζ_cont : Continuous ζ := by fun_prop
  have hker_cont : Continuous ker :=
    Continuous.div continuous_const ((hζ_cont.pow M).mul (hζ_cont.sub continuous_const))
      (fun θ ↦ mul_ne_zero (pow_ne_zero M (hζ_ne θ)) (hζ_sub_q_ne θ))
  have h_int_swap : ∫ θ in (0 : ℝ)..2 * Real.pi, ker θ * f (wθ θ) =
      ∑' n : ℕ, a (n + 1) * ∫ θ in (0 : ℝ)..2 * Real.pi, ker θ * ζ θ ^ (n + 1) := by
    rw [intervalIntegral.integral_of_le (by positivity)]
    have h_int_n : ∀ n : ℕ, Integrable (fun θ ↦ ker θ * (a (n + 1) * ζ θ ^ (n + 1)))
        (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := fun n ↦
      ((hker_cont.mul (continuous_const.mul (hζ_cont.pow (n + 1)))).intervalIntegrable
        0 (2 * Real.pi)).1
    have h_norm_int : Summable fun n : ℕ ↦
        ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ker θ * (a (n + 1) * ζ θ ^ (n + 1))‖ := by
      refine (((summable_geometric_of_lt_one (Real.sqrt_nonneg _) h_sr1).comp_injective
        Nat.succ_injective).mul_left ((2 * Real.pi) * (Cker * B))).of_nonneg_of_le
        (fun _ ↦ setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _) (fun n ↦ ?_)
      have h_le_on : ∀ θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi),
          ‖ker θ * (a (n + 1) * ζ θ ^ (n + 1))‖ ≤
            Cker * (B * (Real.sqrt r) ^ (n + 1)) := fun θ _ ↦ by
        rw [norm_mul, norm_mul, norm_pow, hζ_norm θ]
        refine mul_le_mul ?_ (hB n) (by positivity) (by positivity)
        simp only [ker, norm_div, norm_pow, norm_mul, hζ_norm θ]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left (hζ_sub_q_norm θ) (by positivity))
      calc ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖ker θ * (a (n + 1) * ζ θ ^ (n + 1))‖
          ≤ ∫ _ in Set.Ioc (0 : ℝ) (2 * Real.pi), Cker * (B * (Real.sqrt r) ^ (n + 1)) :=
              setIntegral_mono_on (h_int_n n).norm
                (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc h_le_on
        _ = (2 * Real.pi) * (Cker * B) * (Real.sqrt r) ^ (n + 1) := by
              simp [Real.volume_real_Ioc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]; ring
    rw [setIntegral_congr_fun measurableSet_Ioc
          (fun θ _ ↦ ((h_fwθ θ).mul_left (ker θ)).tsum_eq.symm),
      ← integral_tsum_of_summable_integral_norm h_int_n h_norm_int]
    refine tsum_congr fun n ↦ ?_
    rw [← intervalIntegral.integral_of_le (by positivity), ← intervalIntegral.integral_const_mul]
    congr 1; ext θ; ring
  rw [h_int_swap, ← tsum_mul_left]
  have h_each : ∀ n : ℕ, ((1 : ℂ) / (2 * Real.pi)) *
        (a (n + 1) * ∫ θ in (0 : ℝ)..2 * Real.pi, ker θ * ζ θ ^ (n + 1)) =
      if 1 / (2 * Real.pi * M) < w.im then
        (if M ≤ n then a (n + 1) * q ^ (n + 1) else 0)
      else (if n < M then -(a (n + 1) * q ^ (n + 1)) else 0) := fun n ↦ by
    have h_lt_iff' : ‖q‖ < r ↔ 1 / (2 * Real.pi * M) < w.im := h_lt_iff
    rw [mul_left_comm, wilton_cauchy_geom M n hq0 hr0 hrq]
    simp only [h_lt_iff']; split_ifs <;> ring
  simp_rw [h_each]
  have hpart : wiltonPartialSum a M w = ∑ n ∈ Finset.range M, a (n + 1) * q ^ (n + 1) := by
    rw [wiltonPartialSum_def]
    have hbij : Finset.Icc 1 M = (Finset.range M).map ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
        Function.Embedding.coeFn_mk, Nat.succ_eq_add_one]
      exact ⟨fun ⟨_h1, _h2⟩ ↦ ⟨m - 1, by omega, by omega⟩, fun ⟨n, _hn, hne⟩ ↦ by omega⟩
    rw [hbij, Finset.sum_map]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one]
    rw [show 2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * (w : ℂ) =
      (n + 1 : ℕ) * (2 * Real.pi * Complex.I * (w : ℂ)) by push_cast; ring, Complex.exp_nat_mul]
  have h_sum_q : HasSum (fun n : ℕ ↦ a (n + 1) * q ^ (n + 1)) (f w) := by
    refine (hf_sum w).congr_fun fun n ↦ ?_
    rw [show 2 * Real.pi * Complex.I * (↑n + 1) * (w : ℂ) =
      (n + 1 : ℕ) * (2 * Real.pi * Complex.I * (w : ℂ)) by push_cast; ring, Complex.exp_nat_mul]
  split_ifs with hlt
  · have h_sum_fin : Summable (fun n : ℕ ↦ if n < M then a (n + 1) * q ^ (n + 1) else 0) :=
      summable_of_ne_finset_zero (s := Finset.range M) fun n hn ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (by simpa [Finset.mem_range] using hn)
    have h_eq_sub : (fun n : ℕ ↦ if M ≤ n then a (n + 1) * q ^ (n + 1) else 0) =
        (fun n ↦ a (n + 1) * q ^ (n + 1) -
          if n < M then a (n + 1) * q ^ (n + 1) else 0) := by
      ext n; split_ifs <;> first | omega | ring
    rw [h_eq_sub, h_sum_q.summable.tsum_sub h_sum_fin, h_sum_q.tsum_eq,
      tsum_eq_sum (s := Finset.range M)
        (fun n hn ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by simpa [Finset.mem_range] using hn)),
      hpart]
    have h_fin_eq : ∑ n ∈ Finset.range M, (if n < M then a (n + 1) * q ^ (n + 1) else 0) =
        ∑ n ∈ Finset.range M, a (n + 1) * q ^ (n + 1) :=
      Finset.sum_congr rfl fun n hn ↦ ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_range.mp hn)).elim
    rw [h_fin_eq]
  · rw [zero_sub, hpart, tsum_eq_sum (s := Finset.range M)
        (fun n hn ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by simpa [Finset.mem_range] using hn)),
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun n hn ↦
      ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_range.mp hn)).elim

private lemma norm_one_sub_exp_add_I_mul_sq (η ψ : ℝ) :
    ‖1 - Complex.exp (η + Complex.I * ψ)‖ ^ 2 =
      (1 - Real.exp η) ^ 2 + 4 * Real.exp η * Real.sin (ψ / 2) ^ 2 := by
  have hexp : Complex.exp (η + Complex.I * ψ) =
      (Real.exp η * Real.cos ψ : ℝ) + (Real.exp η * Real.sin ψ : ℝ) * Complex.I := by
    rw [Complex.exp_add, mul_comm Complex.I _, ← Complex.ofReal_exp, Complex.exp_mul_I]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
  rw [Complex.sq_norm, Complex.normSq_apply, hexp]
  simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, sub_zero,
    add_zero, Complex.sub_im, Complex.one_im, Complex.add_im, Complex.mul_im, zero_add,
    mul_one, zero_sub]
  have hcos : 1 - Real.cos ψ = 2 * Real.sin (ψ / 2) ^ 2 := by
    conv_lhs => rw [show ψ = 2 * (ψ / 2) by ring, Real.cos_two_mul]
    linarith [Real.cos_sq_add_sin_sq (ψ / 2)]
  have hsq_id : (1 - Real.exp η * Real.cos ψ) * (1 - Real.exp η * Real.cos ψ) +
      -(Real.exp η * Real.sin ψ) * -(Real.exp η * Real.sin ψ) =
      (1 - Real.exp η) ^ 2 + 2 * Real.exp η * (1 - Real.cos ψ) := by
    have := Real.cos_sq_add_sin_sq ψ; nlinarith [sq_nonneg (Real.exp η)]
  rw [hsq_id, hcos]; ring

private lemma wilton_kernel_integral_bound {M : ℕ} (hM : 2 ≤ M) {η φ : ℝ}
    (hη : 1 / (2 * (M : ℝ)) ≤ |η|) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, 1 / ‖1 - Complex.exp (η + Complex.I * (φ - θ))‖ ≤
      40 * Real.log M := by
  have _hM_pos : (0 : ℝ) < M := by positivity
  have hlogM : Real.log 2 ≤ Real.log M := Real.log_le_log (by norm_num) (by exact_mod_cast hM)
  have h_half : 1 / 2 < Real.log 2 := by
    rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
    have h_sq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ),
      lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 4)]
  by_cases hη1 : 1 ≤ |η|
  · have h_denom : ∀ θ : ℝ, (1 / 2 : ℝ) ≤ ‖1 - Complex.exp (η + Complex.I * (φ - θ))‖ := fun θ ↦ by
      have hnorm : ‖Complex.exp (η + Complex.I * (φ - θ))‖ = Real.exp η := by
        rw [Complex.norm_exp]; simp
      have habs := abs_norm_sub_norm_le (1 : ℂ) (Complex.exp (η + Complex.I * (φ - θ)))
      rw [norm_one, hnorm] at habs; refine le_trans ?_ habs
      rcases le_abs.mp hη1 with hη_pos | hη_neg
      · have : 2 ≤ Real.exp η :=
          (by linarith [Real.add_one_lt_exp one_ne_zero] : (2 : ℝ) ≤ Real.exp 1).trans
            (Real.exp_le_exp.mpr hη_pos)
        rw [abs_of_nonpos (by linarith)]; linarith
      · have h_inv : Real.exp (-1) < 1 / 2 := by
          rw [Real.exp_neg, one_div, inv_lt_inv₀ (by positivity) (by norm_num)]
          linarith [Real.add_one_lt_exp one_ne_zero]
        have : Real.exp η ≤ 1 / 2 := (Real.exp_le_exp.mpr (by linarith)).trans h_inv.le
        rw [abs_of_nonneg (by linarith)]; linarith
    have h_cont : Continuous (fun θ : ℝ ↦ 1 / ‖1 - Complex.exp (η + Complex.I * (φ - θ))‖) :=
      Continuous.div continuous_const (by fun_prop) fun θ ↦
        (lt_of_lt_of_le (by norm_num) (h_denom θ)).ne'
    have hint_le : ∫ θ in (0 : ℝ)..2 * Real.pi,
        1 / ‖1 - Complex.exp (η + Complex.I * (φ - θ))‖ ≤ 4 * Real.pi :=
      (intervalIntegral.integral_mono_on (by positivity) (h_cont.intervalIntegrable _ _)
        (intervalIntegrable_const (c := (2 : ℝ))) fun θ _ ↦ by
          rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) (h_denom θ))]
          linarith [h_denom θ]).trans_eq (by simp; ring)
    nlinarith [Real.pi_pos, Real.pi_lt_d2]
  · have hη_lt1 : |η| < 1 := lt_of_not_ge hη1
    let g : ℝ → ℝ := fun ψ ↦ 1 / ‖1 - Complex.exp (η + Complex.I * ψ)‖
    have h_abs_exp : 1 / (4 * (M : ℝ)) ≤ |1 - Real.exp η| := by
      have h2M_pos : 0 < 1 / (2 * (M : ℝ)) := by positivity
      have h4M_pos : 0 < 1 / (4 * (M : ℝ)) := by positivity
      rcases le_abs.mp hη with hη_pos | hη_neg
      · have h1 : 1 / (2 * (M : ℝ)) ≤ Real.exp η - 1 := by linarith [Real.add_one_le_exp η]
        rw [abs_of_nonpos (by linarith)]
        linarith [show 1 / (4 * (M : ℝ)) ≤ 1 / (2 * (M : ℝ)) by gcongr; norm_num]
      · have h_inv : Real.exp η ≤ 1 / (1 + 1 / (2 * (M : ℝ))) := by
          refine (Real.exp_le_exp.mpr (by linarith : η ≤ -(1 / (2 * (M : ℝ))))).trans ?_
          rw [Real.exp_neg, ← one_div]
          exact one_div_le_one_div_of_le (by positivity)
            (by linarith [Real.add_one_le_exp (1 / (2 * (M : ℝ)))])
        have h_sub : 1 / (4 * (M : ℝ)) ≤ 1 - 1 / (1 + 1 / (2 * (M : ℝ))) := by
          have _hx1 : 1 / (2 * (M : ℝ)) ≤ 1 := by
            rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ 2 * M)
          rw [one_sub_div (by positivity), add_sub_cancel_left]
          calc 1 / (4 * (M : ℝ)) = (1 / (2 * (M : ℝ))) / 2 := by ring
            _ ≤ (1 / (2 * (M : ℝ))) / (1 + 1 / (2 * (M : ℝ))) := by gcongr; linarith
        rw [abs_of_nonneg (by linarith)]; linarith
    have hg_lb : ∀ ψ : ℝ, 1 / (4 * (M : ℝ)) ≤ ‖1 - Complex.exp (η + Complex.I * ψ)‖ := fun ψ ↦ by
      have hsq_exp : (1 / (4 * (M : ℝ))) ^ 2 ≤ (1 - Real.exp η) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (by positivity) h_abs_exp 2
      exact le_of_sq_le_sq (by
        rw [norm_one_sub_exp_add_I_mul_sq η ψ]
        linarith [show 0 ≤ 4 * Real.exp η * Real.sin (ψ / 2) ^ 2 by positivity]) (norm_nonneg _)
    have hg_cont : Continuous g :=
      Continuous.div continuous_const (by fun_prop) fun ψ ↦
        (lt_of_lt_of_le (by positivity) (hg_lb ψ)).ne'
    have hg_per : Function.Periodic g (2 * Real.pi) := fun ψ ↦ by
      dsimp [g]; congr 2
      rw [show (η : ℂ) + Complex.I * (ψ + 2 * Real.pi : ℝ) =
        (η + Complex.I * ψ) + 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hg_even : ∀ ψ : ℝ, g (-ψ) = g ψ := fun ψ ↦ by
      dsimp [g]; congr 1
      rw [show 1 - Complex.exp (η + Complex.I * (-ψ : ℝ)) =
        starRingEnd ℂ (1 - Complex.exp (η + Complex.I * ψ)) by
          simp only [map_sub, map_one, ← Complex.exp_conj, map_add, Complex.conj_ofReal,
            map_mul, Complex.conj_I]; push_cast; ring_nf,
        Complex.norm_conj]
    have h_shift : ∫ θ in (0 : ℝ)..2 * Real.pi, g (φ - θ) = 2 * ∫ ψ in (0 : ℝ)..Real.pi, g ψ := by
      rw [intervalIntegral.integral_comp_sub_left g φ, sub_zero]
      nth_rw 2 [show φ = (φ - 2 * Real.pi) + 2 * Real.pi by ring]
      rw [hg_per.intervalIntegral_add_eq (φ - 2 * Real.pi) (-Real.pi),
        show -Real.pi + 2 * Real.pi = Real.pi by ring,
        ← intervalIntegral.integral_add_adjacent_intervals
          (hg_cont.intervalIntegrable (-Real.pi) 0) (hg_cont.intervalIntegrable 0 Real.pi)]
      have h_neg : ∫ ψ in (-Real.pi)..0, g ψ = ∫ ψ in (0 : ℝ)..Real.pi, g ψ := by
        have := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi) g
        simp only [neg_zero, hg_even] at this; exact this.symm
      rw [h_neg, two_mul]
    have h_1M_le_pi : 1 / (M : ℝ) ≤ Real.pi :=
      le_trans (div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ M)) (by positivity))
        (by linarith [Real.two_le_pi])
    have h_small : ∫ ψ in (0 : ℝ)..(1 / (M : ℝ)), g ψ ≤ 4 :=
      (intervalIntegral.integral_mono_on (by positivity) (hg_cont.intervalIntegrable _ _)
        (intervalIntegrable_const (c := 4 * (M : ℝ))) fun ψ _ ↦ by
          dsimp [g]; rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) (hg_lb ψ))]
          have := mul_le_mul_of_nonneg_right (hg_lb ψ) (by positivity : 0 ≤ 4 * (M : ℝ))
          rw [one_div_mul_cancel (by positivity)] at this; linarith).trans_eq
        (by simp; field_simp)
    have h_large : ∫ ψ in (1 / (M : ℝ))..Real.pi, g ψ ≤ 3 * (Real.log Real.pi + Real.log M) := by
      have h_exp_eta : 1 / 3 < Real.exp η :=
        (by rw [Real.exp_neg, one_div, inv_lt_inv₀ (by norm_num) (by positivity)]
            exact lt_trans Real.exp_one_lt_d9 (by norm_num) : 1 / 3 < Real.exp (-1)).trans
          (Real.exp_lt_exp.mpr (abs_lt.mp hη_lt1).1)
      have h_le : ∀ ψ ∈ Set.Icc (1 / (M : ℝ)) Real.pi, g ψ ≤ 3 / ψ := fun ψ hψ ↦ by
        have hψ_pos : 0 < ψ := lt_of_lt_of_le (by positivity) hψ.1
        have hsin : ψ / Real.pi ≤ Real.sin (ψ / 2) := by
          have h := Real.mul_le_sin (x := ψ / 2) (by positivity) (by linarith [hψ.2])
          rwa [show 2 / Real.pi * (ψ / 2) = ψ / Real.pi by field_simp] at h
        have hnorm_sq : (ψ / 3) ^ 2 ≤ ‖1 - Complex.exp (η + Complex.I * ψ)‖ ^ 2 := by
          rw [norm_one_sub_exp_add_I_mul_sq η ψ]
          have hsin_sq : (ψ / Real.pi) ^ 2 ≤ Real.sin (ψ / 2) ^ 2 := by
            nlinarith [show 0 ≤ ψ / Real.pi by positivity]
          have hpi2 : Real.pi ^ 2 ≤ 12 := by
            nlinarith [Real.pi_pos, lt_trans Real.pi_lt_d2 (by norm_num : (3.15 : ℝ) < 3.4)]
          have h2 : (ψ / 3) ^ 2 ≤ 4 * (1 / 3 : ℝ) * (ψ / Real.pi) ^ 2 := by
            rw [div_pow, div_pow, mul_div_assoc', div_le_div_iff₀ (by norm_num) (by positivity)]
            nlinarith [sq_nonneg ψ]
          nlinarith [sq_nonneg (1 - Real.exp η)]
        have hψ_lb := le_of_sq_le_sq hnorm_sq (norm_nonneg _)
        dsimp [g]; rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hψ_lb) hψ_pos]; linarith
      have h_int_inv : ∫ ψ in (1 / (M : ℝ))..Real.pi, (3 : ℝ) / ψ =
          3 * (Real.log Real.pi + Real.log M) := by
        simp_rw [div_eq_mul_inv, intervalIntegral.integral_const_mul]
        rw [integral_inv_of_pos (by positivity) Real.pi_pos,
          Real.log_div Real.pi_pos.ne' (by positivity)]
        simp [Real.log_inv, sub_neg_eq_add]
      rw [← h_int_inv]
      exact intervalIntegral.integral_mono_on h_1M_le_pi (hg_cont.intervalIntegrable _ _)
        (ContinuousOn.intervalIntegrable_of_Icc h_1M_le_pi
          (continuousOn_const.div continuousOn_id fun ψ hψ ↦
            (lt_of_lt_of_le (by positivity) hψ.1).ne')) h_le
    have hlog_pi : Real.log Real.pi ≤ 2 * Real.log 2 := by
      rw [show (2 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ 2) by rw [Real.log_pow]; norm_num]
      exact Real.log_le_log Real.pi_pos (by linarith [Real.pi_lt_d2])
    have h_eq_int :
        ∫ θ in (0 : ℝ)..2 * Real.pi, 1 / ‖1 - Complex.exp (η + Complex.I * (φ - θ))‖ =
          ∫ θ in (0 : ℝ)..2 * Real.pi, g (φ - θ) := by
      congr 1; ext θ; dsimp [g]; simp [Complex.ofReal_sub]
    rw [h_eq_int, h_shift, ← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 (1 / M)) (hg_cont.intervalIntegrable (1 / M) Real.pi)]
    linarith [h_small, h_large]

/-- **Wilton's truncated Fourier series bound**: for any $\kappa > 0$, $A > 0$, and $1$-periodic
Fourier series $f(w) = \sum_{n=1}^\infty a(n) e^{2\pi i n w}$ satisfying
$\lVert f(w) \rVert \le A / (\mathrm{Im}\,w)^{\kappa / 2}$ on $\mathbb{H}$, there exists $C > 0$
such that for all $M \ge 2$ and all $w \in \mathbb{H}$,
$$\left\lVert \sum_{m=1}^M a(m) e^{2\pi i m w} - \mathbf{1}_{\mathrm{Im}\,w > 1/(2\pi M)} f(w)
\right\rVert \le C e^{-2\pi (\mathrm{Im}\,w)(M+1)} M^{\kappa/2} \log M.$$ -/
theorem exists_wilton_bound {a : ℕ → ℂ} {κ A : ℝ} {f : ℍ → ℂ}
    (hκ : 0 < κ) (hA : 0 < A)
    (hf_sum : ∀ w : ℍ,
      HasSum (fun n : ℕ ↦ a (n + 1) * Complex.exp (2 * Real.pi * Complex.I * (n + 1) * w)) (f w))
    (hf_bound : ∀ w : ℍ, ‖f w‖ ≤ A / w.im ^ (κ / 2)) :
    ∃ C > 0, ∀ (M : ℕ), 2 ≤ M → ∀ w : ℍ,
      ‖wiltonPartialSum a M w - (if 1 / (2 * Real.pi * M) < w.im then f w else 0)‖ ≤
        C * Real.exp (-(2 * Real.pi * w.im * (M + 1))) * (M : ℝ) ^ (κ / 2) * Real.log M := by
  let C : ℝ := 40 * (A * Real.exp (9 / 4) * (4 * Real.pi) ^ (κ / 2)) / (2 * Real.pi)
  refine ⟨C, by positivity, fun M hM w ↦ ?_⟩
  have hM_pos : (0 : ℝ) < M := by positivity
  let β : ℝ := if 1 / (2 * Real.pi * M) < w.im then 1 / 2 else 3 / 2
  let q : ℂ := Complex.exp (2 * Real.pi * Complex.I * w)
  let ζ : ℝ → ℂ := fun θ ↦ Real.exp (-β / M) * Complex.exp (Complex.I * θ)
  let wθ : ℝ → ℍ := fun θ ↦
    ⟨(θ / (2 * Real.pi) : ℂ) + Complex.I * (β / (2 * Real.pi * M)), by
      rw [wilton_circle_im θ β M]; positivity⟩
  obtain ⟨⟨hβ_pos, hβ_ge, hβ_le⟩, hr1, -, hrq, hη⟩ := wilton_beta_spec (by omega : 0 < M) w
  rw [← norm_neg, neg_sub, ← wilton_integral_eval a f hf_sum M hM w]
  let η : ℝ := β / M - 2 * Real.pi * w.im
  let φ : ℝ := 2 * Real.pi * w.re
  have h_one_sub_ne : ∀ θ : ℝ, 1 - Complex.exp (η + Complex.I * (φ - θ)) ≠ 0 := fun θ heq ↦ by
    have hnorm_eq : ‖Complex.exp (η + Complex.I * (φ - θ))‖ = 1 := by
      rw [(sub_eq_zero.mp heq).symm, norm_one]
    rw [Complex.norm_exp, show (η + Complex.I * ((φ : ℂ) - θ)).re = η by
      rw [← Complex.ofReal_sub]; simp, Real.exp_eq_one_iff] at hnorm_eq
    have hη' : 1 / (2 * (M : ℝ)) ≤ |η| := hη
    rw [hnorm_eq, abs_zero] at hη'
    linarith [show (0 : ℝ) < 1 / (2 * (M : ℝ)) by positivity]
  have hq_norm : ‖q‖ = Real.exp (-(2 * Real.pi * w.im)) := by
    simpa [q] using norm_exp_two_pi_I_mul_uhp 1 w
  have hζ_norm : ∀ θ : ℝ, ‖ζ θ‖ = Real.exp (-β / M) := fun θ ↦ by simp [ζ, Complex.norm_exp]
  have h_integrand_norm : ∀ θ : ℝ,
      ‖(q ^ (M + 1) / (ζ θ ^ M * (ζ θ - q))) * f (wθ θ)‖ ≤
        Real.exp (-(2 * Real.pi * w.im * (M + 1))) * Real.exp (9 / 4) *
          (A * (4 * Real.pi) ^ (κ / 2) * (M : ℝ) ^ (κ / 2)) *
          (1 / ‖1 - Complex.exp (η + Complex.I * (φ - θ))‖) := fun θ ↦ by
    have h_ratio : q / ζ θ = Complex.exp (η + Complex.I * (φ - θ)) := by
      have hw : (w : ℂ) = w.re + w.im * Complex.I := (Complex.re_add_im w).symm
      dsimp [q, ζ, η, φ]
      rw [mul_comm (Real.exp (-β / M) : ℂ), div_mul_eq_div_div, ← Complex.exp_sub,
        Complex.ofReal_exp, div_eq_mul_inv, ← Complex.exp_neg, ← Complex.exp_add]
      congr 1; rw [hw]; push_cast
      calc 2 * (Real.pi : ℂ) * Complex.I * (w.re + w.im * Complex.I) - Complex.I * θ + -(-β / M)
          = 2 * Real.pi * Complex.I * w.re + 2 * Real.pi * (Complex.I ^ 2) * w.im -
              Complex.I * θ + β / M := by ring
        _ = _ := by rw [Complex.I_sq]; ring
    have h_sub_factor : ζ θ - q = ζ θ * (1 - Complex.exp (η + Complex.I * (φ - θ))) := by
      rw [mul_sub, mul_one, ← h_ratio, mul_div_cancel₀]
      exact norm_ne_zero_iff.mp ((hζ_norm θ).symm ▸ (Real.exp_pos _).ne')
    have h_ker_eq : ‖q ^ (M + 1) / (ζ θ ^ M * (ζ θ - q))‖ =
        Real.exp (-(2 * Real.pi * w.im * (M + 1))) * Real.exp (β * (1 + 1 / (M : ℝ))) *
          (1 / ‖1 - Complex.exp (η + Complex.I * (φ - θ))‖) := by
      rw [h_sub_factor, norm_div, norm_pow, norm_mul, norm_mul, norm_pow, hq_norm, hζ_norm θ,
        ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      have h1 : (M + 1 : ℕ) * -(2 * Real.pi * w.im) = -(2 * Real.pi * w.im * (M + 1)) := by
        push_cast; ring
      have h2 : Real.exp ((M : ℕ) * (-β / M)) * Real.exp (-β / M) =
          (Real.exp (β * (1 + 1 / (M : ℝ))))⁻¹ := by
        rw [← Real.exp_add, ← Real.exp_neg]; congr 1; field_simp; ring
      rw [h1, ← mul_assoc, h2, div_eq_mul_inv, mul_inv, inv_inv]; ring
    have h_exp_β : Real.exp (β * (1 + 1 / (M : ℝ))) ≤ Real.exp (9 / 4) :=
      Real.exp_le_exp.mpr (by
        have : 1 / (M : ℝ) ≤ 1 / 2 :=
          (div_le_div_iff₀ hM_pos (by norm_num)).mpr
            (by linarith [show (2 : ℝ) ≤ M by exact_mod_cast hM])
        nlinarith)
    have h_fw_bound : ‖f (wθ θ)‖ ≤ A * (4 * Real.pi) ^ (κ / 2) * (M : ℝ) ^ (κ / 2) := by
      have h_le1 : 1 / (4 * Real.pi * M) ≤ (wθ θ).im := by
        change 1 / (4 * Real.pi * M) ≤
          ((θ / (2 * Real.pi) : ℂ) + Complex.I * (β / (2 * Real.pi * M))).im
        rw [wilton_circle_im θ β M]
        calc 1 / (4 * Real.pi * M) = (1 / 2) / (2 * Real.pi * M) := by ring
          _ ≤ β / (2 * Real.pi * M) := by gcongr
      calc ‖f (wθ θ)‖ ≤ A / (wθ θ).im ^ (κ / 2) := hf_bound (wθ θ)
        _ ≤ A / (1 / (4 * Real.pi * M)) ^ (κ / 2) :=
            div_le_div_of_nonneg_left hA.le (by positivity)
              (Real.rpow_le_rpow (by positivity) h_le1 (by positivity))
        _ = A * (4 * Real.pi) ^ (κ / 2) * (M : ℝ) ^ (κ / 2) := by
            rw [one_div, Real.inv_rpow (by positivity), div_inv_eq_mul,
              Real.mul_rpow (by positivity) hM_pos.le, mul_assoc]
    rw [norm_mul, h_ker_eq]
    calc Real.exp (-(2 * Real.pi * w.im * (M + 1))) * Real.exp (β * (1 + 1 / (M : ℝ))) *
          (1 / ‖1 - Complex.exp (η + Complex.I * (φ - θ))‖) * ‖f (wθ θ)‖
        ≤ Real.exp (-(2 * Real.pi * w.im * (M + 1))) * Real.exp (9 / 4) *
            (1 / ‖1 - Complex.exp (η + Complex.I * (φ - θ))‖) *
            (A * (4 * Real.pi) ^ (κ / 2) * (M : ℝ) ^ (κ / 2)) := by gcongr
      _ = _ := by ring
  have hζ_cont : Continuous ζ := by fun_prop
  have h_ker_cont : Continuous (fun θ : ℝ ↦ q ^ (M + 1) / (ζ θ ^ M * (ζ θ - q))) := by
    refine Continuous.div continuous_const ((hζ_cont.pow M).mul (hζ_cont.sub continuous_const)) ?_
    intro θ
    have hζ_ne : ζ θ ≠ 0 := norm_ne_zero_iff.mp ((hζ_norm θ).symm ▸ (Real.exp_pos _).ne')
    exact mul_ne_zero (pow_ne_zero M hζ_ne) fun heq ↦
      hrq (by simpa [β, q] using ((hζ_norm θ).symm.trans (congrArg norm (sub_eq_zero.mp heq))))
  obtain ⟨B, -, hB⟩ := wilton_coeff_majorant a f hf_sum (Real.exp_pos _) hr1
  have h_fw_cont : Continuous (fun θ : ℝ ↦ f (wθ θ)) := by
    have h_eq : (fun θ : ℝ ↦ f (wθ θ)) = fun θ ↦ ∑' n : ℕ, a (n + 1) * ζ θ ^ (n + 1) := by
      ext θ; refine (hf_sum (wθ θ)).tsum_eq.symm.trans (tsum_congr fun n ↦ ?_)
      rw [show 2 * Real.pi * Complex.I * (↑n + 1) * (wθ θ : ℂ) =
        (n + 1 : ℕ) * (2 * Real.pi * Complex.I * (wθ θ : ℂ)) by push_cast; ring,
        Complex.exp_nat_mul, exp_two_pi_I_mul_circle_point θ β (by omega)]
    rw [h_eq]
    refine continuous_tsum (fun n ↦ continuous_const.mul (hζ_cont.pow (n + 1)))
      (((summable_geometric_of_lt_one (Real.sqrt_nonneg _)
        (by rw [Real.sqrt_lt' (by norm_num), one_pow]; exact hr1)).comp_injective
        Nat.succ_injective).mul_left B)
      (fun n θ ↦ by rw [norm_mul, norm_pow, hζ_norm θ]; exact hB n)
  have h_ker_cont_norm : Continuous
      (fun θ : ℝ ↦ 1 / ‖1 - Complex.exp (η + Complex.I * (φ - θ))‖) :=
    Continuous.div continuous_const (by fun_prop) fun θ ↦ (norm_pos_iff.mpr (h_one_sub_ne θ)).ne'
  have h_int_norm_le :
      ‖((1 : ℂ) / (2 * Real.pi)) *
          ∫ θ in (0 : ℝ)..2 * Real.pi, (q ^ (M + 1) / (ζ θ ^ M * (ζ θ - q))) * f (wθ θ)‖ ≤
        (1 / (2 * Real.pi)) *
          ∫ θ in (0 : ℝ)..2 * Real.pi,
            Real.exp (-(2 * Real.pi * w.im * (M + 1))) * Real.exp (9 / 4) *
              (A * (4 * Real.pi) ^ (κ / 2) * (M : ℝ) ^ (κ / 2)) *
              (1 / ‖1 - Complex.exp (η + Complex.I * (φ - θ))‖) := by
    rw [norm_mul, norm_div, norm_one, show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
    gcongr
    refine (intervalIntegral.norm_integral_le_integral_norm (by positivity)).trans ?_
    exact intervalIntegral.integral_mono_on (by positivity)
      ((h_ker_cont.mul h_fw_cont).norm.intervalIntegrable _ _)
      ((h_ker_cont_norm.const_mul _).intervalIntegrable _ _) fun θ _ ↦ h_integrand_norm θ
  refine h_int_norm_le.trans ?_
  rw [intervalIntegral.integral_const_mul]
  have h_ker_int := wilton_kernel_integral_bound (φ := φ) hM hη
  calc (1 / (2 * Real.pi)) *
        (Real.exp (-(2 * Real.pi * w.im * (M + 1))) * Real.exp (9 / 4) *
          (A * (4 * Real.pi) ^ (κ / 2) * (M : ℝ) ^ (κ / 2)) *
          ∫ θ in (0 : ℝ)..2 * Real.pi, 1 / ‖1 - Complex.exp (η + Complex.I * (φ - θ))‖)
      ≤ (1 / (2 * Real.pi)) *
          (Real.exp (-(2 * Real.pi * w.im * (M + 1))) * Real.exp (9 / 4) *
            (A * (4 * Real.pi) ^ (κ / 2) * (M : ℝ) ^ (κ / 2)) * (40 * Real.log M)) := by gcongr
    _ = C * Real.exp (-(2 * Real.pi * w.im * (M + 1))) * (M : ℝ) ^ (κ / 2) * Real.log M := by
          dsimp [C]; ring

/-- Scaled $\lambda > 0$ corollary of `exists_wilton_bound` evaluated at $w = z / \lambda$. -/
theorem exists_wilton_bound_scaled {a : ℕ → ℂ} {κ A lam : ℝ} {f : ℍ → ℂ}
    (hκ : 0 < κ) (hA : 0 < A) (hlam : 0 < lam)
    (hf_sum : ∀ w : ℍ,
      HasSum (fun n : ℕ ↦ a (n + 1) * Complex.exp (2 * Real.pi * Complex.I * (n + 1) * w)) (f w))
    (hf_bound : ∀ w : ℍ, ‖f w‖ ≤ A / w.im ^ (κ / 2)) :
    ∃ C > 0, ∀ (M : ℕ), 2 ≤ M → ∀ z : ℍ,
      let w : ℍ := ⟨(z : ℂ) / lam, by simpa [Complex.div_ofReal_im] using div_pos z.im_pos hlam⟩
      ‖wiltonPartialSum a M w - (if lam / (2 * Real.pi * M) < z.im then f w else 0)‖ ≤
        C * Real.exp (-(2 * Real.pi * z.im * (M + 1) / lam)) *
          (M : ℝ) ^ (κ / 2) * Real.log M := by
  obtain ⟨C, hC, hbound⟩ := exists_wilton_bound hκ hA hf_sum hf_bound
  refine ⟨C, hC, fun M hM z ↦ ?_⟩
  let w : ℍ := ⟨(z : ℂ) / lam, by simpa [Complex.div_ofReal_im] using div_pos z.im_pos hlam⟩
  have hw_im : w.im = z.im / lam := by simp [w, Complex.div_ofReal_im]
  have hcond : (1 / (2 * Real.pi * M) < w.im) ↔ (lam / (2 * Real.pi * M) < z.im) := by
    rw [hw_im, div_lt_div_iff₀ (by positivity) hlam, div_lt_iff₀ (by positivity)]
    constructor <;> intro h <;> nlinarith
  have hexp : -(2 * Real.pi * w.im * (M + 1)) = -(2 * Real.pi * z.im * (M + 1) / lam) := by
    rw [hw_im]; ring
  simpa only [hcond, hexp] using hbound M hM w

/-! ### Part 2: Log-shifted Dirichlet series entire continuation -/

/-- Shifted Dirichlet series $L^\star(s) = c^s L(s) - a(c)$. -/
@[expose]
noncomputable def shiftedDirichlet (L : ℂ → ℂ) (a : ℕ → ℂ) (c : ℕ) (s : ℂ) : ℂ :=
  (c : ℂ) ^ s * L s - a c

/-- Definitional unfolding of `shiftedDirichlet`. -/
theorem shiftedDirichlet_def (L : ℂ → ℂ) (a : ℕ → ℂ) (c : ℕ) (s : ℂ) :
    shiftedDirichlet L a c s = (c : ℂ) ^ s * L s - a c :=
  rfl

/-- Log-shifted Dirichlet series $L_1(s) = c^{-s} \int_0^\infty L^\star(s + u)\,\mathrm{d}u$. -/
@[expose]
noncomputable def logShiftedDirichlet (L : ℂ → ℂ) (a : ℕ → ℂ) (c : ℕ) (s : ℂ) : ℂ :=
  (c : ℂ) ^ (-s) * ∫ u in Set.Ioi (0 : ℝ), shiftedDirichlet L a c (s + u)

/-- Definitional unfolding of `logShiftedDirichlet`. -/
theorem logShiftedDirichlet_def (L : ℂ → ℂ) (a : ℕ → ℂ) (c : ℕ) (s : ℂ) :
    logShiftedDirichlet L a c s =
      (c : ℂ) ^ (-s) * ∫ u in Set.Ioi (0 : ℝ), shiftedDirichlet L a c (s + u) :=
  rfl

private lemma cpow_div_nat_neg {c : ℕ} (hc : 1 ≤ c) (k : ℕ) (z : ℂ) :
    (c : ℂ) ^ z / ((k + c + 1 : ℕ) : ℂ) ^ z =
      ((((k + c + 1 : ℕ) : ℝ) / c : ℝ) : ℂ) ^ (-z) := by
  have hc_pos : (0 : ℝ) < c := by positivity
  have hn_pos : (0 : ℝ) < (k + c + 1 : ℕ) := by positivity
  have hc_ne : (c : ℂ) ≠ 0 := by exact_mod_cast hc_pos.ne'
  have hn_ne : ((k + c + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
  have hr_ne : ((((k + c + 1 : ℕ) : ℝ) / c : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (div_pos hn_pos hc_pos).ne'
  rw [div_eq_mul_inv, ← Complex.cpow_neg, Complex.cpow_def_of_ne_zero hc_ne,
    Complex.cpow_def_of_ne_zero hn_ne, Complex.cpow_def_of_ne_zero hr_ne, ← Complex.exp_add,
    show Complex.log (c : ℂ) = (Real.log (c : ℝ) : ℂ) by simp,
    show Complex.log ((k + c + 1 : ℕ) : ℂ) = (Real.log ((k + c + 1 : ℕ) : ℝ) : ℂ) by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le],
    ← Complex.ofReal_log (div_pos hn_pos hc_pos).le, Real.log_div hn_pos.ne' hc_pos.ne']
  congr 1; push_cast; ring

private lemma shiftedDirichlet_hasSum {L : ℂ → ℂ} {a : ℕ → ℂ} {c : ℕ} {z : ℂ}
    (hc : 1 ≤ c) (ha_zero : ∀ n < c, a n = 0)
    (hL_sum : HasSum (fun n : ℕ ↦ a (n + 1) / ((n + 1 : ℕ) : ℂ) ^ z) (L z)) :
    HasSum (fun k : ℕ ↦ a (k + c + 1) * ((((k + c + 1 : ℕ) : ℝ) / c : ℝ) : ℂ) ^ (-z))
      (shiftedDirichlet L a c z) := by
  have h1 := (hasSum_nat_add_iff' c).mpr (hL_sum.mul_left ((c : ℂ) ^ z))
  have hsum_fin : ∑ m ∈ Finset.range c, (c : ℂ) ^ z * (a (m + 1) / ((m + 1 : ℕ) : ℂ) ^ z) =
      a c := by
    rw [Finset.sum_eq_single (c - 1)]
    · rw [Nat.sub_add_cancel hc, mul_div_cancel₀ _ (Complex.cpow_ne_zero_iff.mpr
        (Or.inl (Nat.cast_ne_zero.mpr (by omega))))]
    · intro m hm hne; simp [ha_zero (m + 1) (by rw [Finset.mem_range] at hm; omega)]
    · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
  rw [hsum_fin] at h1
  refine h1.congr_fun fun k ↦ ?_
  rw [show k + c + 1 = (k + c) + 1 by omega, mul_div_assoc', mul_comm ((c : ℂ) ^ z),
    mul_div_assoc, cpow_div_nat_neg hc k z]

private lemma shiftedDirichlet_tail_norm_le {a : ℕ → ℂ} {c : ℕ} {C_a α : ℝ}
    (hc : 1 ≤ c) (ha_bound : ∀ n : ℕ, ‖a n‖ ≤ C_a * (n : ℝ) ^ α)
    (k : ℕ) (z : ℂ) :
    ‖a (k + c + 1) * ((((k + c + 1 : ℕ) : ℝ) / c : ℝ) : ℂ) ^ (-z)‖ ≤
      (C_a * (c : ℝ) ^ z.re) * ((k + c + 1 : ℕ) : ℝ) ^ (α - z.re) := by
  have hc_pos : (0 : ℝ) < c := by positivity
  have hn_pos : (0 : ℝ) < (k + c + 1 : ℕ) := by positivity
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hn_pos hc_pos), Complex.neg_re,
    Real.div_rpow hn_pos.le hc_pos.le, Real.rpow_neg hn_pos.le, Real.rpow_neg hc_pos.le,
    div_inv_eq_mul]
  calc ‖a (k + c + 1)‖ * ((((k + c + 1 : ℕ) : ℝ) ^ z.re)⁻¹ * (c : ℝ) ^ z.re)
      ≤ (C_a * ((k + c + 1 : ℕ) : ℝ) ^ α) * ((((k + c + 1 : ℕ) : ℝ) ^ z.re)⁻¹ * (c : ℝ) ^ z.re) :=
        by gcongr; exact ha_bound (k + c + 1)
    _ = (C_a * (c : ℝ) ^ z.re) * (((k + c + 1 : ℕ) : ℝ) ^ α / ((k + c + 1 : ℕ) : ℝ) ^ z.re) := by
        ring
    _ = (C_a * (c : ℝ) ^ z.re) * ((k + c + 1 : ℕ) : ℝ) ^ (α - z.re) := by
        rw [← Real.rpow_sub hn_pos]

private lemma norm_le_tsum_of_hasSum_helper {α : Type*} {f : α → ℂ} {x : ℂ}
    (hf : HasSum f x) (hfn : Summable (fun i ↦ ‖f i‖)) : ‖x‖ ≤ ∑' i, ‖f i‖ :=
  le_of_tendsto_of_tendsto hf.norm hfn.hasSum (Eventually.of_forall fun s ↦ norm_sum_le s f)

private lemma continuous_shiftedDirichlet {L : ℂ → ℂ} {a : ℕ → ℂ} {c : ℕ}
    (hc : 1 ≤ c) (hL_cont : Continuous L) : Continuous (shiftedDirichlet L a c) := by
  have h_slit : (c : ℂ) ∈ Complex.slitPlane :=
    Complex.ofReal_mem_slitPlane.mpr (by exact_mod_cast (by omega : 0 < c))
  exact ((continuous_const.cpow continuous_id (fun _ ↦ h_slit)).mul hL_cont).sub continuous_const

private lemma shiftedDirichlet_integral_Ioi {L : ℂ → ℂ} {a : ℕ → ℂ} {c : ℕ}
    {C_a α σ₀ : ℝ} (hc : 1 ≤ c) (ha_zero : ∀ n < c, a n = 0)
    (hC_a : 0 < C_a) (ha_bound : ∀ n : ℕ, ‖a n‖ ≤ C_a * (n : ℝ) ^ α)
    (hσ₀ : max α 0 + 1 < σ₀)
    (hL_sum : ∀ s : ℂ, σ₀ < s.re →
      HasSum (fun n : ℕ ↦ a (n + 1) / ((n + 1 : ℕ) : ℂ) ^ s) (L s))
    {s : ℂ} {U : ℝ} (hsU : σ₀ < s.re + U) :
    IntegrableOn (fun u : ℝ ↦ shiftedDirichlet L a c (s + u)) (Set.Ioi U) ∧
      HasSum (fun k : ℕ ↦ a (k + c + 1) *
          ((((k + c + 1 : ℕ) : ℝ) / c : ℝ) : ℂ) ^ (-(s + U)) /
            (Real.log (((k + c + 1 : ℕ) : ℝ) / c) : ℂ))
        (∫ u in Set.Ioi U, shiftedDirichlet L a c (s + u)) ∧
      ‖∫ u in Set.Ioi U, shiftedDirichlet L a c (s + u)‖ ≤
        (C_a * (c : ℝ) ^ (s.re + U) / Real.log (((c + 1 : ℕ) : ℝ) / c)) *
          ∑' k : ℕ, ((k + c + 1 : ℕ) : ℝ) ^ (α - (s.re + U)) := by
  have hc_pos : (0 : ℝ) < c := by positivity
  let r : ℕ → ℝ := fun k ↦ ((k + c + 1 : ℕ) : ℝ) / c
  have hr_gt1 : ∀ k : ℕ, 1 < r k := fun k ↦ by
    dsimp [r]; rw [one_lt_div hc_pos]; exact_mod_cast (by omega : c < k + c + 1)
  have hlog_pos : ∀ k : ℕ, 0 < Real.log (r k) := fun k ↦ Real.log_pos (hr_gt1 k)
  have hlog_ge : ∀ k : ℕ, Real.log (r 0) ≤ Real.log (r k) := fun k ↦
    Real.log_le_log (zero_lt_one.trans (hr_gt1 0))
      (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 0 + c + 1 ≤ k + c + 1)) hc_pos.le)
  let F : ℕ → ℝ → ℂ := fun k u ↦ a (k + c + 1) * (r k : ℂ) ^ (-(s + u))
  have hF_eq : ∀ k (u : ℝ), F k u =
      (a (k + c + 1) * (r k : ℂ) ^ (-s)) * Complex.exp (-(Real.log (r k) : ℂ) * u) :=
    fun k u ↦ by
      have hr_pos : 0 < r k := zero_lt_one.trans (hr_gt1 k)
      have hr_ne : (r k : ℂ) ≠ 0 := by exact_mod_cast hr_pos.ne'
      simp only [F]; rw [Complex.cpow_def_of_ne_zero hr_ne, Complex.cpow_def_of_ne_zero hr_ne,
        ← Complex.ofReal_log hr_pos.le, mul_assoc, ← Complex.exp_add]; congr 2; ring
  have h_norm_eq : ∀ k (u : ℝ), ‖F k u‖ =
      ‖a (k + c + 1) * (r k : ℂ) ^ (-(s + U))‖ *
        (Real.exp (Real.log (r k) * U) * Real.exp (-Real.log (r k) * u)) := fun k u ↦ by
    have hr_pos : 0 < r k := zero_lt_one.trans (hr_gt1 k)
    dsimp [F]
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hr_pos,
      Complex.norm_cpow_eq_rpow_re_of_pos hr_pos, Complex.neg_re, Complex.neg_re,
      Complex.add_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re,
      Real.rpow_def_of_pos hr_pos, Real.rpow_def_of_pos hr_pos,
      mul_assoc ‖a (k + c + 1)‖, ← Real.exp_add, ← Real.exp_add]
    congr 2; ring
  have hF_int : ∀ k : ℕ, IntegrableOn (F k) (Set.Ioi U) := fun k ↦ by
    have ha_re : (-(Real.log (r k) : ℂ)).re < 0 := by
      rw [Complex.neg_re, Complex.ofReal_re]; exact neg_lt_zero.mpr (hlog_pos k)
    exact IntegrableOn.congr_fun ((integrableOn_exp_mul_complex_Ioi ha_re U).const_mul
      (a (k + c + 1) * (r k : ℂ) ^ (-s)))
      (fun u _ ↦ (hF_eq k u).symm) measurableSet_Ioi
  have hF_eval : ∀ k : ℕ, ∫ u in Set.Ioi U, F k u =
      a (k + c + 1) * (r k : ℂ) ^ (-(s + U)) / (Real.log (r k) : ℂ) := fun k ↦ by
    have ha_re : (-(Real.log (r k) : ℂ)).re < 0 := by
      rw [Complex.neg_re, Complex.ofReal_re]; exact neg_lt_zero.mpr (hlog_pos k)
    have hr_pos : 0 < r k := zero_lt_one.trans (hr_gt1 k)
    have hr_ne : (r k : ℂ) ≠ 0 := by exact_mod_cast hr_pos.ne'
    calc ∫ u in Set.Ioi U, F k u
        = (a (k + c + 1) * (r k : ℂ) ^ (-s)) *
            ∫ u in Set.Ioi U, Complex.exp (-(Real.log (r k) : ℂ) * u) := by
          rw [← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ hF_eq k u
      _ = (a (k + c + 1) * (r k : ℂ) ^ (-s)) *
            (-Complex.exp (-(Real.log (r k) : ℂ) * U) / -(Real.log (r k) : ℂ)) := by
          rw [integral_exp_mul_complex_Ioi ha_re U]
      _ = a (k + c + 1) * (r k : ℂ) ^ (-(s + U)) / (Real.log (r k) : ℂ) := by
          rw [neg_div_neg_eq, Complex.cpow_def_of_ne_zero hr_ne, Complex.cpow_def_of_ne_zero hr_ne,
            ← Complex.ofReal_log hr_pos.le, mul_div_assoc', mul_assoc, ← Complex.exp_add]
          congr 3; ring
  have h_sum_p : Summable (fun k : ℕ ↦ ((k + c + 1 : ℕ) : ℝ) ^ (α - (s.re + U))) :=
    (Real.summable_nat_rpow.mpr (by linarith [le_max_left α 0])).comp_injective fun _ _ h ↦ by omega
  have h_le_div : ∀ k : ℕ, ‖a (k + c + 1) * (r k : ℂ) ^ (-(s + U))‖ / Real.log (r k) ≤
      (C_a * (c : ℝ) ^ (s.re + U) / Real.log (r 0)) *
        ((k + c + 1 : ℕ) : ℝ) ^ (α - (s.re + U)) := fun k ↦ by
    have htail : ‖a (k + c + 1) * (r k : ℂ) ^ (-(s + U))‖ ≤
        (C_a * (c : ℝ) ^ (s.re + U)) * ((k + c + 1 : ℕ) : ℝ) ^ (α - (s.re + U)) := by
      simpa [r, Complex.add_re, Complex.ofReal_re] using
        shiftedDirichlet_tail_norm_le hc ha_bound k (s + U)
    exact (div_le_div₀ (by positivity) htail (hlog_pos 0) (hlog_ge k)).trans_eq (by ring)
  have hF_norm_sum : Summable fun k : ℕ ↦ ∫ u in Set.Ioi U, ‖F k u‖ := by
    refine (h_sum_p.mul_left (C_a * (c : ℝ) ^ (s.re + U) / Real.log (r 0))).of_nonneg_of_le
      (fun _ ↦ setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _) fun k ↦ ?_
    have hint_norm : ∫ u in Set.Ioi U, ‖F k u‖ =
        ‖a (k + c + 1) * (r k : ℂ) ^ (-(s + U))‖ / Real.log (r k) := by
      calc ∫ u in Set.Ioi U, ‖F k u‖
          = (‖a (k + c + 1) * (r k : ℂ) ^ (-(s + U))‖ * Real.exp (Real.log (r k) * U)) *
              ∫ u in Set.Ioi U, Real.exp (-Real.log (r k) * u) := by
            rw [← integral_const_mul]
            exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by rw [h_norm_eq k u]; ring
        _ = (‖a (k + c + 1) * (r k : ℂ) ^ (-(s + U))‖ * Real.exp (Real.log (r k) * U)) *
              (-Real.exp (-Real.log (r k) * U) / -Real.log (r k)) := by
            rw [integral_exp_mul_Ioi (neg_lt_zero.mpr (hlog_pos k)) U]
        _ = ‖a (k + c + 1) * (r k : ℂ) ^ (-(s + U))‖ / Real.log (r k) := by
            rw [neg_div_neg_eq, mul_div_assoc', mul_assoc, ← Real.exp_add,
              show Real.log (r k) * U + -Real.log (r k) * U = 0 by ring, Real.exp_zero, mul_one]
    rw [hint_norm]; exact h_le_div k
  have hF_sum_U : Summable (fun k : ℕ ↦ ‖a (k + c + 1) * (r k : ℂ) ^ (-(s + U))‖) :=
    (h_sum_p.mul_left (C_a * (c : ℝ) ^ (s.re + U))).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun k ↦ by simpa [r, Complex.add_re, Complex.ofReal_re] using
        shiftedDirichlet_tail_norm_le hc ha_bound k (s + U)
  have h_sum_u : ∀ u ∈ Set.Ioi U,
      HasSum (fun k : ℕ ↦ F k u) (shiftedDirichlet L a c (s + u)) := fun u hu ↦
    shiftedDirichlet_hasSum hc ha_zero
      (hL_sum (s + u) (by simpa using lt_trans hsU (by linarith [mem_Ioi.mp hu])))
  have h_meas : AEStronglyMeasurable (fun u : ℝ ↦ shiftedDirichlet L a c (s + u))
      (volume.restrict (Set.Ioi U)) := by
    have h_cont : ∀ N : ℕ, Continuous (fun u : ℝ ↦ ∑ k ∈ Finset.range N, F k u) := fun N ↦ by
      simp_rw [hF_eq]; fun_prop
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun N ↦ (h_cont N).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact (h_sum_u u hu).tendsto_sum_nat
  have h_int : IntegrableOn (fun u : ℝ ↦ shiftedDirichlet L a c (s + u)) (Set.Ioi U) := by
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (hlog_pos 0)) U).const_mul
      ((∑' k : ℕ, ‖a (k + c + 1) * (r k : ℂ) ^ (-(s + U))‖) *
        Real.exp (Real.log (r 0) * U))).mono' h_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_gt : U < u := hu
    have h_le_k : ∀ k : ℕ, ‖F k u‖ ≤ ‖a (k + c + 1) * (r k : ℂ) ^ (-(s + U))‖ *
        (Real.exp (Real.log (r 0) * U) * Real.exp (-Real.log (r 0) * u)) := fun k ↦ by
      rw [h_norm_eq k u, ← Real.exp_add, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [hlog_ge k, hu_gt.le])) (norm_nonneg _)
    have h_sum_Fu : Summable (fun k : ℕ ↦ ‖F k u‖) :=
      (hF_sum_U.mul_right _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) h_le_k
    exact (norm_le_tsum_of_hasSum_helper (h_sum_u u hu) h_sum_Fu).trans
      ((h_sum_Fu.tsum_le_tsum h_le_k (hF_sum_U.mul_right _)).trans_eq
        (by rw [tsum_mul_right, mul_assoc]))
  have h_hasSum := hasSum_integral_of_summable_integral_norm hF_int hF_norm_sum
  rw [setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ (h_sum_u u hu).tsum_eq] at h_hasSum
  have h_hs := h_hasSum.congr_fun fun k ↦ (hF_eval k).symm
  have h_le_term : ∀ k : ℕ,
      ‖a (k + c + 1) * (r k : ℂ) ^ (-(s + U)) / (Real.log (r k) : ℂ)‖ ≤
        (C_a * (c : ℝ) ^ (s.re + U) / Real.log (r 0)) *
          ((k + c + 1 : ℕ) : ℝ) ^ (α - (s.re + U)) := fun k ↦ by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hlog_pos k).le]
    exact h_le_div k
  have h_term_sum : Summable fun k : ℕ ↦
      ‖a (k + c + 1) * (r k : ℂ) ^ (-(s + U)) / (Real.log (r k) : ℂ)‖ :=
    (h_sum_p.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) h_le_term
  have h_norm_int : ‖∫ u in Set.Ioi U, shiftedDirichlet L a c (s + u)‖ ≤
      (C_a * (c : ℝ) ^ (s.re + U) / Real.log (((c + 1 : ℕ) : ℝ) / c)) *
        ∑' k : ℕ, ((k + c + 1 : ℕ) : ℝ) ^ (α - (s.re + U)) := by
    have hr0_eq : r 0 = ((c + 1 : ℕ) : ℝ) / c := by simp [r]
    rw [← hr0_eq]
    exact (norm_le_tsum_of_hasSum_helper h_hs h_term_sum).trans
      ((h_term_sum.tsum_le_tsum h_le_term (h_sum_p.mul_left _)).trans_eq tsum_mul_left)
  exact ⟨h_int, h_hs, h_norm_int⟩

private lemma integrableOn_shiftedDirichlet_Ioi_zero {L : ℂ → ℂ} {a : ℕ → ℂ} {c : ℕ}
    {C_a α σ₀ : ℝ} (hc : 1 ≤ c) (hL_cont : Continuous L) (ha_zero : ∀ n < c, a n = 0)
    (hC_a : 0 < C_a) (ha_bound : ∀ n : ℕ, ‖a n‖ ≤ C_a * (n : ℝ) ^ α)
    (hσ₀ : max α 0 + 1 < σ₀)
    (hL_sum : ∀ s : ℂ, σ₀ < s.re →
      HasSum (fun n : ℕ ↦ a (n + 1) / ((n + 1 : ℕ) : ℂ) ^ s) (L s))
    (s : ℂ) :
    IntegrableOn (fun u : ℝ ↦ shiftedDirichlet L a c (s + u)) (Set.Ioi 0) := by
  let U₀ : ℝ := max (σ₀ - s.re) 0 + 1
  have hsU₀ : σ₀ < s.re + U₀ := by dsimp [U₀]; linarith [le_max_left (σ₀ - s.re) 0]
  have h_Ioc : IntegrableOn (fun u : ℝ ↦ shiftedDirichlet L a c (s + u)) (Set.Ioc 0 U₀) :=
    (((continuous_shiftedDirichlet hc hL_cont).comp
      (continuous_const.add Complex.continuous_ofReal)).intervalIntegrable 0 U₀).1
  rw [← Set.Ioc_union_Ioi_eq_Ioi (by positivity : (0 : ℝ) ≤ U₀)]
  exact h_Ioc.union (shiftedDirichlet_integral_Ioi hc ha_zero hC_a ha_bound hσ₀ hL_sum hsU₀).1

/-- The log-shifted Dirichlet series `logShiftedDirichlet L a c` is entire whenever `L` is entire
and the Dirichlet series converges for $\mathrm{Re}(s) > \sigma_0$. -/
theorem differentiable_logShiftedDirichlet {L : ℂ → ℂ} {a : ℕ → ℂ} {c : ℕ}
    {C_a α σ₀ : ℝ} (hc : 1 ≤ c) (hL_diff : Differentiable ℂ L) (ha_zero : ∀ n < c, a n = 0)
    (hC_a : 0 < C_a) (ha_bound : ∀ n : ℕ, ‖a n‖ ≤ C_a * (n : ℝ) ^ α)
    (hσ₀ : max α 0 + 1 < σ₀)
    (hL_sum : ∀ s : ℂ, σ₀ < s.re →
      HasSum (fun n : ℕ ↦ a (n + 1) / ((n + 1 : ℕ) : ℂ) ^ s) (L s)) :
    Differentiable ℂ (logShiftedDirichlet L a c) := by
  have hc_ne : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h_sd_cont := continuous_shiftedDirichlet (a := a) hc hL_diff.continuous
  have h_pow : Differentiable ℂ (fun s : ℂ ↦ (c : ℂ) ^ (-s)) := fun _ ↦
    (differentiableAt_id.neg).const_cpow (Or.inl hc_ne)
  refine h_pow.mul fun s₀ ↦ ?_
  let U₀ : ℝ := max (σ₀ - s₀.re) 0 + 2
  have h_ball : ∀ s ∈ Metric.ball s₀ 1, σ₀ + 1 ≤ s.re + U₀ := fun s hs ↦ by
    have hdist : |s.re - s₀.re| < 1 :=
      lt_of_le_of_lt (Complex.abs_re_le_norm (s - s₀)) (by simpa [dist_eq_norm] using hs)
    dsimp [U₀]; linarith [(abs_lt.mp hdist).1, le_max_left (σ₀ - s₀.re) 0]
  have h_split : ∀ s ∈ Metric.ball s₀ 1,
      (∫ u in Set.Ioi (0 : ℝ), shiftedDirichlet L a c (s + u)) =
        (∫ u in (0 : ℝ)..U₀, shiftedDirichlet L a c (s + u)) +
          ∑' k : ℕ, a (k + c + 1) * ((((k + c + 1 : ℕ) : ℝ) / c : ℝ) : ℂ) ^ (-(s + U₀)) /
            (Real.log (((k + c + 1 : ℕ) : ℝ) / c) : ℂ) := fun s hs ↦ by
    have h_tr := shiftedDirichlet_integral_Ioi hc ha_zero hC_a ha_bound hσ₀ hL_sum
      (by linarith [h_ball s hs] : σ₀ < s.re + U₀)
    have h_cont : Continuous (fun u : ℝ ↦ shiftedDirichlet L a c (s + u)) :=
      h_sd_cont.comp (continuous_const.add Complex.continuous_ofReal)
    rw [← intervalIntegral.integral_interval_add_Ioi' (h_cont.intervalIntegrable 0 U₀) h_tr.1,
      h_tr.2.1.tsum_eq]
  have h_diff1 : DifferentiableAt ℂ
      (fun s : ℂ ↦ ∫ u in (0 : ℝ)..U₀, shiftedDirichlet L a c (s + u)) s₀ := by
    have h_unc : ContinuousOn (Function.uncurry fun s (u : ℝ) ↦ shiftedDirichlet L a c (s + u))
        (Metric.ball s₀ 1 ×ˢ Set.uIcc 0 U₀) :=
      (h_sd_cont.comp (continuous_fst.add
        (Complex.continuous_ofReal.comp continuous_snd))).continuousOn
    have h_sd_diff : Differentiable ℂ (shiftedDirichlet L a c) := fun z ↦
      ((differentiableAt_id.const_cpow (Or.inl hc_ne)).mul (hL_diff z)).sub
        (differentiableAt_const _)
    have h_fderiv_cont : Continuous
        (fun p : ℂ × ℝ ↦ fderiv ℂ (fun y ↦ shiftedDirichlet L a c (y + p.2)) p.1) := by
      have h_eq : (fun p : ℂ × ℝ ↦ fderiv ℂ (fun y ↦ shiftedDirichlet L a c (y + p.2)) p.1) =
          fun p ↦ (deriv (shiftedDirichlet L a c) (p.1 + p.2)) • ContinuousLinearMap.id ℂ ℂ := by
        funext ⟨y, u⟩
        have hd : HasDerivAt (fun y ↦ shiftedDirichlet L a c (y + u))
            (deriv (shiftedDirichlet L a c) (y + u)) y := by
          simpa only [Function.comp_def, id_eq, mul_one] using
            (h_sd_diff (y + u)).hasDerivAt.comp y ((hasDerivAt_id y).add_const (u : ℂ))
        rw [hd.hasFDerivAt.fderiv]; ext; simp
      rw [h_eq]
      exact (h_sd_diff.deriv.continuous.comp
        (continuous_fst.add (Complex.continuous_ofReal.comp continuous_snd))).smul continuous_const
    exact (intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
      (Metric.ball_mem_nhds s₀ zero_lt_one) h_unc
      (fun u _ y _ ↦ ((h_sd_diff (y + u)).comp y
        (differentiableAt_id.add_const _)).differentiableWithinAt)
      h_fderiv_cont.continuousOn).differentiableAt
  have h_diff2 : DifferentiableAt ℂ
      (fun s : ℂ ↦ ∑' k : ℕ, a (k + c + 1) *
        ((((k + c + 1 : ℕ) : ℝ) / c : ℝ) : ℂ) ^ (-(s + U₀)) /
          (Real.log (((k + c + 1 : ℕ) : ℝ) / c) : ℂ)) s₀ := by
    let r : ℕ → ℝ := fun k ↦ ((k + c + 1 : ℕ) : ℝ) / c
    let g : ℕ → ℂ → ℂ := fun k s ↦ a (k + c + 1) * (r k : ℂ) ^ (-(s + U₀)) / (Real.log (r k) : ℂ)
    let g' : ℕ → ℂ → ℂ := fun k s ↦ -a (k + c + 1) * (r k : ℂ) ^ (-(s + U₀))
    have hc_pos : (0 : ℝ) < c := by positivity
    have hr_gt1 : ∀ k : ℕ, 1 < r k := fun k ↦ by
      dsimp [r]; rw [one_lt_div hc_pos]; exact_mod_cast (by omega : c < k + c + 1)
    have hlog_pos : ∀ k : ℕ, 0 < Real.log (r k) := fun k ↦ Real.log_pos (hr_gt1 k)
    have hg_deriv : ∀ (k : ℕ) (y : ℂ), y ∈ Metric.ball s₀ 1 →
        HasDerivAt (g k) (g' k y) y := fun k y _ ↦ by
      have hr_pos : 0 < r k := zero_lt_one.trans (hr_gt1 k)
      have hr_ne : (r k : ℂ) ≠ 0 := by exact_mod_cast hr_pos.ne'
      have hlog_ne : (Real.log (r k) : ℂ) ≠ 0 := by exact_mod_cast (hlog_pos k).ne'
      have h_inner : HasDerivAt (fun z : ℂ ↦ -(z + U₀)) (-1) y :=
        ((hasDerivAt_id y).add_const (U₀ : ℂ)).neg
      have h_pow_d := (Complex.hasStrictDerivAt_const_cpow (Or.inl hr_ne)).hasDerivAt.comp y h_inner
      have h_full := (h_pow_d.const_mul (a (k + c + 1))).div_const (Real.log (r k) : ℂ)
      have hval : a (k + c + 1) * ((r k : ℂ) ^ (-(y + U₀)) * Complex.log (r k) * -1) /
          (Real.log (r k) : ℂ) = g' k y := by
        rw [← Complex.ofReal_log hr_pos.le]; dsimp [g']; field_simp [hlog_ne]
      rw [hval] at h_full
      simpa only [g, Function.comp_def] using h_full
    have hu_sum : Summable (fun k : ℕ ↦ (C_a * (c : ℝ) ^ (s₀.re + 1 + U₀)) *
        ((k + c + 1 : ℕ) : ℝ) ^ (α - (σ₀ + 1))) :=
      ((Real.summable_nat_rpow.mpr (by linarith [le_max_left α 0])).comp_injective
        fun _ _ h ↦ by omega).mul_left _
    have hg'_bound : ∀ (k : ℕ) (y : ℂ), y ∈ Metric.ball s₀ 1 →
        ‖g' k y‖ ≤ (C_a * (c : ℝ) ^ (s₀.re + 1 + U₀)) * ((k + c + 1 : ℕ) : ℝ) ^ (α - (σ₀ + 1)) :=
      fun k y hy ↦ by
        have hdist : |y.re - s₀.re| < 1 :=
          lt_of_le_of_lt (Complex.abs_re_le_norm (y - s₀)) (by simpa [dist_eq_norm] using hy)
        have htail := shiftedDirichlet_tail_norm_le hc ha_bound k (y + U₀)
        rw [Complex.add_re, Complex.ofReal_re] at htail
        have hc_rpow : (c : ℝ) ^ (y.re + U₀) ≤ (c : ℝ) ^ (s₀.re + 1 + U₀) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hc)
            (by linarith [(abs_lt.mp hdist).2])
        have hn_rpow : ((k + c + 1 : ℕ) : ℝ) ^ (α - (y.re + U₀)) ≤
            ((k + c + 1 : ℕ) : ℝ) ^ (α - (σ₀ + 1)) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ k + c + 1))
            (by linarith [h_ball y hy])
        rw [show ‖g' k y‖ = ‖a (k + c + 1) * (r k : ℂ) ^ (-(y + U₀))‖ by simp [g', neg_mul]]
        exact htail.trans (by gcongr)
    have hg0_sum : Summable (fun k : ℕ ↦ g k s₀) :=
      (shiftedDirichlet_integral_Ioi hc ha_zero hC_a ha_bound hσ₀ hL_sum
        (by linarith [h_ball s₀ (Metric.mem_ball_self zero_lt_one)] : σ₀ < s₀.re + U₀)).2.1.summable
    exact (hasDerivAt_tsum_of_isPreconnected hu_sum Metric.isOpen_ball
      (convex_ball s₀ 1).isPreconnected hg_deriv hg'_bound (Metric.mem_ball_self zero_lt_one)
      hg0_sum (Metric.mem_ball_self zero_lt_one)).differentiableAt
  exact (h_diff1.add h_diff2).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Metric.ball_mem_nhds s₀ zero_lt_one) h_split)

/-- Dirichlet series representation of `logShiftedDirichlet L a c` in the half-plane
$\mathrm{Re}(s) > \sigma_0$. -/
theorem hasSum_logShiftedDirichlet {L : ℂ → ℂ} {a : ℕ → ℂ} {c : ℕ}
    {C_a α σ₀ : ℝ} (hc : 1 ≤ c) (ha_zero : ∀ n < c, a n = 0)
    (hC_a : 0 < C_a) (ha_bound : ∀ n : ℕ, ‖a n‖ ≤ C_a * (n : ℝ) ^ α)
    (hσ₀ : max α 0 + 1 < σ₀)
    (hL_sum : ∀ s : ℂ, σ₀ < s.re →
      HasSum (fun n : ℕ ↦ a (n + 1) / ((n + 1 : ℕ) : ℂ) ^ s) (L s))
    {s : ℂ} (hs : σ₀ < s.re) :
    HasSum (fun n : ℕ ↦ a (n + c + 1) /
        ((Real.log (((n + c + 1 : ℕ) : ℝ) / c) : ℂ) * ((n + c + 1 : ℕ) : ℂ) ^ s))
      (logShiftedDirichlet L a c s) := by
  have h_tr := shiftedDirichlet_integral_Ioi hc ha_zero hC_a ha_bound hσ₀ hL_sum
    (U := 0) (by simpa using hs)
  have h_mul := h_tr.2.1.mul_left ((c : ℂ) ^ (-s))
  rw [← logShiftedDirichlet_def] at h_mul
  simp only [Complex.ofReal_zero, add_zero] at h_mul
  refine h_mul.congr_fun fun n ↦ ?_
  have hc_pos : (0 : ℝ) < c := by positivity
  have hn_pos : (0 : ℝ) < (n + c + 1 : ℕ) := by positivity
  have h_pow : (c : ℂ) ^ (-s) * ((((n + c + 1 : ℕ) : ℝ) / c : ℝ) : ℂ) ^ (-s) =
      1 / ((n + c + 1 : ℕ) : ℂ) ^ s := by
    rw [one_div, ← Complex.cpow_neg ((n + c + 1 : ℕ) : ℂ) s]
    have hc_ne : (c : ℂ) ≠ 0 := by exact_mod_cast hc_pos.ne'
    have hn_ne : ((n + c + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
    have hr_ne : ((((n + c + 1 : ℕ) : ℝ) / c : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (div_pos hn_pos hc_pos).ne'
    rw [Complex.cpow_def_of_ne_zero hc_ne, Complex.cpow_def_of_ne_zero hr_ne,
      Complex.cpow_def_of_ne_zero hn_ne, ← Complex.exp_add,
      show Complex.log (c : ℂ) = (Real.log (c : ℝ) : ℂ) by simp,
      ← Complex.ofReal_log (div_pos hn_pos hc_pos).le,
      show Complex.log ((n + c + 1 : ℕ) : ℂ) = (Real.log ((n + c + 1 : ℕ) : ℝ) : ℂ) by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le],
      Real.log_div hn_pos.ne' hc_pos.ne']
    congr 1; push_cast; ring
  calc a (n + c + 1) /
          ((Real.log (((n + c + 1 : ℕ) : ℝ) / c) : ℂ) * ((n + c + 1 : ℕ) : ℂ) ^ s)
      = a (n + c + 1) * (1 / ((n + c + 1 : ℕ) : ℂ) ^ s) /
          (Real.log (((n + c + 1 : ℕ) : ℝ) / c) : ℂ) := by ring
    _ = (c : ℂ) ^ (-s) * (a (n + c + 1) * ((((n + c + 1 : ℕ) : ℝ) / c : ℝ) : ℂ) ^ (-s) /
          (Real.log (((n + c + 1 : ℕ) : ℝ) / c) : ℂ)) := by rw [← h_pow]; ring

/-- Vertical antiderivative identity for `shiftedDirichlet` in terms of `logShiftedDirichlet`. -/
theorem integral_shiftedDirichlet_vertical {L : ℂ → ℂ} {a : ℕ → ℂ} {c : ℕ}
    {C_a α σ₀ : ℝ} (hc : 1 ≤ c) (hL_diff : Differentiable ℂ L) (ha_zero : ∀ n < c, a n = 0)
    (hC_a : 0 < C_a) (ha_bound : ∀ n : ℕ, ‖a n‖ ≤ C_a * (n : ℝ) ^ α)
    (hσ₀ : max α 0 + 1 < σ₀)
    (hL_sum : ∀ s : ℂ, σ₀ < s.re →
      HasSum (fun n : ℕ ↦ a (n + 1) / ((n + 1 : ℕ) : ℂ) ^ s) (L s))
    (σ t₁ t₂ : ℝ) :
    ∫ u in t₁..t₂, shiftedDirichlet L a c (σ + u * Complex.I) =
      (-Complex.I) * ((c : ℂ) ^ (σ + t₁ * Complex.I) *
          logShiftedDirichlet L a c (σ + t₁ * Complex.I) -
        (c : ℂ) ^ (σ + t₂ * Complex.I) *
          logShiftedDirichlet L a c (σ + t₂ * Complex.I)) := by
  let G : ℂ → ℂ := fun s ↦ (c : ℂ) ^ s * logShiftedDirichlet L a c s
  have hc_ne : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hG_eq : ∀ s : ℂ, G s = ∫ u in Set.Ioi (0 : ℝ), shiftedDirichlet L a c (s + u) := fun s ↦ by
    dsimp [G]; rw [logShiftedDirichlet_def, ← mul_assoc, ← Complex.cpow_add _ _ hc_ne,
      add_neg_cancel, Complex.cpow_zero, one_mul]
  have hG_diff : Differentiable ℂ G :=
    Differentiable.mul (fun _ ↦ differentiableAt_id.const_cpow (Or.inl hc_ne))
      (differentiable_logShiftedDirichlet hc hL_diff ha_zero hC_a ha_bound hσ₀ hL_sum)
  have h_sd_cont := continuous_shiftedDirichlet (a := a) hc hL_diff.continuous
  have hG_deriv : ∀ z : ℂ, HasDerivAt G (-shiftedDirichlet L a c z) z := fun z ↦ by
    have h_trans : ∀ t : ℝ, 0 ≤ t →
        G z - G (z + t) = ∫ v in (0 : ℝ)..t, shiftedDirichlet L a c (z + v) := fun t ht ↦ by
      have h_int0 := integrableOn_shiftedDirichlet_Ioi_zero hc hL_diff.continuous ha_zero hC_a
        ha_bound hσ₀ hL_sum z
      have h_int_t := integrableOn_shiftedDirichlet_Ioi_zero hc hL_diff.continuous ha_zero hC_a
        ha_bound hσ₀ hL_sum (z + t)
      have h_shift : G (z + t) = ∫ v in Set.Ioi t, shiftedDirichlet L a c (z + v) := by
        rw [hG_eq (z + t)]
        refine tendsto_nhds_unique
          (MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 h_int_t tendsto_id) ?_
        have h_comp : ∀ R : ℝ, (∫ v in (0 : ℝ)..R, shiftedDirichlet L a c (z + t + v)) =
            ∫ v in t..t + R, shiftedDirichlet L a c (z + v) := fun R ↦ by
          have hc1 := intervalIntegral.integral_comp_add_right
            (fun v : ℝ ↦ shiftedDirichlet L a c (z + v)) t (a := 0) (b := R)
          simp only [Complex.ofReal_add, zero_add] at hc1
          rw [show t + R = R + t by ring, ← hc1]
          exact intervalIntegral.integral_congr fun v _ ↦ by
            congr 1; ring
        simp_rw [h_comp]
        exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi t
          (h_int0.mono_set (Set.Ioi_subset_Ioi ht)) (tendsto_const_nhds.add_atTop tendsto_id)
      rw [hG_eq z, h_shift, intervalIntegral.integral_Ioi_sub_Ioi h_int0 ht]
    have hd_right : HasDerivWithinAt (fun t : ℝ ↦ G z - G (z + t))
        (-deriv G z) (Set.Ici 0) 0 := by
      have hd_comp : HasDerivAt (fun t : ℝ ↦ G (z + t)) (deriv G z) 0 := by
        have h1 : HasDerivAt (fun w : ℂ ↦ G (z + w)) (deriv G z) 0 := by
          simpa only [Function.comp_def, id_eq, add_zero, mul_one] using
            (hG_diff (z + 0)).hasDerivAt.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_add z)
        simpa only [Complex.ofReal_zero, mul_one] using h1.comp_ofReal
      exact (hd_comp.const_sub (G z)).hasDerivWithinAt
    have hd_int : HasDerivWithinAt (fun t : ℝ ↦ ∫ v in (0 : ℝ)..t, shiftedDirichlet L a c (z + v))
        (shiftedDirichlet L a c z) (Set.Ici 0) 0 := by
      have h_comp_cont : Continuous (fun v : ℝ ↦ shiftedDirichlet L a c (z + v)) :=
        h_sd_cont.comp (continuous_const.add Complex.continuous_ofReal)
      simpa using (intervalIntegral.integral_hasDerivAt_right (h_comp_cont.intervalIntegrable 0 0)
        (h_comp_cont.stronglyMeasurableAtFilter _ _) h_comp_cont.continuousAt).hasDerivWithinAt
    have hd_eq : HasDerivWithinAt (fun t : ℝ ↦ ∫ v in (0 : ℝ)..t, shiftedDirichlet L a c (z + v))
        (-deriv G z) (Set.Ici 0) 0 :=
      hd_right.congr_of_eventuallyEq (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦
        (h_trans t ht).symm) (by simp)
    have hval := congrArg (fun φ : ℝ →L[ℝ] ℂ ↦ φ 1)
      ((uniqueDiffWithinAt_Ici (0 : ℝ)).eq hd_eq hd_int)
    simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hval
    rw [← neg_eq_iff_eq_neg.mp hval]
    exact (hG_diff z).hasDerivAt
  have h_vert_deriv : ∀ u ∈ Set.uIcc t₁ t₂,
      HasDerivAt (fun x : ℝ ↦ G (σ + x * Complex.I))
        ((-shiftedDirichlet L a c (σ + u * Complex.I)) * Complex.I) u := fun u _ ↦ by
    have h_in : HasDerivAt (fun x : ℝ ↦ (σ : ℂ) + x * Complex.I) Complex.I u := by
      simpa using ((hasDerivAt_id u).ofReal_comp.mul_const Complex.I).const_add (σ : ℂ)
    simpa only [Function.comp_def, smul_eq_mul, mul_comm Complex.I] using
      (hG_deriv (σ + u * Complex.I)).scomp u h_in
  have h_int_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt h_vert_deriv
    (((h_sd_cont.comp (continuous_const.add
      (Complex.continuous_ofReal.mul continuous_const))).neg.mul
        continuous_const).intervalIntegrable t₁ t₂)
  calc ∫ u in t₁..t₂, shiftedDirichlet L a c (σ + u * Complex.I)
      = Complex.I * ∫ u in t₁..t₂, (-shiftedDirichlet L a c (σ + u * Complex.I)) * Complex.I := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        calc shiftedDirichlet L a c (σ + u * Complex.I)
            = -(Complex.I ^ 2) * shiftedDirichlet L a c (σ + u * Complex.I) := by
              rw [Complex.I_sq]; ring
          _ = Complex.I * (-shiftedDirichlet L a c (σ + u * Complex.I) * Complex.I) := by ring
    _ = Complex.I * (G (σ + t₂ * Complex.I) - G (σ + t₁ * Complex.I)) := by rw [h_int_eq]
    _ = (-Complex.I) * (G (σ + t₁ * Complex.I) - G (σ + t₂ * Complex.I)) := by ring

/-- Vertical-strip polynomial growth of `logShiftedDirichlet L a c` inherited from polynomial growth
of `L` in vertical strips. -/
theorem exists_logShiftedDirichlet_vertical_bound {L : ℂ → ℂ} {a : ℕ → ℂ} {c : ℕ}
    {C_a α σ₀ σ₁ σ₂ : ℝ} (hc : 1 ≤ c) (hL_cont : Continuous L) (ha_zero : ∀ n < c, a n = 0)
    (hC_a : 0 < C_a) (ha_bound : ∀ n : ℕ, ‖a n‖ ≤ C_a * (n : ℝ) ^ α)
    (hσ₀ : max α 0 + 1 < σ₀)
    (hL_sum : ∀ s : ℂ, σ₀ < s.re →
      HasSum (fun n : ℕ ↦ a (n + 1) / ((n + 1 : ℕ) : ℂ) ^ s) (L s))
    (hL_growth : ∃ C_L > 0, ∃ B : ℝ, ∀ s : ℂ,
      σ₁ ≤ s.re → s.re ≤ max σ₂ (σ₀ + 1) → 1 ≤ |s.im| → ‖L s‖ ≤ C_L * |s.im| ^ B) :
    ∃ C > 0, ∃ B : ℝ, ∀ s : ℂ,
      σ₁ ≤ s.re → s.re ≤ σ₂ → 1 ≤ |s.im| → ‖logShiftedDirichlet L a c s‖ ≤ C * |s.im| ^ B := by
  obtain ⟨C_L, hC_L, B, hLB⟩ := hL_growth
  let U₀ : ℝ := max (σ₀ + 1 - σ₁) 0
  have hU₀ : 0 ≤ U₀ := le_max_right _ _
  let σ₃ : ℝ := σ₂ + U₀
  have hc_pos_nat : 0 < c := by omega
  have hc_pos : (0 : ℝ) < c := by positivity
  have h_sum_L0 : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (α - (σ₀ + 1))) :=
    (Real.summable_nat_rpow.mpr (by linarith [le_max_left α 0])).comp_injective fun _ _ h ↦ by omega
  let C_L' : ℝ := max C_L (C_a * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (α - (σ₀ + 1)))
  have hC_L' : 0 < C_L' := lt_of_lt_of_le hC_L (le_max_left _ _)
  have h_sum_p : Summable (fun k : ℕ ↦ ((k + c + 1 : ℕ) : ℝ) ^ (α - (σ₀ + 1))) :=
    (Real.summable_nat_rpow.mpr (by linarith [le_max_left α 0])).comp_injective fun _ _ h ↦ by omega
  let C_tail : ℝ := (C_a * (c : ℝ) ^ σ₃ / Real.log (((c + 1 : ℕ) : ℝ) / c)) *
      ∑' k : ℕ, ((k + c + 1 : ℕ) : ℝ) ^ (α - (σ₀ + 1))
  let C_fin : ℝ := U₀ * ((c : ℝ) ^ σ₃ * C_L' + ‖a c‖)
  let C : ℝ := (c : ℝ) ^ (-σ₁) * (C_fin + C_tail + 1)
  have hlog0 : 0 < Real.log (((c + 1 : ℕ) : ℝ) / c) := Real.log_pos (by
    rw [one_lt_div hc_pos]; exact_mod_cast (by omega : c < c + 1))
  have hC_tail_nn : 0 ≤ C_tail :=
    mul_nonneg (div_nonneg (mul_nonneg hC_a.le (by positivity)) hlog0.le)
      (tsum_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _)
  have hC_pos : 0 < C := by
    have : 0 ≤ C_fin := mul_nonneg hU₀ (by positivity)
    dsimp [C]; positivity
  refine ⟨C, hC_pos, max B 0, fun s hs₁ hs₂ him ↦ ?_⟩
  have hsU₀ : σ₀ < s.re + U₀ := by dsimp [U₀]; linarith [le_max_left (σ₀ + 1 - σ₁) 0]
  have hsU₀_le : σ₀ + 1 ≤ s.re + U₀ := by dsimp [U₀]; linarith [le_max_left (σ₀ + 1 - σ₁) 0]
  have h_tr := shiftedDirichlet_integral_Ioi hc ha_zero hC_a ha_bound hσ₀ hL_sum hsU₀
  have h_cont : Continuous (fun u : ℝ ↦ shiftedDirichlet L a c (s + u)) :=
    (continuous_shiftedDirichlet (a := a) hc hL_cont).comp
      (continuous_const.add Complex.continuous_ofReal)
  have h_split : (∫ u in Set.Ioi (0 : ℝ), shiftedDirichlet L a c (s + u)) =
      (∫ u in (0 : ℝ)..U₀, shiftedDirichlet L a c (s + u)) +
        ∫ u in Set.Ioi U₀, shiftedDirichlet L a c (s + u) :=
    (intervalIntegral.integral_interval_add_Ioi' (h_cont.intervalIntegrable 0 U₀) h_tr.1).symm
  have him_pow : 1 ≤ |s.im| ^ max B 0 := Real.one_le_rpow him (le_max_right B 0)
  have h_norm_fin : ‖∫ u in (0 : ℝ)..U₀, shiftedDirichlet L a c (s + u)‖ ≤
      C_fin * |s.im| ^ max B 0 := by
    have h_le_u : ∀ u ∈ Set.Icc 0 U₀,
        ‖shiftedDirichlet L a c (s + u)‖ ≤ ((c : ℝ) ^ σ₃ * C_L' + ‖a c‖) * |s.im| ^ max B 0 :=
      fun u hu ↦ by
        have hre1 : σ₁ ≤ (s + u).re := by simp; linarith [hu.1]
        have hre2 : (s + u).re ≤ σ₃ := by simp [σ₃]; linarith [hu.2]
        have h_c_le : ‖(c : ℂ) ^ (s + u)‖ ≤ (c : ℝ) ^ σ₃ := by
          rw [Complex.norm_natCast_cpow_of_pos hc_pos_nat]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hc) hre2
        have h_L_le : ‖L (s + u)‖ ≤ C_L' * |s.im| ^ max B 0 := by
          by_cases hre_lt : (s + u).re ≤ max σ₂ (σ₀ + 1)
          · calc ‖L (s + u)‖
                ≤ C_L * |(s + u).im| ^ B := hLB (s + u) hre1 hre_lt (by simpa using him)
              _ = C_L * |s.im| ^ B := by simp
              _ ≤ C_L' * |s.im| ^ max B 0 :=
                mul_le_mul (le_max_left _ _)
                  (Real.rpow_le_rpow_of_exponent_le him (le_max_left B 0)) (by positivity) hC_L'.le
          · have hre_gt : σ₀ + 1 < (s + u).re :=
              lt_of_le_of_lt (le_max_right σ₂ (σ₀ + 1)) (not_le.mp hre_lt)
            have h_sum_L := hL_sum (s + u) (by linarith)
            have h_le_n : ∀ n : ℕ, ‖a (n + 1) / ((n + 1 : ℕ) : ℂ) ^ (s + u)‖ ≤
                C_a * ((n + 1 : ℕ) : ℝ) ^ (α - (σ₀ + 1)) := fun n ↦ by
              have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
              rw [norm_div, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n),
                div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
              calc ‖a (n + 1)‖ * ((n + 1 : ℕ) : ℝ) ^ (-(s + u).re)
                  ≤ (C_a * ((n + 1 : ℕ) : ℝ) ^ α) * ((n + 1 : ℕ) : ℝ) ^ (-(σ₀ + 1)) :=
                    mul_le_mul (ha_bound (n + 1))
                      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n + 1))
                        (by linarith)) (by positivity) (by positivity)
                _ = C_a * ((n + 1 : ℕ) : ℝ) ^ (α - (σ₀ + 1)) := by
                    rw [Real.rpow_sub hn_pos, Real.rpow_neg hn_pos.le, div_eq_mul_inv]; ring
            have h_norm_sum : Summable (fun n : ℕ ↦ ‖a (n + 1) / ((n + 1 : ℕ) : ℂ) ^ (s + u)‖) :=
              (h_sum_L0.mul_left C_a).of_nonneg_of_le (fun _ ↦ norm_nonneg _) h_le_n
            have h_L_const : ‖L (s + u)‖ ≤ C_a * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (α - (σ₀ + 1)) :=
              (norm_le_tsum_of_hasSum_helper h_sum_L h_norm_sum).trans
                ((h_norm_sum.tsum_le_tsum h_le_n (h_sum_L0.mul_left C_a)).trans_eq tsum_mul_left)
            exact (h_L_const.trans (le_max_right _ _)).trans
              (le_mul_of_one_le_right hC_L'.le him_pow)
        calc ‖shiftedDirichlet L a c (s + u)‖
            ≤ ‖(c : ℂ) ^ (s + u)‖ * ‖L (s + u)‖ + ‖a c‖ := by
              simpa [shiftedDirichlet_def, norm_mul] using
                norm_sub_le ((c : ℂ) ^ (s + u) * L (s + u)) (a c)
          _ ≤ (c : ℝ) ^ σ₃ * (C_L' * |s.im| ^ max B 0) + ‖a c‖ := by gcongr
          _ ≤ ((c : ℝ) ^ σ₃ * C_L' + ‖a c‖) * |s.im| ^ max B 0 := by nlinarith [norm_nonneg (a c)]
    refine (intervalIntegral.norm_integral_le_integral_norm hU₀).trans ?_
    exact (intervalIntegral.integral_mono_on hU₀ (h_cont.norm.intervalIntegrable 0 U₀)
      (intervalIntegrable_const (c := ((c : ℝ) ^ σ₃ * C_L' + ‖a c‖) * |s.im| ^ max B 0))
      h_le_u).trans_eq (by simp [C_fin]; ring)
  have h_norm_tail : ‖∫ u in Set.Ioi U₀, shiftedDirichlet L a c (s + u)‖ ≤ C_tail := by
    refine h_tr.2.2.trans ?_
    have hc_le : (c : ℝ) ^ (s.re + U₀) ≤ (c : ℝ) ^ σ₃ :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hc) (by dsimp [σ₃]; linarith)
    have hs1 : Summable (fun k : ℕ ↦ ((k + c + 1 : ℕ) : ℝ) ^ (α - (s.re + U₀))) :=
      (Real.summable_nat_rpow.mpr (by linarith [le_max_left α 0])).comp_injective
        fun _ _ h ↦ by omega
    have htsum_le : (∑' k : ℕ, ((k + c + 1 : ℕ) : ℝ) ^ (α - (s.re + U₀))) ≤
        ∑' k : ℕ, ((k + c + 1 : ℕ) : ℝ) ^ (α - (σ₀ + 1)) :=
      hs1.tsum_le_tsum (fun k ↦ Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast (by omega : 1 ≤ k + c + 1)) (by linarith)) h_sum_p
    dsimp [C_tail]; gcongr
  rw [logShiftedDirichlet_def, norm_mul, Complex.norm_natCast_cpow_of_pos hc_pos_nat,
    Complex.neg_re, h_split]
  have hc_neg_le : (c : ℝ) ^ (-s.re) ≤ (c : ℝ) ^ (-σ₁) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hc) (by linarith)
  calc (c : ℝ) ^ (-s.re) *
        ‖(∫ u in (0 : ℝ)..U₀, shiftedDirichlet L a c (s + u)) +
          ∫ u in Set.Ioi U₀, shiftedDirichlet L a c (s + u)‖
      ≤ (c : ℝ) ^ (-σ₁) * (‖∫ u in (0 : ℝ)..U₀, shiftedDirichlet L a c (s + u)‖ +
          ‖∫ u in Set.Ioi U₀, shiftedDirichlet L a c (s + u)‖) := by
        gcongr; exact norm_add_le _ _
    _ ≤ (c : ℝ) ^ (-σ₁) * (C_fin * |s.im| ^ max B 0 + C_tail * |s.im| ^ max B 0) := by
        gcongr; exact h_norm_tail.trans (le_mul_of_one_le_right hC_tail_nn him_pow)
    _ ≤ C * |s.im| ^ max B 0 := by
        dsimp [C]; nlinarith [Real.rpow_pos_of_pos hc_pos (-σ₁)]

end PaperLib.CriticalLineZeros
