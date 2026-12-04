module

public import PaperLib.NumberTheory.LSeries.CriticalLineZeros.Wilton

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Lekkerkerker Logarithmic Fourier Series Bounds

This module establishes the general Lekkerkerker large-$\mathrm{Im}$ and small-$\mathrm{Im}$
asymptotic estimates for the logarithmic $1$-periodic Fourier series
$$f_1(w) = \sum_{n=c+1}^\infty \frac{a(n)}{\log(n/c)} e^{2\pi i n w}$$
associated to a cusp-type series $f(w) = \sum_{n=1}^\infty a(n) e^{2\pi i n w}$ satisfying
$\lVert f(w) \rVert \le A / (\mathrm{Im}\,w)^{\kappa/2}$ ($\kappa > 0$) on the upper half-plane
$\mathbb{H}$, uniformly in $\mathrm{Re}\,w \in \mathbb{R}$, together with scaled $\lambda > 0$
corollaries at $w = z / \lambda$.

## Main declarations

- `PaperLib.CriticalLineZeros.logShiftedFourier`: logarithmic $1$-periodic Fourier series
  $f_1(w)$, with `logShiftedFourier_def`, `logShiftedFourier_zero_coeff`,
  `logShiftedFourier_single_two`, and `logShiftedFourier_single_two_ne_zero`.
- `PaperLib.CriticalLineZeros.hasSum_logShiftedFourier`: absolute convergence of
  `logShiftedFourier` on $\mathbb{H}$.
- `PaperLib.CriticalLineZeros.exists_logShiftedFourier_large_im_bound`,
  `PaperLib.CriticalLineZeros.exists_logShiftedFourier_large_im_bound_scaled`: uniform exponential
  decay $O_{y_0}(e^{-2\pi\,\mathrm{Im}\,w})$ for $\mathrm{Im}\,w \ge y_0 > 0$ and its
  $\lambda$-scaled corollary.
- `PaperLib.CriticalLineZeros.exists_logShiftedFourier_small_im_bound`,
  `PaperLib.CriticalLineZeros.exists_logShiftedFourier_small_im_bound_scaled`: uniform
  small-$\mathrm{Im}$ bound $O((\mathrm{Im}\,w)^{-\kappa/2} / \log(1 / \mathrm{Im}\,w))$ via Abel
  summation and Wilton's partial-sum estimate, together with its $\lambda$-scaled corollary.
-/

public section

open Complex Filter MeasureTheory Real Set Topology UpperHalfPlane
open scoped Interval

namespace PaperLib.CriticalLineZeros

/-- Logarithmic Fourier series
$f_1(w) = \sum_{n=0}^\infty \frac{a(n+c+1)}{\log((n+c+1)/c)} e^{2\pi i (n+c+1) w}$ on
$\mathbb{H}$. -/
@[expose]
noncomputable def logShiftedFourier (a : ℕ → ℂ) (c : ℕ) (w : ℍ) : ℂ :=
  ∑' n : ℕ, (a (n + c + 1) / (Real.log (((n + c + 1 : ℕ) : ℝ) / c) : ℂ)) *
    Complex.exp (2 * Real.pi * Complex.I * (n + c + 1 : ℕ) * w)

/-- Definitional unfolding of `logShiftedFourier`. -/
theorem logShiftedFourier_def (a : ℕ → ℂ) (c : ℕ) (w : ℍ) :
    logShiftedFourier a c w =
      ∑' n : ℕ, (a (n + c + 1) / (Real.log (((n + c + 1 : ℕ) : ℝ) / c) : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (n + c + 1 : ℕ) * w) :=
  rfl

/-- With identically zero Fourier coefficients, `logShiftedFourier` vanishes. -/
@[simp, grind =]
theorem logShiftedFourier_zero_coeff (c : ℕ) (w : ℍ) :
    logShiftedFourier (fun _ ↦ 0) c w = 0 := by
  simp [logShiftedFourier_def]

/-- Concrete evaluation of `logShiftedFourier` at `c = 1` for the single-mode sequence
`n ↦ if n = 2 then 1 else 0`. -/
theorem logShiftedFourier_single_two (w : ℍ) :
    logShiftedFourier (fun n ↦ if n = 2 then (1 : ℂ) else 0) 1 w =
      (1 / (Real.log 2 : ℂ)) * Complex.exp (4 * Real.pi * Complex.I * w) := by
  rw [logShiftedFourier_def, tsum_eq_single 0]
  · have h2 : (0 + 1 + 1 : ℕ) = 2 := rfl
    have hite : (if (2 : ℕ) = 2 then (1 : ℂ) else 0) = 1 := by simp
    rw [h2, hite]
    push_cast
    rw [div_one]
    congr 2; ring
  · intro n hn
    have hne : n + 1 + 1 ≠ 2 := by omega
    simp [hne]

/-- Non-vacuity witness: `logShiftedFourier` is nonvanishing everywhere on $\mathbb{H}$ for the
single-mode sequence `n ↦ if n = 2 then 1 else 0` at `c = 1`. -/
theorem logShiftedFourier_single_two_ne_zero (w : ℍ) :
    logShiftedFourier (fun n ↦ if n = 2 then (1 : ℂ) else 0) 1 w ≠ 0 := by
  rw [logShiftedFourier_single_two]
  refine mul_ne_zero (one_div_ne_zero ?_) (Complex.exp_ne_zero _)
  exact_mod_cast (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'

private lemma summable_logShiftedFourier_norm {a : ℕ → ℂ} {c : ℕ} {f : ℍ → ℂ} (hc : 1 ≤ c)
    (hf_sum : ∀ w : ℍ,
      HasSum (fun n : ℕ ↦ a (n + 1) * Complex.exp (2 * Real.pi * Complex.I * (n + 1) * w)) (f w))
    (w : ℍ) :
    Summable fun n : ℕ ↦ ‖(a (n + c + 1) / (Real.log (((n + c + 1 : ℕ) : ℝ) / c) : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * (n + c + 1 : ℕ) * w)‖ := by
  let r : ℝ := Real.exp (-(2 * Real.pi * w.im))
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, w.im_pos])
  obtain ⟨B, hB0, hB⟩ := wilton_coeff_majorant a f hf_sum hr0 hr1
  have h_sr1 : Real.sqrt r < 1 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1), one_pow]; exact hr1
  have hc_pos : (0 : ℝ) < c := by positivity
  have hlog0 : 0 < Real.log (((c + 1 : ℕ) : ℝ) / c) := Real.log_pos (by
    rw [one_lt_div hc_pos]; exact_mod_cast (by omega : c < c + 1))
  have hinj : Function.Injective (fun n : ℕ ↦ n + c + 1) := fun m n h ↦ by dsimp at h; omega
  refine (((summable_geometric_of_lt_one (Real.sqrt_nonneg _) h_sr1).comp_injective hinj).mul_left
    (B / Real.log (((c + 1 : ℕ) : ℝ) / c))).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  have hlog_ge : Real.log (((c + 1 : ℕ) : ℝ) / c) ≤ Real.log (((n + c + 1 : ℕ) : ℝ) / c) :=
    Real.log_le_log (by rw [div_pos_iff_of_pos_right hc_pos]; positivity)
      (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : c + 1 ≤ n + c + 1)) hc_pos.le)
  have hlog_n : 0 < Real.log (((n + c + 1 : ℕ) : ℝ) / c) := hlog0.trans_le hlog_ge
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hlog_n.le,
    norm_exp_two_pi_I_mul_uhp (n + c + 1) w,
    show -(2 * Real.pi * ↑(n + c + 1) * w.im) = (n + c + 1 : ℕ) * -(2 * Real.pi * w.im) by ring,
    Real.exp_nat_mul]
  have hBn : ‖a (n + c + 1)‖ * r ^ (n + c + 1) ≤ B * (Real.sqrt r) ^ (n + c + 1) := by
    simpa [Nat.add_assoc] using hB (n + c)
  calc ‖a (n + c + 1)‖ / Real.log (((n + c + 1 : ℕ) : ℝ) / c) * r ^ (n + c + 1)
      = (‖a (n + c + 1)‖ * r ^ (n + c + 1)) / Real.log (((n + c + 1 : ℕ) : ℝ) / c) := by ring
    _ ≤ (B * (Real.sqrt r) ^ (n + c + 1)) / Real.log (((c + 1 : ℕ) : ℝ) / c) :=
        div_le_div₀ (by positivity) hBn hlog0 hlog_ge
    _ = (B / Real.log (((c + 1 : ℕ) : ℝ) / c)) * (Real.sqrt r) ^ (n + c + 1) := by ring

/-- Convergence of the logarithmic Fourier series `logShiftedFourier a c w` on $\mathbb{H}$. -/
theorem hasSum_logShiftedFourier {a : ℕ → ℂ} {c : ℕ} {f : ℍ → ℂ} (hc : 1 ≤ c)
    (hf_sum : ∀ w : ℍ,
      HasSum (fun n : ℕ ↦ a (n + 1) * Complex.exp (2 * Real.pi * Complex.I * (n + 1) * w)) (f w))
    (w : ℍ) :
    HasSum (fun n : ℕ ↦ (a (n + c + 1) / (Real.log (((n + c + 1 : ℕ) : ℝ) / c) : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (n + c + 1 : ℕ) * w))
      (logShiftedFourier a c w) :=
  (summable_logShiftedFourier_norm hc hf_sum w).of_norm.hasSum

/-- **Lekkerkerker large-$\mathrm{Im}$ bound**: for any threshold $y_0 > 0$,
$\lVert f_1(w) \rVert = O_{y_0}(e^{-2\pi\,\mathrm{Im}\,w})$ uniformly for
$\mathrm{Im}\,w \ge y_0$. -/
theorem exists_logShiftedFourier_large_im_bound {a : ℕ → ℂ} {c : ℕ} {f : ℍ → ℂ} (hc : 1 ≤ c)
    (hf_sum : ∀ w : ℍ,
      HasSum (fun n : ℕ ↦ a (n + 1) * Complex.exp (2 * Real.pi * Complex.I * (n + 1) * w)) (f w))
    {y₀ : ℝ} (hy₀ : 0 < y₀) :
    ∃ C > 0, ∀ w : ℍ, y₀ ≤ w.im →
      ‖logShiftedFourier a c w‖ ≤ C * Real.exp (-(2 * Real.pi * w.im)) := by
  let r₀ : ℝ := Real.exp (-(2 * Real.pi * y₀))
  have hr₀_pos : 0 < r₀ := Real.exp_pos _
  have hr₀_lt1 : r₀ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  obtain ⟨B, hB0, hB⟩ := wilton_coeff_majorant a f hf_sum hr₀_pos hr₀_lt1
  have h_sr1 : Real.sqrt r₀ < 1 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1), one_pow]; exact hr₀_lt1
  have hc_pos : (0 : ℝ) < c := by positivity
  have hlog0 : 0 < Real.log (((c + 1 : ℕ) : ℝ) / c) := Real.log_pos (by
    rw [one_lt_div hc_pos]; exact_mod_cast (by omega : c < c + 1))
  have h_geom : Summable (fun n : ℕ ↦ (Real.sqrt r₀) ^ n) :=
    summable_geometric_of_lt_one (Real.sqrt_nonneg _) h_sr1
  let C : ℝ := ((B + 1) / Real.log (((c + 1 : ℕ) : ℝ) / c)) * ∑' n : ℕ, (Real.sqrt r₀) ^ n
  have hC_pos : 0 < C := mul_pos (div_pos (by linarith) hlog0)
    (lt_of_lt_of_le (by simp : (0 : ℝ) < (Real.sqrt r₀) ^ 0)
      (h_geom.le_tsum 0 fun _ _ ↦ pow_nonneg (Real.sqrt_nonneg _) _))
  refine ⟨C, hC_pos, fun w hw ↦ ?_⟩
  have h_sn := summable_logShiftedFourier_norm hc hf_sum w
  have h_term : ∀ n : ℕ, ‖(a (n + c + 1) / (Real.log (((n + c + 1 : ℕ) : ℝ) / c) : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * (n + c + 1 : ℕ) * w)‖ ≤
        ((B + 1) / Real.log (((c + 1 : ℕ) : ℝ) / c) * Real.exp (-(2 * Real.pi * w.im))) *
          (Real.sqrt r₀) ^ n := fun n ↦ by
    have hlog_ge : Real.log (((c + 1 : ℕ) : ℝ) / c) ≤ Real.log (((n + c + 1 : ℕ) : ℝ) / c) :=
      Real.log_le_log (by rw [div_pos_iff_of_pos_right hc_pos]; positivity)
        (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : c + 1 ≤ n + c + 1)) hc_pos.le)
    have hlog_n : 0 < Real.log (((n + c + 1 : ℕ) : ℝ) / c) := hlog0.trans_le hlog_ge
    have hBn0 : ‖a (n + c + 1)‖ * r₀ ^ (n + c + 1) ≤ B * (Real.sqrt r₀) ^ (n + c + 1) := by
      simpa [Nat.add_assoc] using hB (n + c)
    have hBn : ‖a (n + c + 1)‖ * r₀ ^ (n + c + 1) ≤ (B + 1) * (Real.sqrt r₀) ^ (n + c + 1) :=
      hBn0.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (Real.sqrt_nonneg _) _))
    have h_sr_eq : Real.sqrt r₀ = Real.exp (-(Real.pi * y₀)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr₀_pos, Real.log_exp]; congr 1; ring
    have hexp_le : Real.exp (-(2 * Real.pi * ↑(n + c + 1) * w.im)) ≤
        r₀ ^ (n + c + 1) * Real.exp (-(2 * Real.pi * w.im)) * ((Real.sqrt r₀) ^ (c + 1))⁻¹ := by
      rw [show r₀ ^ (n + c + 1) = Real.exp ((n + c + 1 : ℕ) * -(2 * Real.pi * y₀)) by
            rw [Real.exp_nat_mul],
        h_sr_eq, ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      push_cast
      have hc_ge1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
      have _h_diff : 0 ≤ w.im - y₀ := sub_nonneg.mpr hw
      have h_nonneg : 0 ≤ 2 * Real.pi * (n : ℝ) * (w.im - y₀) +
          2 * Real.pi * (c : ℝ) * (w.im - y₀) + ((c : ℝ) - 1) * (Real.pi * y₀) :=
        add_nonneg (add_nonneg (by positivity) (by positivity))
          (mul_nonneg (sub_nonneg.mpr hc_ge1) (by positivity))
      linarith [show (-(2 * Real.pi * ((n : ℝ) + c + 1) * w.im)) +
          (2 * Real.pi * (n : ℝ) * (w.im - y₀) + 2 * Real.pi * (c : ℝ) * (w.im - y₀) +
            ((c : ℝ) - 1) * (Real.pi * y₀)) =
          ((n : ℝ) + c + 1) * -(2 * Real.pi * y₀) + -(2 * Real.pi * w.im) +
            -(((c : ℝ) + 1) * -(Real.pi * y₀)) by ring]
    have h_prod : ‖a (n + c + 1)‖ * Real.exp (-(2 * Real.pi * ↑(n + c + 1) * w.im)) ≤
        (B + 1) * Real.exp (-(2 * Real.pi * w.im)) * (Real.sqrt r₀) ^ n := by
      calc ‖a (n + c + 1)‖ * Real.exp (-(2 * Real.pi * ↑(n + c + 1) * w.im))
          ≤ ‖a (n + c + 1)‖ * (r₀ ^ (n + c + 1) * Real.exp (-(2 * Real.pi * w.im)) *
              ((Real.sqrt r₀) ^ (c + 1))⁻¹) :=
            mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)
        _ = (‖a (n + c + 1)‖ * r₀ ^ (n + c + 1)) *
              (Real.exp (-(2 * Real.pi * w.im)) * ((Real.sqrt r₀) ^ (c + 1))⁻¹) := by ring
        _ ≤ ((B + 1) * (Real.sqrt r₀) ^ (n + c + 1)) *
              (Real.exp (-(2 * Real.pi * w.im)) * ((Real.sqrt r₀) ^ (c + 1))⁻¹) :=
            mul_le_mul_of_nonneg_right hBn (by positivity)
        _ = (B + 1) * Real.exp (-(2 * Real.pi * w.im)) *
              ((Real.sqrt r₀) ^ (n + (c + 1)) * ((Real.sqrt r₀) ^ (c + 1))⁻¹) := by
            rw [Nat.add_assoc]; ring
        _ = (B + 1) * Real.exp (-(2 * Real.pi * w.im)) * (Real.sqrt r₀) ^ n := by
            rw [pow_add, mul_inv_cancel_right₀ (pow_ne_zero _ (Real.sqrt_pos.mpr hr₀_pos).ne')]
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hlog_n.le,
      norm_exp_two_pi_I_mul_uhp (n + c + 1) w, div_mul_eq_mul_div]
    exact (div_le_div₀ (by positivity) h_prod hlog0 hlog_ge).trans_eq (by ring)
  calc ‖logShiftedFourier a c w‖
      ≤ ∑' n : ℕ, ‖(a (n + c + 1) / (Real.log (((n + c + 1 : ℕ) : ℝ) / c) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (n + c + 1 : ℕ) * w)‖ := by
        rw [logShiftedFourier_def]; exact norm_tsum_le_tsum_norm h_sn
    _ ≤ ∑' n : ℕ, ((B + 1) / Real.log (((c + 1 : ℕ) : ℝ) / c) *
          Real.exp (-(2 * Real.pi * w.im))) * (Real.sqrt r₀) ^ n :=
        h_sn.tsum_le_tsum h_term (h_geom.mul_left _)
    _ = C * Real.exp (-(2 * Real.pi * w.im)) := by rw [tsum_mul_left]; dsimp [C]; ring

private lemma abel_sum_Icc {c N : ℕ} (hN : c + 1 ≤ N) (P : ℕ → ℂ) (b : ℕ → ℝ) :
    ∑ m ∈ Finset.Icc (c + 1) N, (P m - P (m - 1)) * (b m : ℂ) =
      P N * (b N : ℂ) - P c * (b (c + 1) : ℂ) +
        ∑ m ∈ Finset.Ico (c + 1) N, P m * ((b m - b (m + 1) : ℝ) : ℂ) := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hN
  clear hN
  induction K with
  | zero =>
    rw [Nat.add_zero, Finset.Icc_self, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty,
      Nat.add_sub_cancel, sub_mul, add_zero]
  | succ K ih =>
    have hle : c + 1 ≤ c + 1 + K := Nat.le_add_right _ _
    rw [show c + 1 + (K + 1) = (c + 1 + K) + 1 by omega,
      Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Ico_succ_top hle,
      Nat.add_sub_cancel]
    push_cast; ring

private lemma inv_log_sub_inv_log_le {c m : ℕ} (hc : 1 ≤ c) (hm : c + 1 ≤ m) :
    0 ≤ 1 / Real.log ((m : ℝ) / c) - 1 / Real.log (((m + 1 : ℕ) : ℝ) / c) ∧
      1 / Real.log ((m : ℝ) / c) - 1 / Real.log (((m + 1 : ℕ) : ℝ) / c) ≤
        1 / ((m : ℝ) * (Real.log ((m : ℝ) / c)) ^ 2) := by
  have hc_pos : (0 : ℝ) < c := by positivity
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm_gt1 : 1 < (m : ℝ) / c := (one_lt_div hc_pos).mpr (by exact_mod_cast (by omega : c < m))
  have hm1_gt1 : 1 < ((m + 1 : ℕ) : ℝ) / c :=
    (one_lt_div hc_pos).mpr (by exact_mod_cast (by omega : c < m + 1))
  have hlog_m : 0 < Real.log ((m : ℝ) / c) := Real.log_pos hm_gt1
  have hlog_m1 : 0 < Real.log (((m + 1 : ℕ) : ℝ) / c) := Real.log_pos hm1_gt1
  have hlog_le : Real.log ((m : ℝ) / c) ≤ Real.log (((m + 1 : ℕ) : ℝ) / c) :=
    Real.log_le_log (zero_lt_one.trans hm_gt1)
      (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : m ≤ m + 1)) hc_pos.le)
  refine ⟨sub_nonneg.mpr (one_div_le_one_div_of_le hlog_m hlog_le), ?_⟩
  have h_diff : Real.log (((m + 1 : ℕ) : ℝ) / c) - Real.log ((m : ℝ) / c) ≤ 1 / (m : ℝ) := by
    have h_ratio : (((m + 1 : ℕ) : ℝ) / c) / ((m : ℝ) / c) = 1 + 1 / (m : ℝ) := by
      push_cast; field_simp
    rw [← Real.log_div (by positivity) (by positivity), h_ratio]
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)
  rw [div_sub_div 1 1 hlog_m.ne' hlog_m1.ne', one_mul, mul_one]
  calc (Real.log (((m + 1 : ℕ) : ℝ) / c) - Real.log ((m : ℝ) / c)) /
        (Real.log ((m : ℝ) / c) * Real.log (((m + 1 : ℕ) : ℝ) / c))
      ≤ (1 / (m : ℝ)) / (Real.log ((m : ℝ) / c) * Real.log ((m : ℝ) / c)) :=
        div_le_div₀ (by positivity) h_diff (by positivity)
          (mul_le_mul_of_nonneg_left hlog_le hlog_m.le)
    _ = 1 / ((m : ℝ) * (Real.log ((m : ℝ) / c)) ^ 2) := by rw [div_div, sq]

private lemma rpow_neg_mul_log_le {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : 1 ≤ x) :
    x ^ (-δ) * Real.log x ≤ 1 / δ := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have _hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : δ * Real.log x ≤ x ^ δ := by
    calc δ * Real.log x ≤ Real.exp (δ * Real.log x) - 1 :=
          by linarith [Real.add_one_le_exp (δ * Real.log x)]
      _ ≤ Real.exp (δ * Real.log x) := by linarith
      _ = x ^ δ := by rw [Real.rpow_def_of_pos hx_pos, mul_comm]
  rw [Real.rpow_neg hx_pos.le]
  calc (x ^ δ)⁻¹ * Real.log x
      ≤ (x ^ δ)⁻¹ * (x ^ δ / δ) :=
        mul_le_mul_of_nonneg_left ((le_div_iff₀ hδ).mpr (by linarith)) (by positivity)
    _ = 1 / δ := by field_simp [(Real.rpow_pos_of_pos hx_pos δ).ne']

private lemma sum_Ico_rpow_sub_one_le {δ : ℝ} (hδ : 0 < δ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ m ∈ Finset.Ico a b, (m : ℝ) ^ (δ - 1) ≤ (2 * 2 ^ δ / δ) * (b : ℝ) ^ δ := by
  have h_step : ∀ m : ℕ, 1 ≤ m →
      (m : ℝ) ^ (δ - 1) ≤ (2 * 2 ^ δ / δ) * (((m + 1 : ℕ) : ℝ) ^ δ - (m : ℝ) ^ δ) := fun m hm ↦ by
    have hm_pos : (0 : ℝ) < m := by positivity
    have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ m + 1)
    have h_cont_deriv : ContinuousOn (fun x : ℝ ↦ δ * x ^ (δ - 1))
        (Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)) :=
      continuousOn_const.mul ((continuousOn_id' _).rpow_const fun x hx ↦
        Or.inl (lt_of_lt_of_le hm_pos hx.1).ne')
    have h_mvt := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (m : ℝ))
      (b := ((m + 1 : ℕ) : ℝ)) (f := fun x ↦ x ^ δ) (f' := fun x ↦ δ * x ^ (δ - 1))
      (fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (by
        rw [Set.uIcc_of_le hm_le] at hx; linarith [hx.1])))
      (h_cont_deriv.intervalIntegrable_of_Icc hm_le)
    have h_on : ∀ x ∈ Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ),
        (m : ℝ) ^ (δ - 1) ≤ (2 * 2 ^ δ) * x ^ (δ - 1) := fun x hx ↦ by
      have hx_pos : 0 < x := lt_of_lt_of_le hm_pos hx.1
      have h2δ_ge1 : (1 : ℝ) ≤ 2 ^ δ := Real.one_le_rpow (by norm_num) hδ.le
      by_cases hδ1 : 1 ≤ δ
      · exact (Real.rpow_le_rpow hm_pos.le hx.1 (by linarith)).trans
          (le_mul_of_one_le_left (Real.rpow_nonneg hx_pos.le _) (by linarith))
      · have hx_le : x ≤ 2 * (m : ℝ) := by
          push_cast at hx; linarith [hx.2, show (1 : ℝ) ≤ m by exact_mod_cast hm]
        calc (m : ℝ) ^ (δ - 1)
            = 2 ^ (1 - δ) * (2 * (m : ℝ)) ^ (δ - 1) := by
              rw [Real.mul_rpow (by norm_num) hm_pos.le, ← mul_assoc,
                ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                show 1 - δ + (δ - 1) = 0 by ring, Real.rpow_zero, one_mul]
          _ ≤ (2 * 2 ^ δ) * x ^ (δ - 1) :=
              mul_le_mul ((Real.rpow_le_rpow_of_exponent_le (by norm_num)
                (by linarith : 1 - δ ≤ 1)).trans (by rw [Real.rpow_one]; linarith))
                (Real.rpow_le_rpow_of_nonpos hx_pos hx_le (by linarith))
                (by positivity) (by positivity)
    have h_cont_rhs : ContinuousOn (fun x : ℝ ↦ (2 * 2 ^ δ) * x ^ (δ - 1))
        (Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)) :=
      continuousOn_const.mul ((continuousOn_id' _).rpow_const fun x hx ↦
        Or.inl (lt_of_lt_of_le hm_pos hx.1).ne')
    have h_int_le := intervalIntegral.integral_mono_on (μ := volume) hm_le
      (intervalIntegrable_const (c := (m : ℝ) ^ (δ - 1)))
      (h_cont_rhs.intervalIntegrable_of_Icc hm_le) h_on
    simp only [intervalIntegral.integral_const, smul_eq_mul, Nat.cast_add, Nat.cast_one,
      add_sub_cancel_left, one_mul] at h_int_le
    have h_int_eq : ∫ x in (m : ℝ)..((m : ℝ) + 1), (2 * 2 ^ δ) * x ^ (δ - 1) =
        (2 * 2 ^ δ / δ) * (((m + 1 : ℕ) : ℝ) ^ δ - (m : ℝ) ^ δ) := by
      have h1 : ∀ x : ℝ, (2 * 2 ^ δ) * x ^ (δ - 1) = (2 * 2 ^ δ / δ) * (δ * x ^ (δ - 1)) :=
        fun x ↦ by field_simp [hδ.ne']
      simp_rw [h1]
      rw [intervalIntegral.integral_const_mul]
      push_cast at h_mvt ⊢; rw [h_mvt]
    linarith
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  have h_tel : ∑ m ∈ Finset.Ico a (a + K), (((m + 1 : ℕ) : ℝ) ^ δ - (m : ℝ) ^ δ) =
      ((a + K : ℕ) : ℝ) ^ δ - (a : ℝ) ^ δ := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [show a + (K + 1) = (a + K) + 1 by omega, Finset.sum_Ico_succ_top (Nat.le_add_right a K),
        ih]; push_cast; ring
  calc ∑ m ∈ Finset.Ico a (a + K), (m : ℝ) ^ (δ - 1)
      ≤ ∑ m ∈ Finset.Ico a (a + K),
          (2 * 2 ^ δ / δ) * (((m + 1 : ℕ) : ℝ) ^ δ - (m : ℝ) ^ δ) :=
        Finset.sum_le_sum fun m hm ↦ h_step m (ha.trans (Finset.mem_Ico.mp hm).1)
    _ = (2 * 2 ^ δ / δ) * (((a + K : ℕ) : ℝ) ^ δ - (a : ℝ) ^ δ) := by
        rw [← Finset.mul_sum, h_tel]
    _ ≤ (2 * 2 ^ δ / δ) * ((a + K : ℕ) : ℝ) ^ δ :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)

private lemma finite_sum_rpow_div_log_upper {κ : ℝ} (hκ : 0 < κ) {c ℓ : ℕ}
    (hc : 1 ≤ c) (hℓ16 : 16 ≤ ℓ) (hs_ge_2c : (2 * c) ^ 2 ≤ Nat.sqrt ℓ) :
    ∑ m ∈ Finset.Ico (Nat.sqrt ℓ + 1) ℓ,
      (m : ℝ) ^ (κ / 2 - 1) * Real.log m / (Real.log ((m : ℝ) / c)) ^ 2 ≤
        16 * (2 * 2 ^ (κ / 2) / (κ / 2)) * (ℓ : ℝ) ^ (κ / 2) / Real.log ℓ := by
  have hc_pos : (0 : ℝ) < c := by positivity
  have hℓ_pos : (0 : ℝ) < ℓ := by positivity
  have hlogℓ : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast (by omega : 1 < ℓ))
  let s : ℕ := Nat.sqrt ℓ
  have hs_sq_le : s ^ 2 ≤ ℓ := by simpa [sq] using Nat.sqrt_le ℓ
  have hs1_le_ℓ : s + 1 ≤ ℓ := by
    have hs_ge4 : 4 ≤ s := Nat.le_sqrt.mpr (by omega)
    nlinarith
  have h_term2 : ∀ m ∈ Finset.Ico (s + 1) ℓ,
      (m : ℝ) ^ (κ / 2 - 1) * Real.log m / (Real.log ((m : ℝ) / c)) ^ 2 ≤
        (16 / Real.log ℓ) * (m : ℝ) ^ (κ / 2 - 1) := fun m hm ↦ by
    have hm1 := (Finset.mem_Ico.mp hm).1
    have hm2 := (Finset.mem_Ico.mp hm).2
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hm_sq : ℓ < m ^ 2 := lt_of_lt_of_le (by simpa [sq] using Nat.lt_succ_sqrt ℓ)
      (Nat.pow_le_pow_left hm1 2)
    have h_quarter : (ℓ : ℝ) ≤ ((m : ℝ) / c) ^ 4 := by
      have hm_ge_c2 : (c : ℝ) ^ 2 ≤ (m : ℝ) := by
        have hc2_s : c ^ 2 ≤ s := by nlinarith
        exact_mod_cast (hc2_s.trans (by omega : s ≤ m))
      have h_mc2 : (m : ℝ) ≤ ((m : ℝ) / c) ^ 2 := by
        rw [div_pow, le_div_iff₀ (by positivity)]; nlinarith [hm_ge_c2, hc_pos]
      have h_m2_le : (m : ℝ) ^ 2 ≤ (((m : ℝ) / c) ^ 2) ^ 2 := pow_le_pow_left₀ hm_pos.le h_mc2 2
      calc (ℓ : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast hm_sq.le
        _ ≤ ((m : ℝ) / c) ^ 4 := by simpa [← pow_mul] using h_m2_le
    have hlog_q : (1 / 4 : ℝ) * Real.log ℓ ≤ Real.log ((m : ℝ) / c) := by
      have h4 := Real.log_le_log hℓ_pos h_quarter
      rw [Real.log_pow] at h4; push_cast at h4; linarith
    have hlog_le : Real.log m ≤ Real.log ℓ :=
      Real.log_le_log hm_pos (by exact_mod_cast hm2.le)
    calc (m : ℝ) ^ (κ / 2 - 1) * Real.log m / (Real.log ((m : ℝ) / c)) ^ 2
        ≤ (m : ℝ) ^ (κ / 2 - 1) * Real.log ℓ / ((1 / 4 : ℝ) * Real.log ℓ) ^ 2 :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hlog_le (by positivity))
            (by positivity) (pow_le_pow_left₀ (by positivity) hlog_q 2)
      _ = (16 / Real.log ℓ) * (m : ℝ) ^ (κ / 2 - 1) := by field_simp [hlogℓ.ne']; ring
  have h_ico := sum_Ico_rpow_sub_one_le (δ := κ / 2) (by positivity)
    (by omega : 1 ≤ s + 1) hs1_le_ℓ
  calc ∑ m ∈ Finset.Ico (s + 1) ℓ,
        (m : ℝ) ^ (κ / 2 - 1) * Real.log m / (Real.log ((m : ℝ) / c)) ^ 2
      ≤ (16 / Real.log ℓ) * ∑ m ∈ Finset.Ico (s + 1) ℓ, (m : ℝ) ^ (κ / 2 - 1) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum h_term2
    _ ≤ (16 / Real.log ℓ) * ((2 * 2 ^ (κ / 2) / (κ / 2)) * (ℓ : ℝ) ^ (κ / 2)) :=
        mul_le_mul_of_nonneg_left h_ico (by positivity)
    _ = 16 * (2 * 2 ^ (κ / 2) / (κ / 2)) * (ℓ : ℝ) ^ (κ / 2) / Real.log ℓ := by ring

private lemma finite_sum_rpow_div_log_bound {κ : ℝ} (hκ : 0 < κ) {c : ℕ} (hc : 1 ≤ c) :
    ∃ A₁ > 0, ∀ ℓ : ℕ, max 16 ((2 * c) ^ 4 + c + 2) ≤ ℓ →
      ∑ m ∈ Finset.Ico (max 2 (c + 1)) ℓ,
        (m : ℝ) ^ (κ / 2 - 1) * Real.log m / (Real.log ((m : ℝ) / c)) ^ 2 ≤
          A₁ * (ℓ : ℝ) ^ (κ / 2) / Real.log ℓ := by
  have hc_pos : (0 : ℝ) < c := by positivity
  have hlog0 : 0 < Real.log (((c + 1 : ℕ) : ℝ) / c) := Real.log_pos (by
    rw [one_lt_div hc_pos]; exact_mod_cast (by omega : c < c + 1))
  let K₀ : ℝ := 2 * 2 ^ (κ / 2) / (κ / 2)
  let A₁ : ℝ := K₀ * 2 ^ (κ / 2) * (64 / (κ ^ 2 * (Real.log (((c + 1 : ℕ) : ℝ) / c)) ^ 2)) +
      16 * K₀ + 1
  refine ⟨A₁, by positivity, fun ℓ hℓ ↦ ?_⟩
  have hℓ16 : 16 ≤ ℓ := (le_max_left _ _).trans hℓ
  have hℓ_c4 : (2 * c) ^ 4 + c + 2 ≤ ℓ := (le_max_right _ _).trans hℓ
  have hℓ_pos : (0 : ℝ) < ℓ := by positivity
  have hlogℓ : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast (by omega : 1 < ℓ))
  let s : ℕ := Nat.sqrt ℓ
  have hs_sq_le : s ^ 2 ≤ ℓ := by simpa [sq] using Nat.sqrt_le ℓ
  have hs_ge4 : 4 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hs_ge_2c : (2 * c) ^ 2 ≤ s := Nat.le_sqrt.mpr (by nlinarith)
  let m₀ : ℕ := max (max 2 (c + 1)) (s + 1)
  have hm₀_eq : m₀ = s + 1 := by
    have h2c_sq : c ≤ (2 * c) ^ 2 := by nlinarith
    exact max_eq_right (max_le (by omega) (by omega))
  have hm₀_ge_base : max 2 (c + 1) ≤ m₀ := le_max_left _ _
  have hm₀_le_ℓ : m₀ ≤ ℓ := by rw [hm₀_eq]; nlinarith
  rw [← Finset.Ico_union_Ico_eq_Ico hm₀_ge_base hm₀_le_ℓ,
    Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _)]
  have h_m₀_rpow : (m₀ : ℝ) ^ (κ / 2) ≤
      2 ^ (κ / 2) * ((ℓ : ℝ) ^ (κ / 2) * (ℓ : ℝ) ^ (-(κ / 4))) := by
    have hm₀_le_2s : (m₀ : ℝ) ≤ 2 * ((ℓ : ℝ) ^ (1 / 2 : ℝ)) := by
      have hs_le : (s : ℝ) ≤ (ℓ : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by exact_mod_cast hs_sq_le)
      have hm₀_s : (m₀ : ℝ) ≤ 2 * (s : ℝ) := by
        rw [hm₀_eq]; push_cast; linarith [show (4 : ℝ) ≤ s by exact_mod_cast hs_ge4]
      linarith
    calc (m₀ : ℝ) ^ (κ / 2) ≤ (2 * ((ℓ : ℝ) ^ (1 / 2 : ℝ))) ^ (κ / 2) :=
          Real.rpow_le_rpow (by positivity) hm₀_le_2s (by positivity)
      _ = 2 ^ (κ / 2) * ((ℓ : ℝ) ^ (1 / 2 : ℝ)) ^ (κ / 2) :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ = 2 ^ (κ / 2) * ((ℓ : ℝ) ^ (κ / 2) * (ℓ : ℝ) ^ (-(κ / 4))) := by
          congr 1; rw [← Real.rpow_mul hℓ_pos.le, ← Real.rpow_add hℓ_pos]; congr 1; ring
  have h_sum1 : ∑ m ∈ Finset.Ico (max 2 (c + 1)) m₀,
      (m : ℝ) ^ (κ / 2 - 1) * Real.log m / (Real.log ((m : ℝ) / c)) ^ 2 ≤
        (K₀ * 2 ^ (κ / 2) * (64 / (κ ^ 2 * (Real.log (((c + 1 : ℕ) : ℝ) / c)) ^ 2))) *
          (ℓ : ℝ) ^ (κ / 2) / Real.log ℓ := by
    have h_term1 : ∀ m ∈ Finset.Ico (max 2 (c + 1)) m₀,
        (m : ℝ) ^ (κ / 2 - 1) * Real.log m / (Real.log ((m : ℝ) / c)) ^ 2 ≤
          (Real.log ℓ / (Real.log (((c + 1 : ℕ) : ℝ) / c)) ^ 2) * (m : ℝ) ^ (κ / 2 - 1) :=
      fun m hm ↦ by
        have hm1 := (Finset.mem_Ico.mp hm).1
        have hm2 := (Finset.mem_Ico.mp hm).2
        have hlog_ge : Real.log (((c + 1 : ℕ) : ℝ) / c) ≤ Real.log ((m : ℝ) / c) :=
          Real.log_le_log (by rw [div_pos_iff_of_pos_right hc_pos]; positivity)
            (div_le_div_of_nonneg_right
              (by exact_mod_cast (le_trans (le_max_right 2 (c + 1)) hm1)) hc_pos.le)
        have hlog_le : Real.log m ≤ Real.log ℓ :=
          Real.log_le_log (by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 2)
            ((le_max_left 2 (c + 1)).trans hm1))) (by exact_mod_cast (hm2.le.trans hm₀_le_ℓ))
        exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hlog_le (by positivity))
          (by positivity) (pow_le_pow_left₀ hlog0.le hlog_ge 2)).trans_eq (by ring)
    have h_decay : (ℓ : ℝ) ^ (-(κ / 4)) * (Real.log ℓ) ^ 2 ≤ 64 / κ ^ 2 := by
      have h_half := rpow_neg_mul_log_le (δ := κ / 8) (by positivity)
        (by exact_mod_cast (by omega : 1 ≤ ℓ) : (1 : ℝ) ≤ ℓ)
      have h_sq := pow_le_pow_left₀ (by positivity) h_half 2
      rw [mul_pow, ← Real.rpow_natCast ((ℓ : ℝ) ^ _), ← Real.rpow_mul hℓ_pos.le,
        show -(κ / 8) * (2 : ℕ) = -(κ / 4) by push_cast; ring] at h_sq
      exact h_sq.trans_eq (by ring)
    have h_ico := sum_Ico_rpow_sub_one_le (δ := κ / 2) (by positivity)
      (by omega : 1 ≤ max 2 (c + 1)) hm₀_ge_base
    calc ∑ m ∈ Finset.Ico (max 2 (c + 1)) m₀,
          (m : ℝ) ^ (κ / 2 - 1) * Real.log m / (Real.log ((m : ℝ) / c)) ^ 2
        ≤ (Real.log ℓ / (Real.log (((c + 1 : ℕ) : ℝ) / c)) ^ 2) *
            ∑ m ∈ Finset.Ico (max 2 (c + 1)) m₀, (m : ℝ) ^ (κ / 2 - 1) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum h_term1
      _ ≤ (Real.log ℓ / (Real.log (((c + 1 : ℕ) : ℝ) / c)) ^ 2) *
            (K₀ * (2 ^ (κ / 2) * ((ℓ : ℝ) ^ (κ / 2) * (ℓ : ℝ) ^ (-(κ / 4))))) :=
          mul_le_mul_of_nonneg_left
            (h_ico.trans (mul_le_mul_of_nonneg_left h_m₀_rpow (by positivity))) (by positivity)
      _ = (K₀ * 2 ^ (κ / 2) / (Real.log (((c + 1 : ℕ) : ℝ) / c)) ^ 2) *
            ((ℓ : ℝ) ^ (κ / 2) / Real.log ℓ) *
            ((ℓ : ℝ) ^ (-(κ / 4)) * (Real.log ℓ) ^ 2) := by
          field_simp [hlogℓ.ne', hlog0.ne']
      _ ≤ (K₀ * 2 ^ (κ / 2) / (Real.log (((c + 1 : ℕ) : ℝ) / c)) ^ 2) *
            ((ℓ : ℝ) ^ (κ / 2) / Real.log ℓ) * (64 / κ ^ 2) :=
          mul_le_mul_of_nonneg_left h_decay (by positivity)
      _ = _ := by ring
  have h_sum2 : ∑ m ∈ Finset.Ico m₀ ℓ,
      (m : ℝ) ^ (κ / 2 - 1) * Real.log m / (Real.log ((m : ℝ) / c)) ^ 2 ≤
        16 * K₀ * (ℓ : ℝ) ^ (κ / 2) / Real.log ℓ := by
    rw [hm₀_eq]
    exact finite_sum_rpow_div_log_upper hκ hc hℓ16 hs_ge_2c
  have h_pos_extra : 0 ≤ (ℓ : ℝ) ^ (κ / 2) / Real.log ℓ := by positivity
  calc (∑ m ∈ Finset.Ico (max 2 (c + 1)) m₀,
          (m : ℝ) ^ (κ / 2 - 1) * Real.log m / (Real.log ((m : ℝ) / c)) ^ 2) +
        ∑ m ∈ Finset.Ico m₀ ℓ,
          (m : ℝ) ^ (κ / 2 - 1) * Real.log m / (Real.log ((m : ℝ) / c)) ^ 2
      ≤ (K₀ * 2 ^ (κ / 2) * (64 / (κ ^ 2 * (Real.log (((c + 1 : ℕ) : ℝ) / c)) ^ 2))) *
          (ℓ : ℝ) ^ (κ / 2) / Real.log ℓ +
        16 * K₀ * (ℓ : ℝ) ^ (κ / 2) / Real.log ℓ := add_le_add h_sum1 h_sum2
    _ ≤ A₁ * (ℓ : ℝ) ^ (κ / 2) / Real.log ℓ := by
        dsimp [A₁]; rw [add_mul, add_mul, one_mul, add_div, add_div]; linarith

private lemma tail_sum_exp_rpow_bound {κ : ℝ} :
    ∃ A₂ > 0, ∀ (α : ℝ) (ℓ : ℕ), 0 < α → α ≤ 1 → 2 ≤ ℓ → 1 ≤ α * (ℓ : ℝ) →
      Summable (fun k : ℕ ↦
        Real.exp (-α * ((k + ℓ : ℕ) : ℝ)) * ((k + ℓ : ℕ) : ℝ) ^ (κ / 2 - 1)) ∧
      (∑' k : ℕ, Real.exp (-α * ((k + ℓ : ℕ) : ℝ)) * ((k + ℓ : ℕ) : ℝ) ^ (κ / 2 - 1)) ≤
        A₂ / α ^ (κ / 2) := by
  let N : ℕ := ⌈κ / 2⌉₊ + 1
  have hκ_le_N : κ / 2 - 1 ≤ ((N - 1 : ℕ) : ℝ) := by
    have : 1 ≤ N := Nat.le_add_left 1 _
    rw [Nat.cast_sub this]; dsimp [N]; push_cast; linarith [Nat.le_ceil (κ / 2)]
  let A₂ : ℝ := 4 * 2 ^ (N - 1) * (N - 1).factorial
  refine ⟨A₂, by positivity, fun α ℓ hα hα1 hℓ hαℓ ↦ ?_⟩
  have hα_pow : 0 < α ^ (κ / 2) := Real.rpow_pos_of_pos hα _
  have h_one_sub : α / 4 ≤ 1 - Real.exp (-(α / 2)) := by
    have h1 : Real.exp (-(α / 2)) ≤ 1 / (1 + α / 2) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by positivity)
        (by linarith [Real.add_one_le_exp (α / 2)])
    have h2 : α / 4 ≤ 1 - 1 / (1 + α / 2) := by
      rw [one_sub_div (by positivity), add_sub_cancel_left]
      exact (div_le_div_iff₀ (by norm_num) (by positivity)).mpr (by nlinarith)
    linarith
  have h_geom : Summable (fun k : ℕ ↦ (Real.exp (-(α / 2))) ^ k) :=
    summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (by linarith))
  have h_le : ∀ k : ℕ,
      Real.exp (-α * ((k + ℓ : ℕ) : ℝ)) * ((k + ℓ : ℕ) : ℝ) ^ (κ / 2 - 1) ≤
        (2 ^ (N - 1) * ((N - 1).factorial : ℝ) * α ^ (1 - κ / 2)) *
          (Real.exp (-(α / 2))) ^ k := fun k ↦ by
    let m : ℕ := k + ℓ
    have hm_pos : (0 : ℝ) < m := by dsimp [m]; positivity
    have hαm_ge1 : 1 ≤ α * (m : ℝ) :=
      hαℓ.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (by dsimp [m]; omega : ℓ ≤ m)) hα.le)
    have h_rpow : (α * (m : ℝ)) ^ (κ / 2 - 1) ≤
        2 ^ (N - 1) * ((N - 1).factorial : ℝ) * Real.exp (α * (m : ℝ) / 2) := by
      have h_fac : (α * (m : ℝ) / 2) ^ (N - 1) ≤
          ((N - 1).factorial : ℝ) * Real.exp (α * (m : ℝ) / 2) := by
        have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < (N - 1).factorial)).mp
          (Real.pow_div_factorial_le_exp (α * (m : ℝ) / 2) (by positivity) (N - 1))
        linarith
      calc (α * (m : ℝ)) ^ (κ / 2 - 1)
          ≤ (α * (m : ℝ)) ^ ((N - 1 : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hαm_ge1 hκ_le_N
        _ = 2 ^ (N - 1) * (α * (m : ℝ) / 2) ^ (N - 1) := by
            rw [Real.rpow_natCast, ← mul_pow]; congr 1; ring
        _ ≤ 2 ^ (N - 1) * (((N - 1).factorial : ℝ) * Real.exp (α * (m : ℝ) / 2)) := by gcongr
        _ = _ := by ring
    have hm_eq : (m : ℝ) ^ (κ / 2 - 1) = α ^ (1 - κ / 2) * (α * (m : ℝ)) ^ (κ / 2 - 1) := by
      rw [Real.mul_rpow hα.le hm_pos.le, ← mul_assoc, ← Real.rpow_add hα,
        show 1 - κ / 2 + (κ / 2 - 1) = 0 by ring, Real.rpow_zero, one_mul]
    have hexp_eq : Real.exp (-α * (m : ℝ)) * Real.exp (α * (m : ℝ) / 2) =
        Real.exp (-(α * (ℓ : ℝ) / 2)) * (Real.exp (-(α / 2))) ^ k := by
      rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; dsimp [m]; push_cast; ring
    have hexp_ℓ : Real.exp (-(α * (ℓ : ℝ) / 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    calc Real.exp (-α * (m : ℝ)) * (m : ℝ) ^ (κ / 2 - 1)
        = α ^ (1 - κ / 2) * (Real.exp (-α * (m : ℝ)) * (α * (m : ℝ)) ^ (κ / 2 - 1)) := by
          rw [hm_eq]; ring
      _ ≤ α ^ (1 - κ / 2) * (Real.exp (-α * (m : ℝ)) *
            (2 ^ (N - 1) * ((N - 1).factorial : ℝ) * Real.exp (α * (m : ℝ) / 2))) := by gcongr
      _ = (2 ^ (N - 1) * ((N - 1).factorial : ℝ) * α ^ (1 - κ / 2)) *
            Real.exp (-(α * (ℓ : ℝ) / 2)) * (Real.exp (-(α / 2))) ^ k := by
          rw [show Real.exp (-α * (m : ℝ)) * (2 ^ (N - 1) * ((N - 1).factorial : ℝ) *
              Real.exp (α * (m : ℝ) / 2)) = 2 ^ (N - 1) * ((N - 1).factorial : ℝ) *
              (Real.exp (-α * (m : ℝ)) * Real.exp (α * (m : ℝ) / 2)) by ring, hexp_eq]; ring
      _ ≤ (2 ^ (N - 1) * ((N - 1).factorial : ℝ) * α ^ (1 - κ / 2)) * 1 *
            (Real.exp (-(α / 2))) ^ k := by gcongr
      _ = _ := by ring
  have h_sum : Summable (fun k : ℕ ↦
      Real.exp (-α * ((k + ℓ : ℕ) : ℝ)) * ((k + ℓ : ℕ) : ℝ) ^ (κ / 2 - 1)) :=
    (h_geom.mul_left _).of_nonneg_of_le (fun _ ↦ by positivity) h_le
  refine ⟨h_sum, ?_⟩
  have h_inv : (1 - Real.exp (-(α / 2)))⁻¹ ≤ 4 / α := by
    rw [← one_div]
    exact (one_div_le_one_div_of_le (by positivity) h_one_sub).trans_eq (by field_simp)
  have h_alg : (2 ^ (N - 1) * ((N - 1).factorial : ℝ) * α ^ (1 - κ / 2)) * (4 / α) =
      A₂ / α ^ (κ / 2) := by
    rw [Real.rpow_sub hα, Real.rpow_one]
    dsimp [A₂]
    field_simp [hα.ne', hα_pow.ne']
  calc (∑' k : ℕ, Real.exp (-α * ((k + ℓ : ℕ) : ℝ)) * ((k + ℓ : ℕ) : ℝ) ^ (κ / 2 - 1))
      ≤ ∑' k : ℕ, (2 ^ (N - 1) * ((N - 1).factorial : ℝ) * α ^ (1 - κ / 2)) *
          (Real.exp (-(α / 2))) ^ k := h_sum.tsum_le_tsum h_le (h_geom.mul_left _)
    _ = (2 ^ (N - 1) * ((N - 1).factorial : ℝ) * α ^ (1 - κ / 2)) *
          (1 - Real.exp (-(α / 2)))⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_nonneg _)
          (Real.exp_lt_one_iff.mpr (by linarith))]
    _ ≤ (2 ^ (N - 1) * ((N - 1).factorial : ℝ) * α ^ (1 - κ / 2)) * (4 / α) := by gcongr
    _ = A₂ / α ^ (κ / 2) := h_alg

private lemma logShiftedFourier_partial_abel (a : ℕ → ℂ) (f_val : ℂ) {c ℓ N : ℕ}
    (hℓ_gt_c : c + 1 ≤ ℓ) (hN : ℓ + 1 ≤ N) (w : ℍ) :
    let P : ℕ → ℂ := fun m ↦ wiltonPartialSum a m w
    let Q : ℕ → ℂ := fun m ↦ P m - f_val
    let b : ℕ → ℝ := fun m ↦ 1 / Real.log ((m : ℝ) / c)
    (∑ n ∈ Finset.range (N - c),
        (a (n + c + 1) / (Real.log (((n + c + 1 : ℕ) : ℝ) / c) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (n + c + 1 : ℕ) * w)) =
      Q N * (b N : ℂ) + f_val * (b ℓ : ℂ) - P c * (b (c + 1) : ℂ) +
        ∑ m ∈ Finset.Ico (c + 1) ℓ, P m * ((b m - b (m + 1) : ℝ) : ℂ) +
        ∑ m ∈ Finset.Ico ℓ N, Q m * ((b m - b (m + 1) : ℝ) : ℂ) := by
  intro P Q b
  have h_reindex : (∑ n ∈ Finset.range (N - c),
        (a (n + c + 1) / (Real.log (((n + c + 1 : ℕ) : ℝ) / c) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (n + c + 1 : ℕ) * w)) =
      ∑ m ∈ Finset.Icc (c + 1) N, (P m - P (m - 1)) * (b m : ℂ) := by
    have hinj : Function.Injective (fun n : ℕ ↦ n + c + 1) := fun x y h ↦ by dsimp at h; omega
    have hbij : Finset.Icc (c + 1) N = (Finset.range (N - c)).map ⟨fun n ↦ n + c + 1, hinj⟩ := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range]
      exact ⟨fun ⟨_h1, _h2⟩ ↦ ⟨m - (c + 1), by omega, by dsimp; omega⟩,
        fun ⟨n, hn, hm⟩ ↦ by dsimp at hm; omega⟩
    rw [hbij, Finset.sum_map]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [Function.Embedding.coeFn_mk]
    have hsucc := wiltonPartialSum_succ a (n + c) w
    have hsub : P (n + c + 1) - P (n + c) =
        a (n + c + 1) * Complex.exp (2 * Real.pi * Complex.I * (n + c + 1 : ℕ) * w) := by
      dsimp [P]; rw [show n + c + 1 = (n + c) + 1 by omega, hsucc]; ring
    rw [show n + c + 1 - 1 = n + c by omega, hsub]; dsimp [b]
    push_cast; ring
  rw [h_reindex, abel_sum_Icc (by omega : c + 1 ≤ N) P b,
    ← Finset.Ico_union_Ico_eq_Ico hℓ_gt_c (by omega : ℓ ≤ N),
    Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _)]
  have h_tel_aux : ∀ k : ℕ, ∑ m ∈ Finset.Ico ℓ (ℓ + k), ((b m : ℂ) - (b (m + 1) : ℂ)) =
      (b ℓ : ℂ) - (b (ℓ + k) : ℂ) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show ℓ + (k + 1) = (ℓ + k) + 1 by omega,
        Finset.sum_Ico_succ_top (Nat.le_add_right ℓ k), ih]; ring
  have h_Q_sum : ∑ m ∈ Finset.Ico ℓ N, P m * ((b m - b (m + 1) : ℝ) : ℂ) =
      ∑ m ∈ Finset.Ico ℓ N, Q m * ((b m - b (m + 1) : ℝ) : ℂ) +
        f_val * ((b ℓ : ℂ) - (b N : ℂ)) := by
    have h_split_Q : ∀ m : ℕ, P m * ((b m - b (m + 1) : ℝ) : ℂ) =
        Q m * ((b m - b (m + 1) : ℝ) : ℂ) + f_val * ((b m : ℂ) - (b (m + 1) : ℂ)) := fun m ↦ by
      dsimp [Q]; push_cast; ring
    simp_rw [h_split_Q, Finset.sum_add_distrib, ← Finset.mul_sum]
    obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le (by omega : ℓ ≤ N)
    rw [h_tel_aux K]
  rw [h_Q_sum]; dsimp [Q]; ring

private lemma logShiftedFourier_tail_remainder_tendsto {a : ℕ → ℂ} {c : ℕ} {f : ℍ → ℂ}
    (hc : 1 ≤ c)
    (hf_sum : ∀ w : ℍ,
      HasSum (fun n : ℕ ↦ a (n + 1) * Complex.exp (2 * Real.pi * Complex.I * (n + 1) * w)) (f w))
    (w : ℍ) :
    Tendsto (fun N : ℕ ↦ ‖(wiltonPartialSum a (N + c) w - f w) *
      ((1 / Real.log (((N + c : ℕ) : ℝ) / c) : ℝ) : ℂ)‖) atTop (𝓝 0) := by
  have hc_pos : (0 : ℝ) < c := by positivity
  have hlog0 : 0 < Real.log (((c + 1 : ℕ) : ℝ) / c) := Real.log_pos (by
    rw [one_lt_div hc_pos]; exact_mod_cast (by omega : c < c + 1))
  have h_PN : Tendsto (fun N : ℕ ↦ wiltonPartialSum a (N + 1) w) atTop (𝓝 (f w)) := by
    have h_eq : ∀ N : ℕ, wiltonPartialSum a (N + 1) w = ∑ n ∈ Finset.range (N + 1),
        a (n + 1) * Complex.exp (2 * Real.pi * Complex.I * (n + 1) * w) := fun N ↦ by
      rw [wiltonPartialSum_def]
      have hbij : Finset.Icc 1 (N + 1) =
          (Finset.range (N + 1)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range]
        exact ⟨fun ⟨_h1, _h2⟩ ↦ ⟨m - 1, by omega, by dsimp; omega⟩,
          fun ⟨n, hn, hm⟩ ↦ by dsimp at hm; omega⟩
      rw [hbij, Finset.sum_map]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp
    simp_rw [h_eq]
    exact (hf_sum w).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have h_QN : Tendsto (fun N : ℕ ↦ ‖wiltonPartialSum a (N + c) w - f w‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ wiltonPartialSum a (N + c) w - f w) atTop (𝓝 (f w - f w)) := by
      have h_shift : ∀ N : ℕ, wiltonPartialSum a (N + c) w =
          wiltonPartialSum a ((N + (c - 1)) + 1) w := fun N ↦ by congr 1; omega
      simp_rw [h_shift]
      exact (h_PN.comp (tendsto_add_atTop_nat (c - 1))).sub tendsto_const_nhds
    rw [sub_self] at h1
    simpa only [norm_zero] using h1.norm
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
    (by simpa only [zero_mul] using h_QN.mul_const (1 / Real.log (((c + 1 : ℕ) : ℝ) / c)))
  by_cases hNc : N = 0
  · subst hNc
    have hzero : ‖(wiltonPartialSum a (0 + c) w - f w) *
        ((1 / Real.log (((0 + c : ℕ) : ℝ) / c) : ℝ) : ℂ)‖ = 0 := by
      rw [Nat.zero_add, div_self hc_pos.ne', Real.log_one, div_zero, Complex.ofReal_zero,
        mul_zero, norm_zero]
    rw [hzero]
    exact mul_nonneg (norm_nonneg _) (one_div_nonneg.mpr hlog0.le)
  · have hge : c + 1 ≤ N + c := by omega
    have hb_pos : 0 < 1 / Real.log (((N + c : ℕ) : ℝ) / c) := one_div_pos.mpr
      (Real.log_pos ((one_lt_div hc_pos).mpr (by exact_mod_cast (by omega : c < N + c))))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb_pos.le]
    refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hlog0 ?_) (norm_nonneg _)
    exact Real.log_le_log (by rw [div_pos_iff_of_pos_right hc_pos]; positivity)
      (div_le_div_of_nonneg_right (by exact_mod_cast hge) hc_pos.le)

private lemma logShiftedFourier_tail_Q_bound {Q : ℕ → ℂ} {c ℓ N : ℕ} {κ y C_W A₂ : ℝ}
    (hc : 1 ≤ c) (hκ : 0 < κ) (hy_pos : 0 < y) (hC_W : 0 < C_W) (hA₂ : 0 < A₂)
    (hℓ_gt_c : c + 1 ≤ ℓ) (hc2_ℓ : c ^ 2 ≤ ℓ) (hℓ_ge2 : 2 ≤ ℓ)
    (hlog_inv_y_pos : 0 < Real.log (1 / y))
    (hlog_ℓ_ge : (1 / 2 : ℝ) * Real.log (1 / y) ≤ Real.log ℓ)
    (hQ_bound : ∀ m : ℕ, ℓ ≤ m →
      ‖Q m‖ ≤ C_W * Real.exp (-(2 * Real.pi * y * (m + 1))) * (m : ℝ) ^ (κ / 2) * Real.log m)
    (h_tail_summable : Summable (fun k : ℕ ↦
      Real.exp (-(2 * Real.pi * y) * ((k + ℓ : ℕ) : ℝ)) * ((k + ℓ : ℕ) : ℝ) ^ (κ / 2 - 1)))
    (h_tail_val : (∑' k : ℕ,
      Real.exp (-(2 * Real.pi * y) * ((k + ℓ : ℕ) : ℝ)) * ((k + ℓ : ℕ) : ℝ) ^ (κ / 2 - 1)) ≤
        A₂ / (2 * Real.pi * y) ^ (κ / 2))
    (hN : ℓ + 1 ≤ N) :
    let b : ℕ → ℝ := fun m ↦ 1 / Real.log ((m : ℝ) / c)
    ‖∑ m ∈ Finset.Ico ℓ N, Q m * ((b m - b (m + 1) : ℝ) : ℂ)‖ ≤
      (8 * C_W * A₂) / (y ^ (κ / 2) * Real.log (1 / y)) := by
  intro b
  let α : ℝ := 2 * Real.pi * y
  have hc_pos : (0 : ℝ) < c := by positivity
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le (by omega : ℓ ≤ N)
  have h_reindex_K : ∑ m ∈ Finset.Ico ℓ (ℓ + K), ‖Q m * ((b m - b (m + 1) : ℝ) : ℂ)‖ =
      ∑ k ∈ Finset.range K, ‖Q (k + ℓ) * ((b (k + ℓ) - b (k + ℓ + 1) : ℝ) : ℂ)‖ := by
    have hinj : Function.Injective (fun k : ℕ ↦ k + ℓ) := fun x z h ↦ by dsimp at h; omega
    have hbij : Finset.Ico ℓ (ℓ + K) = (Finset.range K).map ⟨fun k ↦ k + ℓ, hinj⟩ := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range]
      exact ⟨fun ⟨_h1, _h2⟩ ↦ ⟨m - ℓ, by omega, by dsimp; omega⟩,
        fun ⟨k, hk, hm⟩ ↦ by dsimp at hm; omega⟩
    rw [hbij, Finset.sum_map]; rfl
  have h_each_k : ∀ k : ℕ, ‖Q (k + ℓ) * ((b (k + ℓ) - b (k + ℓ + 1) : ℝ) : ℂ)‖ ≤
      (4 * C_W / Real.log ℓ) *
        (Real.exp (-α * ((k + ℓ : ℕ) : ℝ)) * ((k + ℓ : ℕ) : ℝ) ^ (κ / 2 - 1)) := fun k ↦ by
    let m : ℕ := k + ℓ
    have hm_ge_ℓ : ℓ ≤ m := Nat.le_add_left ℓ k
    have hm_ge_c1 : c + 1 ≤ m := hℓ_gt_c.trans hm_ge_ℓ
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    obtain ⟨h_b_nn, h_b_ub⟩ := inv_log_sub_inv_log_le hc hm_ge_c1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h_b_nn]
    have hQm : ‖Q m‖ ≤ C_W * Real.exp (-α * (m : ℝ)) * (m : ℝ) ^ (κ / 2) * Real.log m := by
      refine (hQ_bound m hm_ge_ℓ).trans ?_
      have hexp_le : Real.exp (-(2 * Real.pi * y * (m + 1))) ≤ Real.exp (-α * (m : ℝ)) :=
        Real.exp_le_exp.mpr (by dsimp [α]; nlinarith [Real.pi_pos, hy_pos])
      have _hlogm_nn : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
      gcongr
    have hlog_mc_half : (1 / 2 : ℝ) * Real.log m ≤ Real.log ((m : ℝ) / c) := by
      have hm_ge_c2 : (c : ℝ) ^ 2 ≤ (m : ℝ) := by exact_mod_cast (hc2_ℓ.trans hm_ge_ℓ)
      have h_sq : (m : ℝ) ≤ ((m : ℝ) / c) ^ 2 := by
        rw [div_pow, le_div_iff₀ (by positivity)]; nlinarith [hm_ge_c2, hc_pos]
      have h1 := Real.log_le_log hm_pos h_sq
      rw [Real.log_pow] at h1; push_cast at h1; linarith
    have hlogm_pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    have hlogℓ_pos : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast (by omega : 1 < ℓ))
    have hlogℓ_le_m : Real.log ℓ ≤ Real.log m :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < ℓ)) (by exact_mod_cast hm_ge_ℓ)
    have h_log_ratio : Real.log m / (Real.log ((m : ℝ) / c)) ^ 2 ≤ 4 / Real.log ℓ := by
      calc Real.log m / (Real.log ((m : ℝ) / c)) ^ 2
          ≤ Real.log m / ((1 / 2 : ℝ) * Real.log m) ^ 2 :=
            div_le_div₀ hlogm_pos.le le_rfl (by positivity)
              (pow_le_pow_left₀ (by positivity) hlog_mc_half 2)
        _ = 4 / Real.log m := by field_simp [hlogm_pos.ne']; ring
        _ ≤ 4 / Real.log ℓ := div_le_div_of_nonneg_left (by norm_num) hlogℓ_pos hlogℓ_le_m
    calc ‖Q m‖ * (b m - b (m + 1))
        ≤ (C_W * Real.exp (-α * (m : ℝ)) * (m : ℝ) ^ (κ / 2) * Real.log m) *
            (1 / ((m : ℝ) * (Real.log ((m : ℝ) / c)) ^ 2)) :=
          mul_le_mul hQm h_b_ub h_b_nn (by positivity)
      _ = C_W * Real.exp (-α * (m : ℝ)) * ((m : ℝ) ^ (κ / 2) / (m : ℝ)) *
            (Real.log m / (Real.log ((m : ℝ) / c)) ^ 2) := by ring
      _ ≤ C_W * Real.exp (-α * (m : ℝ)) * ((m : ℝ) ^ (κ / 2 - 1)) * (4 / Real.log ℓ) := by
          rw [← Real.rpow_sub_one hm_pos.ne']
          exact mul_le_mul_of_nonneg_left h_log_ratio (by positivity)
      _ = _ := by dsimp [m]; ring
  have hα_ge_y : y ^ (κ / 2) ≤ α ^ (κ / 2) :=
    Real.rpow_le_rpow hy_pos.le (by dsimp [α]; nlinarith [Real.two_le_pi]) (by positivity)
  have hlogℓ_pos : 0 < Real.log ℓ := lt_of_lt_of_le (by positivity) hlog_ℓ_ge
  calc ‖∑ m ∈ Finset.Ico ℓ (ℓ + K), Q m * ((b m - b (m + 1) : ℝ) : ℂ)‖
      ≤ ∑ m ∈ Finset.Ico ℓ (ℓ + K), ‖Q m * ((b m - b (m + 1) : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range K, (4 * C_W / Real.log ℓ) *
          (Real.exp (-α * ((k + ℓ : ℕ) : ℝ)) * ((k + ℓ : ℕ) : ℝ) ^ (κ / 2 - 1)) := by
        rw [h_reindex_K]; exact Finset.sum_le_sum fun k _ ↦ h_each_k k
    _ ≤ ∑' k : ℕ, (4 * C_W / Real.log ℓ) *
          (Real.exp (-α * ((k + ℓ : ℕ) : ℝ)) * ((k + ℓ : ℕ) : ℝ) ^ (κ / 2 - 1)) :=
        (h_tail_summable.mul_left _).sum_le_tsum (Finset.range K) fun _ _ ↦ by positivity
    _ ≤ (4 * C_W / Real.log ℓ) * (A₂ / α ^ (κ / 2)) := by
        rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left h_tail_val (by positivity)
    _ ≤ (4 * C_W / ((1 / 2 : ℝ) * Real.log (1 / y))) * (A₂ / y ^ (κ / 2)) :=
        mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity) hlog_ℓ_ge)
          (div_le_div_of_nonneg_left hA₂.le (Real.rpow_pos_of_pos hy_pos _) hα_ge_y)
          (by positivity) (by positivity)
    _ = (8 * C_W * A₂) / (y ^ (κ / 2) * Real.log (1 / y)) := by
        field_simp [hlog_inv_y_pos.ne', (Real.rpow_pos_of_pos hy_pos (κ / 2)).ne']; ring

private lemma logShiftedFourier_fin_P_bound {P : ℕ → ℂ} {c ℓ : ℕ} {κ y C_W A₁ : ℝ}
    (hc : 1 ≤ c) (hκ : 0 < κ) (hy_pos : 0 < y) (hC_W : 0 < C_W) (hA₁ : 0 < A₁)
    (hℓ_upper : (ℓ : ℝ) ≤ 1 / (Real.pi * y))
    (hlog_inv_y_pos : 0 < Real.log (1 / y))
    (hlog_ℓ_ge : (1 / 2 : ℝ) * Real.log (1 / y) ≤ Real.log ℓ)
    (hP_bound : ∀ m : ℕ, 2 ≤ m → m < ℓ →
      ‖P m‖ ≤ C_W * Real.exp (-(2 * Real.pi * y * (m + 1))) * (m : ℝ) ^ (κ / 2) * Real.log m)
    (h_A₁_step : ∑ m ∈ Finset.Ico (max 2 (c + 1)) ℓ,
      (m : ℝ) ^ (κ / 2 - 1) * Real.log m / (Real.log ((m : ℝ) / c)) ^ 2 ≤
        A₁ * (ℓ : ℝ) ^ (κ / 2) / Real.log ℓ) :
    let b : ℕ → ℝ := fun m ↦ 1 / Real.log ((m : ℝ) / c)
    ‖∑ m ∈ Finset.Ico (c + 1) ℓ, P m * ((b m - b (m + 1) : ℝ) : ℂ)‖ ≤
      (2 * C_W * A₁) / (y ^ (κ / 2) * Real.log (1 / y)) := by
  intro b
  have h_sum_le : ∑ m ∈ Finset.Ico (c + 1) ℓ, ‖P m * ((b m - b (m + 1) : ℝ) : ℂ)‖ ≤
      C_W * ∑ m ∈ Finset.Ico (max 2 (c + 1)) ℓ,
        (m : ℝ) ^ (κ / 2 - 1) * Real.log m / (Real.log ((m : ℝ) / c)) ^ 2 := by
    rw [max_eq_right (by omega : 2 ≤ c + 1), Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hm1 := (Finset.mem_Ico.mp hm).1
    have hm2 := (Finset.mem_Ico.mp hm).2
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    obtain ⟨h_b_nn, h_b_ub⟩ := inv_log_sub_inv_log_le hc hm1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h_b_nn]
    have _hlogm_nn : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
    have hPm : ‖P m‖ ≤ C_W * (m : ℝ) ^ (κ / 2) * Real.log m := by
      refine (hP_bound m (by omega) hm2).trans ?_
      have hexp1 : Real.exp (-(2 * Real.pi * y * (m + 1))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      calc C_W * Real.exp (-(2 * Real.pi * y * (m + 1))) * (m : ℝ) ^ (κ / 2) * Real.log m
          ≤ C_W * 1 * (m : ℝ) ^ (κ / 2) * Real.log m := by gcongr
        _ = _ := by ring
    calc ‖P m‖ * (b m - b (m + 1))
        ≤ (C_W * (m : ℝ) ^ (κ / 2) * Real.log m) *
            (1 / ((m : ℝ) * (Real.log ((m : ℝ) / c)) ^ 2)) :=
          mul_le_mul hPm h_b_ub h_b_nn (by positivity)
      _ = C_W * ((m : ℝ) ^ (κ / 2) / (m : ℝ) * Real.log m / (Real.log ((m : ℝ) / c)) ^ 2) := by
          ring
      _ = C_W * ((m : ℝ) ^ (κ / 2 - 1) * Real.log m / (Real.log ((m : ℝ) / c)) ^ 2) := by
          rw [← Real.rpow_sub_one hm_pos.ne']
  have h_ℓ_pow : (ℓ : ℝ) ^ (κ / 2) ≤ 1 / y ^ (κ / 2) := by
    have hℓ_le_inv : (ℓ : ℝ) ≤ 1 / y :=
      hℓ_upper.trans (one_div_le_one_div_of_le hy_pos (by nlinarith [Real.two_le_pi]))
    exact (Real.rpow_le_rpow (by positivity) hℓ_le_inv (by positivity)).trans_eq
      (by rw [one_div, Real.inv_rpow hy_pos.le, one_div])
  calc ‖∑ m ∈ Finset.Ico (c + 1) ℓ, P m * ((b m - b (m + 1) : ℝ) : ℂ)‖
      ≤ ∑ m ∈ Finset.Ico (c + 1) ℓ, ‖P m * ((b m - b (m + 1) : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ C_W * (A₁ * (ℓ : ℝ) ^ (κ / 2) / Real.log ℓ) :=
        h_sum_le.trans (mul_le_mul_of_nonneg_left h_A₁_step hC_W.le)
    _ ≤ C_W * (A₁ * (1 / y ^ (κ / 2)) / ((1 / 2 : ℝ) * Real.log (1 / y))) := by gcongr
    _ = (2 * C_W * A₁) / (y ^ (κ / 2) * Real.log (1 / y)) := by
        field_simp [hlog_inv_y_pos.ne', (Real.rpow_pos_of_pos hy_pos (κ / 2)).ne']

private lemma norm_abel_split_le (z₁ z₂ z₃ z₄ z₅ : ℂ) :
    ‖z₁ + z₂ - z₃ + z₄ + z₅‖ ≤ ‖z₁‖ + (‖z₂‖ + ‖z₃‖ + ‖z₄‖ + ‖z₅‖) := by
  linarith [norm_add_le (z₁ + z₂ - z₃ + z₄) z₅, norm_add_le (z₁ + z₂ - z₃) z₄,
    norm_sub_le (z₁ + z₂) z₃, norm_add_le z₁ z₂]

private lemma wiltonPartialSum_base_term_bound (a : ℕ → ℂ) {c : ℕ} {κ : ℝ} (hc : 1 ≤ c)
    (hκ : 0 < κ) (w : ℍ) (hy_lt : w.im < 1 / 2) :
    ‖wiltonPartialSum a c w * ((1 / Real.log (((c + 1 : ℕ) : ℝ) / c) : ℝ) : ℂ)‖ ≤
      (((∑ m ∈ Finset.Icc 1 c, ‖a m‖) / Real.log (((c + 1 : ℕ) : ℝ) / c)) * (2 / κ)) /
        (w.im ^ (κ / 2) * Real.log (1 / w.im)) := by
  have hc_pos : (0 : ℝ) < c := by positivity
  have hy_pos : 0 < w.im := w.im_pos
  have hlog0 : 0 < Real.log (((c + 1 : ℕ) : ℝ) / c) := Real.log_pos
    ((one_lt_div hc_pos).mpr (by exact_mod_cast (by omega : c < c + 1)))
  have hlog_inv_y_pos : 0 < Real.log (1 / w.im) :=
    Real.log_pos (by rw [one_lt_div hy_pos]; linarith)
  have h_Pc_le : ‖wiltonPartialSum a c w‖ ≤ ∑ m ∈ Finset.Icc 1 c, ‖a m‖ := by
    rw [wiltonPartialSum_def]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    rw [norm_mul, norm_exp_two_pi_I_mul_uhp m w]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by positivity) hy_pos.le)))
  have h_yrpow_log : w.im ^ (κ / 2) * Real.log (1 / w.im) ≤ 2 / κ := by
    have h1 := rpow_neg_mul_log_le (δ := κ / 2) (by positivity)
      (by rw [one_le_div hy_pos]; linarith : (1 : ℝ) ≤ 1 / w.im)
    rwa [one_div w.im, Real.inv_rpow hy_pos.le, Real.rpow_neg hy_pos.le, inv_inv,
      ← one_div w.im, one_div_div] at h1
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (one_div_nonneg.mpr hlog0.le),
    ← div_eq_mul_one_div]
  refine (div_le_div_of_nonneg_right h_Pc_le hlog0.le).trans
    ((le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos hy_pos _) hlog_inv_y_pos)).mpr ?_)
  exact mul_le_mul_of_nonneg_left h_yrpow_log
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hlog0.le)

/-- **Lekkerkerker small-$\mathrm{Im}$ bound**: there exist $\eta \in (0, 1)$ and $C > 0$ such that
for all $w \in \mathbb{H}$ with $\mathrm{Im}\,w < \eta$,
$$\lVert f_1(w) \rVert \le \frac{C}{(\mathrm{Im}\,w)^{\kappa/2} \log(1 / \mathrm{Im}\,w)}.$$ -/
theorem exists_logShiftedFourier_small_im_bound {a : ℕ → ℂ} {c : ℕ} {κ A : ℝ} {f : ℍ → ℂ}
    (hc : 1 ≤ c) (hκ : 0 < κ) (hA : 0 < A)
    (hf_sum : ∀ w : ℍ,
      HasSum (fun n : ℕ ↦ a (n + 1) * Complex.exp (2 * Real.pi * Complex.I * (n + 1) * w)) (f w))
    (hf_bound : ∀ w : ℍ, ‖f w‖ ≤ A / w.im ^ (κ / 2)) :
    ∃ η ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0, ∀ w : ℍ, w.im < η →
      ‖logShiftedFourier a c w‖ ≤ C / (w.im ^ (κ / 2) * Real.log (1 / w.im)) := by
  obtain ⟨C_W, hC_W, hW⟩ := exists_wilton_bound hκ hA hf_sum hf_bound
  obtain ⟨A₁, hA₁, h_fin_sum⟩ := finite_sum_rpow_div_log_bound hκ hc
  obtain ⟨A₂, hA₂, h_tail_sum⟩ := tail_sum_exp_rpow_bound (κ := κ)
  have hc_pos : (0 : ℝ) < c := by positivity
  have hlog0 : 0 < Real.log (((c + 1 : ℕ) : ℝ) / c) := Real.log_pos
    ((one_lt_div hc_pos).mpr (by exact_mod_cast (by omega : c < c + 1)))
  let L₀ : ℕ := max 16 ((2 * c) ^ 4 + c + 2)
  let η : ℝ := min (1 / (4 * Real.pi ^ 2 * c ^ 2)) (1 / (2 * Real.pi * (L₀ : ℝ)))
  have hL₀_ge16 : 16 ≤ L₀ := le_max_left _ _
  have hc2_L₀ : c ^ 2 ≤ L₀ := by
    have hc4 : c ^ 2 ≤ (2 * c) ^ 4 :=
      (Nat.pow_le_pow_left (by omega : c ≤ 2 * c) 2).trans
        (Nat.pow_le_pow_right (by omega : 1 ≤ 2 * c) (by norm_num : 2 ≤ 4))
    exact (hc4.trans (by omega : (2 * c) ^ 4 ≤ (2 * c) ^ 4 + c + 2)).trans (le_max_right _ _)
  have hc1_L₀ : c + 1 ≤ L₀ := le_trans (by omega) (le_max_right 16 ((2 * c) ^ 4 + c + 2))
  have hη_lt1 : η < 1 := by
    refine lt_of_le_of_lt (min_le_left _ _) ((div_lt_one (by positivity)).mpr ?_)
    have hc2 : (1 : ℝ) ≤ (c : ℝ) ^ 2 := by exact_mod_cast (by nlinarith : 1 ≤ c ^ 2)
    nlinarith [Real.two_le_pi]
  let D_pc : ℝ := ((∑ m ∈ Finset.Icc 1 c, ‖a m‖) / Real.log (((c + 1 : ℕ) : ℝ) / c)) * (2 / κ)
  let C : ℝ := 2 * A + 2 * C_W * A₁ + 8 * C_W * A₂ + D_pc + 1
  have _hD_nn : 0 ≤ D_pc := mul_nonneg
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hlog0.le) (by positivity)
  refine ⟨η, ⟨by dsimp [η]; positivity, hη_lt1⟩, C, by dsimp [C]; positivity, fun w hw_lt ↦ ?_⟩
  set y : ℝ := w.im
  have hy_pos : 0 < y := w.im_pos
  have hy_le1 : y < 1 / (4 * Real.pi ^ 2 * c ^ 2) := lt_of_lt_of_le hw_lt (min_le_left _ _)
  have hy_le2 : y < 1 / (2 * Real.pi * (L₀ : ℝ)) := lt_of_lt_of_le hw_lt (min_le_right _ _)
  have h_inv_gt : (L₀ : ℝ) < 1 / (2 * Real.pi * y) :=
    (lt_div_iff₀ (by positivity)).mpr (by linarith [(lt_div_iff₀ (by positivity)).mp hy_le2])
  let ℓ : ℕ := ⌊1 / (2 * Real.pi * y)⌋₊ + 1
  have hℓ_ge_L₀ : L₀ ≤ ℓ := Nat.le_succ_of_le (Nat.le_floor h_inv_gt.le)
  have hℓ_gt_c : c + 1 ≤ ℓ := hc1_L₀.trans hℓ_ge_L₀
  have hℓ_lower : 1 / (2 * Real.pi * y) < (ℓ : ℝ) := by
    dsimp [ℓ]; push_cast; exact Nat.lt_floor_add_one _
  have hℓ_upper : (ℓ : ℝ) ≤ 1 / (Real.pi * y) := by
    have hfl : (⌊1 / (2 * Real.pi * y)⌋₊ : ℝ) ≤ 1 / (2 * Real.pi * y) :=
      Nat.floor_le (by positivity)
    have h16 : (16 : ℝ) ≤ L₀ := by exact_mod_cast hL₀_ge16
    dsimp [ℓ]; push_cast
    calc (⌊1 / (2 * Real.pi * y)⌋₊ : ℝ) + 1 ≤ 2 * (1 / (2 * Real.pi * y)) := by linarith
      _ = 1 / (Real.pi * y) := by ring
  have hy_lt_half : y < 1 / 2 := by
    have hc2 : (1 : ℝ) ≤ (c : ℝ) ^ 2 := by exact_mod_cast (by nlinarith : 1 ≤ c ^ 2)
    have h16 : 16 ≤ 4 * Real.pi ^ 2 * c ^ 2 := by nlinarith [Real.two_le_pi]
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 16) h16]
  have hlog_inv_y_pos : 0 < Real.log (1 / y) :=
    Real.log_pos (by rw [one_lt_div hy_pos]; linarith)
  have hlog_ℓc_ge : (1 / 2 : ℝ) * Real.log (1 / y) ≤ Real.log ((ℓ : ℝ) / c) := by
    have h_sq : 1 / y ≤ ((ℓ : ℝ) / c) ^ 2 := by
      have h_lc : 1 / (2 * Real.pi * y * c) < (ℓ : ℝ) / c := by
        rw [div_lt_div_iff₀ (by positivity) hc_pos]
        nlinarith [(div_lt_iff₀ (by positivity)).mp hℓ_lower]
      have h_prod : 1 / y ≤ (1 / (2 * Real.pi * y * c)) ^ 2 := by
        rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
        have h_id : 1 / y * (2 * Real.pi * y * c) ^ 2 = (4 * Real.pi ^ 2 * c ^ 2) * y := by
          field_simp; ring
        rw [h_id]; linarith [(lt_div_iff₀ (by positivity)).mp hy_le1]
      exact h_prod.trans (pow_le_pow_left₀ (by positivity) h_lc.le 2)
    have h_log := Real.log_le_log (by positivity) h_sq
    rw [Real.log_pow] at h_log; push_cast at h_log; linarith
  have hlog_ℓ_ge : (1 / 2 : ℝ) * Real.log (1 / y) ≤ Real.log ℓ :=
    hlog_ℓc_ge.trans (Real.log_le_log (div_pos (by positivity) hc_pos)
      (div_le_self (by positivity) (by exact_mod_cast hc)))
  let P : ℕ → ℂ := fun m ↦ wiltonPartialSum a m w
  let Q : ℕ → ℂ := fun m ↦ P m - f w
  let b : ℕ → ℝ := fun m ↦ 1 / Real.log ((m : ℝ) / c)
  have hbℓ_pos : 0 < b ℓ := one_div_pos.mpr
    (Real.log_pos ((one_lt_div hc_pos).mpr (by exact_mod_cast (by omega : c < ℓ))))
  have hP_bound : ∀ m : ℕ, 2 ≤ m → m < ℓ →
      ‖P m‖ ≤ C_W * Real.exp (-(2 * Real.pi * y * (m + 1))) * (m : ℝ) ^ (κ / 2) * Real.log m :=
    fun m hm2 hmℓ ↦ by
      have hm_le : (m : ℝ) ≤ 1 / (2 * Real.pi * y) :=
        (Nat.cast_le.mpr (by dsimp [ℓ] at hmℓ; omega)).trans (Nat.floor_le (by positivity))
      have h_not_lt : ¬(1 / (2 * Real.pi * m) < y) := by
        rw [not_lt, le_div_iff₀ (by positivity)]
        linarith [(le_div_iff₀ (by positivity)).mp hm_le]
      have h := hW m hm2 w
      rwa [ite_eq_right_iff.mpr fun hlt ↦ (h_not_lt hlt).elim, sub_zero] at h
  have hQ_bound : ∀ m : ℕ, ℓ ≤ m →
      ‖Q m‖ ≤ C_W * Real.exp (-(2 * Real.pi * y * (m + 1))) * (m : ℝ) ^ (κ / 2) * Real.log m :=
    fun m hmℓ ↦ by
      have h_lt : 1 / (2 * Real.pi * m) < y := by
        have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
        have hm_gt : 1 / (2 * Real.pi * y) < (m : ℝ) := hℓ_lower.trans_le (by exact_mod_cast hmℓ)
        rw [div_lt_iff₀ (by positivity)]
        linarith [(div_lt_iff₀ (by positivity)).mp hm_gt]
      have h := hW m (by omega) w
      rwa [ite_eq_left_iff.mpr fun hlt ↦ (hlt h_lt).elim] at h
  have h_Pc_term : ‖P c * (b (c + 1) : ℂ)‖ ≤ D_pc / (y ^ (κ / 2) * Real.log (1 / y)) :=
    wiltonPartialSum_base_term_bound a hc hκ w hy_lt_half
  have h_fw_bℓ : ‖f w * (b ℓ : ℂ)‖ ≤ (2 * A) / (y ^ (κ / 2) * Real.log (1 / y)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hbℓ_pos.le]
    calc ‖f w‖ * b ℓ
        ≤ (A / y ^ (κ / 2)) * (1 / ((1 / 2 : ℝ) * Real.log (1 / y))) :=
          mul_le_mul (hf_bound w) (one_div_le_one_div_of_le (by positivity) hlog_ℓc_ge)
            hbℓ_pos.le (by positivity)
      _ = (2 * A) / (y ^ (κ / 2) * Real.log (1 / y)) := by field_simp [hlog_inv_y_pos.ne']
  have h_fin_P := logShiftedFourier_fin_P_bound hc hκ hy_pos hC_W hA₁ hℓ_upper hlog_inv_y_pos
    hlog_ℓ_ge hP_bound (h_fin_sum ℓ hℓ_ge_L₀)
  have hα_le1 : 2 * Real.pi * y ≤ 1 := by
    have h1 : 2 * Real.pi * y < 1 / (L₀ : ℝ) :=
      (lt_div_iff₀ (by positivity)).mpr (by linarith [(lt_div_iff₀ (by positivity)).mp hy_le2])
    exact h1.le.trans (div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ L₀)) (by positivity))
  have hαℓ_ge1 : 1 ≤ (2 * Real.pi * y) * (ℓ : ℝ) := by
    linarith [(div_lt_iff₀ (by positivity)).mp hℓ_lower]
  obtain ⟨h_tail_summable, h_tail_val⟩ := h_tail_sum (2 * Real.pi * y) ℓ (by positivity) hα_le1
    (by omega) hαℓ_ge1
  let B_lim : ℝ := (2 * A + 2 * C_W * A₁ + 8 * C_W * A₂ + D_pc) /
      (y ^ (κ / 2) * Real.log (1 / y))
  have h_part_norm_le : ∀ᶠ M : ℕ in atTop,
      ‖∑ n ∈ Finset.range M,
          (a (n + c + 1) / (Real.log (((n + c + 1 : ℕ) : ℝ) / c) : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (n + c + 1 : ℕ) * w)‖ ≤
        ‖Q (M + c) * (b (M + c) : ℂ)‖ + B_lim := by
    filter_upwards [Filter.eventually_ge_atTop (ℓ + 1)] with M hM
    have h_id := logShiftedFourier_partial_abel a (f w) hℓ_gt_c (N := M + c) (by omega) w
    rw [Nat.add_sub_cancel] at h_id
    rw [h_id]
    have h_tail_M := logShiftedFourier_tail_Q_bound hc hκ hy_pos hC_W hA₂ hℓ_gt_c
      (hc2_L₀.trans hℓ_ge_L₀) (by omega) hlog_inv_y_pos hlog_ℓ_ge hQ_bound
      h_tail_summable h_tail_val (N := M + c) (by omega)
    refine (norm_abel_split_le _ _ _ _ _).trans (add_le_add_right ?_ _)
    linarith [h_fw_bℓ, h_Pc_term, h_fin_P, h_tail_M,
      show (2 * A) / (y ^ (κ / 2) * Real.log (1 / y)) +
        D_pc / (y ^ (κ / 2) * Real.log (1 / y)) +
        (2 * C_W * A₁) / (y ^ (κ / 2) * Real.log (1 / y)) +
        (8 * C_W * A₂) / (y ^ (κ / 2) * Real.log (1 / y)) = B_lim by dsimp [B_lim]; ring]
  have h_lim_le : ‖logShiftedFourier a c w‖ ≤ B_lim := by
    have h_lhs_tend := (hasSum_logShiftedFourier hc hf_sum w).tendsto_sum_nat.norm
    have h_rhs_tend : Tendsto (fun M : ℕ ↦ ‖Q (M + c) * (b (M + c) : ℂ)‖ + B_lim) atTop
        (𝓝 (0 + B_lim)) :=
      (logShiftedFourier_tail_remainder_tendsto hc hf_sum w).add tendsto_const_nhds
    rw [zero_add] at h_rhs_tend
    exact le_of_tendsto_of_tendsto h_lhs_tend h_rhs_tend h_part_norm_le
  exact h_lim_le.trans (div_le_div_of_nonneg_right (by dsimp [C]; linarith) (by positivity))

/-- Scaled $\lambda > 0$ corollary of `exists_logShiftedFourier_large_im_bound` at
$w = z / \lambda$. -/
theorem exists_logShiftedFourier_large_im_bound_scaled {a : ℕ → ℂ} {c : ℕ} {lam : ℝ} {f : ℍ → ℂ}
    (hc : 1 ≤ c) (hlam : 0 < lam)
    (hf_sum : ∀ w : ℍ,
      HasSum (fun n : ℕ ↦ a (n + 1) * Complex.exp (2 * Real.pi * Complex.I * (n + 1) * w)) (f w))
    {y₀ : ℝ} (hy₀ : 0 < y₀) :
    ∃ C > 0, ∀ z : ℍ, y₀ ≤ z.im →
      let w : ℍ := ⟨(z : ℂ) / lam, by simpa [Complex.div_ofReal_im] using div_pos z.im_pos hlam⟩
      ‖logShiftedFourier a c w‖ ≤ C * Real.exp (-(2 * Real.pi * z.im / lam)) := by
  obtain ⟨C, hC, hbound⟩ := exists_logShiftedFourier_large_im_bound hc hf_sum (div_pos hy₀ hlam)
  refine ⟨C, hC, fun z hz ↦ ?_⟩
  let w : ℍ := ⟨(z : ℂ) / lam, by simpa [Complex.div_ofReal_im] using div_pos z.im_pos hlam⟩
  have hw_im : w.im = z.im / lam := by simp [w, Complex.div_ofReal_im]
  have hw_ge : y₀ / lam ≤ w.im := by rw [hw_im]; exact div_le_div_of_nonneg_right hz hlam.le
  simpa only [hw_im, mul_div_assoc] using hbound w hw_ge

/-- Scaled $\lambda > 0$ corollary of `exists_logShiftedFourier_small_im_bound` at
$w = z / \lambda$. -/
theorem exists_logShiftedFourier_small_im_bound_scaled {a : ℕ → ℂ} {c : ℕ} {κ A lam : ℝ}
    {f : ℍ → ℂ} (hc : 1 ≤ c) (hκ : 0 < κ) (hA : 0 < A) (hlam : 0 < lam)
    (hf_sum : ∀ w : ℍ,
      HasSum (fun n : ℕ ↦ a (n + 1) * Complex.exp (2 * Real.pi * Complex.I * (n + 1) * w)) (f w))
    (hf_bound : ∀ w : ℍ, ‖f w‖ ≤ A / w.im ^ (κ / 2)) :
    ∃ η ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0, ∀ z : ℍ, z.im < η →
      let w : ℍ := ⟨(z : ℂ) / lam, by simpa [Complex.div_ofReal_im] using div_pos z.im_pos hlam⟩
      ‖logShiftedFourier a c w‖ ≤ C / (z.im ^ (κ / 2) * Real.log (1 / z.im)) := by
  obtain ⟨η₀, ⟨hη₀_pos, hη₀_lt1⟩, C₀, hC₀, hbound⟩ :=
    exists_logShiftedFourier_small_im_bound hc hκ hA hf_sum hf_bound
  let η : ℝ := min (1 / 2) (min (η₀ * lam) (lam ^ 2))
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hη_lt1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let C : ℝ := 2 * C₀ * lam ^ (κ / 2)
  refine ⟨η, ⟨hη_pos, hη_lt1⟩, C, by positivity, fun z hz ↦ ?_⟩
  let w : ℍ := ⟨(z : ℂ) / lam, by simpa [Complex.div_ofReal_im] using div_pos z.im_pos hlam⟩
  have hw_im : w.im = z.im / lam := by simp [w, Complex.div_ofReal_im]
  have _hz_lt_half : z.im < 1 / 2 := lt_of_lt_of_le hz (min_le_left _ _)
  have hz_lt_η₀ : z.im < η₀ * lam := lt_of_lt_of_le hz ((min_le_right _ _).trans (min_le_left _ _))
  have hz_lt_lam2 : z.im < lam ^ 2 :=
    lt_of_lt_of_le hz ((min_le_right _ _).trans (min_le_right _ _))
  have hw_lt : w.im < η₀ := by rw [hw_im, div_lt_iff₀ hlam]; exact hz_lt_η₀
  have hlog_z_pos : 0 < Real.log (1 / z.im) :=
    Real.log_pos (by rw [one_lt_div z.im_pos]; linarith)
  have h_log_half : (1 / 2 : ℝ) * Real.log (1 / z.im) ≤ Real.log (1 / w.im) := by
    have h_sq : 1 / z.im ≤ (1 / w.im) ^ 2 := by
      rw [hw_im, one_div_div, div_pow, div_le_div_iff₀ z.im_pos (by positivity)]
      nlinarith [z.im_pos, hz_lt_lam2]
    have h1 := Real.log_le_log (by positivity) h_sq
    rw [Real.log_pow] at h1; push_cast at h1; linarith
  calc ‖logShiftedFourier a c w‖
      ≤ C₀ / (w.im ^ (κ / 2) * Real.log (1 / w.im)) := hbound w hw_lt
    _ ≤ C₀ / ((z.im / lam) ^ (κ / 2) * ((1 / 2 : ℝ) * Real.log (1 / z.im))) := by
        rw [hw_im] at h_log_half ⊢
        exact div_le_div_of_nonneg_left hC₀.le (by positivity)
          (mul_le_mul_of_nonneg_left h_log_half (by positivity))
    _ = C / (z.im ^ (κ / 2) * Real.log (1 / z.im)) := by
        dsimp [C]; rw [Real.div_rpow z.im_pos.le hlam.le]
        field_simp [hlog_z_pos.ne', (Real.rpow_pos_of_pos z.im_pos (κ / 2)).ne',
          (Real.rpow_pos_of_pos hlam (κ / 2)).ne']

end PaperLib.CriticalLineZeros
