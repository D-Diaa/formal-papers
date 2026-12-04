module

public import PaperLib.Analysis.OrthogonalPolynomials.AveragedChebyshev
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Lebesgue Constant Bound for Chebyshev Truncation

This module proves the classical Lebesgue-constant uniform approximation bound
`|f x - (truncation f d).eval x| ≤ (4 + (4 / π²) * Real.log d) * B` for Chebyshev partial sums
of continuous functions on `[-1, 1]`.

## Main results

* `PaperLib.Chebyshev.dirichletKernel_l1_le`: `L¹` bound on the Dirichlet kernel
  `(1 / π) * ∫ φ in 0..π, |dirichletKernel d φ| ≤ 3 + (4 / π²) * Real.log d` for `d ≥ 1`.
* `PaperLib.Chebyshev.abs_sub_truncation_le`: Rivlin's Lebesgue-constant uniform bound for
  degree-`d` Chebyshev truncation (`d ≥ 1`).

## References

* T. J. Rivlin, *The Chebyshev Polynomials*, Wiley-Interscience, 1974, Theorem 3.3.
-/

public section

namespace PaperLib.Chebyshev

open Real Polynomial Polynomial.Chebyshev Finset MeasureTheory

private theorem csc_sub_inv_le (u : ℝ) (hu0 : 0 < u) (hu1 : u ≤ π / 2) :
    1 / sin u - 1 / u ≤ 1 - 2 / π := by
  let ψ : ℝ → ℝ := fun t => 1 / sin t - 1 / t
  have hmono : ∀ t ∈ Set.Ioo 0 (π / 2), 0 ≤ deriv ψ t := by
    intro t ht
    have hst : 0 < sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, pi_pos])
    have hct : 0 < cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], ht.2⟩
    have hd : HasDerivAt ψ (1 / t ^ 2 - cos t / sin t ^ 2) t := by
      have hd1 : HasDerivAt (fun x => (sin x)⁻¹) (-(cos t / sin t ^ 2)) t :=
        ((Real.hasDerivAt_sin t).inv hst.ne').congr_deriv (by ring)
      have hd2 : HasDerivAt (fun x => x⁻¹) (-(1 / t ^ 2)) t :=
        ((hasDerivAt_id t).inv ht.1.ne').congr_deriv (by dsimp only [id_eq]; ring)
      have h12 : HasDerivAt (fun x => (sin x)⁻¹ - x⁻¹)
          (-(cos t / sin t ^ 2) - -(1 / t ^ 2)) t := hd1.sub hd2
      simpa only [ψ, one_div] using h12.congr_deriv (by ring)
    rw [hd.deriv, sub_nonneg, div_le_div_iff₀ (sq_pos_of_pos hst) (sq_pos_of_pos ht.1), one_mul]
    have hsin_ge : (2 / π) * t ≤ sin t := by
      have := Real.mul_le_sin ht.1.le ht.2.le; linarith
    have hpi3 : (2 / π) ≥ 1 / 3 := by
      have : π ≤ 4 := le_of_lt Real.pi_lt_four
      rw [ge_iff_le, div_le_div_iff₀ (by norm_num) pi_pos]; linarith
    have hg_mono : MonotoneOn (fun r => sin r ^ 2 - r ^ 2 * cos r) (Set.Icc 0 (π / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (π / 2)) ?_ ?_ ?_
      · fun_prop
      · exact ((differentiable_sin.pow 2).sub
          ((differentiable_id.pow 2).mul differentiable_cos)).differentiableOn
      · intro r hr
        rw [interior_Icc] at hr
        have hdr : HasDerivAt (fun r => sin r ^ 2 - r ^ 2 * cos r)
            (2 * sin r * cos r - (2 * r * cos r - r ^ 2 * sin r)) r := by
          have h1 : HasDerivAt (fun r => sin r ^ 2) (2 * sin r * cos r) r :=
            ((Real.hasDerivAt_sin r).pow 2).congr_deriv (by ring)
          have h2 : HasDerivAt (fun r => r ^ 2 * cos r) (2 * r * cos r - r ^ 2 * sin r) r :=
            (((hasDerivAt_id r).pow 2).mul (Real.hasDerivAt_cos r)).congr_deriv (by simp; ring)
          exact h1.sub h2
        rw [hdr.deriv]
        have hsr : (2 / π) * r ≤ sin r := by
          have := Real.mul_le_sin hr.1.le hr.2.le; linarith
        have hcr : 0 ≤ cos r := (Real.cos_pos_of_mem_Ioo ⟨by linarith [hr.1, pi_pos], hr.2⟩).le
        have hcr1 : cos r ≤ 1 := Real.cos_le_one r
        have hsub_r : r - sin r ≤ r ^ 3 / 6 := by
          have hmono1 : MonotoneOn (fun x => cos x - 1 + x ^ 2 / 2) (Set.Icc 0 r) := by
            refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r) (by fun_prop)
              ((differentiable_cos.sub (differentiable_const 1) |>.add
                (differentiable_id.pow 2 |>.div_const 2)).differentiableOn) fun x hx => ?_
            rw [interior_Icc] at hx
            have hdx : HasDerivAt (fun x => cos x - 1 + x ^ 2 / 2) (x - sin x) x := by
              have h1 := (Real.hasDerivAt_cos x).sub_const 1
              have h2 : HasDerivAt (fun x => x ^ 2 / 2) x x :=
                (((hasDerivAt_id x).pow 2).div_const 2).congr_deriv (by simp)
              exact (h1.add h2).congr_deriv (by ring)
            rw [hdx.deriv]; linarith [Real.sin_le hx.1.le]
          have hmono2 : MonotoneOn (fun x => sin x - x + x ^ 3 / 6) (Set.Icc 0 r) := by
            refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r) (by fun_prop)
              ((differentiable_sin.sub differentiable_id |>.add
                (differentiable_id.pow 3 |>.div_const 6)).differentiableOn) fun x hx => ?_
            rw [interior_Icc] at hx
            have hdx : HasDerivAt (fun x => sin x - x + x ^ 3 / 6) (cos x - 1 +
              x ^ 2 / 2) x := by
              have h1 := (Real.hasDerivAt_sin x).sub (hasDerivAt_id x)
              have h2 : HasDerivAt (fun x => x ^ 3 / 6) (x ^ 2 / 2) x :=
                (((hasDerivAt_id x).pow 3).div_const 6).congr_deriv (by simp; ring)
              exact h1.add h2
            rw [hdx.deriv]
            simpa using hmono1 (Set.left_mem_Icc.mpr hr.1.le) ⟨hx.1.le, hx.2.le⟩ hx.1.le
          have := hmono2 (Set.left_mem_Icc.mpr hr.1.le) (Set.right_mem_Icc.mpr hr.1.le) hr.1.le
          simp only [sin_zero, sub_zero, zero_pow (by norm_num : 3 ≠
            0), zero_div, add_zero] at this
          linarith
        have hr_pos : 0 < r := hr.1
        have hr_sub_nn : 0 ≤ r - sin r := sub_nonneg.mpr (Real.sin_le hr_pos.le)
        have h1 : 2 * cos r * (r - sin r) ≤ r ^ 3 / 3 := by
          have hle1 : cos r * (r - sin r) ≤ 1 * (r ^ 3 / 6) :=
            mul_le_mul hcr1 hsub_r hr_sub_nn zero_le_one
          linarith
        have h2 : r ^ 3 / 3 ≤ r ^ 2 * sin r := by
          have : (1 / 3 : ℝ) * r ≤ sin r :=
            le_trans (mul_le_mul_of_nonneg_right hpi3 hr_pos.le) hsr
          nlinarith [sq_nonneg r]
        linarith
    have := hg_mono (Set.left_mem_Icc.mpr (by linarith [pi_pos]))
      ⟨ht.1.le, ht.2.le⟩ ht.1.le
    simp only [sin_zero, zero_pow (by norm_num : 2 ≠ 0), zero_mul, sub_zero] at this
    linarith
  have hψ_mono : MonotoneOn ψ (Set.Ioc 0 (π / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 (π / 2)) ?_ ?_ ?_
    · refine (continuousOn_const.div continuous_sin.continuousOn fun t ht => ?_).sub
        (continuousOn_const.div continuousOn_id fun t ht => ht.1.ne')
      exact (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, pi_pos])).ne'
    · intro t ht
      rw [interior_Ioc] at ht
      have hst : 0 < sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, pi_pos])
      have h1 : HasDerivAt (fun x => 1 / sin x) (-(cos t / sin t ^ 2)) t := by
        have hd1 : HasDerivAt (fun x => (sin x)⁻¹) (-(cos t / sin t ^ 2)) t :=
          ((Real.hasDerivAt_sin t).inv hst.ne').congr_deriv (by ring)
        simpa only [one_div] using hd1
      have h2 : HasDerivAt (fun x => 1 / x) (-(1 / t ^ 2)) t := by
        have hd2 : HasDerivAt (fun x => x⁻¹) (-(1 / t ^ 2)) t :=
          ((hasDerivAt_id t).inv ht.1.ne').congr_deriv (by dsimp only [id_eq]; ring)
        simpa only [one_div] using hd2
      exact (h1.sub h2).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Ioc] at ht; exact hmono t ht
  have hle := hψ_mono ⟨hu0, hu1⟩ ⟨by positivity, le_rfl⟩ hu1
  have hval : ψ (π / 2) = 1 - 2 / π := by
    dsimp only [ψ]; rw [Real.sin_pi_div_two]; field_simp [pi_ne_zero]
  rwa [hval] at hle

/-- `L¹` bound for the Dirichlet kernel on `[0, π]`: for `d ≥ 1`,
`(1 / π) * ∫ φ in 0..π, |dirichletKernel d φ| ≤ 3 + (4 / π²) * Real.log d`. -/
theorem dirichletKernel_l1_le (d : ℕ) (hd : 1 ≤ d) :
    (1 / π) * ∫ φ in (0 : ℝ)..π, |dirichletKernel d φ| ≤ 3 + (4 / π ^ 2) * Real.log d := by
  have hD_eq (φ : ℝ) (hφ0 : 0 < φ) (hφ1 : φ ≤ π) :
      dirichletKernel d φ = sin (((d : ℝ) + 1 / 2) * φ) / sin (φ / 2) := by
    have hsin_pos : 0 < sin (φ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [eq_div_iff hsin_pos.ne']
    exact dirichletKernel_mul_sin_half d φ
  have h_csc_bound := csc_sub_inv_le
  let N : ℝ := (d : ℝ) + 1 / 2
  have hN_pos : 0 < N := by dsimp only [N]; positivity
  have hN_ge : (3 / 2 : ℝ) ≤ N := by
    dsimp only [N]
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  let φ0 : ℝ := π / N
  have hφ0_pos : 0 < φ0 := div_pos pi_pos hN_pos
  have hφ0_le : φ0 ≤ π := div_le_self pi_pos.le (by linarith)
  have hcont_D : Continuous (dirichletKernel d) := continuous_dirichletKernel d
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont_D.abs.intervalIntegrable 0 φ0) (hcont_D.abs.intervalIntegrable φ0 π)]
  have hpiece1 : (1 / π) * ∫ φ in (0 : ℝ)..φ0, |dirichletKernel d φ| ≤
      (1 + 2 / π) + (φ0 / π) * (1 - 2 / π) := by
    have h1 : ∀ φ ∈ Set.Ioo 0 φ0, |dirichletKernel d φ| ≤
        2 * (sin (N * φ) / φ) + (1 - 2 / π) := by
      intro φ hφ
      have hNφ_pos : 0 < N * φ := mul_pos hN_pos hφ.1
      have hNφ_lt : N * φ < π := by
        have := mul_lt_mul_of_pos_left hφ.2 hN_pos
        rwa [mul_div_cancel₀ _ hN_pos.ne'] at this
      have hsinN : 0 ≤ sin (N * φ) := (Real.sin_pos_of_pos_of_lt_pi hNφ_pos hNφ_lt).le
      have hsin_h : 0 < sin (φ / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ.1]) (by linarith [hφ.2, hφ0_le])
      rw [hD_eq φ hφ.1 (hφ.2.le.trans hφ0_le), abs_of_nonneg (div_nonneg hsinN hsin_h.le)]
      have hcsc := h_csc_bound (φ / 2) (by linarith [hφ.1]) (by linarith [hφ.2, hφ0_le])
      have hbound_inv : 1 / sin (φ / 2) ≤ 2 / φ + (1 - 2 / π) := by
        have : 1 / (φ / 2) = 2 / φ := by ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left hbound_inv hsinN
      have hsinN_le1 : sin (N * φ) ≤ 1 := Real.sin_le_one _
      have h1m_nn : 0 ≤ 1 - 2 / π := by
        rw [sub_nonneg, div_le_one pi_pos]; linarith [Real.two_le_pi]
      calc sin (N * φ) / sin (φ / 2) = sin (N * φ) * (1 / sin (φ / 2)) := by ring
        _ ≤ sin (N * φ) * (2 / φ + (1 - 2 / π)) := hmul
        _ = 2 * (sin (N * φ) / φ) + sin (N * φ) * (1 - 2 / π) := by ring
        _ ≤ 2 * (sin (N * φ) / φ) + 1 * (1 - 2 / π) := by nlinarith
        _ = 2 * (sin (N * φ) / φ) + (1 - 2 / π) := by ring
    have h1_simple : ∀ φ ∈ Set.Ioo 0 φ0, |dirichletKernel d φ| ≤
        2 * (if φ ≤ φ0 / 2 then N else 1 / φ) + (1 - 2 / π) := by
      intro φ hφ
      refine (h1 φ hφ).trans ?_
      have hsin_le : sin (N * φ) / φ ≤ if φ ≤ φ0 / 2 then N else 1 / φ := by
        split_ifs with hhalf
        · rw [div_le_iff₀ hφ.1]
          exact Real.sin_le (mul_nonneg hN_pos.le hφ.1.le)
        · exact div_le_div_of_nonneg_right (Real.sin_le_one _) hφ.1.le
      linarith
    have hhalf_pos : 0 < φ0 / 2 := half_pos hφ0_pos
    have hhalf_le : φ0 / 2 ≤ φ0 := half_le_self hφ0_pos.le
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont_D.abs.intervalIntegrable 0 (φ0 / 2)) (hcont_D.abs.intervalIntegrable (φ0 / 2) φ0)]
    have hA : ∫ φ in (0 : ℝ)..(φ0 / 2), |dirichletKernel d φ| ≤
        (φ0 / 2) * (2 * N + (1 - 2 / π)) := by
      have hle : ∫ φ in (0 : ℝ)..(φ0 / 2), |dirichletKernel d φ| ≤
          ∫ _φ in (0 : ℝ)..(φ0 / 2), (2 * N + (1 - 2 / π)) := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo hhalf_pos.le
          (hcont_D.abs.intervalIntegrable 0 (φ0 / 2)) intervalIntegrable_const fun φ hφ => ?_
        have := h1_simple φ ⟨hφ.1, lt_of_lt_of_le hφ.2 hhalf_le⟩
        simpa [hφ.2.le] using this
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
      exact hle
    have hB : ∫ φ in (φ0 / 2)..φ0, |dirichletKernel d φ| ≤
        2 * Real.log 2 + (φ0 / 2) * (1 - 2 / π) := by
      have hcont_r : ContinuousOn (fun φ => 2 * (1 / φ) + (1 - 2 / π)) (Set.Icc (φ0 / 2) φ0) :=
        (continuousOn_const.mul (continuousOn_const.div continuousOn_id
          fun φ (hφ : φ ∈ Set.Icc (φ0 / 2) φ0) => (lt_of_lt_of_le hhalf_pos hφ.1).ne')).add
          continuousOn_const
      have hle : ∫ φ in (φ0 / 2)..φ0, |dirichletKernel d φ| ≤
          ∫ φ in (φ0 / 2)..φ0, (2 * (1 / φ) + (1 - 2 / π)) := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo hhalf_le
          (hcont_D.abs.intervalIntegrable (φ0 / 2) φ0)
            (hcont_r.intervalIntegrable_of_Icc hhalf_le)
          fun φ hφ => ?_
        have := h1_simple φ ⟨lt_of_lt_of_le hhalf_pos hφ.1.le, hφ.2⟩
        simpa [not_le.mpr hφ.1] using this
      have hint : ∫ φ in (φ0 / 2)..φ0, (2 * (1 / φ) + (1 - 2 / π)) =
          2 * Real.log 2 + (φ0 / 2) * (1 - 2 / π) := by
        have hd : ∀ φ ∈ Set.uIcc (φ0 / 2) φ0,
            HasDerivAt (fun t => 2 * Real.log t + t * (1 - 2 / π)) (2 * (1 / φ) +
              (1 - 2 / π)) φ := by
          intro φ hφ
          rw [Set.uIcc_of_le hhalf_le] at hφ
          have hφp : 0 < φ := lt_of_lt_of_le hhalf_pos hφ.1
          have hd1 : HasDerivAt (fun t => 2 * Real.log t) (2 * (1 / φ)) φ := by
            simpa [one_div] using (Real.hasDerivAt_log hφp.ne').const_mul 2
          have hd2 : HasDerivAt (fun t => t * (1 - 2 / π)) (1 - 2 / π) φ := by
            simpa using (hasDerivAt_id φ).mul_const (1 - 2 / π)
          exact hd1.add hd2
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (hcont_r.intervalIntegrable_of_Icc hhalf_le)]
        rw [Real.log_div hφ0_pos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
        ring
      linarith
    have hlog2_lt : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hNφ0 : φ0 * N = π := div_mul_cancel₀ π hN_pos.ne'
    have hsum_ab : (φ0 / 2) * (2 * N + (1 - 2 / π)) + (2 * Real.log 2 + (φ0 / 2) * (1 - 2 / π)) =
        π + 2 * Real.log 2 + φ0 * (1 - 2 / π) := by
      linarith [hNφ0]
    have htot : (∫ φ in (0 : ℝ)..(φ0 / 2), |dirichletKernel d φ|) +
        (∫ φ in (φ0 / 2)..φ0, |dirichletKernel d φ|) ≤
        π + 2 + φ0 * (1 - 2 / π) := by linarith
    calc (1 / π) * ((∫ φ in (0 : ℝ)..(φ0 / 2), |dirichletKernel d φ|) +
          (∫ φ in (φ0 / 2)..φ0, |dirichletKernel d φ|))
        ≤ (1 / π) * (π + 2 + φ0 * (1 - 2 / π)) := mul_le_mul_of_nonneg_left htot (by positivity)
      _ = (1 + 2 / π) + (φ0 / π) * (1 - 2 / π) := by field_simp [pi_ne_zero]
  have hpiece2 : (1 / π) * ∫ φ in φ0..π, |dirichletKernel d φ| ≤
      ((π - φ0) / π) * (1 - 2 / π) + (4 / π ^ 2) * (1 + Real.log d) := by
    have h2_bound : ∀ φ ∈ Set.Icc φ0 π, |dirichletKernel d φ| ≤
        2 * (|sin (N * φ)| / φ) + (1 - 2 / π) := by
      intro φ hφ
      have hφ_pos : 0 < φ := lt_of_lt_of_le hφ0_pos hφ.1
      have hsin_h : 0 < sin (φ / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hφ.2])
      rw [hD_eq φ hφ_pos hφ.2, abs_div, abs_of_pos hsin_h]
      have hcsc := h_csc_bound (φ / 2) (by linarith) (by linarith [hφ.2])
      have hbound_inv : 1 / sin (φ / 2) ≤ 2 / φ + (1 - 2 / π) := by
        have : 1 / (φ / 2) = 2 / φ := by ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left hbound_inv (abs_nonneg (sin (N * φ)))
      have h1m_nn : 0 ≤ 1 - 2 / π := by
        rw [sub_nonneg, div_le_one pi_pos]; linarith [Real.two_le_pi]
      calc |sin (N * φ)| / sin (φ / 2) = |sin (N * φ)| * (1 / sin (φ / 2)) := by ring
        _ ≤ |sin (N * φ)| * (2 / φ + (1 - 2 / π)) := hmul
        _ = 2 * (|sin (N * φ)| / φ) + |sin (N * φ)| * (1 - 2 / π) := by ring
        _ ≤ 2 * (|sin (N * φ)| / φ) + 1 * (1 - 2 / π) := by
            nlinarith [Real.abs_sin_le_one (N * φ)]
        _ = 2 * (|sin (N * φ)| / φ) + (1 - 2 / π) := by ring
    have hcont_rhs : ContinuousOn (fun φ => 2 * (|sin (N * φ)| / φ) + (1 - 2 / π))
        (Set.Icc φ0 π) :=
      (continuousOn_const.mul
        (((continuous_sin.comp (continuous_const.mul continuous_id)).abs).continuousOn.div
          continuousOn_id fun φ (hφ : φ ∈ Set.Icc φ0 π) =>
            (lt_of_lt_of_le hφ0_pos hφ.1).ne')).add continuousOn_const
    have hint_le : ∫ φ in φ0..π, |dirichletKernel d φ| ≤
        2 * (∫ φ in φ0..π, |sin (N * φ)| / φ) + (π - φ0) * (1 - 2 / π) := by
      have hiD : IntervalIntegrable (fun φ => |dirichletKernel d φ|) volume φ0 π :=
        hcont_D.abs.intervalIntegrable φ0 π
      have hle := intervalIntegral.integral_mono_on hφ0_le hiD
        (hcont_rhs.intervalIntegrable_of_Icc hφ0_le) h2_bound
      have hi1 : IntervalIntegrable (fun φ => 2 * (|sin (N * φ)| / φ)) volume φ0 π :=
        (continuousOn_const.mul (((continuous_sin.comp (continuous_const.mul
          continuous_id)).abs).continuousOn.div continuousOn_id
            fun φ (hφ : φ ∈ Set.Icc φ0 π) =>
              (lt_of_lt_of_le hφ0_pos hφ.1).ne')).intervalIntegrable_of_Icc hφ0_le
      rw [intervalIntegral.integral_add hi1 intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hle
      exact hle
    have hsin_int : ∫ φ in φ0..π, |sin (N * φ)| / φ ≤ (2 / π) * (1 + Real.log d) := by
      let a : ℕ → ℝ := fun k => ((k + 1 : ℕ) : ℝ) * π / N
      have ha0 : a 0 = φ0 := by simp [a, φ0]
      have ha_end : a (d - 1) = (d : ℝ) * π / N := by
        dsimp only [a]
        rw [show ((d - 1 + 1 : ℕ) : ℝ) = (d : ℝ) from by
          exact_mod_cast (show d - 1 + 1 = d by omega)]
      have ha_le_pi : a (d - 1) ≤ π := by
        rw [ha_end, div_le_iff₀ hN_pos]; dsimp only [N]; nlinarith [pi_pos]
      have h0le : φ0 ≤ a (d - 1) := by
        rw [← ha0, ha_end]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) pi_pos.le) hN_pos.le
      have hcont_s : ContinuousOn (fun φ => |sin (N * φ)| / φ) (Set.Icc φ0 π) :=
        ((continuous_sin.comp (continuous_const.mul continuous_id)).abs).continuousOn.div
          continuousOn_id fun φ (hφ : φ ∈ Set.Icc φ0 π) => (lt_of_lt_of_le hφ0_pos hφ.1).ne'
      have hsplit1 : ∫ φ in φ0..π, |sin (N * φ)| / φ =
          (∫ φ in φ0..a (d - 1), |sin (N * φ)| / φ) +
            (∫ φ in a (d - 1)..π, |sin (N * φ)| / φ) :=
        (intervalIntegral.integral_add_adjacent_intervals
          ((hcont_s.mono fun φ (hφ : φ ∈ Set.Icc φ0 (a (d - 1))) =>
            ⟨hφ.1, hφ.2.trans ha_le_pi⟩).intervalIntegrable_of_Icc h0le)
          ((hcont_s.mono fun φ (hφ : φ ∈ Set.Icc (a (d - 1)) π) =>
            ⟨h0le.trans hφ.1, hφ.2⟩).intervalIntegrable_of_Icc ha_le_pi)).symm
      have hsum_adj : ∫ φ in φ0..a (d - 1), |sin (N * φ)| / φ =
          ∑ k ∈ range (d - 1), ∫ φ in a k..a (k + 1), |sin (N * φ)| / φ := by
        rw [← ha0]
        exact (intervalIntegral.sum_integral_adjacent_intervals fun k hk => by
          have hle_k : a k ≤ a (k + 1) := by
            dsimp only [a]; refine div_le_div_of_nonneg_right ?_ hN_pos.le
            have : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
            nlinarith [pi_pos]
          have h0_k : φ0 ≤ a k := by
            rw [← ha0]; dsimp only [a]; refine div_le_div_of_nonneg_right ?_ hN_pos.le
            have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
            simp only [zero_add, Nat.cast_one, one_mul]; nlinarith [pi_pos]
          have hk_pi : a (k + 1) ≤ π := by
            dsimp only [a]; rw [div_le_iff₀ hN_pos]
            have : ((k + 1 + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : k + 2 ≤ d)
            dsimp only [N]; nlinarith [pi_pos]
          exact (hcont_s.mono fun φ (hφ : φ ∈ Set.Icc (a k) (a (k + 1))) =>
            ⟨h0_k.trans hφ.1, hφ.2.trans hk_pi⟩).intervalIntegrable_of_Icc hle_k).symm
      -- Bound each full half-period `[a k, a (k + 1)]`:
      have hfull (k : ℕ) (hk : k ∈ range (d - 1)) :
          ∫ φ in a k..a (k + 1), |sin (N * φ)| / φ ≤ (2 / π) * (1 / ((k + 1 : ℕ) : ℝ)) := by
        have hk_lt := Finset.mem_range.mp hk
        have hle_k : a k ≤ a (k + 1) := by
          dsimp only [a]; refine div_le_div_of_nonneg_right ?_ hN_pos.le
          have : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : k + 1 ≤ k + 2)
          nlinarith [pi_pos]
        have hak_pos : 0 < a k := by dsimp only [a]; positivity
        have hstep1 : ∫ φ in a k..a (k + 1), |sin (N * φ)| / φ ≤
            (1 / a k) * ∫ φ in a k..a (k + 1), |sin (N * φ)| := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on hle_k ?_ ?_ fun φ hφ => ?_
          · exact (((continuous_sin.comp (continuous_const.mul
              continuous_id)).abs).continuousOn.div continuousOn_id
              fun φ (hφ : φ ∈ Set.Icc (a k) (a (k + 1))) =>
                (lt_of_lt_of_le hak_pos hφ.1).ne').intervalIntegrable_of_Icc hle_k
          · exact (continuous_const.mul (continuous_sin.comp
              (continuous_const.mul continuous_id)).abs).intervalIntegrable _ _
          · rw [one_div_mul_eq_div]
            exact div_le_div_of_nonneg_left (abs_nonneg _) hak_pos hφ.1
        have hsin_hp : ∫ φ in a k..a (k + 1), |sin (N * φ)| = 2 / N := by
          have hcomp := intervalIntegral.integral_comp_mul_left (fun u => |sin u|) hN_pos.ne'
            (a := a k) (b := a (k + 1))
          have hNa : N * a k = ((k + 1 : ℕ) : ℝ) * π := by dsimp only [a]; field_simp [hN_pos.ne']
          have hNa1 : N * a (k + 1) = (((k + 1 : ℕ) : ℝ) + 1) * π := by
            dsimp only [a]; push_cast; field_simp [hN_pos.ne']
          rw [hNa, hNa1] at hcomp
          have hper : ∫ u in (((k + 1 : ℕ) : ℝ) * π)..((((k + 1 : ℕ) : ℝ) + 1) * π), |sin u| =
              ∫ u in (0 : ℝ)..π, |sin u| := by
            have hp : Function.Periodic (fun u => |sin u|) π := fun u => by
              dsimp only; rw [Real.sin_add_pi, abs_neg]
            have hpk : Function.Periodic (fun u => |sin u|) (((k + 1 : ℕ) : ℝ) * π) := by
              simpa [nsmul_eq_mul] using hp.nat_mul (k + 1)
            have hshift := intervalIntegral.integral_comp_add_right (fun u => |sin u|)
              (((k + 1 : ℕ) : ℝ) * π) (a := 0) (b := π)
            rw [zero_add, show π + ((k + 1 : ℕ) : ℝ) * π =
              (((k + 1 : ℕ) : ℝ) + 1) * π by ring] at hshift
            rw [← hshift]
            refine intervalIntegral.integral_congr fun u _ => ?_
            have := hpk u
            simpa [add_comm] using this
          have h0pi : ∫ u in (0 : ℝ)..π, |sin u| = 2 := by
            have hcongr : ∫ u in (0 : ℝ)..π, |sin u| = ∫ u in (0 : ℝ)..π, sin u :=
              intervalIntegral.integral_congr fun u hu => by
                rw [Set.uIcc_of_le pi_nonneg] at hu
                exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu.1 hu.2)
            rw [hcongr, integral_sin]; norm_num
          rw [hper, h0pi] at hcomp
          rw [smul_eq_mul] at hcomp
          linarith [show N⁻¹ * 2 = 2 / N by ring]
        rw [hsin_hp] at hstep1
        refine hstep1.trans_eq ?_
        dsimp only [a]; field_simp [hN_pos.ne', pi_ne_zero]
      have htail : ∫ φ in a (d - 1)..π, |sin (N * φ)| / φ ≤ (1 / π) * (1 / (d : ℝ)) := by
        have ha_pos : 0 < a (d - 1) := by rw [ha_end]; positivity
        have hstep1 : ∫ φ in a (d - 1)..π, |sin (N * φ)| / φ ≤
            (1 / a (d - 1)) * ∫ φ in a (d - 1)..π, |sin (N * φ)| := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on ha_le_pi ?_ ?_ fun φ hφ => ?_
          · exact (((continuous_sin.comp (continuous_const.mul
              continuous_id)).abs).continuousOn.div continuousOn_id
              fun φ (hφ : φ ∈ Set.Icc (a (d - 1)) π) =>
                (lt_of_lt_of_le ha_pos hφ.1).ne').intervalIntegrable_of_Icc ha_le_pi
          · exact (continuous_const.mul (continuous_sin.comp
              (continuous_const.mul continuous_id)).abs).intervalIntegrable _ _
          · rw [one_div_mul_eq_div]
            exact div_le_div_of_nonneg_left (abs_nonneg _) ha_pos hφ.1
        have hlen2 : ∫ φ in a (d - 1)..π, |sin (N * φ)| ≤ 1 / N := by
          have hcomp := intervalIntegral.integral_comp_mul_left (fun u => |sin u|) hN_pos.ne'
            (a := a (d - 1)) (b := π)
          have hNa : N * a (d - 1) = (d : ℝ) * π := by rw [ha_end]; field_simp [hN_pos.ne']
          have hNpi : N * π = ((d : ℝ) + 1 / 2) * π := by dsimp only [N]
          rw [hNa, hNpi] at hcomp
          have hshift := intervalIntegral.integral_comp_add_right (fun u => |sin u|)
            ((d : ℝ) * π) (a := 0) (b := π / 2)
          rw [zero_add, show π / 2 + (d : ℝ) * π = ((d : ℝ) + 1 / 2) * π by ring] at hshift
          have hp : Function.Periodic (fun u => |sin u|) ((d : ℝ) * π) := by
            have hp1 : Function.Periodic (fun u => |sin u|) π := fun u => by
              dsimp only; rw [Real.sin_add_pi, abs_neg]
            simpa [nsmul_eq_mul] using hp1.nat_mul d
          have hper : ∫ u in ((d : ℝ) * π)..(((d : ℝ) + 1 / 2) * π), |sin u| =
              ∫ u in (0 : ℝ)..(π / 2), |sin u| := by
            rw [← hshift]
            exact intervalIntegral.integral_congr fun u _ => by simpa [add_comm] using hp u
          have h0pi2 : ∫ u in (0 : ℝ)..(π / 2), |sin u| = 1 := by
            have hcongr : ∫ u in (0 : ℝ)..(π / 2), |sin u| = ∫ u in (0 : ℝ)..(π / 2), sin u :=
              intervalIntegral.integral_congr fun u hu => by
                rw [Set.uIcc_of_le (by positivity)] at hu
                exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu.1 (by linarith [hu.2,
                  pi_pos]))
            rw [hcongr, integral_sin]; norm_num
          rw [hper, h0pi2, smul_eq_mul, mul_one] at hcomp
          linarith [show N⁻¹ = 1 / N by ring]
        have h1 := hstep1.trans (mul_le_mul_of_nonneg_left hlen2 (by positivity))
        refine h1.trans_eq ?_
        rw [ha_end]; field_simp [hN_pos.ne', pi_ne_zero]
      -- Combine with harmonic sum bound `∑_{k=1}^{d-1} (1/k) + 1/(2d) ≤ 1 + log d`!
      have hharm : (∑ k ∈ range (d - 1), (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) +
          (1 / 2 : ℝ) * (1 / (d : ℝ)) ≤ 1 + Real.log d := by
        -- Induction on `d ≥ 1` using `1/(m+1) ≤ log(m+1) - log m`!
        have hind : ∀ m : ℕ, 1 ≤ m →
            ∑ k ∈ range m, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 + Real.log m := by
          intro m hm
          induction m with
          | zero => omega
          | succ m ih =>
            rcases eq_or_ne m 0 with rfl | hm0
            · simp
            · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
              rw [Finset.sum_range_succ]
              have hlog_step : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤
                Real.log (m + 1 : ℕ) - Real.log m := by
                have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
                have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
                have hdiv : ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) = 1 - 1 / ((m + 1 : ℕ) : ℝ) := by
                  push_cast; field_simp [hm1_pos.ne']; ring
                have h := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
                rw [Real.log_div hm_pos.ne' hm1_pos.ne', hdiv] at h
                linarith
              have hih := ih hm1
              push_cast at hih hlog_step ⊢
              linarith
        rcases eq_or_ne d 1 with rfl | hd1
        · norm_num
        · have hd2 : 2 ≤ d := by omega
          have h1 := hind (d - 1) (by omega)
          have hlog_step : (1 : ℝ) / (d : ℝ) ≤ Real.log d - Real.log ((d - 1 : ℕ) : ℝ) := by
            have hm_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
            have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
            have hdiv : ((d - 1 : ℕ) : ℝ) / (d : ℝ) = 1 - 1 / (d : ℝ) := by
              rw [Nat.cast_sub (by omega)]; push_cast; field_simp [hd_pos.ne']
            have h := Real.log_le_sub_one_of_pos (div_pos hm_pos hd_pos)
            rw [Real.log_div hm_pos.ne' hd_pos.ne', hdiv] at h
            linarith
          have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
          have : (1 / 2 : ℝ) * (1 / (d : ℝ)) ≤ (1 : ℝ) / (d : ℝ) := by
            have : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
            linarith
          linarith
      rw [hsplit1, hsum_adj]
      have htot_s := (add_le_add (Finset.sum_le_sum hfull) htail)
      rw [← Finset.mul_sum] at htot_s
      have hcomb : (2 / π) * ∑ k ∈ range (d - 1), (1 : ℝ) / ((k + 1 : ℕ) : ℝ) +
          (1 / π) * (1 / (d : ℝ)) =
          (2 / π) * ((∑ k ∈ range (d - 1), (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) +
            (1 / 2 : ℝ) * (1 / (d : ℝ))) := by ring
      rw [hcomb] at htot_s
      exact htot_s.trans (mul_le_mul_of_nonneg_left hharm (by positivity))
    calc (1 / π) * ∫ φ in φ0..π, |dirichletKernel d φ|
        ≤ (1 / π) * (2 * ((2 / π) * (1 + Real.log d)) + (π - φ0) * (1 - 2 / π)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith [hint_le, hsin_int]
      _ = ((π - φ0) / π) * (1 - 2 / π) + (4 / π ^ 2) * (1 + Real.log d) := by
          field_simp [pi_ne_zero]; ring
  -- Combine Piece 1 + Piece 2: the `φ0 / π` and `2 / π` terms cancel!
  have h4pi2 : 4 / π ^ 2 ≤ 1 := by
    rw [div_le_one (sq_pos_of_pos pi_pos)]
    have : (2 : ℝ) ≤ π := Real.two_le_pi
    nlinarith
  have hsum12 : (1 / π) * ((∫ φ in (0 : ℝ)..φ0, |dirichletKernel d φ|) +
      (∫ φ in φ0..π, |dirichletKernel d φ|)) ≤
      (1 + 2 / π) + (φ0 / π) * (1 - 2 / π) +
        (((π - φ0) / π) * (1 - 2 / π) + (4 / π ^ 2) * (1 + Real.log d)) := by
    rw [mul_add]
    exact add_le_add hpiece1 hpiece2
  have hcancel : (1 + 2 / π) + (φ0 / π) * (1 - 2 / π) +
      (((π - φ0) / π) * (1 - 2 / π) + (4 / π ^ 2) * (1 + Real.log d)) =
      2 + (4 / π ^ 2) + (4 / π ^ 2) * Real.log d := by
    field_simp [pi_ne_zero]; ring
  rw [hcancel] at hsum12
  linarith
-- Apply `|g x - S_d(g) x| ≤ (1 + L_d) B`.

/-- **Lebesgue constant bound for Chebyshev truncation** (Rivlin, Theorem 3.3):
for any continuous `f : [-1, 1] → ℝ`, `d ≥ 1`, and polynomial `P` of degree `≤ d` with
`|f - P| ≤ B` on `[-1, 1]`, we have `|f x - (truncation f d).eval x| ≤ (4 + (4 / π²) log d) * B`. -/
theorem abs_sub_truncation_le {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1) 1))
    {d : ℕ} (hd : 1 ≤ d) {P : Polynomial ℝ} (hP : P.natDegree ≤ d)
    {B : ℝ} (hB : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |f x - P.eval x| ≤ B) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |f x - (truncation f d).eval x| ≤ (4 + (4 / π ^ 2) * Real.log d) * B := by
  intro x hx
  have hB_nn : 0 ≤ B := (abs_nonneg (f 0 - P.eval 0)).trans (hB 0 ⟨by norm_num, by norm_num⟩)
  let g : ℝ → ℝ := fun y => f y - P.eval y
  have hg : ContinuousOn g (Set.Icc (-1) 1) := hf.sub P.continuous.continuousOn
  have hPeq := truncation_poly_eq P hP
  have htr : (truncation g d).eval x = (truncation f d).eval x - P.eval x := by
    rw [← hPeq, truncation_eval, truncation_eval, truncation_eval]
    have hc (k : ℕ) : coeff g k = coeff f k - coeff P.eval k := by
      have hg_eq : g = fun y => 1 * f y + (-1) * P.eval y := by ext y; dsimp [g]; ring
      rw [hg_eq, coeff_linear hf P.continuous.continuousOn]; ring
    simp_rw [hc, sub_div, sub_mul, Finset.sum_sub_distrib]; ring
  have hLd := dirichletKernel_l1_le d hd
  have hS_g : |(truncation g d).eval x| ≤ (3 + (4 / π ^ 2) * Real.log d) * B := by
    let θ := arccos x
    rw [← cos_arccos hx.1 hx.2, truncation_eval_cos hg d θ]
    have hpi : (-π : ℝ) ≤ π := by linarith [pi_pos]
    have hcont_g : Continuous (fun u : ℝ => g (cos u)) :=
      continuousOn_univ.mp
        (hg.comp continuous_cos.continuousOn fun u _ => ⟨neg_one_le_cos u, cos_le_one u⟩)
    have hcont_D : Continuous (dirichletKernel d) := continuous_dirichletKernel d
    have hle : |∫ φ in (-π)..π, g (cos (θ - φ)) * dirichletKernel d φ| ≤
        ∫ φ in (-π)..π, B * |dirichletKernel d φ| := by
      calc |∫ φ in (-π)..π, g (cos (θ - φ)) * dirichletKernel d φ|
          ≤ ∫ φ in (-π)..π, |g (cos (θ - φ)) * dirichletKernel d φ| :=
            intervalIntegral.abs_integral_le_integral_abs hpi
        _ ≤ ∫ φ in (-π)..π, B * |dirichletKernel d φ| := by
            refine intervalIntegral.integral_mono_on hpi
              (((hcont_g.comp (continuous_const.sub continuous_id)).mul
                hcont_D).abs.intervalIntegrable _ _)
              ((continuous_const.mul hcont_D.abs).intervalIntegrable _ _) fun φ _ => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right
              (hB (cos (θ - φ)) ⟨neg_one_le_cos _, cos_le_one _⟩) (abs_nonneg _)
    have heven : ∫ φ in (-π)..π, |dirichletKernel d φ| =
      2 * ∫ φ in (0 : ℝ)..π, |dirichletKernel d φ| := by
      have hi1 : IntervalIntegrable (fun φ => |dirichletKernel d φ|) volume (-π) 0 :=
        hcont_D.abs.intervalIntegrable (-π) 0
      have hi2 : IntervalIntegrable (fun φ => |dirichletKernel d φ|) volume 0 π :=
        hcont_D.abs.intervalIntegrable 0 π
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
      have hneg := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := π)
        (fun φ => |dirichletKernel d φ|)
      have he : ∀ φ, |dirichletKernel d (-φ)| = |dirichletKernel d φ| := fun φ => by
        rw [dirichletKernel_neg]
      simp_rw [he, neg_zero] at hneg
      linarith
    rw [intervalIntegral.integral_const_mul, heven] at hle
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * π))]
    calc (1 / (2 * π)) * |∫ φ in (-π)..π, g (cos (θ - φ)) * dirichletKernel d φ|
        ≤ (1 / (2 * π)) * (B * (2 * ∫ φ in (0 : ℝ)..π, |dirichletKernel d φ|)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ((1 / π) * ∫ φ in (0 : ℝ)..π, |dirichletKernel d φ|) * B := by
          field_simp [pi_ne_zero]
      _ ≤ (3 + (4 / π ^ 2) * Real.log d) * B := mul_le_mul_of_nonneg_right hLd hB_nn
  have hrew : f x - (truncation f d).eval x = g x - (truncation g d).eval x := by
    dsimp only [g]; linarith [htr]
  rw [hrew]
  calc |g x - (truncation g d).eval x|
      ≤ |g x| + |(truncation g d).eval x| := abs_sub _ _
    _ ≤ B + (3 + (4 / π ^ 2) * Real.log d) * B := add_le_add (hB x hx) hS_g
    _ = (4 + (4 / π ^ 2) * Real.log d) * B := by ring


end PaperLib.Chebyshev
