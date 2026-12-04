module

public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.HilbertBasis

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Uniform Supremum Bound for Orthonormal Laguerre Functions

Establishes Gautschi-type two-sided Gamma-factorial power bounds for `α ≥ 0` and proves the
classical Muckenhoupt–Szegő uniform supremum bound on `(0, ∞)` for the orthonormal Laguerre
functions
`φ_n^{(α)}(x) = √(n! / Γ(n + α + 1)) * x ^ (α / 2) * exp (-x / 2) * L_n^{(α)}(x)`.

## Main declarations

* `Polynomial.rpow_le_Gamma_add_nat_add_one_div_factorial`,
  `Polynomial.Gamma_add_nat_add_one_div_factorial_le_rpow`: two-sided power bounds
  `k ^ α ≤ Γ(k + α + 1) / k! ≤ (k + α + 1) ^ α` for `0 ≤ α` and `1 ≤ k`.
* `Polynomial.exists_abs_genLaguerre_mul_le`: uniform supremum bound
  `∃ C > 0, ∀ n (x > 0), |√(n! / Γ(n + α + 1)) * x ^ (α / 2) * exp (-x / 2) * L_n^{(α)}(x)| ≤ C`.
* `Polynomial.exists_abs_orthonormalLaguerrePoly_mul_le`: equivalent uniform supremum bound
  stated in terms of `Polynomial.orthonormalLaguerrePoly (α + 1) 1 n` and
  `ProbabilityTheory.gammaPDFReal (α + 1) 1`.
-/

public section

noncomputable section

open Finset Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Nat

namespace Polynomial

section GammaRatios

/-- Lower Gautschi-type Gamma-factorial ratio bound: for `0 ≤ α` and `1 ≤ k`,
`(k : ℝ) ^ α ≤ Real.Gamma (k + α + 1) / (k ! : ℝ)`. -/
theorem rpow_le_Gamma_add_nat_add_one_div_factorial {α : ℝ} (hα : 0 ≤ α) {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ α ≤ Real.Gamma (k + α + 1) / (k ! : ℝ) := by
  rcases hα.eq_or_lt with rfl | hα_pos
  · simp [Real.Gamma_nat_eq_factorial, div_self (show (k ! : ℝ) ≠ 0 by positivity)]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hka1_pos : (0 : ℝ) < (k : ℝ) + 1 + α := by linarith
  have hslope := Real.convexOn_log_Gamma.slope_mono_adjacent
    (Set.mem_Ioi.mpr hk_pos) (Set.mem_Ioi.mpr hka1_pos)
    (by linarith : (k : ℝ) < (k : ℝ) + 1)
    (by linarith : (k : ℝ) + 1 < (k : ℝ) + 1 + α)
  have hG1 : Real.Gamma ((k : ℝ) + 1) = (k ! : ℝ) := Real.Gamma_nat_eq_factorial k
  have hs1 : slope (Real.log ∘ Real.Gamma) (k : ℝ) ((k : ℝ) + 1) = Real.log k := by
    rw [slope_def_field, Function.comp_apply, Function.comp_apply,
      show (k : ℝ) + 1 - k = 1 by ring, div_one, Real.Gamma_add_one hk_pos.ne',
      Real.log_mul hk_pos.ne' (Real.Gamma_pos_of_pos hk_pos).ne']
    ring
  have hs2 : slope (Real.log ∘ Real.Gamma) ((k : ℝ) + 1) ((k : ℝ) + 1 + α) =
      (Real.log (Real.Gamma ((k : ℝ) + α + 1)) - Real.log (k ! : ℝ)) / α := by
    rw [slope_def_field, Function.comp_apply, Function.comp_apply,
      show (k : ℝ) + 1 + α - ((k : ℝ) + 1) = α by ring,
      show (k : ℝ) + 1 + α = (k : ℝ) + α + 1 by ring, hG1]
  rw [← slope_def_field, ← slope_def_field, hs1, hs2, le_div_iff₀ hα_pos] at hslope
  have hfac_pos : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr k.factorial_pos
  have hG_pos : 0 < Real.Gamma ((k : ℝ) + α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hexp := Real.exp_le_exp.mpr hslope
  rw [← Real.rpow_def_of_pos hk_pos, Real.exp_sub, Real.exp_log hG_pos,
    Real.exp_log hfac_pos] at hexp
  exact hexp

/-- Upper Gautschi-type Gamma-factorial ratio bound: for `0 ≤ α` and `n : ℕ`,
`Real.Gamma (n + α + 1) / (n ! : ℝ) ≤ (n + α + 1) ^ α`. -/
theorem Gamma_add_nat_add_one_div_factorial_le_rpow {α : ℝ} (hα : 0 ≤ α) (n : ℕ) :
    Real.Gamma (n + α + 1) / (n ! : ℝ) ≤ ((n : ℝ) + α + 1) ^ α := by
  rcases hα.eq_or_lt with rfl | hα_pos
  · simp [Real.Gamma_nat_eq_factorial, div_self (show (n ! : ℝ) ≠ 0 by positivity)]
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hna1_pos : (0 : ℝ) < (n : ℝ) + α + 1 := by linarith
  have hna2_pos : (0 : ℝ) < (n : ℝ) + α + 2 := by linarith
  have hslope := Real.convexOn_log_Gamma.slope_mono_adjacent
    (Set.mem_Ioi.mpr hn1_pos) (Set.mem_Ioi.mpr hna2_pos)
    (by linarith : (n : ℝ) + 1 < (n : ℝ) + α + 1)
    (by linarith : (n : ℝ) + α + 1 < (n : ℝ) + α + 2)
  have hG1 : Real.Gamma ((n : ℝ) + 1) = (n ! : ℝ) := Real.Gamma_nat_eq_factorial n
  have hs1 : slope (Real.log ∘ Real.Gamma) ((n : ℝ) + 1) ((n : ℝ) + α + 1) =
      (Real.log (Real.Gamma ((n : ℝ) + α + 1)) - Real.log (n ! : ℝ)) / α := by
    rw [slope_def_field, Function.comp_apply, Function.comp_apply,
      show (n : ℝ) + α + 1 - ((n : ℝ) + 1) = α by ring, hG1]
  have hs2 : slope (Real.log ∘ Real.Gamma) ((n : ℝ) + α + 1) ((n : ℝ) + α + 2) =
      Real.log ((n : ℝ) + α + 1) := by
    rw [slope_def_field, Function.comp_apply, Function.comp_apply,
      show (n : ℝ) + α + 2 - ((n : ℝ) + α + 1) = 1 by ring, div_one,
      show (n : ℝ) + α + 2 = ((n : ℝ) + α + 1) + 1 by ring,
      Real.Gamma_add_one hna1_pos.ne',
      Real.log_mul hna1_pos.ne' (Real.Gamma_pos_of_pos hna1_pos).ne']
    ring
  rw [← slope_def_field, ← slope_def_field, hs1, hs2, div_le_iff₀ hα_pos] at hslope
  have hfac_pos : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr n.factorial_pos
  have hG_pos : 0 < Real.Gamma ((n : ℝ) + α + 1) := Real.Gamma_pos_of_pos hna1_pos
  have hexp := Real.exp_le_exp.mpr hslope
  rw [← Real.rpow_def_of_pos hna1_pos, Real.exp_sub, Real.exp_log hG_pos,
    Real.exp_log hfac_pos] at hexp
  exact hexp

end GammaRatios

section SonineProof

private noncomputable def laguerreWaveFun (α : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt ((n ! : ℝ) / Real.Gamma (n + α + 1)) *
    x ^ (α / 2) * Real.exp (-x / 2) * (genLaguerre ℝ α n).eval x

private noncomputable def laguerreWaveDeriv (α : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt ((n ! : ℝ) / Real.Gamma (n + α + 1)) *
    x ^ (α / 2) * Real.exp (-x / 2) *
      ((α / (2 * x) - 1 / 2) * (genLaguerre ℝ α n).eval x +
        (genLaguerre ℝ α n).derivative.eval x)

private lemma hasDerivAt_laguerreWaveFun {α : ℝ} (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (laguerreWaveFun α n) (laguerreWaveDeriv α n x) x := by
  set c : ℝ := Real.sqrt ((n ! : ℝ) / Real.Gamma (n + α + 1))
  have hd_pow : HasDerivAt (fun t : ℝ ↦ t ^ (α / 2)) ((α / 2) * x ^ (α / 2 - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hd_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t / 2)) ((-1 / 2) * Real.exp (-x / 2)) x := by
    simpa [div_eq_mul_inv, mul_comm] using ((hasDerivAt_neg x).div_const (2 : ℝ)).exp
  have hd_poly : HasDerivAt (fun t : ℝ ↦ (genLaguerre ℝ α n).eval t)
      ((genLaguerre ℝ α n).derivative.eval x) x :=
    (genLaguerre ℝ α n).hasDerivAt x
  have h1 : HasDerivAt (fun t : ℝ ↦ c * t ^ (α / 2) * Real.exp (-t / 2) *
      (genLaguerre ℝ α n).eval t)
      ((c * ((α / 2) * x ^ (α / 2 - 1)) * Real.exp (-x / 2) +
        c * x ^ (α / 2) * ((-1 / 2) * Real.exp (-x / 2))) * (genLaguerre ℝ α n).eval x +
        c * x ^ (α / 2) * Real.exp (-x / 2) * (genLaguerre ℝ α n).derivative.eval x) x :=
    (((hd_pow.const_mul c).mul hd_exp).mul hd_poly)
  refine h1.congr_deriv ?_
  have hx_pow : x ^ (α / 2 - 1) = x ^ (α / 2) * x⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_neg_one]
  rw [hx_pow]
  dsimp only [laguerreWaveDeriv, c]
  have hxne : x ≠ 0 := hx.ne'
  field_simp [hxne]
  ring

private lemma hasDerivAt_mul_laguerreWaveDeriv {α : ℝ} (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ t * laguerreWaveDeriv α n t)
      (-((n : ℝ) + (α + 1) / 2 - x / 4 - α ^ 2 / (4 * x)) * laguerreWaveFun α n x) x := by
  set c : ℝ := Real.sqrt ((n ! : ℝ) / Real.Gamma (n + α + 1))
  let P := genLaguerre ℝ α n
  have hd_pow : HasDerivAt (fun t : ℝ ↦ t ^ (α / 2)) ((α / 2) * x ^ (α / 2 - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hd_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t / 2)) ((-1 / 2) * Real.exp (-x / 2)) x := by
    simpa [div_eq_mul_inv, mul_comm] using ((hasDerivAt_neg x).div_const (2 : ℝ)).exp
  have hd_inner : HasDerivAt (fun t : ℝ ↦ (α / 2 - t / 2) * P.eval t + t * P.derivative.eval t)
      ((0 - 1 / 2) * P.eval x + (α / 2 - x / 2) * P.derivative.eval x +
        (1 * P.derivative.eval x + x * P.derivative.derivative.eval x)) x := by
    have hd_lin : HasDerivAt (fun t : ℝ ↦ α / 2 - t / 2) (0 - 1 / 2) x :=
      (hasDerivAt_const x (α / 2)).sub ((hasDerivAt_id x).div_const 2)
    exact (hd_lin.mul (P.hasDerivAt x)).add ((hasDerivAt_id x).mul (P.derivative.hasDerivAt x))
  have h1 : HasDerivAt (fun t : ℝ ↦ t * laguerreWaveDeriv α n t)
      ((c * ((α / 2) * x ^ (α / 2 - 1)) * Real.exp (-x / 2) +
        c * x ^ (α / 2) * ((-1 / 2) * Real.exp (-x / 2))) *
          ((α / 2 - x / 2) * P.eval x + x * P.derivative.eval x) +
        c * x ^ (α / 2) * Real.exp (-x / 2) *
          ((0 - 1 / 2) * P.eval x + (α / 2 - x / 2) * P.derivative.eval x +
            (1 * P.derivative.eval x + x * P.derivative.derivative.eval x))) x := by
    refine (((hd_pow.const_mul c).mul hd_exp).mul hd_inner).congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hx.ne'] with t ht
    dsimp only [laguerreWaveDeriv, c, P]
    simp only [Pi.mul_apply]
    field_simp [ht]
  refine h1.congr_deriv ?_
  have hode : x * P.derivative.derivative.eval x + (α + 1 - x) * P.derivative.eval x +
      (n : ℝ) * P.eval x = 0 := by
    simpa [P] using congrArg (eval x) (genLaguerre_ode ℝ α n)
  have hx_pow : x ^ (α / 2 - 1) = x ^ (α / 2) * x⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_neg_one]
  rw [hx_pow]
  dsimp only [laguerreWaveFun, c, P]
  have hxne : x ≠ 0 := hx.ne'
  have hfac : c * x ^ (α / 2) * Real.exp (-x / 2) *
      (((α / 2) * x⁻¹ - 1 / 2) * ((α / 2 - x / 2) * P.eval x + x * P.derivative.eval x) +
        ((0 - 1 / 2) * P.eval x + (α / 2 - x / 2) * P.derivative.eval x +
          (1 * P.derivative.eval x + x * P.derivative.derivative.eval x))) =
      -((n : ℝ) + (α + 1) / 2 - x / 4 - α ^ 2 / (4 * x)) *
        (c * x ^ (α / 2) * Real.exp (-x / 2) * P.eval x) := by
    have hpoly_id : ((α / 2) * x⁻¹ - 1 / 2) *
          ((α / 2 - x / 2) * P.eval x + x * P.derivative.eval x) +
        ((0 - 1 / 2) * P.eval x + (α / 2 - x / 2) * P.derivative.eval x +
          (1 * P.derivative.eval x + x * P.derivative.derivative.eval x)) +
        ((n : ℝ) + (α + 1) / 2 - x / 4 - α ^ 2 / (4 * x)) * P.eval x =
        x * P.derivative.derivative.eval x + (α + 1 - x) * P.derivative.eval x +
          (n : ℝ) * P.eval x := by
      field_simp [hxne]; ring
    linear_combination (c * x ^ (α / 2) * Real.exp (-x / 2)) * (hpoly_id.trans hode)
  calc (c * ((α / 2) * (x ^ (α / 2) * x⁻¹)) * Real.exp (-x / 2) +
          c * x ^ (α / 2) * ((-1 / 2) * Real.exp (-x / 2))) *
        ((α / 2 - x / 2) * P.eval x + x * P.derivative.eval x) +
        c * x ^ (α / 2) * Real.exp (-x / 2) *
          ((0 - 1 / 2) * P.eval x + (α / 2 - x / 2) * P.derivative.eval x +
            (1 * P.derivative.eval x + x * P.derivative.derivative.eval x))
      = c * x ^ (α / 2) * Real.exp (-x / 2) *
          (((α / 2) * x⁻¹ - 1 / 2) * ((α / 2 - x / 2) * P.eval x + x * P.derivative.eval x) +
            ((0 - 1 / 2) * P.eval x + (α / 2 - x / 2) * P.derivative.eval x +
              (1 * P.derivative.eval x + x * P.derivative.derivative.eval x))) := by ring
    _ = -((n : ℝ) + (α + 1) / 2 - x / 4 - α ^ 2 / (4 * x)) *
          (c * x ^ (α / 2) * Real.exp (-x / 2) * P.eval x) := hfac

private lemma one_le_ringChoose_add_nat {α : ℝ} (hα : 0 ≤ α) (j : ℕ) :
    1 ≤ Ring.choose (α + (j : ℝ)) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : α + ((j + 1 : ℕ) : ℝ) = (α + (j : ℝ)) + 1 := by push_cast; ring
    rw [h1, Ring.choose_succ_succ]
    have hnonneg : 0 ≤ Ring.choose (α + (j : ℝ)) (j + 1) := by
      rcases hα.eq_or_lt with rfl | hα_pos
      · norm_cast; simp [Ring.choose_natCast]
      · have h := ring_choose_add_sub_one_pos (r := α) hα_pos (j + 1)
        have harg : ((j + 1 : ℕ) : ℝ) + α - 1 = α + (j : ℝ) := by push_cast; ring
        rw [harg] at h
        exact h.le
    linarith

private lemma abs_genLaguerre_eval_le_exp {α : ℝ} (hα : 0 ≤ α) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |(genLaguerre ℝ α n).eval x| ≤
      (Real.Gamma (n + α + 1) / (Real.Gamma (α + 1) * (n ! : ℝ))) * Real.exp (n * x) := by
  have hG0_pos : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hGn_pos : 0 < Real.Gamma (n + α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hfac_pos : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr n.factorial_pos
  have hC0 : Ring.choose (α + n) n = Real.Gamma (n + α + 1) / (Real.Gamma (α + 1) * (n ! : ℝ)) := by
    have h := Gamma_add_nat_add_one_div_factorial (by linarith : -1 < α) n
    rw [div_eq_iff hfac_pos.ne'] at h
    rw [eq_div_iff (mul_ne_zero hG0_pos.ne' hfac_pos.ne'),
      show (n : ℝ) + α + 1 = α + (n : ℝ) + 1 by ring, h]
    ring
  rw [genLaguerre_def, eval_finsetSum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ k ∈ range (n + 1),
      |(C ((-1 : ℝ) ^ k * Ring.choose (α + n) (n - k) / (k ! : ℝ)) * X ^ k).eval x| ≤
        (Real.Gamma (n + α + 1) / (Real.Gamma (α + 1) * (n ! : ℝ))) *
          (((n : ℝ) * x) ^ k / (k ! : ℝ)) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    simp only [eval_mul, eval_C, eval_pow, eval_X, abs_mul, abs_div, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, Nat.abs_cast]
    have hch_eq : Ring.choose (α + n) (n - k) * Ring.choose (α + k) k =
        (n.choose k : ℝ) * Ring.choose (α + n) n := by
      have h := Ring.choose_smul_choose (α + n) (Nat.sub_le n k)
      simp only [nsmul_eq_mul] at h
      rw [Nat.choose_symm hkn, show n - (n - k) = k by omega,
        show α + (n : ℝ) - ((n - k : ℕ) : ℝ) = α + (k : ℝ) by
          rw [Nat.cast_sub hkn]; ring] at h
      exact h.symm
    have hch_k_ge : 1 ≤ Ring.choose (α + k) k := one_le_ringChoose_add_nat hα k
    have hch_nonneg : 0 ≤ Ring.choose (α + n) (n - k) := by
      have h := ring_choose_add_sub_one_pos (r := α + (k : ℝ) + 1) (by linarith) (n - k)
      have harg : ((n - k : ℕ) : ℝ) + (α + (k : ℝ) + 1) - 1 = α + (n : ℝ) := by
        rw [Nat.cast_sub hkn]; ring
      rw [harg] at h
      exact h.le
    have hch_bound : Ring.choose (α + n) (n - k) ≤ (n.choose k : ℝ) * Ring.choose (α + n) n := by
      calc Ring.choose (α + n) (n - k)
          = Ring.choose (α + n) (n - k) * 1 := (mul_one _).symm
        _ ≤ Ring.choose (α + n) (n - k) * Ring.choose (α + k) k :=
            mul_le_mul_of_nonneg_left hch_k_ge hch_nonneg
        _ = (n.choose k : ℝ) * Ring.choose (α + n) n := hch_eq
    have hchoose_pow : (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by
      exact_mod_cast Nat.choose_le_pow n k
    have hcn_nonneg : 0 ≤ Ring.choose (α + n) n := by
      rw [hC0]; positivity
    have hch_pow : Ring.choose (α + n) (n - k) ≤ (n : ℝ) ^ k * Ring.choose (α + n) n :=
      hch_bound.trans (mul_le_mul_of_nonneg_right hchoose_pow hcn_nonneg)
    rw [abs_of_nonneg hch_nonneg, abs_of_nonneg hx, mul_pow]
    calc Ring.choose (α + n) (n - k) / (k ! : ℝ) * x ^ k
        ≤ ((n : ℝ) ^ k * Ring.choose (α + n) n) / (k ! : ℝ) * x ^ k :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hch_pow (Nat.cast_nonneg _))
            (pow_nonneg hx k)
      _ = (Real.Gamma (n + α + 1) / (Real.Gamma (α + 1) * (n ! : ℝ))) *
            ((n : ℝ) ^ k * x ^ k / (k ! : ℝ)) := by
          rw [hC0]; ring
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left
    (Real.sum_le_exp_of_nonneg (by positivity) (n + 1)) (by positivity)

private lemma small_x_wave_bounds {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} (hx0 : 0 < x) (hx_le : x ≤ (α ^ 2 + 1) / (2 * (n : ℝ) + α + 1)) :
    |laguerreWaveFun α n x| ≤
      ((α ^ 2 + 1) ^ (α / 2) * Real.exp ((α ^ 2 + 1) / 2)) / Real.Gamma (α + 1) ∧
    |x * laguerreWaveDeriv α n x| ≤
      (α / 2 + (α ^ 2 + 1)) *
        (((α ^ 2 + 1) ^ (α / 2) * Real.exp ((α ^ 2 + 1) / 2)) / Real.Gamma (α + 1)) := by
  have hG0_pos : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hGn_pos : 0 < Real.Gamma (n + α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hfac_pos : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr n.factorial_pos
  have hdenom_pos : 0 < 2 * (n : ℝ) + α + 1 := by positivity
  have hnx_le : (n : ℝ) * x ≤ (α ^ 2 + 1) / 2 := by
    calc (n : ℝ) * x ≤ (n : ℝ) * ((α ^ 2 + 1) / (2 * (n : ℝ) + α + 1)) :=
          mul_le_mul_of_nonneg_left hx_le (Nat.cast_nonneg n)
      _ ≤ (α ^ 2 + 1) / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ hdenom_pos two_pos]
          nlinarith [sq_nonneg α]
  have hna1_x_le : ((n : ℝ) + α + 1) * x ≤ α ^ 2 + 1 := by
    calc ((n : ℝ) + α + 1) * x
        ≤ ((n : ℝ) + α + 1) * ((α ^ 2 + 1) / (2 * (n : ℝ) + α + 1)) :=
          mul_le_mul_of_nonneg_left hx_le (by positivity)
      _ ≤ α ^ 2 + 1 := by
          rw [mul_div_assoc', div_le_iff₀ hdenom_pos]
          nlinarith [sq_nonneg α, Nat.cast_nonneg (α := ℝ) n]
  have hratio_le := Gamma_add_nat_add_one_div_factorial_le_rpow hα n
  have hsqrt_mul : Real.sqrt ((n ! : ℝ) / Real.Gamma (n + α + 1)) *
      (Real.Gamma (n + α + 1) / (Real.Gamma (α + 1) * (n ! : ℝ))) =
      Real.sqrt (Real.Gamma (n + α + 1) / (n ! : ℝ)) / Real.Gamma (α + 1) := by
    set R : ℝ := Real.Gamma (n + α + 1) / (n ! : ℝ)
    have hR_pos : 0 < R := div_pos hGn_pos hfac_pos
    have h1 : (n ! : ℝ) / Real.Gamma (n + α + 1) = R⁻¹ := by
      dsimp [R]; rw [inv_div]
    have h2 : Real.Gamma (n + α + 1) / (Real.Gamma (α + 1) * (n ! : ℝ)) =
        R / Real.Gamma (α + 1) := by
      dsimp [R]; ring
    have hrt_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR_pos
    rw [h1, h2, Real.sqrt_inv, ← mul_div_assoc, inv_mul_eq_div, div_div,
      div_eq_div_iff (mul_ne_zero hrt_pos.ne' hG0_pos.ne') hG0_pos.ne',
      ← mul_assoc, Real.mul_self_sqrt hR_pos.le]
  have hpow_bound : Real.sqrt (Real.Gamma (n + α + 1) / (n ! : ℝ)) * x ^ (α / 2) ≤
      (α ^ 2 + 1) ^ (α / 2) := by
    have hsq1 : Real.sqrt (Real.Gamma (n + α + 1) / (n ! : ℝ)) ≤
        ((n : ℝ) + α + 1) ^ (α / 2) := by
      have h1 := Real.sqrt_le_sqrt hratio_le
      have h2 : Real.sqrt (((n : ℝ) + α + 1) ^ α) = ((n : ℝ) + α + 1) ^ (α / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
        congr 1; ring
      rwa [h2] at h1
    calc Real.sqrt (Real.Gamma (n + α + 1) / (n ! : ℝ)) * x ^ (α / 2)
        ≤ ((n : ℝ) + α + 1) ^ (α / 2) * x ^ (α / 2) :=
          mul_le_mul_of_nonneg_right hsq1 (Real.rpow_nonneg hx0.le _)
      _ = (((n : ℝ) + α + 1) * x) ^ (α / 2) :=
          (Real.mul_rpow (by positivity) hx0.le).symm
      _ ≤ (α ^ 2 + 1) ^ (α / 2) :=
          Real.rpow_le_rpow (by positivity) hna1_x_le (by positivity)
  have hexp_bound : Real.exp (-x / 2) * Real.exp ((n : ℝ) * x) ≤ Real.exp ((α ^ 2 + 1) / 2) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hmain_bound : |laguerreWaveFun α n x| ≤
      ((α ^ 2 + 1) ^ (α / 2) * Real.exp ((α ^ 2 + 1) / 2)) / Real.Gamma (α + 1) := by
    dsimp only [laguerreWaveFun]
    rw [abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.rpow_nonneg hx0.le _),
      abs_of_pos (Real.exp_pos _)]
    calc Real.sqrt ((n ! : ℝ) / Real.Gamma (n + α + 1)) * x ^ (α / 2) * Real.exp (-x / 2) *
          |(genLaguerre ℝ α n).eval x|
        ≤ Real.sqrt ((n ! : ℝ) / Real.Gamma (n + α + 1)) * x ^ (α / 2) * Real.exp (-x / 2) *
            ((Real.Gamma (n + α + 1) / (Real.Gamma (α + 1) * (n ! : ℝ))) * Real.exp (n * x)) := by
          gcongr
          exact abs_genLaguerre_eval_le_exp hα n hx0.le
      _ = (Real.sqrt (Real.Gamma (n + α + 1) / (n ! : ℝ)) * x ^ (α / 2)) *
            (Real.exp (-x / 2) * Real.exp ((n : ℝ) * x)) / Real.Gamma (α + 1) := by
          calc Real.sqrt ((n ! : ℝ) / Real.Gamma (n + α + 1)) * x ^ (α / 2) * Real.exp (-x / 2) *
                ((Real.Gamma (n + α + 1) / (Real.Gamma (α + 1) * (n ! : ℝ))) * Real.exp (n * x))
              = (Real.sqrt ((n ! : ℝ) / Real.Gamma (n + α + 1)) *
                  (Real.Gamma (n + α + 1) / (Real.Gamma (α + 1) * (n ! : ℝ)))) *
                  x ^ (α / 2) * (Real.exp (-x / 2) * Real.exp (n * x)) := by ring
            _ = (Real.sqrt (Real.Gamma (n + α + 1) / (n ! : ℝ)) / Real.Gamma (α + 1)) *
                  x ^ (α / 2) * (Real.exp (-x / 2) * Real.exp (n * x)) := by rw [hsqrt_mul]
            _ = (Real.sqrt (Real.Gamma (n + α + 1) / (n ! : ℝ)) * x ^ (α / 2)) *
                  (Real.exp (-x / 2) * Real.exp ((n : ℝ) * x)) / Real.Gamma (α + 1) := by ring
      _ ≤ ((α ^ 2 + 1) ^ (α / 2) * Real.exp ((α ^ 2 + 1) / 2)) / Real.Gamma (α + 1) := by
          gcongr
  refine ⟨hmain_bound, ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hderiv_eq : (genLaguerre ℝ α (m + 1)).derivative = -genLaguerre ℝ (α + 1) m :=
    derivative_genLaguerre_succ ℝ α m
  have hderiv_poly_bound : |x * (genLaguerre ℝ α (m + 1)).derivative.eval x| ≤
      ((α ^ 2 + 1) / 2) * (Real.Gamma ((m + 1 : ℕ) + α + 1) /
        (Real.Gamma (α + 1) * ((m + 1)! : ℝ))) * Real.exp ((m + 1 : ℕ) * x) := by
    rw [hderiv_eq, eval_neg, abs_mul, abs_neg, abs_of_pos hx0]
    have hb := abs_genLaguerre_eval_le_exp (by linarith : 0 ≤ α + 1) m hx0.le
    have hGm : Real.Gamma ((m : ℝ) + (α + 1) + 1) = Real.Gamma (((m + 1 : ℕ) : ℝ) + α + 1) := by
      push_cast; ring_nf
    have hGa2 : Real.Gamma (α + 1 + 1) = (α + 1) * Real.Gamma (α + 1) :=
      Real.Gamma_add_one (by linarith)
    have hfac_m1 : (((m + 1)! : ℕ) : ℝ) = ((m : ℝ) + 1) * (m ! : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hm1_x : ((m : ℝ) + 1) * x ≤ (α ^ 2 + 1) / 2 := by
      simpa [Nat.cast_add, Nat.cast_one] using hnx_le
    have hexp_m : Real.exp ((m : ℝ) * x) ≤ Real.exp (((m + 1 : ℕ) : ℝ) * x) := by
      apply Real.exp_le_exp.mpr
      push_cast
      nlinarith [hx0.le]
    calc x * |(genLaguerre ℝ (α + 1) m).eval x|
        ≤ x * ((Real.Gamma (m + (α + 1) + 1) / (Real.Gamma (α + 1 + 1) * (m ! : ℝ))) *
            Real.exp (m * x)) := mul_le_mul_of_nonneg_left hb hx0.le
      _ ≤ (((m : ℝ) + 1) * x / (α + 1)) *
            (Real.Gamma (((m + 1 : ℕ) : ℝ) + α + 1) /
              (Real.Gamma (α + 1) * (((m + 1)! : ℕ) : ℝ))) *
            Real.exp (((m + 1 : ℕ) : ℝ) * x) := by
          rw [hGm, hGa2, hfac_m1, ← mul_assoc]
          have hrat_eq : x * (Real.Gamma (((m + 1 : ℕ) : ℝ) + α + 1) /
              (((α + 1) * Real.Gamma (α + 1)) * (m ! : ℝ))) =
              (((m : ℝ) + 1) * x / (α + 1)) *
                (Real.Gamma (((m + 1 : ℕ) : ℝ) + α + 1) /
                  (Real.Gamma (α + 1) * (((m : ℝ) + 1) * (m ! : ℝ)))) := by
            have h1 : (α + 1 : ℝ) ≠ 0 := by linarith
            have h2 : (m : ℝ) + 1 ≠ 0 := by positivity
            field_simp [h1, h2]
          rw [hrat_eq]
          gcongr
      _ ≤ ((α ^ 2 + 1) / 2) *
            (Real.Gamma (((m + 1 : ℕ) : ℝ) + α + 1) /
              (Real.Gamma (α + 1) * (((m + 1)! : ℕ) : ℝ))) *
            Real.exp (((m + 1 : ℕ) : ℝ) * x) := by
          have hdiv1 : ((m : ℝ) + 1) * x / (α + 1) ≤ (α ^ 2 + 1) / 2 := by
            calc ((m : ℝ) + 1) * x / (α + 1) ≤ ((m : ℝ) + 1) * x / 1 :=
                  div_le_div_of_nonneg_left (by positivity) zero_lt_one (by linarith)
              _ = ((m : ℝ) + 1) * x := div_one _
              _ ≤ (α ^ 2 + 1) / 2 := hm1_x
          gcongr
  have hx_le_one : x ≤ α ^ 2 + 1 := by
    have hden1 : (1 : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) + α + 1 := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
    calc x ≤ (α ^ 2 + 1) / (2 * ((m + 1 : ℕ) : ℝ) + α + 1) := hx_le
      _ ≤ (α ^ 2 + 1) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hden1
      _ = α ^ 2 + 1 := div_one _
  have hmul_id : x * laguerreWaveDeriv α (m + 1) x =
      (α / 2 - x / 2) * laguerreWaveFun α (m + 1) x +
        Real.sqrt (((m + 1)! : ℝ) / Real.Gamma ((m + 1 : ℕ) + α + 1)) *
          x ^ (α / 2) * Real.exp (-x / 2) * (x * (genLaguerre ℝ α (m + 1)).derivative.eval x) := by
    dsimp only [laguerreWaveDeriv, laguerreWaveFun]
    have hxne : x ≠ 0 := hx0.ne'
    field_simp [hxne]
  rw [hmul_id]
  refine (abs_add_le _ _).trans ?_
  have hpart1 : |(α / 2 - x / 2) * laguerreWaveFun α (m + 1) x| ≤
      (α / 2 + (α ^ 2 + 1) / 2) *
        (((α ^ 2 + 1) ^ (α / 2) * Real.exp ((α ^ 2 + 1) / 2)) / Real.Gamma (α + 1)) := by
    rw [abs_mul]
    have habs_coeff : |α / 2 - x / 2| ≤ α / 2 + (α ^ 2 + 1) / 2 := by
      rw [abs_le]; constructor <;> linarith
    exact mul_le_mul habs_coeff hmain_bound (abs_nonneg _) (by positivity)
  have hpart2 : |Real.sqrt (((m + 1)! : ℝ) / Real.Gamma ((m + 1 : ℕ) + α + 1)) *
      x ^ (α / 2) * Real.exp (-x / 2) * (x * (genLaguerre ℝ α (m + 1)).derivative.eval x)| ≤
      ((α ^ 2 + 1) / 2) *
        (((α ^ 2 + 1) ^ (α / 2) * Real.exp ((α ^ 2 + 1) / 2)) / Real.Gamma (α + 1)) := by
    rw [abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.rpow_nonneg hx0.le _),
      abs_of_pos (Real.exp_pos _)]
    calc Real.sqrt (((m + 1)! : ℝ) / Real.Gamma ((m + 1 : ℕ) + α + 1)) *
          x ^ (α / 2) * Real.exp (-x / 2) * |x * (genLaguerre ℝ α (m + 1)).derivative.eval x|
        ≤ Real.sqrt (((m + 1)! : ℝ) / Real.Gamma ((m + 1 : ℕ) + α + 1)) *
            x ^ (α / 2) * Real.exp (-x / 2) *
            (((α ^ 2 + 1) / 2) * (Real.Gamma ((m + 1 : ℕ) + α + 1) /
              (Real.Gamma (α + 1) * ((m + 1)! : ℝ))) * Real.exp ((m + 1 : ℕ) * x)) := by
          gcongr
      _ = ((α ^ 2 + 1) / 2) *
            ((Real.sqrt (Real.Gamma ((m + 1 : ℕ) + α + 1) / ((m + 1)! : ℝ)) * x ^ (α / 2)) *
              (Real.exp (-x / 2) * Real.exp (((m + 1 : ℕ) : ℝ) * x)) / Real.Gamma (α + 1)) := by
          calc Real.sqrt (((m + 1)! : ℝ) / Real.Gamma ((m + 1 : ℕ) + α + 1)) *
                x ^ (α / 2) * Real.exp (-x / 2) *
                (((α ^ 2 + 1) / 2) * (Real.Gamma ((m + 1 : ℕ) + α + 1) /
                  (Real.Gamma (α + 1) * ((m + 1)! : ℝ))) * Real.exp ((m + 1 : ℕ) * x))
              = ((α ^ 2 + 1) / 2) *
                  ((Real.sqrt (((m + 1)! : ℝ) / Real.Gamma ((m + 1 : ℕ) + α + 1)) *
                    (Real.Gamma ((m + 1 : ℕ) + α + 1) /
                      (Real.Gamma (α + 1) * ((m + 1)! : ℝ)))) *
                    x ^ (α / 2) * (Real.exp (-x / 2) * Real.exp (((m + 1 : ℕ) : ℝ) * x))) := by
                  ring
            _ = ((α ^ 2 + 1) / 2) *
                  ((Real.sqrt (Real.Gamma ((m + 1 : ℕ) + α + 1) / ((m + 1)! : ℝ)) /
                    Real.Gamma (α + 1)) *
                    x ^ (α / 2) * (Real.exp (-x / 2) * Real.exp (((m + 1 : ℕ) : ℝ) * x))) := by
                  rw [hsqrt_mul]
            _ = ((α ^ 2 + 1) / 2) *
                  ((Real.sqrt (Real.Gamma ((m + 1 : ℕ) + α + 1) / ((m + 1)! : ℝ)) *
                    x ^ (α / 2)) *
                    (Real.exp (-x / 2) * Real.exp (((m + 1 : ℕ) : ℝ) * x)) /
                    Real.Gamma (α + 1)) := by
                  ring
      _ ≤ ((α ^ 2 + 1) / 2) *
            (((α ^ 2 + 1) ^ (α / 2) * Real.exp ((α ^ 2 + 1) / 2)) / Real.Gamma (α + 1)) := by
          gcongr
  linarith [hpart1, hpart2]

private lemma tendsto_laguerreWaveFun_atTop (α : ℝ) (n : ℕ) :
    Filter.Tendsto (laguerreWaveFun α n) Filter.atTop (nhds 0) := by
  set c : ℝ := Real.sqrt ((n ! : ℝ) / Real.Gamma (n + α + 1))
  have hsum : Filter.Tendsto (fun x : ℝ ↦ ∑ k ∈ range (n + 1),
      (c * ((-1 : ℝ) ^ k * Ring.choose (α + n) (n - k) / (k ! : ℝ))) *
        (x ^ (α / 2 + k) * Real.exp (-(1 / 2 : ℝ) * x))) Filter.atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∑ _k ∈ range (n + 1), (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finsetSum _ fun k _ ↦ ?_
    simpa only [mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (α / 2 + k) (1 / 2) (by norm_num)).const_mul _
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp only [laguerreWaveFun]
  rw [genLaguerre_def, eval_finsetSum, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  rw [Real.rpow_add hx, Real.rpow_natCast, show -(1 / 2 : ℝ) * x = -x / 2 by ring]
  ring

private lemma tendsto_mul_laguerreWaveDeriv_atTop (α : ℝ) (n : ℕ) :
    Filter.Tendsto (fun x : ℝ ↦ x * laguerreWaveDeriv α n x) Filter.atTop (nhds 0) := by
  set c : ℝ := Real.sqrt ((n ! : ℝ) / Real.Gamma (n + α + 1))
  let R : ℝ[X] := C (α / 2) * genLaguerre ℝ α n - C (1 / 2) * (X * genLaguerre ℝ α n) +
    X * (genLaguerre ℝ α n).derivative
  have hsum : Filter.Tendsto (fun x : ℝ ↦ ∑ k ∈ range (R.natDegree + 1),
      (c * R.coeff k) * (x ^ (α / 2 + k) * Real.exp (-(1 / 2 : ℝ) * x))) Filter.atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∑ _k ∈ range (R.natDegree + 1), (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finsetSum _ fun k _ ↦ ?_
    simpa only [mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (α / 2 + k) (1 / 2) (by norm_num)).const_mul _
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  have hxne : x ≠ 0 := hx.ne'
  have hR : x * laguerreWaveDeriv α n x = c * x ^ (α / 2) * Real.exp (-x / 2) * R.eval x := by
    dsimp only [laguerreWaveDeriv, R]
    simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X]
    field_simp [hxne]
    ring
  rw [hR, eval_eq_sum_range, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Real.rpow_add hx, Real.rpow_natCast, show -(1 / 2 : ℝ) * x = -x / 2 by ring]
  ring

private lemma integral_sq_laguerreWaveFun_eq_one {α : ℝ} (hα : 0 ≤ α) (n : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), laguerreWaveFun α n x ^ 2 = 1 := by
  set c : ℝ := Real.sqrt ((n ! : ℝ) / Real.Gamma (n + α + 1))
  have hc_sq : c ^ 2 = (n ! : ℝ) / Real.Gamma (n + α + 1) :=
    Real.sq_sqrt (by positivity)
  have hpt : ∀ x ∈ Set.Ioi (0 : ℝ),
      laguerreWaveFun α n x ^ 2 = c ^ 2 *
        ((genLaguerre ℝ α n).eval x * (genLaguerre ℝ α n).eval x * (x ^ α * Real.exp (-x))) := by
    intro x hx
    have hx0 : 0 < x := hx
    dsimp only [laguerreWaveFun]
    have hpow : (x ^ (α / 2)) ^ 2 = x ^ α := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; ring
    have hexp : Real.exp (-x / 2) ^ 2 = Real.exp (-x) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    calc (c * x ^ (α / 2) * Real.exp (-x / 2) * (genLaguerre ℝ α n).eval x) ^ 2
        = c ^ 2 * ((genLaguerre ℝ α n).eval x * (genLaguerre ℝ α n).eval x *
            ((x ^ (α / 2)) ^ 2 * Real.exp (-x / 2) ^ 2)) := by ring
      _ = c ^ 2 * ((genLaguerre ℝ α n).eval x * (genLaguerre ℝ α n).eval x *
            (x ^ α * Real.exp (-x))) := by rw [hpow, hexp]
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul,
    integral_genLaguerre_mul (by linarith : -1 < α) n n, ite_eq_left rfl, hc_sq]
  have hGn : Real.Gamma ((n : ℝ) + α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hfn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [show α + (n : ℝ) + 1 = (n : ℝ) + α + 1 by ring]
  field_simp [hGn, hfn]

private lemma fixed_n_wave_bound {α : ℝ} (hα : 0 ≤ α) (n : ℕ) :
    ∃ M > 0, ∀ {x : ℝ}, 0 < x → |laguerreWaveFun α n x| ≤ M := by
  obtain ⟨R, hR_lt⟩ := Filter.eventually_atTop.mp
    ((tendsto_laguerreWaveFun_atTop α n).eventually (Metric.ball_mem_nhds 0 zero_lt_one))
  let R' : ℝ := max R 1
  have hcont : ContinuousOn (fun x : ℝ ↦ |laguerreWaveFun α n x|) (Set.Icc 0 R') := by
    have hfun : (fun x : ℝ ↦ |laguerreWaveFun α n x|) =
        fun x : ℝ ↦ |Real.sqrt ((n ! : ℝ) / Real.Gamma (n + α + 1)) *
          x ^ (α / 2) * Real.exp (-x / 2) * (genLaguerre ℝ α n).eval x| := rfl
    rw [hfun]
    exact (((continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity))).mul
      (Real.continuous_exp.comp (continuous_neg.div_const 2))).mul
      (genLaguerre ℝ α n).continuous).abs.continuousOn
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max (|M₀| + 1) 1, by positivity, fun {x} hx0 ↦ ?_⟩
  rcases le_or_gt x R' with hxR | hxR
  · have hb := hM₀ x ⟨hx0.le, hxR⟩
    rw [Real.norm_eq_abs, abs_abs] at hb
    exact hb.trans ((le_abs_self M₀).trans (by linarith [le_max_left (|M₀| + 1) 1]))
  · have hx_ge_R : R ≤ x := (le_max_left R 1).trans hxR.le
    have hlt := hR_lt x hx_ge_R
    rw [Real.dist_eq, sub_zero] at hlt
    exact hlt.le.trans (le_max_right (|M₀| + 1) 1)

private def sturmQ (α : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ((2 * (n : ℝ) + α + 1) / 2) * t - t ^ 2 / 4 - α ^ 2 / 4

private lemma hasDerivAt_sturmQ (α : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (sturmQ α n) (((2 * (n : ℝ) + α + 1) - t) / 2) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ ((2 * (n : ℝ) + α + 1) / 2) * s - s ^ 2 / 4 - α ^ 2 / 4)
      (((2 * (n : ℝ) + α + 1) / 2) * 1 - ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 4) t :=
    HasDerivAt.sub_const (α ^ 2 / 4)
      (HasDerivAt.sub (HasDerivAt.const_mul ((2 * (n : ℝ) + α + 1) / 2) (hasDerivAt_id' t))
        (HasDerivAt.div_const (hasDerivAt_pow 2 t) 4))
  refine h1.congr_deriv ?_
  norm_num
  ring

private lemma hasDerivAt_sq_laguerreWaveFun (α : ℝ) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ laguerreWaveFun α n s ^ 2)
      (2 * laguerreWaveFun α n t * laguerreWaveDeriv α n t) t := by
  have hd := HasDerivAt.pow (@hasDerivAt_laguerreWaveFun α n t ht) 2
  refine hd.congr_deriv ?_
  norm_num

private lemma hasDerivAt_sq_mul_laguerreWaveDeriv (α : ℝ) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ (s * laguerreWaveDeriv α n s) ^ 2)
      (2 * (t * laguerreWaveDeriv α n t) *
        (-((n : ℝ) + (α + 1) / 2 - t / 4 - α ^ 2 / (4 * t)) * laguerreWaveFun α n t)) t := by
  have hd := HasDerivAt.pow (@hasDerivAt_mul_laguerreWaveDeriv α n t ht) 2
  refine hd.congr_deriv ?_
  norm_num

private lemma sturmQ_eq_mul (α : ℝ) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    t * ((n : ℝ) + (α + 1) / 2 - t / 4 - α ^ 2 / (4 * t)) = sturmQ α n t := by
  dsimp [sturmQ]
  field_simp [ht.ne']
  ring

private lemma hasDerivAt_sturmH (α : ℝ) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ s * laguerreWaveDeriv α n s * laguerreWaveFun α n s)
      (t * laguerreWaveDeriv α n t ^ 2 - (sturmQ α n t / t) * laguerreWaveFun α n t ^ 2) t := by
  have hd := (@hasDerivAt_mul_laguerreWaveDeriv α n t ht).mul (@hasDerivAt_laguerreWaveFun α n t ht)
  refine hd.congr_deriv ?_
  have htQ_eq := sturmQ_eq_mul α n ht
  have htne : t ≠ 0 := ht.ne'
  calc -((n : ℝ) + (α + 1) / 2 - t / 4 - α ^ 2 / (4 * t)) * laguerreWaveFun α n t *
        laguerreWaveFun α n t + (t * laguerreWaveDeriv α n t) * laguerreWaveDeriv α n t
      = t * laguerreWaveDeriv α n t ^ 2 -
          ((t * ((n : ℝ) + (α + 1) / 2 - t / 4 - α ^ 2 / (4 * t))) / t) *
            laguerreWaveFun α n t ^ 2 := by field_simp [htne]; ring
    _ = t * laguerreWaveDeriv α n t ^ 2 - (sturmQ α n t / t) * laguerreWaveFun α n t ^ 2 := by
        rw [htQ_eq]

private lemma sturmH_nonpos_of_sturmQ_nonpos (α : ℝ) (n : ℕ) {tplus : ℝ} (htplus_pos : 0 < tplus)
    (hQ_nonpos : ∀ s : ℝ, tplus ≤ s → sturmQ α n s ≤ 0) {t : ℝ} (ht : tplus ≤ t) :
    t * laguerreWaveDeriv α n t * laguerreWaveFun α n t ≤ 0 := by
  let H : ℝ → ℝ := fun s ↦ s * laguerreWaveDeriv α n s * laguerreWaveFun α n s
  have hH_mono : MonotoneOn H (Set.Ici tplus) :=
    monotoneOn_of_deriv_nonneg (convex_Ici tplus)
      (fun s hs ↦
        (hasDerivAt_sturmH α n (lt_of_lt_of_le htplus_pos hs)).continuousAt.continuousWithinAt)
      (fun s hs ↦ by
        rw [interior_Ici] at hs
        exact (hasDerivAt_sturmH α n
          (lt_trans htplus_pos hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [interior_Ici] at hs
        have hs_pos : 0 < s := lt_trans htplus_pos hs
        rw [(hasDerivAt_sturmH α n hs_pos).deriv]
        have h1 : 0 ≤ s * laguerreWaveDeriv α n s ^ 2 := by positivity
        have h2 : (sturmQ α n s / s) * laguerreWaveFun α n s ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg
            (div_nonpos_of_nonpos_of_nonneg (hQ_nonpos s (le_of_lt hs)) hs_pos.le) (sq_nonneg _)
        linarith)
  have hH_tendsto : Filter.Tendsto H Filter.atTop (nhds 0) := by
    simpa only [H, mul_zero] using
      (tendsto_mul_laguerreWaveDeriv_atTop α n).mul (tendsto_laguerreWaveFun_atTop α n)
  by_contra hpos
  push Not at hpos
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (hH_tendsto.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < H t / 2)))
  let s₀ : ℝ := max t M
  have h1 := hH_mono (Set.mem_Ici.mpr ht)
    (Set.mem_Ici.mpr (ht.trans (le_max_left t M))) (le_max_left t M)
  have h2 := hM s₀ (le_max_right t M)
  linarith

private lemma sturm_mid_interval_bound {α : ℝ} (hα : 0 ≤ α) (n : ℕ)
    {tstar tmid tplus D₁ : ℝ} (htstar_pos : 0 < tstar)
    (htmid_eq : tmid = (3 / 2 : ℝ) * tstar) (htmid_lt : tmid < tplus)
    (hφ_mid : laguerreWaveFun α n tmid ^ 2 ≤ D₁)
    (hH_mid : |tmid * laguerreWaveDeriv α n tmid * laguerreWaveFun α n tmid| ≤
      Real.sqrt (3 / 16) * D₁ * tstar)
    (hH_tplus : tplus * laguerreWaveDeriv α n tplus * laguerreWaveFun α n tplus ≤ 0)
    (hQ_bound : ∀ s ∈ Set.Icc tmid tplus, sturmQ α n s ≤ (1 / 8 : ℝ) * tstar * s) :
    ∀ t ∈ Set.Icc tmid tplus,
      laguerreWaveFun α n t ^ 2 ≤ D₁ + 1 + (2 / 3 : ℝ) * (Real.sqrt (3 / 16) * D₁ + 1 / 8) := by
  have htmid_pos : 0 < tmid := by linarith
  have hcont_φ : Continuous (laguerreWaveFun α n) := by
    unfold laguerreWaveFun
    exact (((continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity))).mul
      (Real.continuous_exp.comp (continuous_neg.div_const 2))).mul
      (genLaguerre ℝ α n).continuous)
  have hcont_φ' : ContinuousOn (laguerreWaveDeriv α n) (Set.Icc tmid tplus) := by
    unfold laguerreWaveDeriv
    refine (((continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity))).mul
      (Real.continuous_exp.comp (continuous_neg.div_const 2))).continuousOn.mul ?_)
    refine ((((continuousOn_const.div (continuousOn_const.mul continuousOn_id)
      fun s (hs : s ∈ Set.Icc tmid tplus) ↦
        mul_ne_zero two_ne_zero (lt_of_lt_of_le htmid_pos hs.1).ne').sub continuousOn_const).mul
      (genLaguerre ℝ α n).continuousOn).add (genLaguerre ℝ α n).derivative.continuousOn)
  have hcont_tQ : Continuous (sturmQ α n) := by unfold sturmQ; fun_prop
  have hcont_Q_div : ContinuousOn
      (fun s : ℝ ↦ (sturmQ α n s / s) * laguerreWaveFun α n s ^ 2) (Set.Icc tmid tplus) :=
    ((hcont_tQ.continuousOn.div (continuousOn_id (s := Set.Icc tmid tplus)) fun s hs ↦
      (lt_of_lt_of_le htmid_pos hs.1).ne').mul (hcont_φ.continuousOn.pow 2))
  have hcont_H_deriv : ContinuousOn
      (fun s : ℝ ↦ s * laguerreWaveDeriv α n s ^ 2 -
        (sturmQ α n s / s) * laguerreWaveFun α n s ^ 2) (Set.Icc tmid tplus) :=
    (continuousOn_id.mul (hcont_φ'.pow 2)).sub hcont_Q_div
  have hftc_H : ∫ s in tmid..tplus,
      (s * laguerreWaveDeriv α n s ^ 2 - (sturmQ α n s / s) * laguerreWaveFun α n s ^ 2) =
      tplus * laguerreWaveDeriv α n tplus * laguerreWaveFun α n tplus -
        tmid * laguerreWaveDeriv α n tmid * laguerreWaveFun α n tmid := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ s * laguerreWaveDeriv α n s * laguerreWaveFun α n s)
      (fun s hs ↦ ?_) ?_
    · rw [Set.uIcc_of_le htmid_lt.le] at hs
      exact hasDerivAt_sturmH α n (lt_of_lt_of_le htmid_pos hs.1)
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le htmid_lt.le]
      exact hcont_H_deriv.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint_φ_sq : ∫ s in tmid..tplus, laguerreWaveFun α n s ^ 2 ≤ 1 := by
    rw [intervalIntegral.integral_of_le htmid_lt.le, ← integral_sq_laguerreWaveFun_eq_one hα n]
    refine setIntegral_mono_set ?_ (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (ae_of_all _ fun s hs ↦ lt_trans htmid_pos hs.1)
    have hint_poly := integrableOn_poly_mul_laguerreWeight (by linarith : -1 < α)
      (genLaguerre ℝ α n * genLaguerre ℝ α n)
    set c : ℝ := Real.sqrt ((n ! : ℝ) / Real.Gamma (n + α + 1))
    refine IntegrableOn.congr_fun (hint_poly.const_mul (c ^ 2))
      (fun s (hs : 0 < s) ↦ ?_) measurableSet_Ioi
    unfold laguerreWaveFun
    have hpow : (s ^ (α / 2)) ^ 2 = s ^ α := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]; congr 1; ring
    have hexp : Real.exp (-s / 2) ^ 2 = Real.exp (-s) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    simp only [eval_mul]
    calc c ^ 2 * ((genLaguerre ℝ α n).eval s * (genLaguerre ℝ α n).eval s *
            (s ^ α * Real.exp (-s)))
        = c ^ 2 * ((genLaguerre ℝ α n).eval s * (genLaguerre ℝ α n).eval s *
            ((s ^ (α / 2)) ^ 2 * Real.exp (-s / 2) ^ 2)) := by rw [hpow, hexp]
      _ = (c * s ^ (α / 2) * Real.exp (-s / 2) * (genLaguerre ℝ α n).eval s) ^ 2 := by ring
  have hint_deriv_sq : ∫ s in tmid..tplus, laguerreWaveDeriv α n s ^ 2 ≤
      (2 / 3 : ℝ) * (Real.sqrt (3 / 16) * D₁ + 1 / 8) := by
    have hint1 : IntervalIntegrable (fun s : ℝ ↦ s * laguerreWaveDeriv α n s ^ 2)
        volume tmid tplus := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le htmid_lt.le]
      exact IntegrableOn.mono_set
        (continuousOn_id.mul (hcont_φ'.pow 2)).integrableOn_Icc Set.Ioc_subset_Icc_self
    have hint2 : IntervalIntegrable (fun s : ℝ ↦ (sturmQ α n s / s) * laguerreWaveFun α n s ^ 2)
        volume tmid tplus := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le htmid_lt.le]
      exact hcont_Q_div.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hsub := intervalIntegral.integral_sub hint1 hint2
    rw [hftc_H] at hsub
    have hHmid_le : -(tmid * laguerreWaveDeriv α n tmid * laguerreWaveFun α n tmid) ≤
        Real.sqrt (3 / 16) * D₁ * tstar := by
      linarith [abs_le.mp hH_mid]
    have htQ_div_le : ∫ s in tmid..tplus, (sturmQ α n s / s) * laguerreWaveFun α n s ^ 2 ≤
        (1 / 8 : ℝ) * tstar := by
      calc ∫ s in tmid..tplus, (sturmQ α n s / s) * laguerreWaveFun α n s ^ 2
          ≤ ∫ s in tmid..tplus, ((1 / 8 : ℝ) * tstar) * laguerreWaveFun α n s ^ 2 := by
            refine intervalIntegral.integral_mono_on htmid_lt.le hint2
              ((intervalIntegrable_iff_integrableOn_Ioc_of_le htmid_lt.le).mpr
                (IntegrableOn.mono_set
                  ((hcont_φ.continuousOn.pow 2).const_mul _).integrableOn_Icc
                  Set.Ioc_subset_Icc_self)) fun s hs ↦ ?_
            have hs_pos : 0 < s := lt_of_lt_of_le htmid_pos hs.1
            exact mul_le_mul_of_nonneg_right
              ((div_le_iff₀ hs_pos).mpr (hQ_bound s hs)) (sq_nonneg _)
        _ = ((1 / 8 : ℝ) * tstar) * ∫ s in tmid..tplus, laguerreWaveFun α n s ^ 2 :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ ((1 / 8 : ℝ) * tstar) * 1 :=
            mul_le_mul_of_nonneg_left hint_φ_sq (by positivity)
        _ = (1 / 8 : ℝ) * tstar := mul_one _
    have hs_mul_le : tmid * ∫ s in tmid..tplus, laguerreWaveDeriv α n s ^ 2 ≤
        ∫ s in tmid..tplus, s * laguerreWaveDeriv α n s ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on htmid_lt.le
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le htmid_lt.le).mpr
          (IntegrableOn.mono_set
            ((hcont_φ'.pow 2).const_mul tmid).integrableOn_Icc Set.Ioc_subset_Icc_self))
        hint1 fun s hs ↦ mul_le_mul_of_nonneg_right hs.1 (sq_nonneg _)
    have hcomb : ((3 / 2 : ℝ) * tstar) * ∫ s in tmid..tplus, laguerreWaveDeriv α n s ^ 2 ≤
        (Real.sqrt (3 / 16) * D₁ + 1 / 8) * tstar := by
      rw [← htmid_eq]; linarith
    have hmul_div : ((3 / 2 : ℝ) * ∫ s in tmid..tplus, laguerreWaveDeriv α n s ^ 2) * tstar ≤
        (Real.sqrt (3 / 16) * D₁ + 1 / 8) * tstar := by linarith
    have hdiv32 := le_of_mul_le_mul_right hmul_div htstar_pos
    linarith
  intro t ht
  have hftc_sq : ∫ s in tmid..t, 2 * laguerreWaveFun α n s * laguerreWaveDeriv α n s =
      laguerreWaveFun α n t ^ 2 - laguerreWaveFun α n tmid ^ 2 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ laguerreWaveFun α n s ^ 2) (fun s hs ↦ ?_) ?_
    · rw [Set.uIcc_of_le ht.1] at hs
      exact hasDerivAt_sq_laguerreWaveFun α n (lt_of_lt_of_le htmid_pos hs.1)
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
      exact IntegrableOn.mono_set
        (((hcont_φ.continuousOn.const_mul 2).mul hcont_φ').mono
          (Set.Icc_subset_Icc_right ht.2)).integrableOn_Icc Set.Ioc_subset_Icc_self
  have hamgm : ∫ s in tmid..t, 2 * laguerreWaveFun α n s * laguerreWaveDeriv α n s ≤
      ∫ s in tmid..tplus, (laguerreWaveFun α n s ^ 2 + laguerreWaveDeriv α n s ^ 2) := by
    have hint_a : IntervalIntegrable
        (fun s : ℝ ↦ 2 * laguerreWaveFun α n s * laguerreWaveDeriv α n s) volume tmid t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
      exact IntegrableOn.mono_set
        (((hcont_φ.continuousOn.const_mul 2).mul hcont_φ').mono
          (Set.Icc_subset_Icc_right ht.2)).integrableOn_Icc Set.Ioc_subset_Icc_self
    have hint_b : IntervalIntegrable
        (fun s : ℝ ↦ laguerreWaveFun α n s ^ 2 + laguerreWaveDeriv α n s ^ 2) volume tmid t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
      exact IntegrableOn.mono_set
        (((hcont_φ.continuousOn.pow 2).add (hcont_φ'.pow 2)).mono
          (Set.Icc_subset_Icc_right ht.2)).integrableOn_Icc Set.Ioc_subset_Icc_self
    have hstep1 : ∫ s in tmid..t, 2 * laguerreWaveFun α n s * laguerreWaveDeriv α n s ≤
        ∫ s in tmid..t, (laguerreWaveFun α n s ^ 2 + laguerreWaveDeriv α n s ^ 2) :=
      intervalIntegral.integral_mono_on ht.1 hint_a hint_b fun s _ ↦
        two_mul_le_add_sq (laguerreWaveFun α n s) (laguerreWaveDeriv α n s)
    have hstep2 : ∫ s in tmid..t, (laguerreWaveFun α n s ^ 2 + laguerreWaveDeriv α n s ^ 2) ≤
        ∫ s in tmid..tplus, (laguerreWaveFun α n s ^ 2 + laguerreWaveDeriv α n s ^ 2) := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le htmid_lt.le]
      refine setIntegral_mono_set ?_ (Filter.Eventually.of_forall fun _ ↦ by positivity)
        (ae_of_all _ fun s hs ↦ ⟨hs.1, hs.2.trans ht.2⟩)
      exact IntegrableOn.mono_set
        ((hcont_φ.continuousOn.pow 2).add (hcont_φ'.pow 2)).integrableOn_Icc Set.Ioc_subset_Icc_self
    exact hstep1.trans hstep2
  have hsplit_sum : ∫ s in tmid..tplus, (laguerreWaveFun α n s ^ 2 + laguerreWaveDeriv α n s ^ 2) =
      (∫ s in tmid..tplus, laguerreWaveFun α n s ^ 2) +
        (∫ s in tmid..tplus, laguerreWaveDeriv α n s ^ 2) := by
    refine intervalIntegral.integral_add ?_ ?_
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le htmid_lt.le]
      exact IntegrableOn.mono_set
        (hcont_φ.continuousOn.pow 2).integrableOn_Icc Set.Ioc_subset_Icc_self
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le htmid_lt.le]
      exact IntegrableOn.mono_set (hcont_φ'.pow 2).integrableOn_Icc Set.Ioc_subset_Icc_self
  have hdiff_le : laguerreWaveFun α n t ^ 2 - laguerreWaveFun α n tmid ^ 2 ≤
      1 + (2 / 3 : ℝ) * (Real.sqrt (3 / 16) * D₁ + 1 / 8) := by
    linarith [hftc_sq, hamgm, hsplit_sum, hint_φ_sq, hint_deriv_sq]
  linarith [hdiff_le, hφ_mid]

private def waveBoundA0 (α : ℝ) : ℝ :=
  ((α ^ 2 + 1) ^ (α / 2) * Real.exp ((α ^ 2 + 1) / 2)) / Real.Gamma (α + 1)

private def waveBoundB0 (α : ℝ) : ℝ :=
  (α / 2 + (α ^ 2 + 1)) * waveBoundA0 α

private def waveBoundF0 (α : ℝ) : ℝ :=
  waveBoundA0 α ^ 2 + (16 / 3) * waveBoundB0 α ^ 2

private def waveBoundD1 (α : ℝ) : ℝ :=
  2 * waveBoundF0 α

private def waveBoundE1 (α : ℝ) : ℝ :=
  waveBoundD1 α + 1 + (2 / 3 : ℝ) * (Real.sqrt (3 / 16) * waveBoundD1 α + 1 / 8)

private lemma waveBoundA0_pos {α : ℝ} (hα : 0 ≤ α) : 0 < waveBoundA0 α := by
  unfold waveBoundA0
  have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  positivity

private lemma waveBoundF0_nonneg {α : ℝ} (_hα : 0 ≤ α) : 0 ≤ waveBoundF0 α := by
  unfold waveBoundF0
  positivity

private lemma waveBoundD1_pos {α : ℝ} (hα : 0 ≤ α) : 0 < waveBoundD1 α := by
  have hA := waveBoundA0_pos hα
  unfold waveBoundD1 waveBoundF0
  positivity

private lemma sturm_left_and_mid_bound {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (hn : ⌈α ^ 2 + 1⌉₊ ≤ n) :
    let tstar : ℝ := 2 * (n : ℝ) + α + 1
    let t0 : ℝ := (α ^ 2 + 1) / tstar
    let tmid : ℝ := (3 / 2 : ℝ) * tstar
    (∀ t ∈ Set.Icc t0 tstar, laguerreWaveFun α n t ^ 2 ≤ waveBoundF0 α) ∧
    (∀ t ∈ Set.Icc tstar tmid, laguerreWaveFun α n t ^ 2 ≤ waveBoundD1 α) ∧
    (|tmid * laguerreWaveDeriv α n tmid * laguerreWaveFun α n tmid| ≤
      Real.sqrt (3 / 16) * waveBoundD1 α * tstar) := by
  intro tstar t0 tmid
  have hn1 : 1 ≤ n :=
    (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne').trans hn
  have hn_ge : α ^ 2 + 1 ≤ (n : ℝ) := Nat.ceil_le.mp hn
  have htstar_ge : 2 * (α ^ 2 + 1) + α + 1 ≤ tstar := by dsimp [tstar]; linarith
  have htstar_pos : 0 < tstar := by positivity
  have ht0_pos : 0 < t0 := by positivity
  have ht0_lt_tstar : t0 < tstar := by
    rw [div_lt_iff₀ htstar_pos]
    nlinarith
  have htQ_t0 : 3 / 16 ≤ sturmQ α n t0 := by
    dsimp [sturmQ, t0, tstar]
    have hdiv : α ^ 2 + 1 ≤ (2 * (n : ℝ) + α + 1) / 2 := by linarith
    have hsq : ((α ^ 2 + 1) / (2 * (n : ℝ) + α + 1)) ^ 2 ≤ 1 / 4 := by
      rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos htstar_pos) (by norm_num)]
      nlinarith [sq_nonneg α]
    have hmul : ((2 * (n : ℝ) + α + 1) / 2) * ((α ^ 2 + 1) / (2 * (n : ℝ) + α + 1)) =
        (α ^ 2 + 1) / 2 := by
      field_simp [htstar_pos.ne']
    linarith [sq_nonneg α]
  have htQ_mono_left : MonotoneOn (sturmQ α n) (Set.Icc t0 tstar) :=
    monotoneOn_of_deriv_nonneg (convex_Icc t0 tstar)
      (fun t _ ↦ (hasDerivAt_sturmQ α n t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hasDerivAt_sturmQ α n t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        rw [(hasDerivAt_sturmQ α n t).deriv]
        dsimp [tstar] at ht
        linarith [ht.2])
  have htQ_ge_left : ∀ t ∈ Set.Icc t0 tstar, 3 / 16 ≤ sturmQ α n t := fun t ht ↦
    htQ_t0.trans (htQ_mono_left ⟨le_rfl, ht0_lt_tstar.le⟩ ht ht.1)
  let F : ℝ → ℝ :=
    fun t ↦ laguerreWaveFun α n t ^ 2 + (t * laguerreWaveDeriv α n t) ^ 2 / sturmQ α n t
  have hF_deriv : ∀ t ∈ Set.Icc t0 tstar,
      HasDerivAt F
        (-((t * laguerreWaveDeriv α n t) ^ 2 / sturmQ α n t ^ 2) * ((tstar - t) / 2)) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ht0_pos ht.1
    have htQ_pos : 0 < sturmQ α n t := lt_of_lt_of_le (by norm_num) (htQ_ge_left t ht)
    have hd2 := (hasDerivAt_sq_mul_laguerreWaveDeriv α n ht_pos).div (hasDerivAt_sturmQ α n t)
      htQ_pos.ne'
    refine ((hasDerivAt_sq_laguerreWaveFun α n ht_pos).add hd2).congr_deriv ?_
    have htQ_eq := sturmQ_eq_mul α n ht_pos
    have htQ_ne : sturmQ α n t ≠ 0 := htQ_pos.ne'
    dsimp only [tstar]
    calc 2 * laguerreWaveFun α n t * laguerreWaveDeriv α n t +
          (2 * (t * laguerreWaveDeriv α n t) *
            (-((n : ℝ) + (α + 1) / 2 - t / 4 - α ^ 2 / (4 * t)) * laguerreWaveFun α n t) *
              sturmQ α n t -
            (t * laguerreWaveDeriv α n t) ^ 2 * ((2 * (n : ℝ) + α + 1 - t) / 2)) / sturmQ α n t ^ 2
        = 2 * laguerreWaveFun α n t * laguerreWaveDeriv α n t +
          (-2 * laguerreWaveDeriv α n t * laguerreWaveFun α n t *
            (t * ((n : ℝ) + (α + 1) / 2 - t / 4 - α ^ 2 / (4 * t))) * sturmQ α n t -
            (t * laguerreWaveDeriv α n t) ^ 2 * ((2 * (n : ℝ) + α + 1 - t) / 2)) /
              sturmQ α n t ^ 2 := by ring
      _ = 2 * laguerreWaveFun α n t * laguerreWaveDeriv α n t +
          (-2 * laguerreWaveDeriv α n t * laguerreWaveFun α n t * sturmQ α n t * sturmQ α n t -
            (t * laguerreWaveDeriv α n t) ^ 2 * ((2 * (n : ℝ) + α + 1 - t) / 2)) /
              sturmQ α n t ^ 2 := by rw [htQ_eq]
      _ = -((t * laguerreWaveDeriv α n t) ^ 2 / sturmQ α n t ^ 2) *
            ((2 * (n : ℝ) + α + 1 - t) / 2) := by
          field_simp [htQ_ne]; ring
  have hF_anti : AntitoneOn F (Set.Icc t0 tstar) :=
    antitoneOn_of_deriv_nonpos (convex_Icc t0 tstar)
      (fun t ht ↦ (hF_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (hF_deriv t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        rw [(hF_deriv t ⟨ht.1.le, ht.2.le⟩).deriv]
        have h1 : 0 ≤ (t * laguerreWaveDeriv α n t) ^ 2 / sturmQ α n t ^ 2 := by positivity
        have h2 : 0 ≤ (tstar - t) / 2 := by linarith [ht.2]
        nlinarith)
  have hF_t0 : F t0 ≤ waveBoundF0 α := by
    obtain ⟨hA, hB⟩ := small_x_wave_bounds hα hn1 ht0_pos le_rfl
    have hA_sq : laguerreWaveFun α n t0 ^ 2 ≤ waveBoundA0 α ^ 2 := by
      have habs : |laguerreWaveFun α n t0| ≤ waveBoundA0 α := hA
      nlinarith [sq_abs (laguerreWaveFun α n t0), abs_nonneg (laguerreWaveFun α n t0)]
    have hB_sq : (t0 * laguerreWaveDeriv α n t0) ^ 2 ≤ waveBoundB0 α ^ 2 := by
      have habs : |t0 * laguerreWaveDeriv α n t0| ≤ waveBoundB0 α := hB
      nlinarith [sq_abs (t0 * laguerreWaveDeriv α n t0), abs_nonneg (t0 * laguerreWaveDeriv α n t0)]
    have hdiv : (t0 * laguerreWaveDeriv α n t0) ^ 2 / sturmQ α n t0 ≤
        (16 / 3) * waveBoundB0 α ^ 2 := by
      calc (t0 * laguerreWaveDeriv α n t0) ^ 2 / sturmQ α n t0
          ≤ waveBoundB0 α ^ 2 / (3 / 16) := div_le_div₀ (sq_nonneg _) hB_sq (by norm_num) htQ_t0
        _ = (16 / 3) * waveBoundB0 α ^ 2 := by ring
    dsimp [F]
    rw [waveBoundF0]
    linarith
  have hleft_bound : ∀ t ∈ Set.Icc t0 tstar, laguerreWaveFun α n t ^ 2 ≤ waveBoundF0 α := fun t ht ↦
    (le_add_of_nonneg_right (div_nonneg (sq_nonneg _)
      (le_trans (by norm_num) (htQ_ge_left t ht)))).trans
      ((hF_anti ⟨le_rfl, ht0_lt_tstar.le⟩ ht ht.1).trans hF_t0)
  have htQ_anti_right : AntitoneOn (sturmQ α n) (Set.Ici tstar) :=
    antitoneOn_of_deriv_nonpos (convex_Ici tstar)
      (fun t _ ↦ (hasDerivAt_sturmQ α n t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hasDerivAt_sturmQ α n t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        rw [(hasDerivAt_sturmQ α n t).deriv]
        have hlt : tstar < t := ht
        dsimp [tstar] at hlt
        linarith)
  have htQ_ge_mid : ∀ t ∈ Set.Icc tstar tmid, (1 / 8 : ℝ) * tstar ^ 2 ≤ sturmQ α n t := by
    intro t ht
    have h1 := htQ_anti_right (Set.mem_Ici.mpr ht.1) (Set.mem_Ici.mpr (ht.1.trans ht.2)) ht.2
    have hmid_val : (1 / 8 : ℝ) * tstar ^ 2 ≤ sturmQ α n tmid := by
      have hexp : sturmQ α n tmid = (3 / 16 : ℝ) * tstar ^ 2 - α ^ 2 / 4 := by
        dsimp [sturmQ, tmid, tstar]; ring
      nlinarith [sq_nonneg α]
    exact hmid_val.trans h1
  let G : ℝ → ℝ :=
    fun t ↦ sturmQ α n t * laguerreWaveFun α n t ^ 2 + (t * laguerreWaveDeriv α n t) ^ 2
  have hG_deriv : ∀ t ∈ Set.Icc tstar tmid,
      HasDerivAt G (((tstar - t) / 2) * laguerreWaveFun α n t ^ 2) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le htstar_pos ht.1
    have hd1 := (hasDerivAt_sturmQ α n t).mul (hasDerivAt_sq_laguerreWaveFun α n ht_pos)
    refine (hd1.add (hasDerivAt_sq_mul_laguerreWaveDeriv α n ht_pos)).congr_deriv ?_
    have htQ_eq := sturmQ_eq_mul α n ht_pos
    dsimp only [tstar]
    calc ((2 * (n : ℝ) + α + 1 - t) / 2) * laguerreWaveFun α n t ^ 2 +
          sturmQ α n t * (2 * laguerreWaveFun α n t * laguerreWaveDeriv α n t) +
          2 * (t * laguerreWaveDeriv α n t) *
            (-((n : ℝ) + (α + 1) / 2 - t / 4 - α ^ 2 / (4 * t)) * laguerreWaveFun α n t)
        = ((2 * (n : ℝ) + α + 1 - t) / 2) * laguerreWaveFun α n t ^ 2 +
          sturmQ α n t * (2 * laguerreWaveFun α n t * laguerreWaveDeriv α n t) -
          2 * laguerreWaveDeriv α n t * laguerreWaveFun α n t *
            (t * ((n : ℝ) + (α + 1) / 2 - t / 4 - α ^ 2 / (4 * t))) := by ring
      _ = ((2 * (n : ℝ) + α + 1 - t) / 2) * laguerreWaveFun α n t ^ 2 +
          sturmQ α n t * (2 * laguerreWaveFun α n t * laguerreWaveDeriv α n t) -
          2 * laguerreWaveDeriv α n t * laguerreWaveFun α n t * sturmQ α n t := by rw [htQ_eq]
      _ = ((2 * (n : ℝ) + α + 1 - t) / 2) * laguerreWaveFun α n t ^ 2 := by ring
  have hG_anti : AntitoneOn G (Set.Icc tstar tmid) :=
    antitoneOn_of_deriv_nonpos (convex_Icc tstar tmid)
      (fun t ht ↦ (hG_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (hG_deriv t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        rw [(hG_deriv t ⟨ht.1.le, ht.2.le⟩).deriv]
        have h1 : (tstar - t) / 2 ≤ 0 := by linarith [ht.1]
        nlinarith [sq_nonneg (laguerreWaveFun α n t)])
  have hG_tstar : G tstar ≤ (1 / 4 : ℝ) * tstar ^ 2 * waveBoundF0 α := by
    have htQ_ts_pos : 0 < sturmQ α n tstar :=
      lt_of_lt_of_le (by positivity) (htQ_ge_mid tstar ⟨le_rfl, by dsimp [tmid]; linarith⟩)
    have hF_ts : F tstar ≤ waveBoundF0 α :=
      (hF_anti ⟨le_rfl, ht0_lt_tstar.le⟩ ⟨ht0_lt_tstar.le, le_rfl⟩ ht0_lt_tstar.le).trans hF_t0
    have hG_eq : G tstar = sturmQ α n tstar * F tstar := by
      dsimp [G, F]; field_simp [htQ_ts_pos.ne']
    have htQ_ts_le : sturmQ α n tstar ≤ (1 / 4 : ℝ) * tstar ^ 2 := by
      have hexp : sturmQ α n tstar = (1 / 4 : ℝ) * tstar ^ 2 - α ^ 2 / 4 := by
        dsimp [sturmQ, tstar]; ring
      linarith [sq_nonneg α]
    have hF_ts_nn : 0 ≤ F tstar := by
      dsimp [F]; exact add_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) htQ_ts_pos.le)
    rw [hG_eq]
    exact mul_le_mul htQ_ts_le hF_ts hF_ts_nn (by positivity)
  have hG_le_mid : ∀ t ∈ Set.Icc tstar tmid, G t ≤ (1 / 4 : ℝ) * tstar ^ 2 * waveBoundF0 α :=
    fun t ht ↦ (hG_anti ⟨le_rfl, by dsimp [tmid]; linarith⟩ ht ht.1).trans hG_tstar
  have hmid_bound : ∀ t ∈ Set.Icc tstar tmid, laguerreWaveFun α n t ^ 2 ≤ waveBoundD1 α := by
    intro t ht
    have h1 : ((1 / 8 : ℝ) * tstar ^ 2) * laguerreWaveFun α n t ^ 2 ≤ G t :=
      (mul_le_mul_of_nonneg_right (htQ_ge_mid t ht) (sq_nonneg _)).trans
        (le_add_of_nonneg_right (sq_nonneg _))
    have h2 := h1.trans (hG_le_mid t ht)
    have hts2 : 0 < tstar ^ 2 := sq_pos_of_pos htstar_pos
    rw [waveBoundD1]
    nlinarith
  refine ⟨hleft_bound, hmid_bound, ?_⟩
  have hmid_mem : tmid ∈ Set.Icc tstar tmid := ⟨by dsimp [tmid]; linarith, le_rfl⟩
  have hG_mid := hG_le_mid tmid hmid_mem
  have hφ_mid_sq : laguerreWaveFun α n tmid ^ 2 ≤ waveBoundD1 α := hmid_bound tmid hmid_mem
  have hd_sq : (tmid * laguerreWaveDeriv α n tmid) ^ 2 ≤ (1 / 4 : ℝ) * tstar ^ 2 * waveBoundF0 α :=
    (le_add_of_nonneg_left (mul_nonneg (le_trans (by positivity) (htQ_ge_mid tmid hmid_mem))
      (sq_nonneg _))).trans hG_mid
  have hd_abs : |tmid * laguerreWaveDeriv α n tmid| ≤
      Real.sqrt ((1 / 4 : ℝ) * tstar ^ 2 * waveBoundF0 α) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hd_sq
  have hφ_abs : |laguerreWaveFun α n tmid| ≤ Real.sqrt (waveBoundD1 α) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hφ_mid_sq
  have hF0_nn := waveBoundF0_nonneg hα
  have hD1_pos := waveBoundD1_pos hα
  rw [abs_mul]
  calc |tmid * laguerreWaveDeriv α n tmid| * |laguerreWaveFun α n tmid|
      ≤ Real.sqrt ((1 / 4 : ℝ) * tstar ^ 2 * waveBoundF0 α) * Real.sqrt (waveBoundD1 α) :=
        mul_le_mul hd_abs hφ_abs (abs_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt (((1 / 4 : ℝ) * tstar ^ 2 * waveBoundF0 α) * waveBoundD1 α) :=
        (Real.sqrt_mul (by positivity) _).symm
    _ ≤ Real.sqrt ((3 / 16 : ℝ) * waveBoundD1 α ^ 2 * tstar ^ 2) := by
        apply Real.sqrt_le_sqrt
        have hD1_eq : waveBoundD1 α = 2 * waveBoundF0 α := rfl
        rw [hD1_eq]
        nlinarith [sq_nonneg tstar]
    _ = Real.sqrt (3 / 16) * waveBoundD1 α * tstar := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
          Real.sqrt_sq hD1_pos.le, Real.sqrt_sq htstar_pos.le]

private lemma large_n_wave_bound {α : ℝ} (hα : 0 ≤ α) :
    ∃ C > 0, ∀ {n : ℕ}, ⌈α ^ 2 + 1⌉₊ ≤ n → ∀ {x : ℝ}, 0 < x → |laguerreWaveFun α n x| ≤ C := by
  have hA0_pos := waveBoundA0_pos hα
  have hF0_nn := waveBoundF0_nonneg hα
  have hD1_pos := waveBoundD1_pos hα
  have hF0_le_D1 : waveBoundF0 α ≤ waveBoundD1 α := by
    rw [waveBoundD1]; linarith
  refine ⟨max (Real.sqrt (max (waveBoundD1 α) (waveBoundE1 α))) 1, by positivity,
    fun {n} hn {x} hx0 ↦ ?_⟩
  have hn1 : 1 ≤ n :=
    (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne').trans hn
  have hn_ge : α ^ 2 + 1 ≤ (n : ℝ) := Nat.ceil_le.mp hn
  let tstar : ℝ := 2 * (n : ℝ) + α + 1
  have htstar_ge : 2 * (α ^ 2 + 1) + α + 1 ≤ tstar := by dsimp [tstar]; linarith
  have htstar_pos : 0 < tstar := by positivity
  let t0 : ℝ := (α ^ 2 + 1) / tstar
  let tmid : ℝ := (3 / 2 : ℝ) * tstar
  obtain ⟨hleft_bound, hmid_bound, hH_mid_abs⟩ := sturm_left_and_mid_bound hα hn
  -- Case 1: `0 < x ≤ t0`
  rcases le_or_gt x t0 with hx_t0 | hx_gt_t0
  · obtain ⟨h1, _⟩ := small_x_wave_bounds hα hn1 hx0 hx_t0
    have hF₀ : waveBoundA0 α ≤ Real.sqrt (max (waveBoundD1 α) (waveBoundE1 α)) := by
      have hA_sq : waveBoundA0 α ^ 2 ≤ waveBoundF0 α := by
        rw [waveBoundF0]; exact le_add_of_nonneg_right (by positivity)
      have hA_D : waveBoundA0 α ^ 2 ≤ max (waveBoundD1 α) (waveBoundE1 α) :=
        (hA_sq.trans hF0_le_D1).trans (le_max_left _ _)
      calc waveBoundA0 α = Real.sqrt (waveBoundA0 α ^ 2) := (Real.sqrt_sq hA0_pos.le).symm
        _ ≤ Real.sqrt (max (waveBoundD1 α) (waveBoundE1 α)) := Real.sqrt_le_sqrt hA_D
    exact h1.trans (hF₀.trans (le_max_left _ _))
  -- Case 2: `t0 < x ≤ tstar`
  rcases le_or_gt x tstar with hx_tstar | hx_gt_tstar
  · have hsq : laguerreWaveFun α n x ^ 2 ≤ max (waveBoundD1 α) (waveBoundE1 α) :=
      ((hleft_bound x ⟨hx_gt_t0.le, hx_tstar⟩).trans hF0_le_D1).trans (le_max_left _ _)
    calc |laguerreWaveFun α n x|
        = Real.sqrt (laguerreWaveFun α n x ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (max (waveBoundD1 α) (waveBoundE1 α)) := Real.sqrt_le_sqrt hsq
      _ ≤ max (Real.sqrt (max (waveBoundD1 α) (waveBoundE1 α))) 1 := le_max_left _ _
  -- Case 3: `tstar < x ≤ tmid`
  rcases le_or_gt x tmid with hx_tmid | hx_gt_tmid
  · have hsq : laguerreWaveFun α n x ^ 2 ≤ max (waveBoundD1 α) (waveBoundE1 α) :=
      (hmid_bound x ⟨hx_gt_tstar.le, hx_tmid⟩).trans (le_max_left _ _)
    calc |laguerreWaveFun α n x|
        = Real.sqrt (laguerreWaveFun α n x ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (max (waveBoundD1 α) (waveBoundE1 α)) := Real.sqrt_le_sqrt hsq
      _ ≤ max (Real.sqrt (max (waveBoundD1 α) (waveBoundE1 α))) 1 := le_max_left _ _
  -- Turning point `tplus = tstar + √(tstar^2 - α^2)`
  have htstar_gt_alpha : α < tstar := by nlinarith [sq_nonneg α]
  have hdisc_pos : 0 < tstar ^ 2 - α ^ 2 := by nlinarith [sq_nonneg α]
  let tplus : ℝ := tstar + Real.sqrt (tstar ^ 2 - α ^ 2)
  have htplus_gt : tstar < tplus := by dsimp [tplus]; linarith [Real.sqrt_pos.mpr hdisc_pos]
  have htmid_lt_tplus : tmid < tplus := by
    have hrt : (1 / 2 : ℝ) * tstar < Real.sqrt (tstar ^ 2 - α ^ 2) := by
      calc (1 / 2 : ℝ) * tstar = Real.sqrt (((1 / 2 : ℝ) * tstar) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
        _ < Real.sqrt (tstar ^ 2 - α ^ 2) :=
            Real.sqrt_lt_sqrt (by positivity) (by nlinarith [sq_nonneg α])
    dsimp [tmid, tplus]; linarith
  have htQ_tplus : sturmQ α n tplus = 0 := by
    have hsq : Real.sqrt (tstar ^ 2 - α ^ 2) ^ 2 = tstar ^ 2 - α ^ 2 := Real.sq_sqrt hdisc_pos.le
    have hexp : sturmQ α n tplus =
        (tstar ^ 2 - (Real.sqrt (tstar ^ 2 - α ^ 2)) ^ 2 - α ^ 2) / 4 := by
      dsimp [sturmQ, tplus, tstar]
      ring
    linarith
  have htQ_anti_right : AntitoneOn (sturmQ α n) (Set.Ici tstar) :=
    antitoneOn_of_deriv_nonpos (convex_Ici tstar)
      (fun t _ ↦ (hasDerivAt_sturmQ α n t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hasDerivAt_sturmQ α n t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        rw [(hasDerivAt_sturmQ α n t).deriv]
        have hlt : tstar < t := ht
        dsimp [tstar] at hlt
        linarith)
  let H : ℝ → ℝ := fun t ↦ t * laguerreWaveDeriv α n t * laguerreWaveFun α n t
  have hH_nonpos_right : ∀ t : ℝ, tplus ≤ t → H t ≤ 0 := fun t ht ↦
    sturmH_nonpos_of_sturmQ_nonpos α n (lt_trans htstar_pos htplus_gt) (fun s hs ↦ by
      rw [← htQ_tplus]
      exact htQ_anti_right (Set.mem_Ici.mpr htplus_gt.le)
        (Set.mem_Ici.mpr (htplus_gt.le.trans hs)) hs) ht
  have hmid_mem : tmid ∈ Set.Icc tstar tmid := ⟨by dsimp [tmid]; linarith, le_rfl⟩
  have hmid_to_tplus : ∀ t ∈ Set.Icc tmid tplus, laguerreWaveFun α n t ^ 2 ≤ waveBoundE1 α :=
    sturm_mid_interval_bound hα n htstar_pos rfl htmid_lt_tplus
      (hmid_bound tmid hmid_mem) hH_mid_abs (hH_nonpos_right tplus le_rfl) fun s hs ↦ by
        have h1 := htQ_anti_right (Set.mem_Ici.mpr (by dsimp [tmid]; linarith : tstar ≤ tmid))
          (Set.mem_Ici.mpr ((by dsimp [tmid]; linarith : tstar ≤ tmid).trans hs.1)) hs.1
        have hmid_eq : sturmQ α n tmid = (3 / 16 : ℝ) * tstar ^ 2 - α ^ 2 / 4 := by
          dsimp [sturmQ, tmid, tstar]; ring
        have hts_s : (3 / 16 : ℝ) * tstar ^ 2 ≤ (1 / 8 : ℝ) * tstar * s := by
          dsimp [tmid] at hs; nlinarith [hs.1]
        linarith [sq_nonneg α]
  -- Case 4: `tmid < x ≤ tplus`
  rcases le_or_gt x tplus with hx_tplus | hx_gt_tplus
  · have hsq : laguerreWaveFun α n x ^ 2 ≤ max (waveBoundD1 α) (waveBoundE1 α) :=
      (hmid_to_tplus x ⟨hx_gt_tmid.le, hx_tplus⟩).trans
        (le_max_right (waveBoundD1 α) (waveBoundE1 α))
    calc |laguerreWaveFun α n x|
        = Real.sqrt (laguerreWaveFun α n x ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (max (waveBoundD1 α) (waveBoundE1 α)) := Real.sqrt_le_sqrt hsq
      _ ≤ max (Real.sqrt (max (waveBoundD1 α) (waveBoundE1 α))) 1 := le_max_left _ _
  -- Case 5: `tplus < x` (where `(φ^2)' = (2 / s) * H(s) ≤ 0`)
  have hsq_anti : AntitoneOn (fun s : ℝ ↦ laguerreWaveFun α n s ^ 2) (Set.Ici tplus) :=
    antitoneOn_of_deriv_nonpos (convex_Ici tplus)
      (fun s hs ↦ (hasDerivAt_sq_laguerreWaveFun α n
        (lt_of_lt_of_le (lt_trans htstar_pos htplus_gt) hs)).continuousAt.continuousWithinAt)
      (fun s hs ↦ by
        rw [interior_Ici] at hs
        exact (hasDerivAt_sq_laguerreWaveFun α n
          (lt_trans (lt_trans htstar_pos htplus_gt) hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [interior_Ici] at hs
        have hs_pos : 0 < s := lt_trans (lt_trans htstar_pos htplus_gt) hs
        rw [(hasDerivAt_sq_laguerreWaveFun α n hs_pos).deriv]
        have hrel : 2 * laguerreWaveFun α n s * laguerreWaveDeriv α n s = (2 / s) * H s := by
          dsimp [H]; field_simp [hs_pos.ne']
        rw [hrel]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hH_nonpos_right s hs.le))
  have hsq_x : laguerreWaveFun α n x ^ 2 ≤ max (waveBoundD1 α) (waveBoundE1 α) :=
    (hsq_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx_gt_tplus.le) hx_gt_tplus.le).trans
      ((hmid_to_tplus tplus ⟨htmid_lt_tplus.le, le_rfl⟩).trans
        (le_max_right (waveBoundD1 α) (waveBoundE1 α)))
  calc |laguerreWaveFun α n x|
      = Real.sqrt (laguerreWaveFun α n x ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (max (waveBoundD1 α) (waveBoundE1 α)) := Real.sqrt_le_sqrt hsq_x
    _ ≤ max (Real.sqrt (max (waveBoundD1 α) (waveBoundE1 α))) 1 := le_max_left _ _

end SonineProof

section PublicBounds

/-- **Muckenhoupt–Szegő uniform supremum bound for orthonormal Laguerre functions**:
for every real `α ≥ 0`, there exists `C > 0` independent of `n` and `x` such that
`|√(n! / Γ(n + α + 1)) * x ^ (α / 2) * exp (-x / 2) * L_n^{(α)}(x)| ≤ C`
for all `n : ℕ` and all `x > 0`. -/
theorem exists_abs_genLaguerre_mul_le {α : ℝ} (hα : 0 ≤ α) :
    ∃ C > 0, ∀ (n : ℕ) {x : ℝ}, 0 < x →
      |Real.sqrt ((n ! : ℝ) / Real.Gamma (n + α + 1)) *
        x ^ (α / 2) * Real.exp (-x / 2) * (genLaguerre ℝ α n).eval x| ≤ C := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := large_n_wave_bound hα
  let N₀ : ℕ := ⌈α ^ 2 + 1⌉₊
  have hex : ∀ k ∈ range N₀, ∃ M > 0, ∀ {x : ℝ}, 0 < x → |laguerreWaveFun α k x| ≤ M :=
    fun k _ ↦ fixed_n_wave_bound hα k
  choose M hM_pos hM using hex
  let C : ℝ := max C₀ ((range N₀).sup' (nonempty_range_iff.mpr
    (Nat.ceil_pos.mpr (by positivity)).ne') fun k ↦ if hk : k ∈ range N₀ then M k hk else 1)
  refine ⟨C, lt_of_lt_of_le hC₀_pos (le_max_left _ _), fun n {x} hx ↦ ?_⟩
  by_cases hn : N₀ ≤ n
  · exact (hC₀ hn hx).trans (le_max_left _ _)
  · push Not at hn
    have hmem : n ∈ range N₀ := mem_range.mpr hn
    have hle : |laguerreWaveFun α n x| ≤
        (range N₀).sup' (nonempty_range_iff.mpr (Nat.ceil_pos.mpr (by positivity)).ne')
          fun k ↦ if hk : k ∈ range N₀ then M k hk else 1 := by
      have h1 : |laguerreWaveFun α n x| ≤ if hk : n ∈ range N₀ then M n hk else 1 := by
        simp only [hmem, ↓reduceDIte]; exact hM n hmem hx
      exact h1.trans (le_sup' (fun k ↦ if hk : k ∈ range N₀ then M k hk else 1) hmem)
    exact hle.trans (le_max_right _ _)

/-- **Uniform supremum bound in `orthonormalLaguerrePoly` / `gammaPDFReal` normalization**:
for every `α ≥ 0`, there exists `C > 0` independent of `n` and `x` such that
`|√(gammaPDFReal (α + 1) 1 x) * (orthonormalLaguerrePoly (α + 1) 1 n).eval x| ≤ C`
for all `n : ℕ` and `x > 0`. -/
theorem exists_abs_orthonormalLaguerrePoly_mul_le {α : ℝ} (hα : 0 ≤ α) :
    ∃ C > 0, ∀ (n : ℕ) {x : ℝ}, 0 < x →
      |Real.sqrt (gammaPDFReal (α + 1) 1 x) *
        (orthonormalLaguerrePoly (α + 1) 1 n).eval x| ≤ C := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_abs_genLaguerre_mul_le hα
  have hG0_pos : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  refine ⟨C₀, hC₀_pos, fun n {x} hx ↦ ?_⟩
  have hch : Ring.choose ((n : ℝ) + (α + 1) - 1) n =
      Real.Gamma ((n : ℝ) + α + 1) / ((n ! : ℝ) * Real.Gamma (α + 1)) := by
    have h := Gamma_add_nat_add_one_div_factorial (by linarith : -1 < α) n
    have hfn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [show α + (n : ℝ) + 1 = (n : ℝ) + α + 1 by ring, show α + (n : ℝ) = (n : ℝ) + α by ring,
      div_eq_iff hfn] at h
    rw [show (n : ℝ) + (α + 1) - 1 = (n : ℝ) + α by ring,
      eq_div_iff (mul_ne_zero hfn hG0_pos.ne')]
    linarith
  have hsqrt_ch : Real.sqrt (Ring.choose ((n : ℝ) + (α + 1) - 1) n) =
      Real.sqrt (Real.Gamma ((n : ℝ) + α + 1) / (n ! : ℝ)) / Real.sqrt (Real.Gamma (α + 1)) := by
    rw [hch, div_mul_eq_div_div, Real.sqrt_div (by positivity)]
  have hpdf : Real.sqrt (gammaPDFReal (α + 1) 1 x) =
      (1 / Real.sqrt (Real.Gamma (α + 1))) * x ^ (α / 2) * Real.exp (-x / 2) := by
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx.le, add_sub_cancel_right, Real.one_rpow,
      one_mul, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_div zero_le_one, Real.sqrt_one]
    have hpow : Real.sqrt (x ^ α) = x ^ (α / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]; congr 1; ring
    have hexp : Real.sqrt (Real.exp (-x)) = Real.exp (-x / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
    rw [hpow, hexp]
  have hid : Real.sqrt (gammaPDFReal (α + 1) 1 x) *
      (orthonormalLaguerrePoly (α + 1) 1 n).eval x =
      (-1 : ℝ) ^ n *
        (Real.sqrt ((n ! : ℝ) / Real.Gamma (n + α + 1)) *
          x ^ (α / 2) * Real.exp (-x / 2) * (genLaguerre ℝ α n).eval x) := by
    rw [hpdf, orthonormalLaguerrePoly_def, hsqrt_ch, eval_mul, eval_C, eval_comp, eval_mul,
      eval_C, eval_X, one_mul, add_sub_cancel_right]
    have hGn_pos : 0 < Real.Gamma ((n : ℝ) + α + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hfn_pos : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr n.factorial_pos
    have hrt_inv : (Real.sqrt (Real.Gamma ((n : ℝ) + α + 1) / (n ! : ℝ)))⁻¹ =
        Real.sqrt ((n ! : ℝ) / Real.Gamma ((n : ℝ) + α + 1)) := by
      rw [← Real.sqrt_inv, inv_div]
    have hrtG : Real.sqrt (Real.Gamma (α + 1)) ≠ 0 := (Real.sqrt_pos.mpr hG0_pos).ne'
    have hrtR : Real.sqrt (Real.Gamma ((n : ℝ) + α + 1) / (n ! : ℝ)) ≠ 0 :=
      (Real.sqrt_pos.mpr (div_pos hGn_pos hfn_pos)).ne'
    rw [← hrt_inv]
    field_simp [hrtG, hrtR]
  rw [hid, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact hC₀ n hx

end PublicBounds

end Polynomial
