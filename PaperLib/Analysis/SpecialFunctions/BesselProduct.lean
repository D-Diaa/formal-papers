/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
public import Mathlib.Analysis.Analytic.Order
public import TauCeti.Analysis.Complex.GrowthOrder

import PaperLib.Analysis.SpecialFunctions.Airy
import PaperLib.NumberTheory.ClassFieldHecke.Chebotarev.HadamardProduct
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Complex.GrowthOrder.Exponential

/-!
# Canonical Hadamard Product, Partial Fractions, and Rayleigh Sums for Bessel Functions

This module develops the entire-function factorization and spectral-sum theory of the Bessel
function of the first kind `J_ν` for all real orders `ν > -1`:

1. **Normalized entire Bessel factor** (`Complex.besselJNormalized` and `Real.besselJNormalized`):
   `F_ν(w) = Γ(ν + 1) * ₀F̃₁(; ν + 1; -w / 4)`, its power series, entire analyticity,
   second-order differential equation `w F_ν''(w) + (ν + 1) F_ν'(w) + (1 / 4) F_ν(w) = 0`,
   real-part compatibility with `Real.besselJOrderReduced`, and growth order `OrderLE F_ν (1 / 2)`.
2. **Complex zero locus via Lommel's integral**: for `ν > -1`, every complex zero of `F_ν` is real,
   strictly positive, simple, and of the form `(j_{ν, k + 1})^2` for a unique `k : ℕ`.
3. **Canonical Hadamard product of genus zero**: reciprocal-power summability
   `∑_k (j_{ν, k + 1})^{-2 m} < ∞` for `m ≥ 1`, the infinite product
   `F_ν(w) = ∏_{k=0}^∞ (1 - w / j_{ν, k + 1}^2)` (both `HasProd` and `tprod` forms), and the
   Laplace-axis specialization at `w = -2 z`.
4. **Logarithmic-derivative partial-fraction and Stieltjes ratio expansions**:
   `F_ν'(w) / F_ν(w) = - ∑_{k=0}^∞ (j_{ν, k + 1}^2 - w)⁻¹` off the zero locus, and the real
   Stieltjes partial-fraction identity for `J_{ν + 1}(1 / x) / J_ν(1 / x)`.
5. **Rayleigh sums and Kishore's recursion**: `Real.besselRayleighSum ν n = ∑_k j_{ν, k + 1}^{-2n}`,
   the power series of `-F_ν'(w) / F_ν(w)` on the disk `‖w‖ < j_{ν, 1}^2`, Kishore's nonlinear
   recursion `σ_n(ν) = (n + ν)⁻¹ ∑_{m=1}^{n-1} σ_m(ν) σ_{n-m}(ν)` for `n ≥ 2`, the closed forms
   `σ_1(ν) = (4 (ν + 1))⁻¹` and `σ_2(ν) = (16 (ν + 1)^2 (ν + 2))⁻¹`, and concrete witnesses at
   `ν = 1 / 2` and the boundary degeneration `ν = -1`.

## Main declarations

* `Complex.besselJNormalized`, `Real.besselJNormalized`, `Complex.besselJNormalized_zero`,
  `Complex.besselJNormalized_ofReal_re`, `Complex.hasSum_besselJNormalized`,
  `Complex.differentiable_besselJNormalized`, `Complex.analyticAt_besselJNormalized`,
  `Complex.besselJNormalized_ode`, `Complex.orderLE_besselJNormalized`: normalized entire Bessel
  factor, ODE, and order-`1 / 2` growth bound.
* `Complex.besselJNormalized_eq_zero_iff`, `Complex.deriv_besselJNormalized_zero_ne_zero`,
  `Complex.analyticOrderAt_besselJNormalized_sq`: complete complex zero locus and simplicity.
* `Real.summable_inv_sq_besselJOrderZero_pow`, `Complex.hasProd_besselJNormalized`,
  `Complex.besselJNormalized_eq_tprod`, `Complex.regularizedHGFun_eq_tprod_laplace`:
  reciprocal-power summability and genus-zero canonical Hadamard product.
* `Complex.hasSum_logDeriv_besselJNormalized`, `Complex.deriv_div_besselJNormalized_eq_neg_tsum`,
  `Real.besselJ_add_one_div_besselJ_eq_tsum`: logarithmic-derivative partial fractions and real
  Stieltjes Bessel-ratio expansion.
* `Real.besselRayleighSum`, `Complex.hasSum_neg_deriv_div_besselJNormalized_besselRayleighSum`,
  `Real.besselRayleighSum_one`, `Real.besselRayleighSum_two`, `Real.besselRayleighSum_rec`,
  `Real.besselRayleighSum_one_half_one`, `Complex.besselJNormalized_neg_one`: Rayleigh sums,
  power-series expansion, Kishore's recursion, and nontriviality / boundary witnesses.
-/

public section

noncomputable section

open Filter Set Metric Bornology Asymptotics MeasureTheory
open scoped Nat Topology Real

/-! ### 1. Normalized entire Bessel factor, ODE, and order-`1 / 2` growth -/

namespace Complex

/-- Normalized entire Bessel factor `F_ν(w) = Γ(ν + 1) * ₀F̃₁(; ν + 1; -w / 4)`, normalized so that
`F_ν(0) = 1` whenever `ν + 1 ∉ -ℕ` (in particular for `Re(ν) > -1`). -/
def besselJNormalized (ν w : ℂ) : ℂ :=
  Gamma (ν + 1) * regularizedHGFun 0 {ν + 1} (-w / 4)

/-- Unfolding formula for `Complex.besselJNormalized`. -/
lemma besselJNormalized_def (ν w : ℂ) :
    besselJNormalized ν w = Gamma (ν + 1) * regularizedHGFun 0 {ν + 1} (-w / 4) := by rfl

/-- Normalization at the origin: `besselJNormalized ν 0 = 1` whenever `ν + 1 ∉ -ℕ`. -/
theorem besselJNormalized_zero {ν : ℂ} (hν : ∀ k : ℕ, ν + 1 ≠ -(k : ℂ)) :
    besselJNormalized ν 0 = 1 := by
  rw [besselJNormalized_def, neg_zero, zero_div, regularizedHGFun_zero,
    regularizedHGFunCoeff_zero_singleton, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero,
    add_zero]
  exact mul_inv_cancel₀ (Gamma_ne_zero hν)

/-- Normalization at the origin for `-1 < ν.re`. -/
@[simp, grind =]
theorem besselJNormalized_zero_of_neg_one_lt {ν : ℂ} (hν : -1 < ν.re) :
    besselJNormalized ν 0 = 1 := by
  refine besselJNormalized_zero fun k hk ↦ ?_
  have hre := congrArg Complex.re hk
  simp only [add_re, one_re, neg_re, natCast_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) k]

/-- Boundary degeneration at `ν = -1`: `besselJNormalized (-1) w = 0` since `Γ(0) = 0`. -/
@[simp, grind =]
theorem besselJNormalized_neg_one (w : ℂ) : besselJNormalized (-1) w = 0 := by
  simp [besselJNormalized_def]

/-- Schwarz reflection for `Complex.besselJNormalized` at a real order `ν : ℝ`. -/
theorem besselJNormalized_conj (ν : ℝ) (w : ℂ) :
    besselJNormalized (ν : ℂ) (starRingEnd ℂ w) = starRingEnd ℂ (besselJNormalized (ν : ℂ) w) := by
  rw [besselJNormalized_def, besselJNormalized_def,
    show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; ring, Gamma_ofReal,
    show -starRingEnd ℂ w / 4 = starRingEnd ℂ (-w / 4) by simp [map_div₀, map_ofNat],
    regularizedHGFun_zero_singleton_ofReal_conj, map_mul, conj_ofReal]

/-- Real-axis value of `Complex.besselJNormalized`: `Im(F_ν(w)) = 0` for `ν, w : ℝ`. -/
@[simp]
theorem besselJNormalized_ofReal_im (ν w : ℝ) :
    (besselJNormalized (ν : ℂ) (w : ℂ)).im = 0 := by
  rw [besselJNormalized_def,
    show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; ring, Gamma_ofReal,
    show -(w : ℂ) / 4 = ((-w / 4 : ℝ) : ℂ) by push_cast; ring,
    mul_im, ofReal_re, ofReal_im, regularizedHGFun_zero_singleton_ofReal_im, mul_zero, zero_mul,
    add_zero]

/-- Real-part bridge connecting `Complex.besselJNormalized` to `Real.besselJOrderReduced`. -/
theorem besselJNormalized_ofReal_re (ν w : ℝ) :
    (besselJNormalized (ν : ℂ) (w : ℂ)).re = Real.Gamma (ν + 1) * Real.besselJOrderReduced ν w := by
  rw [besselJNormalized_def, Real.besselJOrderReduced_def,
    show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; ring, Gamma_ofReal,
    mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]

/-- Power-series expansion of `Complex.besselJNormalized ν w`. -/
theorem hasSum_besselJNormalized (ν w : ℂ) :
    HasSum (fun k : ℕ ↦ Gamma (ν + 1) / (k ! * Gamma (ν + 1 + k)) * (-w / 4) ^ k)
      (besselJNormalized ν w) := by
  rw [besselJNormalized_def]
  refine ((hasSum_regularizedHGFun (a := 0) (b := {ν + 1}) (by simp) (-w / 4)).mul_left
    (Gamma (ν + 1))).congr_fun fun k ↦ ?_
  rw [regularizedHGFunCoeff_zero_singleton]; ring

/-- Entire analyticity of `Complex.besselJNormalized ν` at every `w : ℂ`. -/
@[fun_prop]
theorem analyticAt_besselJNormalized (ν w : ℂ) : AnalyticAt ℂ (besselJNormalized ν) w := by
  have hfun : besselJNormalized ν =
      fun z ↦ Gamma (ν + 1) * regularizedHGFun 0 {ν + 1} (-z / 4) :=
    funext (besselJNormalized_def ν)
  rw [hfun]
  exact analyticAt_const.mul ((analyticAt_regularizedHGFun_zero _).comp
    (analyticAt_id.neg.div analyticAt_const (by norm_num)))

/-- Global complex differentiability of `Complex.besselJNormalized ν`. -/
@[fun_prop]
theorem differentiable_besselJNormalized (ν : ℂ) : Differentiable ℂ (besselJNormalized ν) :=
  fun w ↦ (analyticAt_besselJNormalized ν w).differentiableAt

/-- First derivative of `Complex.besselJNormalized ν`:
`F_ν'(w) = -(Γ(ν + 1) / 4) * ₀F̃₁(; ν + 2; -w / 4)`. -/
theorem hasDerivAt_besselJNormalized (ν w : ℂ) :
    HasDerivAt (besselJNormalized ν)
      (-(Gamma (ν + 1) / 4) * regularizedHGFun 0 {ν + 2} (-w / 4)) w := by
  have hlin : HasDerivAt (fun z : ℂ ↦ -z / 4) (-1 / 4) w := by
    simpa [neg_div] using (hasDerivAt_id' w).neg.div_const (4 : ℂ)
  have hcomp := (hasDerivAt_regularizedHGFun_zero_singleton (ν + 1) (-w / 4)).comp w hlin
  refine ((hcomp.const_mul (Gamma (ν + 1))).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  rw [show ν + 1 + 1 = ν + 2 by ring]; ring

/-- Pointwise derivative formula for `Complex.besselJNormalized ν`. -/
theorem deriv_besselJNormalized (ν w : ℂ) :
    deriv (besselJNormalized ν) w =
      -(Gamma (ν + 1) / 4) * regularizedHGFun 0 {ν + 2} (-w / 4) :=
  (hasDerivAt_besselJNormalized ν w).deriv

/-- Derivative at the origin: `F_ν'(0) = -(4 * (ν + 1))⁻¹` whenever `ν + 1 ∉ -ℕ`. -/
theorem deriv_besselJNormalized_zero {ν : ℂ} (hν : ∀ k : ℕ, ν + 1 ≠ -(k : ℂ)) :
    deriv (besselJNormalized ν) 0 = -(4 * (ν + 1))⁻¹ := by
  have hν1 : ν + 1 ≠ 0 := by simpa using hν 0
  have hG : Gamma (ν + 1) ≠ 0 := Gamma_ne_zero hν
  rw [deriv_besselJNormalized, neg_zero, zero_div, regularizedHGFun_zero,
    regularizedHGFunCoeff_zero_singleton, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero,
    add_zero, show ν + 2 = (ν + 1) + 1 by ring, Gamma_add_one _ hν1]
  field_simp [hG, hν1]

/-- **Second-order differential equation** for `Complex.besselJNormalized ν`:
`w * F_ν''(w) + (ν + 1) * F_ν'(w) + (1 / 4) * F_ν(w) = 0` for all `ν, w : ℂ`. -/
theorem besselJNormalized_ode (ν w : ℂ) :
    w * deriv (deriv (besselJNormalized ν)) w + (ν + 1) * deriv (besselJNormalized ν) w +
      (1 / 4) * besselJNormalized ν w = 0 := by
  have hlin : HasDerivAt (fun z : ℂ ↦ -z / 4) (-1 / 4) w := by
    simpa [neg_div] using (hasDerivAt_id' w).neg.div_const (4 : ℂ)
  have hd2 : HasDerivAt (deriv (besselJNormalized ν))
      ((Gamma (ν + 1) / 16) * regularizedHGFun 0 {ν + 3} (-w / 4)) w := by
    have hcomp := (hasDerivAt_regularizedHGFun_zero_singleton (ν + 2) (-w / 4)).comp w hlin
    refine ((hcomp.const_mul (-(Gamma (ν + 1) / 4))).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ deriv_besselJNormalized ν z)).congr_deriv ?_
    rw [show ν + 2 + 1 = ν + 3 by ring]; ring
  have hcontig := regularizedHGFun_zero_singleton_eq_mul_add_mul (ν + 1) (-w / 4)
  rw [show ν + 1 + 1 = ν + 2 by ring, show ν + 1 + 2 = ν + 3 by ring] at hcontig
  rw [hd2.deriv, deriv_besselJNormalized, besselJNormalized_def, hcontig]
  ring

private lemma factorial_two_mul_le_four_pow_mul_sq (k : ℕ) :
    ((2 * k)! : ℝ) ≤ 4 ^ k * (k ! : ℝ) ^ 2 := by
  have hmul : Nat.choose (2 * k) k * (k ! * k !) = (2 * k)! := by
    have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
    rwa [show 2 * k - k = k by omega, mul_assoc] at h
  have hreal : ((2 * k)! : ℝ) ≤ ((2 ^ (2 * k) * (k ! * k !) : ℕ) : ℝ) := by
    exact_mod_cast hmul ▸ Nat.mul_le_mul_right _ (Nat.choose_le_two_pow (2 * k) k)
  push_cast at hreal
  rwa [show (2 : ℝ) ^ (2 * k) = 4 ^ k by rw [pow_mul]; norm_num, ← sq] at hreal

private lemma factorial_eq_prod_range_add_one (m : ℕ) :
    (m ! : ℝ) = ∏ j ∈ Finset.range m, ((j : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ r ih => rw [Finset.prod_range_succ, ← ih, Nat.factorial_succ]; push_cast; ring

/-- **Growth order `≤ 1 / 2`**: for every real `ν > -1`, `Complex.besselJNormalized (ν : ℂ)` has
order at most `1 / 2` in the sense of `TauCeti.OrderLE`. -/
theorem orderLE_besselJNormalized {ν : ℝ} (hν : -1 < ν) :
    TauCeti.OrderLE (besselJNormalized (ν : ℂ)) (1 / 2) := by
  have hν1_pos : 0 < ν + 1 := by linarith
  have hG1_pos : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos hν1_pos
  set C : ℝ := 1 + (ν + 1)⁻¹
  have hC_pos : 0 < C := by positivity
  have hbound : ∀ w : ℂ, ‖besselJNormalized (ν : ℂ) w‖ ≤ C * Real.exp (2 * Real.sqrt ‖w‖) := by
    intro w
    have hdom_sum : Summable (fun k : ℕ ↦ C * ((2 * Real.sqrt ‖w‖) ^ (2 * k) / ((2 * k)! : ℝ))) :=
      ((Real.summable_pow_div_factorial (2 * Real.sqrt ‖w‖)).comp_injective
        (mul_right_injective₀ two_ne_zero)).mul_left C
    have hterm_le : ∀ k : ℕ,
        ‖Gamma ((ν : ℂ) + 1) / (k ! * Gamma ((ν : ℂ) + 1 + k)) * (-w / 4) ^ k‖ ≤
          C * ((2 * Real.sqrt ‖w‖) ^ (2 * k) / ((2 * k)! : ℝ)) := by
      intro k
      have hGcast : Gamma ((ν : ℂ) + 1) = (Real.Gamma (ν + 1) : ℂ) := by
        rw [show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; ring, Gamma_ofReal]
      have hGkcast : Gamma ((ν : ℂ) + 1 + k) = (Real.Gamma (ν + 1 + k) : ℂ) := by
        rw [show (ν : ℂ) + 1 + k = ((ν + 1 + k : ℝ) : ℂ) by push_cast; ring, Gamma_ofReal]
      have hGk_pos : 0 < Real.Gamma (ν + 1 + k) := Real.Gamma_pos_of_pos (by positivity)
      rw [hGcast, hGkcast, norm_mul, norm_div, norm_mul, norm_pow, norm_div, norm_neg,
        Complex.norm_real, Complex.norm_real, Complex.norm_natCast,
        Real.norm_of_nonneg hG1_pos.le, Real.norm_of_nonneg hGk_pos.le,
        show ‖(4 : ℂ)‖ = 4 by norm_num, div_pow,
        show (2 * Real.sqrt ‖w‖) ^ (2 * k) = 4 ^ k * ‖w‖ ^ k by
          rw [pow_mul, mul_pow, Real.sq_sqrt (norm_nonneg w), show (2 : ℝ) ^ 2 = 4 by norm_num,
            mul_pow]]
      cases k with
      | zero =>
        simp only [Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero, add_zero,
          div_self hG1_pos.ne', pow_zero, div_one, mul_zero, mul_one]
        dsimp only [C]; linarith [inv_pos.mpr hν1_pos]
      | succ m =>
        have hprod_ge : (ν + 1) * (m ! : ℝ) ≤ ∏ j ∈ Finset.range (m + 1), (ν + 1 + j) := by
          rw [Finset.prod_range_succ', Nat.cast_zero, add_zero, mul_comm (ν + 1)]
          refine mul_le_mul_of_nonneg_right ?_ hν1_pos.le
          rw [factorial_eq_prod_range_add_one m]
          exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ by push_cast; linarith
        have hG_ge : (ν + 1) * (m ! : ℝ) * Real.Gamma (ν + 1) ≤
            Real.Gamma (ν + 1 + ((m + 1 : ℕ) : ℝ)) :=
          Real.prod_range_add_mul_Gamma hν1_pos (m + 1) ▸
            mul_le_mul_of_nonneg_right hprod_ge hG1_pos.le
        have hm1_le_pow : ((m + 1 : ℕ) : ℝ) ≤ 4 ^ (m + 1) :=
          le_trans (by exact_mod_cast Nat.lt_two_pow_self.le)
            (by gcongr; norm_num : (2 : ℝ) ^ (m + 1) ≤ _)
        have hquot : (ν + 1) * (m ! : ℝ) ≤
            Real.Gamma (ν + 1 + ((m + 1 : ℕ) : ℝ)) / Real.Gamma (ν + 1) :=
          (le_div_iff₀ hG1_pos).mpr hG_ge
        have hstep : ((m + 1)! : ℝ) ≤
            C * 4 ^ (m + 1) * (Real.Gamma (ν + 1 + ((m + 1 : ℕ) : ℝ)) / Real.Gamma (ν + 1)) := by
          have hC_ge : (ν + 1)⁻¹ ≤ C := by dsimp only [C]; linarith
          calc ((m + 1)! : ℝ) = (ν + 1)⁻¹ * ((m + 1 : ℕ) : ℝ) * ((ν + 1) * (m ! : ℝ)) := by
                rw [Nat.factorial_succ]; push_cast; field_simp [hν1_pos.ne']
            _ ≤ C * 4 ^ (m + 1) *
                  (Real.Gamma (ν + 1 + ((m + 1 : ℕ) : ℝ)) / Real.Gamma (ν + 1)) := by gcongr
        have hfac_bound : ((2 * (m + 1))! : ℝ) * Real.Gamma (ν + 1) ≤
            C * 4 ^ (m + 1) * (((m + 1)! : ℝ) *
              Real.Gamma (ν + 1 + ((m + 1 : ℕ) : ℝ)) * 4 ^ (m + 1)) := by
          have hsq4 : ((2 * (m + 1))! : ℝ) ≤ 4 ^ (m + 1) * (((m + 1)! : ℝ) * ((m + 1)! : ℝ)) := by
            simpa [sq] using factorial_two_mul_le_four_pow_mul_sq (m + 1)
          have h1 : ((2 * (m + 1))! : ℝ) ≤ 4 ^ (m + 1) * (((m + 1)! : ℝ) *
              (C * 4 ^ (m + 1) * (Real.Gamma (ν + 1 + ((m + 1 : ℕ) : ℝ)) /
                Real.Gamma (ν + 1)))) := hsq4.trans (by gcongr)
          have h2 := mul_le_mul_of_nonneg_right h1 hG1_pos.le
          have hsimp : 4 ^ (m + 1) * (((m + 1)! : ℝ) *
              (C * 4 ^ (m + 1) * (Real.Gamma (ν + 1 + ((m + 1 : ℕ) : ℝ)) /
                Real.Gamma (ν + 1)))) * Real.Gamma (ν + 1) =
              C * 4 ^ (m + 1) * (((m + 1)! : ℝ) *
                Real.Gamma (ν + 1 + ((m + 1 : ℕ) : ℝ)) * 4 ^ (m + 1)) := by
            field_simp [hG1_pos.ne']
          linarith
        have hdiv : Real.Gamma (ν + 1) / (((m + 1)! : ℝ) *
              Real.Gamma (ν + 1 + ((m + 1 : ℕ) : ℝ)) * 4 ^ (m + 1)) ≤
            C * 4 ^ (m + 1) / ((2 * (m + 1))! : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        calc Real.Gamma (ν + 1) / (((m + 1)! : ℝ) *
                Real.Gamma (ν + 1 + ((m + 1 : ℕ) : ℝ))) * (‖w‖ ^ (m + 1) / 4 ^ (m + 1))
            = (Real.Gamma (ν + 1) / (((m + 1)! : ℝ) *
                Real.Gamma (ν + 1 + ((m + 1 : ℕ) : ℝ)) * 4 ^ (m + 1))) * ‖w‖ ^ (m + 1) := by ring
          _ ≤ (C * 4 ^ (m + 1) / ((2 * (m + 1))! : ℝ)) * ‖w‖ ^ (m + 1) := by gcongr
          _ = C * (4 ^ (m + 1) * ‖w‖ ^ (m + 1) / ((2 * (m + 1))! : ℝ)) := by ring
    have hnorm_sum := hdom_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
    have hle_exp : ∑' k : ℕ, (2 * Real.sqrt ‖w‖) ^ (2 * k) / ((2 * k)! : ℝ) ≤
        Real.exp (2 * Real.sqrt ‖w‖) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      exact ((Real.summable_pow_div_factorial (2 * Real.sqrt ‖w‖)).comp_injective
        (mul_right_injective₀ two_ne_zero)).tsum_le_tsum_of_inj
        (fun k ↦ 2 * k) (mul_right_injective₀ two_ne_zero)
        (fun _ _ ↦ by positivity) (fun _ ↦ le_rfl)
        (Real.summable_pow_div_factorial (2 * Real.sqrt ‖w‖))
    calc ‖besselJNormalized (ν : ℂ) w‖
        = ‖∑' k : ℕ, Gamma ((ν : ℂ) + 1) / (k ! * Gamma ((ν : ℂ) + 1 + k)) * (-w / 4) ^ k‖ := by
          rw [(hasSum_besselJNormalized (ν : ℂ) w).tsum_eq]
      _ ≤ ∑' k : ℕ, ‖Gamma ((ν : ℂ) + 1) / (k ! * Gamma ((ν : ℂ) + 1 + k)) * (-w / 4) ^ k‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' k : ℕ, C * ((2 * Real.sqrt ‖w‖) ^ (2 * k) / ((2 * k)! : ℝ)) :=
          hnorm_sum.tsum_le_tsum hterm_le hdom_sum
      _ = C * ∑' k : ℕ, (2 * Real.sqrt ‖w‖) ^ (2 * k) / ((2 * k)! : ℝ) := tsum_mul_left
      _ ≤ C * Real.exp (2 * Real.sqrt ‖w‖) := by gcongr
  rw [TauCeti.orderLE_def]
  intro A' hA'
  refine (IsBigO.of_bound C (Eventually.of_forall fun w ↦ ?_)).trans
    (TauCeti.isBigO_exp_mul_norm_rpow 2 hA')
  rw [Real.norm_eq_abs, Real.abs_exp, ← Real.sqrt_eq_rpow]
  exact hbound w

end Complex

namespace Real

/-- Real normalized entire Bessel factor `Real.besselJNormalized ν w = Γ(ν + 1) *
Real.besselJOrderReduced ν w`, agreeing with `(Complex.besselJNormalized ν w).re`. -/
def besselJNormalized (ν w : ℝ) : ℝ :=
  Gamma (ν + 1) * besselJOrderReduced ν w

/-- Unfolding formula for `Real.besselJNormalized`. -/
lemma besselJNormalized_def (ν w : ℝ) :
    besselJNormalized ν w = Gamma (ν + 1) * besselJOrderReduced ν w := by rfl

/-- Real-part identity connecting `Real.besselJNormalized` and `Complex.besselJNormalized`. -/
theorem besselJNormalized_eq_re (ν w : ℝ) :
    besselJNormalized ν w = (Complex.besselJNormalized (ν : ℂ) (w : ℂ)).re :=
  (Complex.besselJNormalized_ofReal_re ν w).symm

/-- Value at the origin: `Real.besselJNormalized ν 0 = 1` for `-1 < ν`. -/
@[simp, grind =]
theorem besselJNormalized_zero {ν : ℝ} (hν : -1 < ν) : besselJNormalized ν 0 = 1 := by
  rw [besselJNormalized_def, besselJOrderReduced_zero]
  exact mul_inv_cancel₀ (Gamma_pos_of_pos (by linarith)).ne'

/-- Boundary degeneration at `ν = -1`: `Real.besselJNormalized (-1) w = 0`. -/
@[simp, grind =]
theorem besselJNormalized_neg_one (w : ℝ) : besselJNormalized (-1) w = 0 := by
  simp [besselJNormalized_def]

/-- Factorization `J_ν(r) = (r / 2)^ν / Γ(ν + 1) * besselJNormalized ν (r^2)` for `-1 < ν`. -/
theorem besselJ_eq_rpow_mul_besselJNormalized {ν : ℝ} (hν : -1 < ν) (r : ℝ) :
    besselJ ν r = (r / 2) ^ ν / Gamma (ν + 1) * besselJNormalized ν (r ^ 2) := by
  have hG : Gamma (ν + 1) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  rw [besselJ_eq_rpow_mul_besselJOrderReduced, besselJNormalized_def]
  field_simp [hG]

end Real

/-! ### 2. Complex zero locus and simplicity via Lommel's integral -/

namespace Complex

private lemma hasDerivAt_besselJNormalized_mul_sq (ν a : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ besselJNormalized ν (a * (t : ℂ) ^ 2))
      (2 * a * (x : ℂ) * deriv (besselJNormalized ν) (a * (x : ℂ) ^ 2)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ a * (t : ℂ) ^ 2) (a * (2 * (x : ℂ))) x :=
    (by simpa using (hasDerivAt_pow 2 (x : ℂ)).comp_ofReal :
      HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2) (2 * (x : ℂ)) x).const_mul a
  exact (((differentiable_besselJNormalized ν _).hasDerivAt).comp x h1).congr_deriv (by ring)

private lemma hasDerivAt_deriv_besselJNormalized_mul_sq (ν a : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ deriv (besselJNormalized ν) (a * (t : ℂ) ^ 2))
      (2 * a * (x : ℂ) * deriv (deriv (besselJNormalized ν)) (a * (x : ℂ) ^ 2)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ a * (t : ℂ) ^ 2) (a * (2 * (x : ℂ))) x :=
    (by simpa using (hasDerivAt_pow 2 (x : ℂ)).comp_ofReal :
      HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2) (2 * (x : ℂ)) x).const_mul a
  have hd : DifferentiableAt ℂ (deriv (besselJNormalized ν)) (a * (x : ℂ) ^ 2) :=
    (analyticAt_besselJNormalized ν _).deriv.differentiableAt
  refine (hd.hasDerivAt.comp x h1).congr_deriv ?_; ring

private lemma hasDerivAt_lommelWronskian (ν : ℝ) (a b : ℂ) {x : ℝ} (hx : 0 < x) :
    let F := besselJNormalized (ν : ℂ)
    let W : ℝ → ℂ := fun t ↦
      ((t ^ (2 * ν + 2) : ℝ) : ℂ) *
        (2 * a * deriv F (a * (t : ℂ) ^ 2) * F (b * (t : ℂ) ^ 2) -
         2 * b * F (a * (t : ℂ) ^ 2) * deriv F (b * (t : ℂ) ^ 2))
    HasDerivAt W
      (((x ^ (2 * ν + 1) : ℝ) : ℂ) * (b - a) * F (a * (x : ℂ) ^ 2) * F (b * (x : ℂ) ^ 2)) x := by
  intro F W
  have hrpow : HasDerivAt (fun t : ℝ ↦ ((t ^ (2 * ν + 2) : ℝ) : ℂ))
      (((2 * ν + 2) * x ^ (2 * ν + 1) : ℝ) : ℂ) x := by
    have h := Real.hasDerivAt_rpow_const (p := 2 * ν + 2) (Or.inl hx.ne')
    rw [show 2 * ν + 2 - 1 = 2 * ν + 1 by ring] at h
    exact h.ofReal_comp
  have hbr : HasDerivAt (fun t : ℝ ↦
      2 * a * deriv F (a * (t : ℂ) ^ 2) * F (b * (t : ℂ) ^ 2) -
      2 * b * F (a * (t : ℂ) ^ 2) * deriv F (b * (t : ℂ) ^ 2))
      ((2 * a * (2 * a * (x : ℂ) * deriv (deriv F) (a * (x : ℂ) ^ 2)) * F (b * (x : ℂ) ^ 2) +
        2 * a * deriv F (a * (x : ℂ) ^ 2) * (2 * b * (x : ℂ) * deriv F (b * (x : ℂ) ^ 2))) -
       (2 * b * (2 * a * (x : ℂ) * deriv F (a * (x : ℂ) ^ 2)) * deriv F (b * (x : ℂ) ^ 2) +
        2 * b * F (a * (x : ℂ) ^ 2) * (2 * b * (x : ℂ) * deriv (deriv F) (b * (x : ℂ) ^ 2)))) x :=
    (((hasDerivAt_deriv_besselJNormalized_mul_sq (ν : ℂ) a x).const_mul (2 * a)).mul
      (hasDerivAt_besselJNormalized_mul_sq (ν : ℂ) b x)).sub
    (((hasDerivAt_besselJNormalized_mul_sq (ν : ℂ) a x).const_mul (2 * b)).mul
      (hasDerivAt_deriv_besselJNormalized_mul_sq (ν : ℂ) b x))
  refine (hrpow.mul hbr).congr_deriv ?_
  have hodeA := besselJNormalized_ode (ν : ℂ) (a * (x : ℂ) ^ 2)
  have hodeB := besselJNormalized_ode (ν : ℂ) (b * (x : ℂ) ^ 2)
  have hxpow : (x ^ (2 * ν + 2) : ℝ) = x ^ (2 * ν + 1) * x := by
    rw [show 2 * ν + 2 = (2 * ν + 1) + 1 by ring, Real.rpow_add_one hx.ne']
  push_cast [hxpow]
  linear_combination 4 * ((x ^ (2 * ν + 1) : ℝ) : ℂ) * a * F (b * (x : ℂ) ^ 2) * hodeA -
    4 * ((x ^ (2 * ν + 1) : ℝ) : ℂ) * b * F (a * (x : ℂ) ^ 2) * hodeB

private lemma im_eq_zero_of_besselJNormalized_eq_zero {ν : ℝ} (hν : -1 < ν) {a : ℂ}
    (ha : besselJNormalized (ν : ℂ) a = 0) : a.im = 0 := by
  let F := besselJNormalized (ν : ℂ)
  let b := starRingEnd ℂ a
  have hb : F b = 0 := by dsimp [F, b]; rw [besselJNormalized_conj, ha, map_zero]
  have hF_cont : Continuous F := (differentiable_besselJNormalized (ν : ℂ)).continuous
  let W : ℝ → ℂ := fun t ↦
    ((t ^ (2 * ν + 2) : ℝ) : ℂ) *
      (2 * a * deriv F (a * (t : ℂ) ^ 2) * F (b * (t : ℂ) ^ 2) -
       2 * b * F (a * (t : ℂ) ^ 2) * deriv F (b * (t : ℂ) ^ 2))
  let g : ℝ → ℂ := fun t ↦
    ((t ^ (2 * ν + 1) : ℝ) : ℂ) * (b - a) * F (a * (t : ℂ) ^ 2) * F (b * (t : ℂ) ^ 2)
  have hW1 : W 1 = 0 := by simp [W, F, ha, hb]
  have hint_g : IntervalIntegrable g volume 0 1 := by
    have hr0 : IntervalIntegrable (fun t : ℝ ↦ t ^ (2 * ν + 1)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hr : IntervalIntegrable (fun t : ℝ ↦ ((t ^ (2 * ν + 1) : ℝ) : ℂ)) volume 0 1 :=
      ⟨hr0.1.ofReal, hr0.2.ofReal⟩
    have hcont : Continuous (fun t : ℝ ↦ (b - a) * F (a * (t : ℂ) ^ 2) * F (b * (t : ℂ) ^ 2)) := by
      fun_prop
    have heq : g = fun t : ℝ ↦
        ((t ^ (2 * ν + 1) : ℝ) : ℂ) * ((b - a) * F (a * (t : ℂ) ^ 2) * F (b * (t : ℂ) ^ 2)) :=
      funext fun _ ↦ by dsimp [g]; ring
    exact heq ▸ hr.mul_continuousOn hcont.continuousOn
  have hftc : ∀ ε : ℝ, 0 < ε → ε < 1 → ∫ t in ε..1, g t = -W ε := fun ε hε0 hε1 ↦ by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := W) (f' := g)
      (fun x hx ↦ hasDerivAt_lommelWronskian ν a b (hε0.trans_le (uIcc_of_le hε1.le ▸ hx).1))
      (hint_g.mono_set (uIcc_subset_uIcc (by simp [hε0.le, hε1.le]) (by simp)))
    rwa [hW1, zero_sub] at h
  have hlim_int : Tendsto (fun ε : ℝ ↦ ∫ t in ε..1, g t) (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..1, g t)) := by
    have hcont : ContinuousOn (fun ε : ℝ ↦ ∫ t in ε..1, g t) (uIcc 0 1) :=
      (intervalIntegral.continuousOn_primitive_interval' hint_g right_mem_uIcc).neg.congr
        fun ε _ ↦ intervalIntegral.integral_symm 1 ε
    refine (hcont 0 left_mem_uIcc).tendsto.mono_left (nhdsWithin_le_iff.mpr ?_)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    exact Set.mem_uIcc.mpr (Or.inl ⟨hx.1.le, hx.2.le⟩)
  have hlim_W : Tendsto (fun ε : ℝ ↦ -W ε) (𝓝[>] 0) (𝓝 0) := by
    have hpow : Tendsto (fun ε : ℝ ↦ ((ε ^ (2 * ν + 2) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have h := (Real.continuousAt_rpow_const 0 (2 * ν + 2) (Or.inr (by linarith))).tendsto
      rw [Real.zero_rpow (by linarith)] at h
      exact ((Complex.continuous_ofReal.tendsto 0).comp h).mono_left nhdsWithin_le_nhds
    have hbr_cont : Continuous (fun t : ℝ ↦
        2 * a * deriv F (a * (t : ℂ) ^ 2) * F (b * (t : ℂ) ^ 2) -
        2 * b * F (a * (t : ℂ) ^ 2) * deriv F (b * (t : ℂ) ^ 2)) := by
      have hdF_cont : Continuous (deriv F) :=
        continuous_iff_continuousAt.mpr fun w ↦
          (analyticAt_besselJNormalized (ν : ℂ) w).deriv.continuousAt
      fun_prop
    have hbr_lim : Tendsto (fun t : ℝ ↦
        2 * a * deriv F (a * (t : ℂ) ^ 2) * F (b * (t : ℂ) ^ 2) -
        2 * b * F (a * (t : ℂ) ^ 2) * deriv F (b * (t : ℂ) ^ 2)) (𝓝[>] 0) (𝓝 _) :=
      (hbr_cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    simpa [W] using (hpow.mul hbr_lim).neg
  have hint_zero : ∫ t in (0 : ℝ)..1, g t = 0 := tendsto_nhds_unique
    (hlim_int.congr' (by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε using hftc ε hε.1 hε.2))
    hlim_W
  have hreal_int : ∫ t in (0 : ℝ)..1, g t =
      (b - a) * (((∫ t in (0 : ℝ)..1, t ^ (2 * ν + 1) * ‖F (a * (t : ℂ) ^ 2)‖ ^ 2) : ℝ) : ℂ) := by
    have hcongr : ∀ t : ℝ,
        g t = (b - a) * (((t ^ (2 * ν + 1) * ‖F (a * (t : ℂ) ^ 2)‖ ^ 2 : ℝ) : ℂ)) := fun t ↦ by
      dsimp only [g, b]
      have hconj : F (starRingEnd ℂ a * (t : ℂ) ^ 2) = starRingEnd ℂ (F (a * (t : ℂ) ^ 2)) := by
        dsimp only [F]
        rw [show starRingEnd ℂ a * (t : ℂ) ^ 2 = starRingEnd ℂ (a * (t : ℂ) ^ 2) by simp,
          besselJNormalized_conj]
      rw [hconj, mul_assoc (((t ^ (2 * ν + 1) : ℝ) : ℂ) * (starRingEnd ℂ a - a)),
        mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; ring
    simp_rw [hcongr]; rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  have hint_pos : 0 < ∫ t in (0 : ℝ)..1, t ^ (2 * ν + 1) * ‖F (a * (t : ℂ) ^ 2)‖ ^ 2 := by
    have hF0 : ‖F (a * ((0 : ℝ) : ℂ) ^ 2)‖ ^ 2 = 1 := by
      have h0 : besselJNormalized (ν : ℂ) 0 = 1 :=
        besselJNormalized_zero_of_neg_one_lt (by simpa using hν)
      simp [F, h0]
    have hcont_norm : Continuous (fun t : ℝ ↦ ‖F (a * (t : ℂ) ^ 2)‖ ^ 2) := by fun_prop
    have hev_half : ∀ᶠ t : ℝ in 𝓝 0, (1 / 2 : ℝ) < ‖F (a * (t : ℂ) ^ 2)‖ ^ 2 :=
      hcont_norm.continuousAt.eventually (by
        dsimp only; rw [hF0]; exact Ioi_mem_nhds (by norm_num))
    obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp hev_half
    set c := min (δ / 2) (1 / 2)
    have hc0 : 0 < c := lt_min (half_pos hδ0) (by norm_num)
    have hc1 : c ≤ 1 := (min_le_right _ _).trans (by norm_num)
    have hc_mem : c ∈ uIcc (0 : ℝ) 1 := Set.mem_uIcc.mpr (Or.inl ⟨hc0.le, hc1⟩)
    have hint_real : IntervalIntegrable (fun t : ℝ ↦ t ^ (2 * ν + 1) * ‖F (a * (t : ℂ) ^ 2)‖ ^ 2)
        volume 0 1 :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_continuousOn
        hcont_norm.continuousOn
    have hge_c : ∫ t in (0 : ℝ)..c, t ^ (2 * ν + 1) * (1 / 2) ≤
        ∫ t in (0 : ℝ)..c, t ^ (2 * ν + 1) * ‖F (a * (t : ℂ) ^ 2)‖ ^ 2 :=
      intervalIntegral.integral_mono_on hc0.le
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_const (1 / 2))
        (hint_real.mono_set (uIcc_subset_uIcc left_mem_uIcc hc_mem)) fun t ht ↦
          mul_le_mul_of_nonneg_left (hδ (by
            rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
            exact ht.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ0)))).le
            (Real.rpow_nonneg ht.1 _)
    have hle_1 : ∫ t in (0 : ℝ)..c, t ^ (2 * ν + 1) * ‖F (a * (t : ℂ) ^ 2)‖ ^ 2 ≤
        ∫ t in (0 : ℝ)..1, t ^ (2 * ν + 1) * ‖F (a * (t : ℂ) ^ 2)‖ ^ 2 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint_real.mono_set (uIcc_subset_uIcc left_mem_uIcc hc_mem))
        (hint_real.mono_set (uIcc_subset_uIcc hc_mem right_mem_uIcc))]
      exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hc1 fun t ht ↦
        mul_nonneg (Real.rpow_nonneg (hc0.le.trans ht.1) _) (sq_nonneg _))
    have hval_c : 0 < ∫ t in (0 : ℝ)..c, t ^ (2 * ν + 1) * (1 / 2) := by
      rw [intervalIntegral.integral_mul_const, integral_rpow (Or.inl (by linarith)),
        Real.zero_rpow (by linarith), sub_zero]
      have : 0 < c ^ (2 * ν + 1 + 1) := Real.rpow_pos_of_pos hc0 _
      have : 0 < 2 * ν + 1 + 1 := by linarith
      positivity
    linarith
  rw [hreal_int] at hint_zero
  have him := congrArg Complex.im
    ((mul_eq_zero.mp hint_zero).resolve_right (ofReal_ne_zero.mpr hint_pos.ne'))
  simp only [b, sub_im, conj_im, zero_im] at him
  linarith

/-- **Complete complex zero locus of `Complex.besselJNormalized`**: for every real `ν > -1` and
`a : ℂ`, `besselJNormalized ν a = 0` if and only if `a = (Real.besselJOrderZero ν (k + 1))^2`
for some `k : ℕ`. -/
theorem besselJNormalized_eq_zero_iff {ν : ℝ} (hν : -1 < ν) (a : ℂ) :
    besselJNormalized (ν : ℂ) a = 0 ↔ ∃ k : ℕ, a = (Real.besselJOrderZero ν (k + 1) : ℂ) ^ 2 := by
  constructor
  · intro ha
    have him : a.im = 0 := im_eq_zero_of_besselJNormalized_eq_zero hν ha
    have ha_eq : a = (a.re : ℂ) := Complex.ext rfl (by simp [him])
    rw [ha_eq] at ha ⊢
    have hG_pos : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hre_pos : 0 < a.re := by
      by_contra! hle
      have hpos_reg : 0 < (regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} ((-a.re / 4 : ℝ) : ℂ)).re :=
        regularizedHGFun_zero_singleton_ofReal_re_pos (by linarith) (by linarith)
      have hF_pos : 0 < (besselJNormalized (ν : ℂ) (a.re : ℂ)).re := by
        rw [besselJNormalized_ofReal_re, Real.besselJOrderReduced_def]
        refine mul_pos hG_pos ?_
        simpa [show ((ν + 1 : ℝ) : ℂ) = (ν : ℂ) + 1 by push_cast; ring,
          show ((-a.re / 4 : ℝ) : ℂ) = -(a.re : ℂ) / 4 by push_cast; ring] using hpos_reg
      rw [ha, zero_re] at hF_pos
      exact hF_pos.false
    set r : ℝ := Real.sqrt a.re
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hre_pos
    have hsq : r ^ 2 = a.re := Real.sq_sqrt hre_pos.le
    have hJ : Real.besselJ ν r = 0 := by
      rw [Real.besselJ_eq_rpow_mul_besselJNormalized hν, Real.besselJNormalized_eq_re, hsq, ha,
        zero_re, mul_zero]
    obtain ⟨m, hm, hrm⟩ := (Real.besselJ_eq_zero_iff_exists_besselJOrderZero hν hr_pos).mp hJ
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact ⟨k, by rw [← hsq, hrm, ofReal_pow]⟩
  · rintro ⟨k, rfl⟩
    have hre :
        (besselJNormalized (ν : ℂ) ((Real.besselJOrderZero ν (k + 1) ^ 2 : ℝ) : ℂ)).re = 0 := by
      rw [← Real.besselJNormalized_eq_re]
      have hJ := Real.besselJ_besselJOrderZero hν (Nat.succ_pos k)
      rw [Real.besselJ_eq_rpow_mul_besselJNormalized hν] at hJ
      have hfac_ne : (Real.besselJOrderZero ν (k + 1) / 2) ^ ν / Real.Gamma (ν + 1) ≠ 0 :=
        div_ne_zero (Real.rpow_pos_of_pos (half_pos
          (Real.besselJOrderZero_pos hν (Nat.succ_pos k))) _).ne'
          (Real.Gamma_pos_of_pos (by linarith)).ne'
      exact (mul_eq_zero.mp hJ).resolve_left hfac_ne
    have him := besselJNormalized_ofReal_im ν (Real.besselJOrderZero ν (k + 1) ^ 2)
    rw [← ofReal_pow]
    exact Complex.ext hre him

/-- Every zero `(j_{ν, k + 1})^2` of `Complex.besselJNormalized (ν : ℂ)` (`ν > -1`) is simple:
its derivative does not vanish there. -/
theorem deriv_besselJNormalized_zero_ne_zero {ν : ℝ} (hν : -1 < ν) (k : ℕ) :
    deriv (besselJNormalized (ν : ℂ)) ((Real.besselJOrderZero ν (k + 1) : ℂ) ^ 2) ≠ 0 := by
  set r : ℝ := Real.besselJOrderZero ν (k + 1)
  have hr : 0 < r := Real.besselJOrderZero_pos hν (Nat.succ_pos k)
  have hF0 : besselJNormalized (ν : ℂ) ((r : ℂ) ^ 2) = 0 :=
    (besselJNormalized_eq_zero_iff hν _).mpr ⟨k, rfl⟩
  have hFr0 : Real.besselJNormalized ν (r ^ 2) = 0 := by
    rw [Real.besselJNormalized_eq_re, ofReal_pow, hF0, zero_re]
  have hpow : HasDerivAt (fun x : ℝ ↦ (x / 2) ^ ν / Real.Gamma (ν + 1))
      (1 / 2 * ν * (r / 2) ^ (ν - 1) / Real.Gamma (ν + 1)) r :=
    (((hasDerivAt_id' r).div_const 2).rpow_const (Or.inl (half_pos hr).ne')).div_const _
  have hF_real : HasDerivAt (fun x : ℝ ↦ Real.besselJNormalized ν (x ^ 2))
      (2 * r * (deriv (besselJNormalized (ν : ℂ)) ((r : ℂ) ^ 2)).re) r := by
    have hc := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r
      (hasDerivAt_besselJNormalized_mul_sq (ν : ℂ) 1 r)
    refine (hc.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
    · simp only [Function.comp_apply, Complex.reCLM_apply, one_mul, ← ofReal_pow,
        ← Real.besselJNormalized_eq_re]
    · simp only [Complex.reCLM_apply, mul_one, one_mul]
      rw [show (2 : ℂ) * (r : ℂ) * deriv (besselJNormalized (ν : ℂ)) ((r : ℂ) ^ 2) =
          ((2 * r : ℝ) : ℂ) * deriv (besselJNormalized (ν : ℂ)) ((r : ℂ) ^ 2) by push_cast; ring,
        re_ofReal_mul]
  have hdJ : HasDerivAt (Real.besselJ ν)
      ((1 / 2 * ν * (r / 2) ^ (ν - 1) / Real.Gamma (ν + 1)) * Real.besselJNormalized ν (r ^ 2) +
        ((r / 2) ^ ν / Real.Gamma (ν + 1)) *
          (2 * r * (deriv (besselJNormalized (ν : ℂ)) ((r : ℂ) ^ 2)).re)) r :=
    (hpow.mul hF_real).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ Real.besselJ_eq_rpow_mul_besselJNormalized hν x)
  have hderiv_val := hdJ.deriv
  rw [hFr0, mul_zero, zero_add] at hderiv_val
  intro hd0
  rw [hd0, zero_re, mul_zero, mul_zero] at hderiv_val
  exact Real.deriv_besselJ_besselJOrderZero_ne_zero hν (Nat.succ_pos k) hderiv_val

/-- Simplicity in terms of `analyticOrderAt`: at every zero `(j_{ν, k + 1})^2` (`ν > -1`),
`Complex.besselJNormalized (ν : ℂ)` vanishes to order `1`. -/
theorem analyticOrderAt_besselJNormalized_sq {ν : ℝ} (hν : -1 < ν) (k : ℕ) :
    analyticOrderAt (besselJNormalized (ν : ℂ)) ((Real.besselJOrderZero ν (k + 1) : ℂ) ^ 2) = 1 :=
  (analyticAt_besselJNormalized (ν : ℂ) _).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    ((besselJNormalized_eq_zero_iff hν _).mpr ⟨k, rfl⟩)
    (deriv_besselJNormalized_zero_ne_zero hν k)

end Complex

/-! ### 3. Reciprocal-power summability and genus-zero canonical Hadamard product -/

namespace Real

private lemma exists_linear_lower_bound_besselJOrderZero {ν : ℝ} (hν : -1 < ν) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, c * ((k : ℝ) + 1) ≤ besselJOrderZero ν (k + 1) := by
  have hstep_ge_half : ∀ {μ : ℝ}, 1 / 2 ≤ μ → ∀ k : ℕ,
      besselJOrderZero μ 1 + (k : ℝ) * π ≤ besselJOrderZero μ (k + 1) := by
    intro μ hμ k
    induction k with
    | zero => simp
    | succ k ih =>
      have hgap := pi_le_besselJOrderZero_succ_sub hμ (Nat.succ_pos k)
      push_cast; linarith
  have hfrom_ge_half : ∀ {μ : ℝ}, 1 / 2 ≤ μ →
      ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, c * ((k : ℝ) + 1) ≤ besselJOrderZero μ (k + 1) := by
    intro μ hμ
    refine ⟨min (besselJOrderZero μ 1) π,
      lt_min (besselJOrderZero_pos (by linarith) le_rfl) pi_pos, fun k ↦ ?_⟩
    have h1 := hstep_ge_half hμ k
    have hc1 : min (besselJOrderZero μ 1) π ≤ besselJOrderZero μ 1 := min_le_left _ _
    have hc2 : min (besselJOrderZero μ 1) π ≤ π := min_le_right _ _
    nlinarith [k.cast_nonneg (α := ℝ)]
  have hlift : ∀ {μ : ℝ}, -1 < μ →
      (∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, c * ((k : ℝ) + 1) ≤ besselJOrderZero (μ + 1) (k + 1)) →
      ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, c * ((k : ℝ) + 1) ≤ besselJOrderZero μ (k + 1) := by
    intro μ hμ ⟨c₁, hc₁, hlin₁⟩
    refine ⟨min (besselJOrderZero μ 1) (c₁ / 2),
      lt_min (besselJOrderZero_pos hμ le_rfl) (half_pos hc₁), fun k ↦ ?_⟩
    cases k with
    | zero =>
      simp only [Nat.cast_zero, zero_add, mul_one]
      exact min_le_left _ _
    | succ m =>
      have hint := (besselJOrderZero_lt_add_one_lt_succ hμ (Nat.succ_pos m)).2
      have h1 := hlin₁ m
      have hc2 : min (besselJOrderZero μ 1) (c₁ / 2) ≤ c₁ / 2 := min_le_right _ _
      push_cast
      nlinarith [m.cast_nonneg (α := ℝ)]
  by_cases h1 : 1 / 2 ≤ ν
  · exact hfrom_ge_half h1
  · by_cases h2 : 1 / 2 ≤ ν + 1
    · exact hlift hν (hfrom_ge_half h2)
    · exact hlift hν (hlift (by linarith) (hfrom_ge_half (by linarith)))

/-- **Reciprocal-power summability of Bessel zeros**: for every real `ν > -1` and integer `m ≥ 1`,
`∑' k, ((j_{ν, k + 1})^2)⁻¹ ^ m` converges. -/
theorem summable_inv_sq_besselJOrderZero_pow {ν : ℝ} (hν : -1 < ν) {m : ℕ} (hm : 1 ≤ m) :
    Summable (fun k : ℕ ↦ ((besselJOrderZero ν (k + 1)) ^ 2)⁻¹ ^ m) := by
  obtain ⟨c, hc, hlin⟩ := exists_linear_lower_bound_besselJOrderZero hν
  have hsum1 : Summable (fun k : ℕ ↦ ((besselJOrderZero ν (k + 1)) ^ 2)⁻¹) := by
    have hp : Summable (fun k : ℕ ↦ (c ^ 2)⁻¹ * (1 / ((k : ℝ) + 1) ^ 2)) := by
      have h := (Real.summable_nat_pow_inv.mpr one_lt_two).comp_injective (add_left_injective 1)
      exact (h.congr fun k ↦ by simp [one_div]).mul_left (c ^ 2)⁻¹
    refine hp.of_nonneg_of_le (fun k ↦ by positivity) fun k ↦ ?_
    have hsq : (c * ((k : ℝ) + 1)) ^ 2 ≤ besselJOrderZero ν (k + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hlin k) 2
    rw [mul_pow] at hsq
    calc (besselJOrderZero ν (k + 1) ^ 2)⁻¹
        ≤ (c ^ 2 * ((k : ℝ) + 1) ^ 2)⁻¹ := inv_anti₀ (by positivity) hsq
      _ = (c ^ 2)⁻¹ * (1 / ((k : ℝ) + 1) ^ 2) := by rw [mul_inv, one_div]
  have hdom : Summable (fun k : ℕ ↦
      ((besselJOrderZero ν 1) ^ 2)⁻¹ ^ (m - 1) * ((besselJOrderZero ν (k + 1)) ^ 2)⁻¹) :=
    hsum1.mul_left _
  refine hdom.of_nonneg_of_le (fun k ↦ by positivity) fun k ↦ ?_
  have h1 : besselJOrderZero ν 1 ≤ besselJOrderZero ν (k + 1) :=
    (strictMono_besselJOrderZero hν).monotone (Nat.succ_pos k)
  have hle : ((besselJOrderZero ν (k + 1)) ^ 2)⁻¹ ≤ ((besselJOrderZero ν 1) ^ 2)⁻¹ :=
    inv_anti₀ (sq_pos_of_pos (besselJOrderZero_pos hν le_rfl))
      (pow_le_pow_left₀ (besselJOrderZero_pos hν le_rfl).le h1 2)
  have hm_split : m = (m - 1) + 1 := by omega
  conv_lhs => rw [hm_split, pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle (m - 1)) (by positivity)

end Real

namespace Complex

private lemma genusZeroProd_hasProdLocallyUniformlyOn {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k)
    (hsum1 : Summable (fun k ↦ (a k)⁻¹)) (R : ℝ) :
    HasProdLocallyUniformlyOn (fun (k : ℕ) (w : ℂ) ↦ 1 - w / (a k : ℂ))
      (fun w : ℂ ↦ ∏' k : ℕ, (1 - w / (a k : ℂ))) (ball (0 : ℂ) R) := by
  have h := (hsum1.mul_left (max R 0)).hasProdLocallyUniformlyOn_nat_one_add (K := ball (0 : ℂ) R)
    (f := fun (k : ℕ) (w : ℂ) ↦ -(w / (a k : ℂ))) isOpen_ball
    (Eventually.of_forall fun k w hw ↦ ?_) fun k ↦ by fun_prop
  · simpa only [← sub_eq_add_neg] using h
  · rw [mem_ball, dist_zero_right] at hw
    rw [norm_neg, norm_div, Complex.norm_real, Real.norm_of_nonneg (ha_pos k).le, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hw.le.trans (le_max_left R 0)) (inv_nonneg.mpr (ha_pos k).le)

private lemma genusZeroProd_multipliable {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k)
    (hsum1 : Summable (fun k ↦ (a k)⁻¹)) (w : ℂ) :
    Multipliable (fun k : ℕ ↦ 1 - w / (a k : ℂ)) := by
  have hsw : Summable (fun k : ℕ ↦ -(w / (a k : ℂ))) :=
    (hsum1.mul_left ‖w‖).of_norm_bounded fun k ↦ by
      rw [norm_neg, norm_div, Complex.norm_real, Real.norm_of_nonneg (ha_pos k).le, div_eq_mul_inv]
  simpa only [← sub_eq_add_neg] using Complex.multipliable_one_add_of_summable hsw

private lemma eq_genusZeroProd_of_hadamard {F : ℂ → ℂ} {a : ℕ → ℝ}
    (hF_diff : Differentiable ℂ F) (hF0 : F 0 = 1) (hF_ord : TauCeti.OrderLE F (1 / 2))
    (hF_neg_ge : ∀ r : ℝ, 0 ≤ r → 1 ≤ ‖F (-(r : ℂ))‖)
    (hlogDeriv_im : (logDeriv F 0).im = 0)
    (ha_pos : ∀ k, 0 < a k) (ha_inj : Function.Injective a)
    (hsum1 : Summable (fun k ↦ (a k)⁻¹))
    (hsum34 : Summable (fun k ↦ (a k) ^ (-(3 / 4 : ℝ))))
    (hF_z1 : ∀ k, analyticOrderAt F (a k : ℂ) = 1)
    (hF_z0 : ∀ z, (∀ k, z ≠ (a k : ℂ)) → analyticOrderAt F z = 0) (w : ℂ) :
    F w = ∏' k : ℕ, (1 - w / (a k : ℂ)) := by
  have hhad := TauCeti.hadamard_factorization_orderLE_one hF_diff
    (hF_ord.mono (by norm_num : (1 / 2 : ℝ) ≤ 1)) (by simp [hF0])
  have hcan_eq : ∀ z : ℂ, TauCeti.canonicalProd (analyticOrderNatAt F) z =
      exp (z * ∑' k : ℕ, ((a k : ℂ)⁻¹)) * ∏' k : ℕ, (1 - z / (a k : ℂ)) := fun z ↦ by
    have hinj : Function.Injective (fun k : ℕ ↦ (a k : ℂ)) := ofReal_injective.comp ha_inj
    have hsupp : Function.mulSupport (fun ρ : ℂ ↦
        Complex.weierstrassFactor 1 (z / ρ) ^ analyticOrderNatAt F ρ) ⊆
        Set.range (fun k : ℕ ↦ (a k : ℂ)) := by
      intro ρ hρ
      by_contra hmem
      have h0 : analyticOrderNatAt F ρ = 0 := by
        rw [analyticOrderNatAt, hF_z0 ρ fun k hk ↦ hmem ⟨k, hk.symm⟩]; rfl
      exact hρ (by simp [h0])
    rw [TauCeti.canonicalProd_def, ← tprod_subtype_eq_of_mulSupport_subset hsupp,
      tprod_range
        (fun ρ : ℂ ↦ Complex.weierstrassFactor 1 (z / ρ) ^ analyticOrderNatAt F ρ) hinj]
    have hterm : ∀ k : ℕ,
        Complex.weierstrassFactor 1 (z / (a k : ℂ)) ^ analyticOrderNatAt F (a k : ℂ) =
          exp (z * (a k : ℂ)⁻¹) * (1 - z / (a k : ℂ)) := fun k ↦ by
      have hm1 : analyticOrderNatAt F (a k : ℂ) = 1 := by
        rw [analyticOrderNatAt, hF_z1 k]; rfl
      rw [hm1, pow_one, Complex.weierstrassFactor_one_left, mul_comm, ← div_eq_mul_inv]
    simp_rw [hterm]
    have hsum_c : Summable (fun k : ℕ ↦ z * (a k : ℂ)⁻¹) :=
      ((Complex.ofRealCLM.summable hsum1).congr fun k ↦ by simp).mul_left z
    have hp_exp : HasProd (fun k : ℕ ↦ exp (z * (a k : ℂ)⁻¹))
        (exp (z * ∑' k : ℕ, (a k : ℂ)⁻¹)) := by
      rw [← tsum_mul_left]; exact hsum_c.hasSum.cexp
    exact (hp_exp.mul (genusZeroProd_multipliable ha_pos hsum1 z).hasProd).tprod_eq
  set β : ℂ := logDeriv F 0 + ∑' k : ℕ, (a k : ℂ)⁻¹
  have hF_fac : ∀ z : ℂ, F z = exp (β * z) * ∏' k : ℕ, (1 - z / (a k : ℂ)) := fun z ↦ by
    have hz := hhad z
    rw [hF0, one_mul, hcan_eq z] at hz
    rw [hz, ← mul_assoc, ← exp_add]; congr 2; dsimp [β]; ring
  have hP_bound : ∀ z : ℂ, ‖∏' k : ℕ, (1 - z / (a k : ℂ))‖ ≤
      Real.exp ((2 * ∑' k, (a k) ^ (-(3 / 4 : ℝ))) * ‖z‖ ^ (3 / 4 : ℝ)) := fun z ↦ by
    have hm := genusZeroProd_multipliable ha_pos hsum1 z
    have h1 : ∀ k : ℕ, ‖1 - z / (a k : ℂ)‖ ≤
        Real.exp (2 * (a k) ^ (-(3 / 4 : ℝ)) * ‖z‖ ^ (3 / 4 : ℝ)) := fun k ↦ by
      have hap := ha_pos k
      set t : ℝ := ‖z‖ / a k
      have ht_nn : 0 ≤ t := div_nonneg (norm_nonneg z) hap.le
      have hnorm_sub : ‖1 - z / (a k : ℂ)‖ ≤ 1 + t := by
        calc ‖1 - z / (a k : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖z / (a k : ℂ)‖ := norm_sub_le _ _
          _ = 1 + t := by rw [norm_one, norm_div, Complex.norm_real, Real.norm_of_nonneg hap.le]
      have h1t_le : 1 + t ≤ Real.exp (2 * t ^ (3 / 4 : ℝ)) := by
        have ht34_nn : 0 ≤ t ^ (3 / 4 : ℝ) := Real.rpow_nonneg ht_nn _
        by_cases ht1 : t ≤ 1
        · have ht_le : t ≤ t ^ (3 / 4 : ℝ) := by
            rcases eq_or_lt_of_le ht_nn with ht0 | ht0
            · rw [← ht0]; simp
            · exact (Real.rpow_one t).symm.trans_le
                (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by norm_num : (3 / 4 : ℝ) ≤ 1))
          rw [add_comm]
          exact (Real.add_one_le_exp t).trans (Real.exp_le_exp.mpr (by linarith))
        · push Not at ht1
          have hlog := Real.log_le_log (by linarith : 0 < 1 + t) (by linarith : 1 + t ≤ 2 * t)
          have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
          have hlogt : Real.log t ≤ (4 / 3 : ℝ) * (t ^ (3 / 4 : ℝ) - 1) := by
            have h := Real.log_le_sub_one_of_pos
              (Real.rpow_pos_of_pos (by linarith : 0 < t) (3 / 4))
            rw [Real.log_rpow (by linarith)] at h; linarith
          rw [← Real.exp_log (by linarith : 0 < 1 + t)]
          refine Real.exp_le_exp.mpr (hlog.trans ?_)
          rw [Real.log_mul two_ne_zero (by linarith)]; linarith
      have ht34 : t ^ (3 / 4 : ℝ) = (a k) ^ (-(3 / 4 : ℝ)) * ‖z‖ ^ (3 / 4 : ℝ) := by
        dsimp [t]; rw [Real.div_rpow (norm_nonneg z) hap.le, Real.rpow_neg hap.le, div_eq_inv_mul]
      rw [mul_assoc, ← ht34]; exact hnorm_sub.trans h1t_le
    have hexp_prod : HasProd (fun k : ℕ ↦ Real.exp (2 * (a k) ^ (-(3 / 4 : ℝ)) * ‖z‖ ^ (3 / 4 : ℝ)))
        (Real.exp ((2 * ∑' k, (a k) ^ (-(3 / 4 : ℝ))) * ‖z‖ ^ (3 / 4 : ℝ))) := by
      have heq : (2 * ∑' k, (a k) ^ (-(3 / 4 : ℝ))) * ‖z‖ ^ (3 / 4 : ℝ) =
          ∑' k, 2 * (a k) ^ (-(3 / 4 : ℝ)) * ‖z‖ ^ (3 / 4 : ℝ) := by
        rw [← tsum_mul_left, ← tsum_mul_right]
      rw [heq]; exact ((hsum34.mul_left 2).mul_right (‖z‖ ^ (3 / 4 : ℝ))).hasSum.rexp
    exact le_of_tendsto_of_tendsto hm.hasProd.norm hexp_prod (Eventually.of_forall fun s ↦ by
      simp only [norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ h1 k)
  have hβ_im : β.im = 0 := by
    have hhs : HasSum (fun k : ℕ ↦ (a k : ℂ)⁻¹) ((∑' k : ℕ, (a k)⁻¹ : ℝ) : ℂ) :=
      (Complex.ofRealCLM.hasSum hsum1.hasSum).congr_fun fun k ↦ by simp
    dsimp [β]; rw [hlogDeriv_im, hhs.tsum_eq, ofReal_im, add_zero]
  have hP_neg_ge : ∀ r : ℝ, 0 ≤ r → 1 ≤ ‖∏' k : ℕ, (1 - (-(r : ℂ)) / (a k : ℂ))‖ := fun r hr ↦ by
    have hm := genusZeroProd_multipliable ha_pos hsum1 (-(r : ℂ))
    refine ge_of_tendsto hm.hasProd.norm (Eventually.of_forall fun s ↦ ?_)
    simp only [norm_prod]
    calc (1 : ℝ) = ∏ _k ∈ s, (1 : ℝ) := by simp
      _ ≤ ∏ k ∈ s, ‖1 - (-(r : ℂ)) / (a k : ℂ)‖ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun k _ ↦ by
            have hfac : 1 - (-(r : ℂ)) / (a k : ℂ) = ((1 + r / a k : ℝ) : ℂ) := by push_cast; ring
            have hnn : 0 ≤ r / a k := div_nonneg hr (ha_pos k).le
            rw [hfac, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  have hβ_re_nn : 0 ≤ β.re := by
    by_contra! hlt
    set δ : ℝ := -β.re
    have hδ : 0 < δ := neg_pos.mpr hlt
    obtain ⟨C, hC_pos, hC_ev⟩ := (hF_ord.isBigO (by norm_num : (1 / 2 : ℝ) < 3 / 4)).exists_pos
    obtain ⟨R₀, _, hR₀⟩ := Filter.hasBasis_cobounded_norm.mem_iff.mp hC_ev.bound
    set u : ℝ := max 1 (max R₀ (max (2 / δ) (2 * (|Real.log C| + 1) / δ)))
    have hu1 : 1 ≤ u := le_max_left _ _
    have huR : R₀ ≤ u := (le_max_left _ _).trans (le_max_right _ _)
    have huδ : 2 / δ ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have huC : 2 * (|Real.log C| + 1) / δ ≤ u :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    set r : ℝ := u ^ (4 : ℕ)
    have hr_pos : 0 < r := pow_pos (lt_of_lt_of_le zero_lt_one hu1) 4
    have hur : u ≤ r := by simpa using pow_le_pow_right₀ hu1 (show 1 ≤ 4 by omega)
    have hr34 : r ^ (3 / 4 : ℝ) = u ^ (3 : ℕ) := by
      dsimp [r]; rw [← Real.rpow_natCast u 4, ← Real.rpow_mul (by linarith),
        show ((4 : ℕ) : ℝ) * (3 / 4 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hnorm_z : ‖(-(r : ℂ))‖ = r := by
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    have hFz := hR₀ (by rw [hnorm_z]; exact huR.trans hur : R₀ ≤ ‖(-(r : ℂ))‖)
    simp only [Set.mem_ofPred_eq, hnorm_z, Real.norm_eq_abs, Real.abs_exp] at hFz
    have hexp_le : Real.exp (δ * r) ≤ C * Real.exp (r ^ (3 / 4 : ℝ)) := by
      have hre : (β * -(r : ℂ)).re = δ * r := by simp [δ]
      calc Real.exp (δ * r) = ‖exp (β * -(r : ℂ))‖ := by rw [Complex.norm_exp, hre]
        _ ≤ ‖exp (β * -(r : ℂ))‖ * ‖∏' k : ℕ, (1 - (-(r : ℂ)) / (a k : ℂ))‖ :=
            le_mul_of_one_le_right (norm_nonneg _) (hP_neg_ge r hr_pos.le)
        _ = ‖F (-(r : ℂ))‖ := by rw [hF_fac (-(r : ℂ)), norm_mul]
        _ ≤ C * Real.exp (r ^ (3 / 4 : ℝ)) := hFz
    rw [← Real.exp_log hC_pos, ← Real.exp_add, Real.exp_le_exp, hr34] at hexp_le
    have h1 : 2 * u ^ (3 : ℕ) ≤ δ * r := by
      have : 2 ≤ δ * u := by linarith [(div_le_iff₀ hδ).mp huδ]
      calc 2 * u ^ (3 : ℕ) ≤ (δ * u) * u ^ (3 : ℕ) := by gcongr
        _ = δ * r := by dsimp [r]; ring
    have h2 : 2 * (|Real.log C| + 1) ≤ δ * r :=
      (by linarith [(div_le_iff₀ hδ).mp huC] : 2 * (|Real.log C| + 1) ≤ δ * u).trans
        (mul_le_mul_of_nonneg_left hur hδ.le)
    linarith [le_abs_self (Real.log C)]
  have hβ_re_np : β.re ≤ 0 := by
    by_contra! hgt
    set S : ℝ := 2 * ∑' k, (a k) ^ (-(3 / 4 : ℝ))
    have hS_nn : 0 ≤ S := mul_nonneg zero_le_two
      (tsum_nonneg fun k ↦ Real.rpow_nonneg (ha_pos k).le _)
    set u : ℝ := (S + 1) / β.re
    have hu_pos : 0 < u := div_pos (by linarith) hgt
    set r : ℝ := u ^ (4 : ℕ)
    have hr_pos : 0 < r := pow_pos hu_pos 4
    have hr34 : r ^ (3 / 4 : ℝ) = u ^ (3 : ℕ) := by
      dsimp [r]; rw [← Real.rpow_natCast u 4, ← Real.rpow_mul hu_pos.le,
        show ((4 : ℕ) : ℝ) * (3 / 4 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hnorm_z : ‖(-(r : ℂ))‖ = r := by
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    have h1 : 1 ≤ Real.exp (S * r ^ (3 / 4 : ℝ) - β.re * r) := by
      have hre : (β * -(r : ℂ)).re = -β.re * r := by simp
      calc (1 : ℝ) ≤ ‖F (-(r : ℂ))‖ := hF_neg_ge r hr_pos.le
        _ = ‖exp (β * -(r : ℂ))‖ * ‖∏' k : ℕ, (1 - (-(r : ℂ)) / (a k : ℂ))‖ := by
            rw [hF_fac (-(r : ℂ)), norm_mul]
        _ ≤ Real.exp (-β.re * r) * Real.exp (S * r ^ (3 / 4 : ℝ)) := by
            rw [Complex.norm_exp, hre]
            exact mul_le_mul_of_nonneg_left
              (by simpa only [S, hnorm_z] using hP_bound (-(r : ℂ))) (Real.exp_pos _).le
        _ = Real.exp (S * r ^ (3 / 4 : ℝ) - β.re * r) := by
            rw [← Real.exp_add]; congr 1; ring
    have hle : β.re * r ≤ S * u ^ (3 : ℕ) := by
      have := Real.one_le_exp_iff.mp h1; rw [hr34] at this; linarith
    have heq : β.re * r = (S + 1) * u ^ (3 : ℕ) := by
      calc β.re * r = (β.re * u) * u ^ (3 : ℕ) := by dsimp [r]; ring
        _ = (S + 1) * u ^ (3 : ℕ) := by rw [mul_div_cancel₀ _ hgt.ne']
    linarith [pow_pos hu_pos 3]
  have hβ : β = 0 := Complex.ext (le_antisymm hβ_re_np hβ_re_nn) hβ_im
  rw [hF_fac w, hβ, zero_mul, exp_zero, one_mul]

/-- **Genus-zero canonical Hadamard product** (`tprod` form): for every real `ν > -1` and `w : ℂ`,
`besselJNormalized ν w = ∏' k, (1 - w / (j_{ν, k + 1})^2)`. -/
theorem besselJNormalized_eq_tprod {ν : ℝ} (hν : -1 < ν) (w : ℂ) :
    besselJNormalized (ν : ℂ) w =
      ∏' k : ℕ, (1 - w / ((Real.besselJOrderZero ν (k + 1) : ℂ) ^ 2)) := by
  obtain ⟨c, hc, hlin⟩ := Real.exists_linear_lower_bound_besselJOrderZero hν
  let a : ℕ → ℝ := fun k ↦ Real.besselJOrderZero ν (k + 1) ^ 2
  have ha_pos : ∀ k, 0 < a k := fun k ↦
    sq_pos_of_pos (Real.besselJOrderZero_pos hν (Nat.succ_pos k))
  have ha_inj : Function.Injective a := fun i j hij ↦ by
    have hi := Real.besselJOrderZero_pos hν (Nat.succ_pos i)
    have hj := Real.besselJOrderZero_pos hν (Nat.succ_pos j)
    have heq : Real.besselJOrderZero ν (i + 1) = Real.besselJOrderZero ν (j + 1) := by
      rw [← Real.sqrt_sq hi.le, ← Real.sqrt_sq hj.le]; exact congrArg Real.sqrt hij
    exact Nat.succ.inj ((Real.strictMono_besselJOrderZero hν).injective heq)
  have hsum1 : Summable (fun k ↦ (a k)⁻¹) := by
    simpa [a] using Real.summable_inv_sq_besselJOrderZero_pow hν (m := 1) le_rfl
  have hsum34 : Summable (fun k ↦ (a k) ^ (-(3 / 4 : ℝ))) := by
    have hp : Summable (fun k : ℕ ↦ (c ^ 2) ^ (-(3 / 4 : ℝ)) * (((k : ℝ) + 1) ^ (3 / 2 : ℝ))⁻¹) :=
      (((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).comp_injective
        (add_left_injective 1)).congr fun k ↦ by simp).mul_left _
    refine hp.of_nonneg_of_le (fun k ↦ Real.rpow_nonneg (ha_pos k).le _) fun k ↦ ?_
    have hsq : c ^ 2 * ((k : ℝ) + 1) ^ 2 ≤ a k := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (hlin k) 2
    calc (a k) ^ (-(3 / 4 : ℝ))
        ≤ (c ^ 2 * ((k : ℝ) + 1) ^ 2) ^ (-(3 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by norm_num)
      _ = (c ^ 2) ^ (-(3 / 4 : ℝ)) * (((k : ℝ) + 1) ^ 2) ^ (-(3 / 4 : ℝ)) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = (c ^ 2) ^ (-(3 / 4 : ℝ)) * (((k : ℝ) + 1) ^ (3 / 2 : ℝ))⁻¹ := by
          rw [← Real.rpow_natCast ((k : ℝ) + 1) 2, ← Real.rpow_mul (by positivity),
            show ((2 : ℕ) : ℝ) * -(3 / 4 : ℝ) = -(3 / 2 : ℝ) by norm_num,
            Real.rpow_neg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
  have hF_neg_ge : ∀ r : ℝ, 0 ≤ r → 1 ≤ ‖besselJNormalized (ν : ℂ) (-(r : ℂ))‖ := fun r hr ↦ by
    have hhs := Complex.reCLM.hasSum (hasSum_besselJNormalized (ν : ℂ) (-(r : ℂ)))
    have hG1 : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hterm : ∀ k : ℕ,
        (Gamma ((ν : ℂ) + 1) / ((k ! : ℂ) * Gamma ((ν : ℂ) + 1 + k)) * (-(-(r : ℂ)) / 4) ^ k).re =
          Real.Gamma (ν + 1) / ((k ! : ℝ) * Real.Gamma (ν + 1 + k)) * (r / 4) ^ k := fun k ↦ by
      have hGcast : Gamma ((ν : ℂ) + 1) = (Real.Gamma (ν + 1) : ℂ) := by
        rw [show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; ring, Gamma_ofReal]
      have hGkcast : Gamma ((ν : ℂ) + 1 + k) = (Real.Gamma (ν + 1 + k) : ℂ) := by
        rw [show (ν : ℂ) + 1 + k = ((ν + 1 + k : ℝ) : ℂ) by push_cast; ring, Gamma_ofReal]
      rw [hGcast, hGkcast, neg_neg, show (r : ℂ) / 4 = ((r / 4 : ℝ) : ℂ) by push_cast; ring,
        ← ofReal_pow, ← ofReal_natCast, ← ofReal_mul, ← ofReal_div, ← ofReal_mul, ofReal_re]
    have hge : 1 ≤ (besselJNormalized (ν : ℂ) (-(r : ℂ))).re := by
      rw [← Complex.reCLM_apply, ← hhs.tsum_eq]
      have h0 : Complex.reCLM (Gamma ((ν : ℂ) + 1) / (((0 : ℕ)! : ℂ) *
          Gamma ((ν : ℂ) + 1 + (0 : ℕ))) * (-(-(r : ℂ)) / 4) ^ (0 : ℕ)) = 1 := by
        rw [Complex.reCLM_apply, hterm 0]; simp [hG1.ne']
      rw [← h0]
      exact hhs.summable.le_tsum 0 fun k _ ↦ by
        simp only [Complex.reCLM_apply, hterm k]
        have hGk : 0 < Real.Gamma (ν + 1 + k) :=
          Real.Gamma_pos_of_pos (by linarith [k.cast_nonneg (α := ℝ)])
        positivity
    exact hge.trans (Complex.re_le_norm _)
  have hlogDeriv_im : (logDeriv (besselJNormalized (ν : ℂ)) 0).im = 0 := by
    have hν' : ∀ k : ℕ, (ν : ℂ) + 1 ≠ -(k : ℂ) := fun k hk ↦ by
      have := congrArg Complex.re hk
      simp only [add_re, ofReal_re, one_re, neg_re, natCast_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [logDeriv_apply, besselJNormalized_zero_of_neg_one_lt (by simpa using hν), div_one,
      deriv_besselJNormalized_zero hν',
      show -(4 * ((ν : ℂ) + 1))⁻¹ = ((-(4 * (ν + 1))⁻¹ : ℝ) : ℂ) by push_cast; ring, ofReal_im]
  simpa only [a, ofReal_pow] using eq_genusZeroProd_of_hadamard
    (differentiable_besselJNormalized (ν : ℂ))
    (besselJNormalized_zero_of_neg_one_lt (by simpa using hν))
    (orderLE_besselJNormalized hν) hF_neg_ge hlogDeriv_im ha_pos ha_inj hsum1 hsum34
    (fun k ↦ by simpa only [a, ofReal_pow] using analyticOrderAt_besselJNormalized_sq hν k)
    (fun z hz ↦ (analyticAt_besselJNormalized (ν : ℂ) z).analyticOrderAt_eq_zero.mpr fun h0 ↦ by
      obtain ⟨k, hk⟩ := (besselJNormalized_eq_zero_iff hν z).mp h0
      exact hz k (by simpa [a, ofReal_pow] using hk)) w

/-- **Genus-zero canonical Hadamard product** (`HasProd` form): for every real `ν > -1` and
`w : ℂ`, `HasProd (fun k ↦ 1 - w / (j_{ν, k + 1})^2) (besselJNormalized ν w)`. -/
theorem hasProd_besselJNormalized {ν : ℝ} (hν : -1 < ν) (w : ℂ) :
    HasProd (fun k : ℕ ↦ 1 - w / ((Real.besselJOrderZero ν (k + 1) : ℂ) ^ 2))
      (besselJNormalized (ν : ℂ) w) := by
  have hsum1 : Summable (fun k ↦ (Real.besselJOrderZero ν (k + 1) ^ 2)⁻¹) := by
    simpa using Real.summable_inv_sq_besselJOrderZero_pow hν (m := 1) le_rfl
  have hm := genusZeroProd_multipliable
    (fun k ↦ sq_pos_of_pos (Real.besselJOrderZero_pos hν (Nat.succ_pos k))) hsum1 w
  rw [besselJNormalized_eq_tprod hν w]
  simpa only [ofReal_pow] using hm.hasProd

/-- **Laplace-axis canonical product identity**: evaluating the Hadamard product at `w = -2 * z`
gives `Γ(ν + 1) * ₀F̃₁(; ν + 1; z / 2) = ∏' k, (1 + z * (2 / j_{ν, k + 1}^2))`. -/
theorem regularizedHGFun_eq_tprod_laplace {ν : ℝ} (hν : -1 < ν) (z : ℂ) :
    Gamma ((ν : ℂ) + 1) * regularizedHGFun 0 {(ν : ℂ) + 1} (z / 2) =
      ∏' k : ℕ, (1 + z * (2 / ((Real.besselJOrderZero ν (k + 1) : ℂ) ^ 2))) := by
  have h := besselJNormalized_eq_tprod hν (-2 * z)
  rw [besselJNormalized_def, show -(-2 * z) / 4 = z / 2 by ring] at h
  rw [h]; congr 1; ext k; ring

end Complex

/-! ### 4. Logarithmic-derivative partial fractions and Stieltjes Bessel-ratio identity -/

namespace Complex

private lemma hasSum_logDeriv_genusZeroProd {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k)
    (hsum1 : Summable (fun k ↦ (a k)⁻¹)) {w : ℂ} (hw : ∀ k, w ≠ (a k : ℂ))
    (hP_ne : (∏' k : ℕ, (1 - w / (a k : ℂ))) ≠ 0) :
    HasSum (fun k : ℕ ↦ -((a k : ℂ) - w)⁻¹)
      (logDeriv (fun z : ℂ ↦ ∏' k : ℕ, (1 - z / (a k : ℂ))) w) := by
  have hne_sub : ∀ k, (a k : ℂ) - w ≠ 0 := fun k h0 ↦ hw k (sub_eq_zero.mp h0).symm
  have hld : ∀ k, logDeriv (fun z : ℂ ↦ 1 - z / (a k : ℂ)) w = -((a k : ℂ) - w)⁻¹ := fun k ↦ by
    have ha_ne : (a k : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ha_pos k).ne'
    have hd : HasDerivAt (fun z : ℂ ↦ 1 - z / (a k : ℂ)) (0 - 1 / (a k : ℂ)) w :=
      (hasDerivAt_const w (1 : ℂ)).sub ((hasDerivAt_id' w).div_const (a k : ℂ))
    rw [logDeriv_apply, hd.deriv]; field_simp [ha_ne, hne_sub k]; ring
  have hsum_ld : Summable (fun k : ℕ ↦ -((a k : ℂ) - w)⁻¹) := by
    have htend : Tendsto a atTop atTop := tendsto_atTop.mpr fun B ↦ by
      have hB : 0 < max 1 B := lt_max_of_lt_left zero_lt_one
      filter_upwards [hsum1.tendsto_atTop_zero.eventually (gt_mem_nhds (inv_pos.mpr hB))] with k hk
      exact (le_max_right 1 B).trans ((inv_lt_inv₀ (ha_pos k) hB).mp hk).le
    refine (hsum1.mul_left 2).of_norm_bounded_eventually_nat ?_
    filter_upwards [htend.eventually_ge_atTop (2 * ‖w‖)] with k hk
    have hap := ha_pos k
    have hlo : a k / 2 ≤ ‖(a k : ℂ) - w‖ := by
      have hrev := abs_norm_sub_norm_le (a k : ℂ) w
      rw [Complex.norm_real, Real.norm_of_nonneg hap.le] at hrev; linarith [(abs_le.mp hrev).2]
    rw [norm_neg, norm_inv, show 2 * (a k)⁻¹ = (a k / 2)⁻¹ by field_simp [hap.ne']]
    exact inv_anti₀ (half_pos hap) hlo
  have hsm : Summable (fun k ↦ logDeriv (fun z : ℂ ↦ 1 - z / (a k : ℂ)) w) := by
    simpa only [hld] using hsum_ld
  have hfu : ∀ k, 1 - w / (a k : ℂ) ≠ 0 := fun k h0 ↦
    hw k ((div_eq_one_iff_eq (ofReal_ne_zero.mpr (ha_pos k).ne')).mp (sub_eq_zero.mp h0).symm)
  have heq := logDeriv_tprod_eq_tsum isOpen_ball
    (by rw [mem_ball, dist_zero_right]; linarith : w ∈ ball (0 : ℂ) (‖w‖ + 1)) hfu
    (fun k ↦ by fun_prop) hsm
    (genusZeroProd_hasProdLocallyUniformlyOn ha_pos hsum1 (‖w‖ + 1)).multipliableLocallyUniformlyOn
    hP_ne
  rw [heq]; simpa only [hld] using hsm.hasSum

/-- **Logarithmic-derivative partial-fraction series** (`HasSum` form): for `ν > -1` and `w : ℂ`
not in the zero locus `{(j_{ν, k + 1})^2}`,
`HasSum (fun k ↦ -((j_{ν, k + 1})^2 - w)⁻¹) (F_ν'(w) / F_ν(w))`. -/
theorem hasSum_logDeriv_besselJNormalized {ν : ℝ} (hν : -1 < ν) {w : ℂ}
    (hw : ∀ k : ℕ, w ≠ (Real.besselJOrderZero ν (k + 1) : ℂ) ^ 2) :
    HasSum (fun k : ℕ ↦ -(((Real.besselJOrderZero ν (k + 1) : ℂ) ^ 2) - w)⁻¹)
      (deriv (besselJNormalized (ν : ℂ)) w / besselJNormalized (ν : ℂ) w) := by
  let a : ℕ → ℝ := fun k ↦ Real.besselJOrderZero ν (k + 1) ^ 2
  have ha_pos : ∀ k, 0 < a k := fun k ↦
    sq_pos_of_pos (Real.besselJOrderZero_pos hν (Nat.succ_pos k))
  have hsum1 : Summable (fun k ↦ (a k)⁻¹) := by
    simpa [a] using Real.summable_inv_sq_besselJOrderZero_pow hν (m := 1) le_rfl
  have hfun : besselJNormalized (ν : ℂ) = fun z : ℂ ↦ ∏' k : ℕ, (1 - z / (a k : ℂ)) := by
    ext z; simpa [a, ofReal_pow] using besselJNormalized_eq_tprod hν z
  have hF_ne : besselJNormalized (ν : ℂ) w ≠ 0 := fun h0 ↦ by
    obtain ⟨k, hk⟩ := (besselJNormalized_eq_zero_iff hν w).mp h0; exact hw k hk
  have hhs := hasSum_logDeriv_genusZeroProd ha_pos hsum1
    (fun k ↦ by simpa [a, ofReal_pow] using hw k) (hfun ▸ hF_ne)
  rw [← hfun, logDeriv_apply] at hhs
  simpa only [a, ofReal_pow] using hhs

/-- **Logarithmic-derivative partial-fraction identity** (`tsum` form): for `ν > -1` and `w : ℂ`
not in the zero locus `{(j_{ν, k + 1})^2}`,
`F_ν'(w) / F_ν(w) = - ∑' k, ((j_{ν, k + 1})^2 - w)⁻¹`. -/
theorem deriv_div_besselJNormalized_eq_neg_tsum {ν : ℝ} (hν : -1 < ν) {w : ℂ}
    (hw : ∀ k : ℕ, w ≠ (Real.besselJOrderZero ν (k + 1) : ℂ) ^ 2) :
    deriv (besselJNormalized (ν : ℂ)) w / besselJNormalized (ν : ℂ) w =
      -∑' k : ℕ, (((Real.besselJOrderZero ν (k + 1) : ℂ) ^ 2) - w)⁻¹ := by
  have h := (hasSum_logDeriv_besselJNormalized hν hw).neg
  simp only [neg_neg] at h
  rw [h.tsum_eq, neg_neg]

end Complex

namespace Real

/-- **Stieltjes partial-fraction expansion of the Bessel ratio `J_{ν + 1}(1 / x) / J_ν(1 / x)`**:
for every real `ν > -1` and `x > 0` avoiding all reciprocal positive zeros `j_{ν, k + 1}⁻¹`,
`J_{ν + 1}(1 / x) / J_ν(1 / x) = ∑' k, j_{ν, k + 1}⁻² * ((x - j_{ν, k + 1}⁻¹)⁻¹ +
(x + j_{ν, k + 1}⁻¹)⁻¹)`. -/
theorem besselJ_add_one_div_besselJ_eq_tsum {ν x : ℝ} (hν : -1 < ν) (hx : 0 < x)
    (hxz : ∀ k : ℕ, (besselJOrderZero ν (k + 1))⁻¹ ≠ x) :
    besselJ (ν + 1) (1 / x) / besselJ ν (1 / x) =
      ∑' k : ℕ, ((besselJOrderZero ν (k + 1)) ^ 2)⁻¹ *
        ((x - (besselJOrderZero ν (k + 1))⁻¹)⁻¹ + (x + (besselJOrderZero ν (k + 1))⁻¹)⁻¹) := by
  set y : ℝ := 1 / x
  have hy : 0 < y := one_div_pos.mpr hx
  have hG : Gamma (ν + 1) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have hyz : ∀ k : ℕ, y ≠ besselJOrderZero ν (k + 1) := fun k h ↦
    hxz k (by rw [← h]; dsimp [y]; field_simp [hx.ne'])
  have hwz : ∀ k : ℕ, ((y : ℂ) ^ 2) ≠ (besselJOrderZero ν (k + 1) : ℂ) ^ 2 := fun k h ↦ by
    have hre : y ^ 2 = besselJOrderZero ν (k + 1) ^ 2 := by
      simpa [← Complex.ofReal_pow] using congrArg Complex.re h
    exact hyz k (by rw [← sqrt_sq hy.le, ← sqrt_sq (besselJOrderZero_pos hν (Nat.succ_pos k)).le,
      hre])
  have hd1 := hasDerivAt_rpow_neg_mul_besselJ ν hy
  have hd2 : HasDerivAt (fun t : ℝ ↦ (t / 2) ^ (-ν) * besselJ ν t)
      (2 * y * (deriv (Complex.besselJNormalized (ν : ℂ)) ((y : ℂ) ^ 2)).re / Gamma (ν + 1)) y := by
    have hc := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y
      (Complex.hasDerivAt_besselJNormalized_mul_sq (ν : ℂ) 1 y)).div_const (Gamma (ν + 1))
    refine (hc.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds hy] with t (ht : 0 < t)
      simp only [Function.comp_apply, Complex.reCLM_apply, one_mul, ← Complex.ofReal_pow,
        ← besselJNormalized_eq_re]
      have hpow_t : (t / 2) ^ (-ν) * (t / 2) ^ ν = 1 := by
        rw [← rpow_add (half_pos ht), neg_add_cancel, rpow_zero]
      rw [besselJ_eq_rpow_mul_besselJNormalized hν t]
      field_simp [hG]
      rw [hpow_t, one_mul]
    · simp only [Complex.reCLM_apply, mul_one, one_mul]
      rw [show (2 : ℂ) * (y : ℂ) * deriv (Complex.besselJNormalized (ν : ℂ)) ((y : ℂ) ^ 2) =
        ((2 * y : ℝ) : ℂ) * deriv (Complex.besselJNormalized (ν : ℂ)) ((y : ℂ) ^ 2) by
          push_cast; ring, Complex.re_ofReal_mul]
  have hderiv_eq := hd1.unique hd2
  have hFy_eq : Complex.besselJNormalized (ν : ℂ) ((y : ℂ) ^ 2) =
      (besselJNormalized ν (y ^ 2) : ℂ) := by
    rw [← Complex.ofReal_pow]
    exact Complex.ext (besselJNormalized_eq_re ν (y ^ 2)).symm
      (Complex.besselJNormalized_ofReal_im ν (y ^ 2))
  have hFy_ne : besselJNormalized ν (y ^ 2) ≠ 0 := fun h0 ↦ by
    have hc0 : Complex.besselJNormalized (ν : ℂ) ((y : ℂ) ^ 2) = 0 := by rw [hFy_eq, h0]; simp
    obtain ⟨k, hk⟩ := (Complex.besselJNormalized_eq_zero_iff hν _).mp hc0; exact hwz k hk
  have hJy := besselJ_eq_rpow_mul_besselJNormalized hν y
  have hpow_inv : (y / 2) ^ (-ν) * (y / 2) ^ ν = 1 := by
    rw [← rpow_add (half_pos hy), neg_add_cancel, rpow_zero]
  have hJy1 : besselJ (ν + 1) y =
      -((y / 2) ^ ν / Gamma (ν + 1)) *
        (2 * y * (deriv (Complex.besselJNormalized (ν : ℂ)) ((y : ℂ) ^ 2)).re) := by
    have hmul := congrArg (fun u ↦ -(y / 2) ^ ν * u) hderiv_eq
    rw [show -(y / 2) ^ ν * (-(y / 2) ^ (-ν) * besselJ (ν + 1) y) =
      ((y / 2) ^ (-ν) * (y / 2) ^ ν) * besselJ (ν + 1) y by ring, hpow_inv, one_mul] at hmul
    rw [hmul]; ring
  have hrat : besselJ (ν + 1) y / besselJ ν y =
      -2 * y * (deriv (Complex.besselJNormalized (ν : ℂ)) ((y : ℂ) ^ 2) /
        Complex.besselJNormalized (ν : ℂ) ((y : ℂ) ^ 2)).re := by
    have hfac_ne : (y / 2) ^ ν / Gamma (ν + 1) ≠ 0 :=
      div_ne_zero (rpow_pos_of_pos (half_pos hy) _).ne' hG
    rw [hJy1, hJy, hFy_eq, div_eq_mul_inv (deriv _ _), ← Complex.ofReal_inv,
      mul_comm (deriv _ _), Complex.re_ofReal_mul]
    field_simp [hfac_ne, hFy_ne]
  have hhs_re := Complex.reCLM.hasSum
    ((Complex.hasSum_logDeriv_besselJNormalized hν hwz).mul_left ((-2 * y : ℝ) : ℂ))
  rw [Complex.reCLM_apply, Complex.re_ofReal_mul, ← hrat] at hhs_re
  refine (hhs_re.congr_fun fun k ↦ ?_).tsum_eq.symm
  set j := besselJOrderZero ν (k + 1)
  have hj : 0 < j := besselJOrderZero_pos hν (Nat.succ_pos k)
  have hj_sub : j ^ 2 - y ^ 2 ≠ 0 := fun h0 ↦ hwz k (by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow]
    exact congrArg Complex.ofReal (sub_eq_zero.mp h0).symm)
  have hx_sub : x - j⁻¹ ≠ 0 := sub_ne_zero.mpr (hxz k).symm
  have hx_add : x + j⁻¹ ≠ 0 := by positivity
  simp only [Complex.reCLM_apply, ← Complex.ofReal_pow]
  rw [show ((j ^ 2 : ℝ) : ℂ) - ((y ^ 2 : ℝ) : ℂ) = ((j ^ 2 - y ^ 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_inv, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hyx : y = x⁻¹ := one_div x
  have hprod : j ^ 2 * x ^ 2 - 1 ≠ 0 := by
    intro h0; apply hj_sub; rw [hyx]; field_simp [hx.ne']; linarith
  have hsub2 : j * x - 1 ≠ 0 := by
    intro h0; apply hx_sub; field_simp [hj.ne']; linarith
  have hadd2 : j * x + 1 ≠ 0 := by positivity
  rw [hyx]; field_simp [hx.ne', hj.ne', hj_sub, hx_sub, hx_add, hprod, hsub2, hadd2]; ring

/-- Specialization of `Real.besselJ_add_one_div_besselJ_eq_tsum` to the pole-free ray
`x > (j_{ν, 1})⁻¹`. -/
theorem besselJ_add_one_div_besselJ_eq_tsum_of_inv_lt {ν x : ℝ} (hν : -1 < ν)
    (hx : (besselJOrderZero ν 1)⁻¹ < x) :
    besselJ (ν + 1) (1 / x) / besselJ ν (1 / x) =
      ∑' k : ℕ, ((besselJOrderZero ν (k + 1)) ^ 2)⁻¹ *
        ((x - (besselJOrderZero ν (k + 1))⁻¹)⁻¹ + (x + (besselJOrderZero ν (k + 1))⁻¹)⁻¹) := by
  have hj1 : 0 < besselJOrderZero ν 1 := besselJOrderZero_pos hν le_rfl
  refine besselJ_add_one_div_besselJ_eq_tsum hν ((inv_pos.mpr hj1).trans hx) fun k ↦ (lt_of_le_of_lt
    (inv_anti₀ hj1 ((strictMono_besselJOrderZero hν).monotone (Nat.succ_pos k))) hx).ne

/-! ### 5. Rayleigh sums, Maclaurin expansion, Kishore's recursion, and witnesses -/

/-- **Rayleigh sum** `σ_n(ν) = ∑_{k=0}^∞ j_{ν, k + 1}^{-2n}` of reciprocal even powers of the
positive zeros of `J_ν`. -/
def besselRayleighSum (ν : ℝ) (n : ℕ) : ℝ :=
  ∑' k : ℕ, (((besselJOrderZero ν (k + 1)) ^ 2)⁻¹) ^ n

/-- Unfolding formula for `Real.besselRayleighSum`. -/
lemma besselRayleighSum_def (ν : ℝ) (n : ℕ) :
    besselRayleighSum ν n = ∑' k : ℕ, (((besselJOrderZero ν (k + 1)) ^ 2)⁻¹) ^ n := by rfl

/-- Strict positivity of every Rayleigh sum `σ_n(ν)` for `ν > -1` and `n ≥ 1`. -/
theorem besselRayleighSum_pos {ν : ℝ} (hν : -1 < ν) {n : ℕ} (hn : 1 ≤ n) :
    0 < besselRayleighSum ν n := by
  rw [besselRayleighSum_def]
  exact (summable_inv_sq_besselJOrderZero_pow hν hn).tsum_pos
    (fun k ↦ pow_nonneg (inv_nonneg.mpr (sq_nonneg _)) n) 0
    (pow_pos (inv_pos.mpr (sq_pos_of_pos (besselJOrderZero_pos hν le_rfl))) n)

end Real

namespace Complex

/-- **Maclaurin expansion of `-F_ν'(w) / F_ν(w)`**: for `ν > -1` and `‖w‖ < j_{ν, 1}^2`,
`-F_ν'(w) / F_ν(w) = ∑_{m=0}^∞ σ_{m + 1}(ν) w^m`. -/
theorem hasSum_neg_deriv_div_besselJNormalized_besselRayleighSum {ν : ℝ} (hν : -1 < ν) {w : ℂ}
    (hw : ‖w‖ < (Real.besselJOrderZero ν 1) ^ 2) :
    HasSum (fun m : ℕ ↦ (Real.besselRayleighSum ν (m + 1) : ℂ) * w ^ m)
      (-deriv (besselJNormalized (ν : ℂ)) w / besselJNormalized (ν : ℂ) w) := by
  let a : ℕ → ℝ := fun k ↦ Real.besselJOrderZero ν (k + 1) ^ 2
  have ha1 : ∀ k, a 0 ≤ a k := fun k ↦ pow_le_pow_left₀
    (Real.besselJOrderZero_pos hν le_rfl).le
    ((Real.strictMono_besselJOrderZero hν).monotone (Nat.succ_pos k)) 2
  have ha0_pos : 0 < a 0 := sq_pos_of_pos (Real.besselJOrderZero_pos hν le_rfl)
  have ha_pos : ∀ k, 0 < a k := fun k ↦ ha0_pos.trans_le (ha1 k)
  have hw_lt : ∀ k, ‖w‖ < a k := fun k ↦ hw.trans_le (ha1 k)
  have hw_ne : ∀ k, w ≠ (Real.besselJOrderZero ν (k + 1) : ℂ) ^ 2 := fun k hk ↦ by
    have : ‖w‖ = a k := by
      rw [hk, ← ofReal_pow, Complex.norm_real, Real.norm_of_nonneg (ha_pos k).le]
    exact (hw_lt k).ne this
  have hsum1 : Summable (fun k ↦ (a k)⁻¹) := by
    simpa [a] using Real.summable_inv_sq_besselJOrderZero_pow hν (m := 1) le_rfl
  let f : ℕ → ℕ → ℂ := fun k m ↦ (((a k)⁻¹ ^ (m + 1) : ℝ) : ℂ) * w ^ m
  have hgeom_norm : ∀ k, HasSum (fun m ↦ ‖f k m‖) ((a k - ‖w‖)⁻¹) := fun k ↦ by
    have hap := ha_pos k
    have hg := (hasSum_geometric_of_lt_one (div_nonneg (norm_nonneg w) hap.le)
      ((div_lt_one hap).mpr (hw_lt k))).mul_left (a k)⁻¹
    rw [show (a k)⁻¹ * (1 - ‖w‖ / a k)⁻¹ = (a k - ‖w‖)⁻¹ by
      field_simp [hap.ne', (sub_pos.mpr (hw_lt k)).ne']] at hg
    refine hg.congr_fun fun m ↦ ?_
    dsimp [f]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hap.le) _),
      norm_pow, div_pow, pow_succ, div_eq_mul_inv, inv_pow]; ring
  have hsum_maj : Summable (fun k ↦ (a k - ‖w‖)⁻¹) := by
    set η := 1 - ‖w‖ / a 0
    have hη : 0 < η := sub_pos.mpr ((div_lt_one ha0_pos).mpr hw)
    refine (hsum1.mul_left η⁻¹).of_nonneg_of_le
      (fun k ↦ inv_nonneg.mpr (sub_pos.mpr (hw_lt k)).le) fun k ↦ ?_
    have hle : η * a k ≤ a k - ‖w‖ := by
      have hdiv : ‖w‖ / a k ≤ ‖w‖ / a 0 := div_le_div_of_nonneg_left (norm_nonneg w) ha0_pos (ha1 k)
      have h1 := mul_le_mul_of_nonneg_right
        (by dsimp [η]; linarith : η ≤ 1 - ‖w‖ / a k) (ha_pos k).le
      have h2 : (1 - ‖w‖ / a k) * a k = a k - ‖w‖ := by field_simp [(ha_pos k).ne']
      linarith
    rw [← mul_inv]; exact inv_anti₀ (mul_pos hη (ha_pos k)) hle
  have hprod_sum : Summable (Function.uncurry f) :=
    Summable.of_norm ((summable_prod_of_nonneg (f := fun p : ℕ × ℕ ↦ ‖Function.uncurry f p‖)
      (fun _ ↦ norm_nonneg _)).mpr ⟨fun k ↦ (hgeom_norm k).summable,
        by simpa only [Function.uncurry_apply_pair, (hgeom_norm _).tsum_eq] using hsum_maj⟩)
  have hgeom_c : ∀ k, HasSum (fun m ↦ f k m) (((a k : ℂ) - w)⁻¹) := fun k ↦ by
    have hap := ha_pos k
    have ha_ne : (a k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hap.ne'
    have hq : ‖w / (a k : ℂ)‖ < 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hap.le, div_lt_one hap]; exact hw_lt k
    have hg := (hasSum_geometric_of_norm_lt_one hq).mul_left ((a k : ℂ)⁻¹)
    have hsub_ne : (a k : ℂ) - w ≠ 0 := fun h0 ↦
      hw_ne k (by simpa [a] using (sub_eq_zero.mp h0).symm)
    rw [show (a k : ℂ)⁻¹ * (1 - w / (a k : ℂ))⁻¹ = ((a k : ℂ) - w)⁻¹ by
      field_simp [ha_ne, hsub_ne]] at hg
    refine hg.congr_fun fun m ↦ ?_
    dsimp [f]; push_cast; rw [div_pow, pow_succ, div_eq_mul_inv, inv_pow]; ring
  have hcol : ∀ m, HasSum (fun k ↦ f k m) ((Real.besselRayleighSum ν (m + 1) : ℂ) * w ^ m) := by
    intro m
    have hr := (Real.summable_inv_sq_besselJOrderZero_pow hν (Nat.succ_pos m)).hasSum
    rw [← Real.besselRayleighSum_def] at hr
    exact (Complex.ofRealCLM.hasSum hr).mul_right (w ^ m)
  have hpf := (hasSum_logDeriv_besselJNormalized hν hw_ne).neg
  simp only [neg_neg, ← neg_div] at hpf
  have hrow : HasSum (fun k ↦ ∑' m, f k m)
      (-deriv (besselJNormalized (ν : ℂ)) w / besselJNormalized (ν : ℂ) w) := by
    simpa only [(hgeom_c _).tsum_eq, a, ofReal_pow] using hpf
  have hcomm : (∑' m, ∑' k, f k m) = ∑' k, ∑' m, f k m := hprod_sum.tsum_comm
  have hs_m : Summable (fun m ↦ ∑' k, f k m) := hprod_sum.prod_symm.prod
  have hh := hs_m.hasSum
  rw [hcomm, hrow.tsum_eq] at hh
  simpa only [(hcol _).tsum_eq] using hh

private lemma besselRayleighSum_riccati_coeff {ν : ℝ} (hν : -1 < ν) :
    ((ν + 1) * Real.besselRayleighSum ν 1 = 1 / 4) ∧
    ∀ n : ℕ, 2 ≤ n → (n + ν) * Real.besselRayleighSum ν n =
      ∑ m ∈ Finset.Ico 1 n, Real.besselRayleighSum ν m * Real.besselRayleighSum ν (n - m) := by
  let F := besselJNormalized (ν : ℂ)
  let g : ℂ → ℂ := fun w ↦ -deriv F w / F w
  let σ : ℕ → ℂ := fun m ↦ (Real.besselRayleighSum ν (m + 1) : ℂ)
  set R₀ := (Real.besselJOrderZero ν 1) ^ 2
  have hR₀ : 0 < R₀ := sq_pos_of_pos (Real.besselJOrderZero_pos hν le_rfl)
  set r := R₀ / 2
  have hr : 0 < r := half_pos hR₀
  have hrR : r < R₀ := half_lt_self hR₀
  have hσ_le : ∀ m, ‖σ m‖ ≤ Real.besselRayleighSum ν 1 * R₀⁻¹ ^ m := fun m ↦ by
    have hsm := Real.summable_inv_sq_besselJOrderZero_pow hν (Nat.succ_pos m)
    have hs1 := Real.summable_inv_sq_besselJOrderZero_pow hν (m := 1) le_rfl
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.besselRayleighSum_pos hν (Nat.succ_pos m)).le,
      Real.besselRayleighSum_def, Real.besselRayleighSum_def, ← tsum_mul_right]
    refine hsm.tsum_le_tsum (fun k ↦ ?_) (hs1.mul_right _)
    have hle : ((Real.besselJOrderZero ν (k + 1)) ^ 2)⁻¹ ≤ R₀⁻¹ :=
      inv_anti₀ hR₀ (pow_le_pow_left₀ (Real.besselJOrderZero_pos hν le_rfl).le
        ((Real.strictMono_besselJOrderZero hν).monotone (Nat.succ_pos k)) 2)
    rw [pow_succ', pow_one]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle m)
      (inv_nonneg.mpr (sq_nonneg _))
  have hu : Summable (fun m : ℕ ↦ ‖σ m‖ * r ^ m) := by
    have hσ1_nn : 0 ≤ Real.besselRayleighSum ν 1 := (Real.besselRayleighSum_pos hν le_rfl).le
    refine ((hasSum_geometric_of_lt_one (mul_nonneg hr.le (inv_nonneg.mpr hR₀.le))
      (by dsimp [r]; rw [div_mul_eq_mul_div, mul_inv_cancel₀ hR₀.ne']; norm_num :
        r * R₀⁻¹ < 1)).summable.mul_left (Real.besselRayleighSum ν 1)).of_nonneg_of_le
      (fun m ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr.le m)) fun m ↦ ?_
    calc ‖σ m‖ * r ^ m ≤ (Real.besselRayleighSum ν 1 * R₀⁻¹ ^ m) * r ^ m := by gcongr; exact hσ_le m
      _ = Real.besselRayleighSum ν 1 * (r * R₀⁻¹) ^ m := by rw [mul_pow]; ring
  have hg_sum : ∀ w ∈ ball (0 : ℂ) r, HasSum (fun m ↦ σ m * w ^ m) (g w) := fun w hw ↦
    hasSum_neg_deriv_div_besselJNormalized_besselRayleighSum hν
      ((by simpa [mem_ball, dist_zero_right] using hw : ‖w‖ < r).trans hrR)
  have hdg_sum : ∀ w ∈ ball (0 : ℂ) r,
      HasSum (fun m : ℕ ↦ (m : ℂ) * σ m * w ^ (m - 1)) (deriv g w) := fun w hw ↦ by
    have hd := hasSum_deriv_of_summable_norm hu (F := fun m z ↦ σ m * z ^ m)
      (fun m ↦ by fun_prop) isOpen_ball (fun m z hz ↦ by
        rw [norm_mul, norm_pow]; gcongr
        exact (by simpa [mem_ball, dist_zero_right] using hz : ‖z‖ < r).le) hw
    have hev : (fun z ↦ ∑' m, σ m * z ^ m) =ᶠ[𝓝 w] g :=
      eventually_of_mem (isOpen_ball.mem_nhds hw) fun z hz ↦ (hg_sum z hz).tsum_eq
    rw [Filter.EventuallyEq.deriv_eq hev] at hd
    refine hd.congr_fun fun m ↦ ?_
    cases m with
    | zero => simp
    | succ k =>
      have hdk : HasDerivAt (fun z : ℂ ↦ σ (k + 1) * z ^ (k + 1))
          (σ (k + 1) * (((k + 1 : ℕ) : ℂ) * w ^ k)) w := (hasDerivAt_pow (k + 1) w).const_mul _
      rw [hdk.deriv]; simp; ring
  have hriccati : ∀ w ∈ ball (0 : ℂ) r,
      ((ν : ℂ) + 1) * g w + w * deriv g w = 1 / 4 + w * (g w * g w) := fun w hw ↦ by
    have hF_ne : ∀ z ∈ ball (0 : ℂ) r, F z ≠ 0 := fun z hz h0 ↦ by
      obtain ⟨k, rfl⟩ := (besselJNormalized_eq_zero_iff hν z).mp h0
      have hzR : ‖(Real.besselJOrderZero ν (k + 1) : ℂ) ^ 2‖ < R₀ :=
        (by simpa [mem_ball, dist_zero_right] using hz : ‖_‖ < r).trans hrR
      rw [norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.besselJOrderZero_pos hν (Nat.succ_pos k)).le] at hzR
      exact hzR.not_ge (pow_le_pow_left₀ (Real.besselJOrderZero_pos hν le_rfl).le
        ((Real.strictMono_besselJOrderZero hν).monotone (Nat.succ_pos k)) 2)
    have hg_diff : DifferentiableAt ℂ g w :=
      (analyticAt_besselJNormalized (ν : ℂ) w).deriv.differentiableAt.neg.div
        (differentiable_besselJNormalized (ν : ℂ) w) (hF_ne w hw)
    have hdF_ev : deriv F =ᶠ[𝓝 w] fun z ↦ -g z * F z :=
      eventually_of_mem (isOpen_ball.mem_nhds hw) fun z hz ↦ by
        dsimp [g]; field_simp [hF_ne z hz]
    have hd_prod : HasDerivAt (fun z ↦ -g z * F z)
        (-deriv g w * F w + -g w * deriv F w) w :=
      hg_diff.hasDerivAt.neg.mul (differentiable_besselJNormalized (ν : ℂ) w).hasDerivAt
    have hd2F : deriv (deriv F) w = (-deriv g w + g w * g w) * F w := by
      rw [hdF_ev.deriv_eq, hd_prod.deriv, hdF_ev.self_of_nhds]; ring
    have hode := besselJNormalized_ode (ν : ℂ) w
    change w * deriv (deriv F) w + ((ν : ℂ) + 1) * deriv F w + 1 / 4 * F w = 0 at hode
    rw [hd2F, hdF_ev.self_of_nhds] at hode
    have hmul : (((ν : ℂ) + 1) * g w + w * deriv g w - (1 / 4 + w * (g w * g w))) * F w = 0 := by
      linear_combination -hode
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (hF_ne w hw))
  let cL : ℕ → ℂ := fun m ↦ ((ν : ℂ) + 1 + m) * σ m
  let cR : ℕ → ℂ := fun m ↦ match m with
    | 0 => 1 / 4
    | k + 1 => ∑ j ∈ Finset.range (k + 1), σ j * σ (k - j)
  have hpL : HasFPowerSeriesAt (fun w ↦ ((ν : ℂ) + 1) * g w + w * deriv g w)
      (FormalMultilinearSeries.ofScalars ℂ cL) 0 := by
    rw [hasFPowerSeriesAt_iff']
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with w hw
    have h1 := (hg_sum w hw).mul_left ((ν : ℂ) + 1)
    have h2 : HasSum (fun m : ℕ ↦ (m : ℂ) * σ m * w ^ m) (w * deriv g w) :=
      ((hdg_sum w hw).mul_left w).congr_fun fun m ↦ by
        cases m with | zero => simp | succ k => simp [pow_succ]; ring
    refine (h1.add h2).congr_fun fun m ↦ ?_
    rw [FormalMultilinearSeries.coeff_ofScalars, sub_zero, smul_eq_mul]; dsimp [cL]; ring
  have hpR : HasFPowerSeriesAt (fun w ↦ 1 / 4 + w * (g w * g w))
      (FormalMultilinearSeries.ofScalars ℂ cR) 0 := by
    rw [hasFPowerSeriesAt_iff']
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with w hw
    have hsn : Summable (fun m ↦ ‖σ m * w ^ m‖) := hu.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun m ↦ by rw [norm_mul, norm_pow]; gcongr; exact (by simpa using hw : ‖w‖ < r).le
    have hcauchy : HasSum (fun k : ℕ ↦ (∑ j ∈ Finset.range (k + 1), σ j * σ (k - j)) * w ^ (k + 1))
        (w * (g w * g w)) := by
      have hc := (hasSum_sum_range_mul_of_summable_norm hsn hsn).mul_left w
      rw [(hg_sum w hw).tsum_eq] at hc
      refine hc.congr_fun fun k ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j + (k - j) = k := Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      calc σ j * σ (k - j) * w ^ (k + 1)
          = σ j * σ (k - j) * (w ^ (j + (k - j)) * w) := by rw [hjk, pow_succ]
        _ = w * (σ j * w ^ j * (σ (k - j) * w ^ (k - j))) := by rw [pow_add]; ring
    have hshift : HasSum (fun m : ℕ ↦ w ^ m • (FormalMultilinearSeries.ofScalars ℂ cR).coeff m)
        (1 / 4 + w * (g w * g w)) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, pow_zero, one_smul,
        FormalMultilinearSeries.coeff_ofScalars, cR, add_sub_cancel_left]
      exact hcauchy.congr_fun fun k ↦ by rw [smul_eq_mul, mul_comm]
    simpa only [sub_zero] using hshift
  have heq_ser : cL = cR := FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
    (hpL.eq_formalMultilinearSeries_of_eventually hpR
      (eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr)) hriccati))
  constructor
  · have h0 := congrArg Complex.re (congrFun heq_ser 0)
    simpa [cL, cR, σ] using h0
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have hk := congrArg Complex.re (congrFun heq_ser (k + 1))
    have hlhs : (cL (k + 1)).re = (((k + 2 : ℕ) : ℝ) + ν) * Real.besselRayleighSum ν (k + 2) := by
      have : cL (k + 1) = ((((k + 2 : ℕ) : ℝ) + ν) * Real.besselRayleighSum ν (k + 2) : ℝ) := by
        dsimp [cL, σ]; push_cast; ring
      rw [this, ofReal_re]
    have hrhs : (cR (k + 1)).re = ∑ m ∈ Finset.Ico 1 (k + 2),
        Real.besselRayleighSum ν m * Real.besselRayleighSum ν (k + 2 - m) := by
      have hc : cR (k + 1) = (((∑ j ∈ Finset.range (k + 1),
          Real.besselRayleighSum ν (j + 1) * Real.besselRayleighSum ν (k - j + 1)) : ℝ) : ℂ) := by
        dsimp [cR, σ]; push_cast; rfl
      rw [hc, ofReal_re, show Finset.Ico 1 (k + 2) = (Finset.range (k + 1)).map
        ⟨(· + 1), add_left_injective 1⟩ by
          ext m; simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range,
            Function.Embedding.coeFn_mk]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨m - 1, by omega, by omega⟩, fun ⟨j, hj, hjm⟩ ↦ by omega⟩,
        Finset.sum_map]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Function.Embedding.coeFn_mk]
      congr 2; have := Finset.mem_range.mp hj; omega
    rw [hlhs, hrhs] at hk; exact hk

end Complex

namespace Real

/-- **First Rayleigh sum**: `σ_1(ν) = (4 * (ν + 1))⁻¹` for all `ν > -1`. -/
theorem besselRayleighSum_one {ν : ℝ} (hν : -1 < ν) :
    besselRayleighSum ν 1 = (4 * (ν + 1))⁻¹ := by
  have h := (Complex.besselRayleighSum_riccati_coeff hν).1
  have hne : ν + 1 ≠ 0 := by linarith
  field_simp [hne] at h ⊢; linarith

/-- **Kishore's recursion** for Bessel Rayleigh sums: for `ν > -1` and `n ≥ 2`,
`σ_n(ν) = (n + ν)⁻¹ * ∑ m ∈ Finset.Ico 1 n, σ_m(ν) * σ_{n - m}(ν)`. -/
theorem besselRayleighSum_rec {ν : ℝ} (hν : -1 < ν) {n : ℕ} (hn : 2 ≤ n) :
    besselRayleighSum ν n =
      (n + ν)⁻¹ * ∑ m ∈ Finset.Ico 1 n, besselRayleighSum ν m * besselRayleighSum ν (n - m) := by
  have h := (Complex.besselRayleighSum_riccati_coeff hν).2 n hn
  have hpos : 0 < (n : ℝ) + ν := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [← h, inv_mul_cancel_left₀ hpos.ne']

/-- **Second Rayleigh sum**: `σ_2(ν) = (16 * (ν + 1)^2 * (ν + 2))⁻¹` for all `ν > -1`. -/
theorem besselRayleighSum_two {ν : ℝ} (hν : -1 < ν) :
    besselRayleighSum ν 2 = (16 * (ν + 1) ^ 2 * (ν + 2))⁻¹ := by
  rw [besselRayleighSum_rec hν le_rfl, show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton,
    show 2 - 1 = 1 by rfl, besselRayleighSum_one hν]
  have h1 : ν + 1 ≠ 0 := by linarith
  have h2 : ν + 2 ≠ 0 := by linarith
  have h3 : (2 : ℝ) + ν ≠ 0 := by linarith
  push_cast; field_simp [h1, h2, h3]; ring

/-- Concrete witness at `ν = 1 / 2`: `σ_1(1 / 2) = ∑_{k=1}^∞ (k π)^{-2} = 1 / 6`. -/
theorem besselRayleighSum_one_half_one : besselRayleighSum (1 / 2) 1 = 1 / 6 := by
  rw [besselRayleighSum_one (by norm_num)]; norm_num

end Real

end
