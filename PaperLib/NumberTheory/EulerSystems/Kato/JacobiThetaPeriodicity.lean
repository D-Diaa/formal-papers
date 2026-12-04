/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Quasi-Periodicity and Lattice Zero Locus of the Odd Jacobi Theta Function

For a modular parameter `τ` in the complex upper half-plane `ℍ`, the nome
`q(τ) = exp(2 π i τ)` has norm strictly less than `1`. Constructing the unnormalized odd
Jacobi--Weierstrass theta function via the convergent bilateral infinite product
`sin(π z) ∏_{n ≥ 1} (1 - q(τ)^n exp(2 π i z)) ∏_{n ≥ 1} (1 - q(τ)^n exp(-2 π i z))`
yields an entire function of `z ∈ ℂ` that is odd, transforms under every lattice translation
`z ↦ z + u τ + v` (`u, v ∈ ℤ`) with multiplier `(-1)^(u + v) exp(-π i (u^2 τ + 2 u z))`,
and vanishes precisely on the period lattice `ℤ τ + ℤ`.

## Main declarations

* `JacobiThetaPeriodicity.exists_odd_jacobiTheta_quasiPeriodic`:
  existence of an odd entire function `θ₁ : ℂ → ℍ → ℂ` in `z` with exact `(u, v)`
  quasi-periodicity multiplier and simple-lattice zero locus `ℤ τ + ℤ`.
* `PaperLib.NumberTheory.EulerSystems.Kato.JacobiThetaPeriodicity.half_periods_ne_zero`:
  vanishing at `0`, `1`, and `τ` together with nonvanishing at the three primitive
  half-periods `1 / 2`, `τ / 2`, and `(τ + 1) / 2`.
* `PaperLib.NumberTheory.EulerSystems.Kato.JacobiThetaPeriodicity.half_period_reflection`:
  reflection identities around `1 / 2` and `τ / 2` for odd quasi-periodic functions.
* `PaperLib.NumberTheory.EulerSystems.Kato.JacobiThetaPeriodicity.norm_shift_gt`:
  strict norm growth at `z = 1 / 2` under any lattice shift `u τ + v` with `u ≠ 0`.
* `PaperLib.NumberTheory.EulerSystems.Kato.JacobiThetaPeriodicity.gaussian_theta_exists`:
  specialization to the Gaussian square lattice `ℤ i + ℤ` at `τ = i`.
-/

public section

open _root_.UpperHalfPlane hiding I

namespace PaperLib.NumberTheory.EulerSystems.Kato.JacobiThetaPeriodicity

/-! ### 1. Unilateral Infinite Product Factor and Convergence -/

private noncomputable def qParam (τ : ℍ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ))

private noncomputable def prodFactor (w q : ℂ) : ℂ :=
  ∏' n : ℕ, (1 - q ^ (n + 1) * w)

private noncomputable def thetaOne (z : ℂ) (τ : ℍ) : ℂ :=
  Complex.sin (Real.pi * z) *
    prodFactor (Complex.exp (2 * Real.pi * Complex.I * z)) (qParam τ) *
    prodFactor (Complex.exp (-2 * Real.pi * Complex.I * z)) (qParam τ)

private theorem norm_qParam_lt_one (τ : ℍ) : ‖qParam τ‖ < 1 := by
  simpa [qParam] using UpperHalfPlane.norm_exp_two_pi_I_lt_one τ

private theorem summable_norm_prodTerm (w : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖q ^ (n + 1) * w‖) := by
  have hgeom : Summable (fun n : ℕ ↦ (‖q‖ * ‖w‖) * ‖q‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (‖q‖ * ‖w‖)
  refine hgeom.congr (fun n ↦ ?_)
  rw [norm_mul, norm_pow, pow_succ]
  ring

private theorem multipliable_prodFactor (w : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable (fun n : ℕ ↦ 1 - q ^ (n + 1) * w) :=
  multipliable_one_sub_of_summable (summable_norm_prodTerm w hq)

private theorem prodFactor_eq_zero_iff (w : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    prodFactor w q = 0 ↔ ∃ n : ℕ, 1 - q ^ (n + 1) * w = 0 := by
  constructor
  · intro hzero
    by_contra hnone
    have hnone' : ∀ n : ℕ, 1 - q ^ (n + 1) * w ≠ 0 :=
      fun n hn ↦ hnone ⟨n, hn⟩
    have hsum : Summable (fun n : ℕ ↦ ‖-(q ^ (n + 1) * w)‖) := by
      simpa only [norm_neg] using summable_norm_prodTerm w hq
    have hne : ∏' n : ℕ, (1 + -(q ^ (n + 1) * w)) ≠ 0 :=
      tprod_one_add_ne_zero_of_summable
        (fun n ↦ by simpa only [← sub_eq_add_neg] using hnone' n) hsum
    apply hne
    simpa only [prodFactor, sub_eq_add_neg] using hzero
  · intro hex
    exact tprod_of_exists_eq_zero hex

private theorem one_sub_mul_prodFactor (w : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    (1 - q * w) * prodFactor (q * w) q = prodFactor w q := by
  have hmul : Multipliable (fun n : ℕ ↦ 1 - q ^ (n + 1 + 1) * w) := by
    have hqw : Multipliable (fun n : ℕ ↦ 1 - q ^ (n + 1) * (q * w)) :=
      multipliable_prodFactor (q * w) hq
    refine hqw.congr (fun n ↦ ?_)
    ring
  have hshift :
      (∏' n : ℕ, (1 - q ^ (n + 1) * w)) =
        (1 - q ^ (0 + 1) * w) * ∏' n : ℕ, (1 - q ^ (n + 1 + 1) * w) :=
    tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 - q ^ (n + 1) * w) hmul
  have htail :
      (∏' n : ℕ, (1 - q ^ (n + 1 + 1) * w)) = prodFactor (q * w) q := by
    unfold prodFactor
    refine tprod_congr (fun n ↦ ?_)
    ring
  calc
    (1 - q * w) * prodFactor (q * w) q
      = (1 - q ^ (0 + 1) * w) * ∏' n : ℕ, (1 - q ^ (n + 1 + 1) * w) := by
        rw [zero_add, pow_one, htail]
    _ = prodFactor w q := hshift.symm

/-! ### 2. Entire Holomorphy via Locally Uniform Convergence -/

private theorem differentiable_finset_prod
    {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ}
    (hF : ∀ i : ι, Differentiable ℂ (F i)) :
    Differentiable ℂ (fun z : ℂ ↦ ∏ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a t hat ih =>
    have hstep :
        (fun z : ℂ ↦ ∏ i ∈ insert a t, F i z) =
          fun z : ℂ ↦ F a z * ∏ i ∈ t, F i z := by
      funext z
      exact Finset.prod_insert hat
    rw [hstep]
    exact (hF a).mul ih

private theorem differentiable_prodFactor_exp (c : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    Differentiable ℂ (fun z : ℂ ↦ prodFactor (Complex.exp (c * z)) q) := by
  intro z₀
  let R : ℝ := ‖z₀‖ + 1
  have hz₀ : z₀ ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [R]
    linarith
  let M : ℝ := Real.exp (‖c‖ * R)
  let f : ℕ → ℂ → ℂ := fun n z ↦ -(q ^ (n + 1) * Complex.exp (c * z))
  let u : ℕ → ℝ := fun n ↦ (‖q‖ * M) * ‖q‖ ^ n
  have hu : Summable u :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (‖q‖ * M)
  have hbound :
      ∀ᶠ n in Filter.atTop, ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖f n z‖ ≤ u n := by
    refine Filter.Eventually.of_forall (fun n z hz ↦ ?_)
    have hz_norm : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hexp_le : ‖Complex.exp (c * z)‖ ≤ M := by
      rw [Complex.norm_exp]
      dsimp [M]
      refine Real.exp_le_exp.mpr ?_
      have hre : (c * z).re ≤ ‖c * z‖ := Complex.re_le_norm (c * z)
      rw [norm_mul] at hre
      exact hre.trans (mul_le_mul_of_nonneg_left hz_norm (norm_nonneg c))
    have hfn : ‖f n z‖ = (‖q‖ * ‖Complex.exp (c * z)‖) * ‖q‖ ^ n := by
      dsimp [f]
      rw [norm_neg, norm_mul, norm_pow, pow_succ]
      ring
    rw [hfn]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp_le (norm_nonneg q))
      (pow_nonneg (norm_nonneg q) n)
  have hf_diff : ∀ n : ℕ, Differentiable ℂ (fun z : ℂ ↦ 1 + f n z) := by
    intro n
    dsimp [f]
    have hexp_d : Differentiable ℂ (fun z : ℂ ↦ Complex.exp (c * z)) :=
      Complex.differentiable_exp.comp (differentiable_id.const_mul c)
    exact (differentiable_const (1 : ℂ)).add ((hexp_d.const_mul (q ^ (n + 1))).neg)
  have hf_cts : ∀ n : ℕ, ContinuousOn (f n) (Metric.closedBall (0 : ℂ) R) := by
    intro n
    dsimp [f]
    have hexp_c : Continuous (fun z : ℂ ↦ Complex.exp (c * z)) :=
      Complex.continuous_exp.comp (continuous_const.mul continuous_id)
    exact ((continuous_const.mul hexp_c).neg).continuousOn
  have hprod_unif :
      HasProdUniformlyOn (fun n z ↦ 1 + f n z)
        (fun z ↦ ∏' n : ℕ, (1 + f n z)) (Metric.closedBall (0 : ℂ) R) :=
    Summable.hasProdUniformlyOn_nat_one_add (isCompact_closedBall (0 : ℂ) R) hu hbound hf_cts
  have htend_ball :
      TendstoLocallyUniformlyOn
        (fun (s : Finset ℕ) (z : ℂ) ↦ ∏ n ∈ s, (1 + f n z))
        (fun z : ℂ ↦ ∏' n : ℕ, (1 + f n z))
        Filter.atTop (Metric.ball (0 : ℂ) R) := by
    rw [hasProdUniformlyOn_iff_tendstoUniformlyOn] at hprod_unif
    exact (hprod_unif.mono Metric.ball_subset_closedBall).tendstoLocallyUniformlyOn
  have hpart_diff :
      ∀ᶠ s : Finset ℕ in Filter.atTop,
        DifferentiableOn ℂ (fun z : ℂ ↦ ∏ n ∈ s, (1 + f n z)) (Metric.ball (0 : ℂ) R) :=
    Filter.Eventually.of_forall
      (fun s ↦ (differentiable_finset_prod s hf_diff).differentiableOn)
  have hdiff_on :
      DifferentiableOn ℂ (fun z : ℂ ↦ ∏' n : ℕ, (1 + f n z)) (Metric.ball (0 : ℂ) R) :=
    htend_ball.differentiableOn hpart_diff Metric.isOpen_ball
  have heq :
      (fun z : ℂ ↦ prodFactor (Complex.exp (c * z)) q) =
        fun z : ℂ ↦ ∏' n : ℕ, (1 + f n z) := by
    funext z
    dsimp [prodFactor, f]
    refine tprod_congr (fun n ↦ ?_)
    ring
  rw [heq]
  exact hdiff_on.differentiableAt (Metric.isOpen_ball.mem_nhds hz₀)

private theorem differentiable_thetaOne (τ : ℍ) :
    Differentiable ℂ (fun z : ℂ ↦ thetaOne z τ) := by
  have hq : ‖qParam τ‖ < 1 := norm_qParam_lt_one τ
  have hsin : Differentiable ℂ (fun z : ℂ ↦ Complex.sin (Real.pi * z)) :=
    Complex.differentiable_sin.comp (differentiable_id.const_mul (Real.pi : ℂ))
  have hp1 :
      Differentiable ℂ
        (fun z : ℂ ↦ prodFactor (Complex.exp ((2 * Real.pi * Complex.I) * z)) (qParam τ)) :=
    differentiable_prodFactor_exp (2 * Real.pi * Complex.I) hq
  have hp2 :
      Differentiable ℂ
        (fun z : ℂ ↦ prodFactor (Complex.exp ((-2 * Real.pi * Complex.I) * z)) (qParam τ)) :=
    differentiable_prodFactor_exp (-2 * Real.pi * Complex.I) hq
  exact (hsin.mul hp1).mul hp2

/-! ### 3. Oddness and Exact Lattice Quasi-Periodicity -/

private theorem thetaOne_neg (z : ℂ) (τ : ℍ) : thetaOne (-z) τ = -thetaOne z τ := by
  unfold thetaOne
  have h1 : (Real.pi : ℂ) * (-z) = -((Real.pi : ℂ) * z) := by ring
  have h2 : 2 * (Real.pi : ℂ) * Complex.I * (-z) = -2 * (Real.pi : ℂ) * Complex.I * z := by
    ring
  have h3 : -2 * (Real.pi : ℂ) * Complex.I * (-z) = 2 * (Real.pi : ℂ) * Complex.I * z := by
    ring
  rw [h1, Complex.sin_neg, h2, h3]
  ring

private theorem exp_two_pi_I_add_one (z : ℂ) :
    Complex.exp (2 * Real.pi * Complex.I * (z + 1)) =
      Complex.exp (2 * Real.pi * Complex.I * z) := by
  have hsplit :
      2 * (Real.pi : ℂ) * Complex.I * (z + 1) =
        2 * (Real.pi : ℂ) * Complex.I * z + 2 * (Real.pi : ℂ) * Complex.I := by
    ring
  rw [hsplit, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private theorem thetaOne_add_one (z : ℂ) (τ : ℍ) : thetaOne (z + 1) τ = -thetaOne z τ := by
  unfold thetaOne
  have hsin : Complex.sin ((Real.pi : ℂ) * (z + 1)) = -Complex.sin ((Real.pi : ℂ) * z) := by
    have hpi : (Real.pi : ℂ) * (z + 1) = (Real.pi : ℂ) * z + (Real.pi : ℂ) := by ring
    rw [hpi, Complex.sin_add_pi]
  have hexp_neg :
      Complex.exp (-2 * Real.pi * Complex.I * (z + 1)) =
        Complex.exp (-2 * Real.pi * Complex.I * z) := by
    have hn1 : -2 * (Real.pi : ℂ) * Complex.I * (z + 1) =
        -(2 * (Real.pi : ℂ) * Complex.I * (z + 1)) := by ring
    have hn2 : -2 * (Real.pi : ℂ) * Complex.I * z =
        -(2 * (Real.pi : ℂ) * Complex.I * z) := by ring
    rw [hn1, hn2, Complex.exp_neg, Complex.exp_neg, exp_two_pi_I_add_one]
  rw [hsin, exp_two_pi_I_add_one, hexp_neg]
  ring

private theorem thetaOne_sub_one (z : ℂ) (τ : ℍ) : thetaOne (z - 1) τ = -thetaOne z τ := by
  have hstep : thetaOne ((z - 1) + 1) τ = -thetaOne (z - 1) τ := thetaOne_add_one (z - 1) τ
  rw [sub_add_cancel] at hstep
  rw [hstep, neg_neg]

private theorem thetaOne_add_int (z : ℂ) (τ : ℍ) (v : ℤ) :
    thetaOne (z + (v : ℂ)) τ = (-1 : ℂ) ^ v * thetaOne z τ := by
  induction v using Int.induction_on with
  | zero =>
    simp
  | succ k ih =>
    let m : ℤ := k
    change thetaOne (z + ((m + 1 : ℤ) : ℂ)) τ = (-1 : ℂ) ^ (m + 1) * thetaOne z τ
    have ih' : thetaOne (z + (m : ℂ)) τ = (-1 : ℂ) ^ m * thetaOne z τ := ih
    have hcast : z + ((m + 1 : ℤ) : ℂ) = (z + (m : ℂ)) + 1 := by
      rw [Int.cast_add, Int.cast_one]
      ring
    have hzpow : (-1 : ℂ) ^ (m + 1) = -((-1 : ℂ) ^ m) := by
      rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one]
      ring
    rw [hcast, thetaOne_add_one, ih', hzpow]
    ring
  | pred k ih =>
    let m : ℤ := -(k : ℤ)
    change thetaOne (z + ((m - 1 : ℤ) : ℂ)) τ = (-1 : ℂ) ^ (m - 1) * thetaOne z τ
    have ih' : thetaOne (z + (m : ℂ)) τ = (-1 : ℂ) ^ m * thetaOne z τ := ih
    have hcast : z + ((m - 1 : ℤ) : ℂ) = (z + (m : ℂ)) - 1 := by
      rw [Int.cast_sub, Int.cast_one]
      ring
    have hzpow : (-1 : ℂ) ^ (m - 1) = -((-1 : ℂ) ^ m) := by
      have hsub : m - 1 = m + (-1 : ℤ) := by omega
      rw [hsub, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
      norm_num
    rw [hcast, thetaOne_sub_one, ih', hzpow]
    ring

private theorem two_I_mul_sin_pi (w : ℂ) :
    (2 * Complex.I) * Complex.sin ((Real.pi : ℂ) * w) =
      Complex.exp (Real.pi * Complex.I * w) *
        (1 - Complex.exp (-2 * Real.pi * Complex.I * w)) := by
  rw [Complex.sin]
  have hexp :
      Complex.exp (Real.pi * Complex.I * w) * Complex.exp (-2 * Real.pi * Complex.I * w) =
        Complex.exp (-((Real.pi : ℂ) * w) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hexp2 :
      Complex.exp (Real.pi * Complex.I * w) = Complex.exp ((Real.pi : ℂ) * w * Complex.I) := by
    congr 1
    ring
  calc
    (2 * Complex.I) *
        ((Complex.exp (-((Real.pi : ℂ) * w) * Complex.I) -
            Complex.exp ((Real.pi : ℂ) * w * Complex.I)) * Complex.I / 2)
      = (Complex.exp (-((Real.pi : ℂ) * w) * Complex.I) -
          Complex.exp ((Real.pi : ℂ) * w * Complex.I)) * (Complex.I ^ 2) := by ring
    _ = Complex.exp ((Real.pi : ℂ) * w * Complex.I) -
          Complex.exp (-((Real.pi : ℂ) * w) * Complex.I) := by
        rw [Complex.I_sq]
        ring
    _ = Complex.exp (Real.pi * Complex.I * w) -
          Complex.exp (Real.pi * Complex.I * w) *
            Complex.exp (-2 * Real.pi * Complex.I * w) := by
        rw [← hexp, hexp2]
    _ = Complex.exp (Real.pi * Complex.I * w) *
          (1 - Complex.exp (-2 * Real.pi * Complex.I * w)) := by ring

private theorem two_I_mul_sin_pi_add_tau (z : ℂ) (τ : ℍ) :
    (2 * Complex.I) * Complex.sin ((Real.pi : ℂ) * (z + (τ : ℂ))) =
      -Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) + 2 * z)) *
        Complex.exp (Real.pi * Complex.I * z) *
        (1 - qParam τ * Complex.exp (2 * Real.pi * Complex.I * z)) := by
  rw [two_I_mul_sin_pi (z + (τ : ℂ)), qParam]
  have h1 :
      Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) + 2 * z)) *
          Complex.exp (Real.pi * Complex.I * z) =
        Complex.exp (-Real.pi * Complex.I * (z + (τ : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have h2 :
      Complex.exp (-Real.pi * Complex.I * (z + (τ : ℂ))) *
          (Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * z)) =
        Complex.exp (Real.pi * Complex.I * (z + (τ : ℂ))) := by
    rw [← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  have h3 :
      Complex.exp (Real.pi * Complex.I * (z + (τ : ℂ))) *
          Complex.exp (-2 * Real.pi * Complex.I * (z + (τ : ℂ))) =
        Complex.exp (-Real.pi * Complex.I * (z + (τ : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  calc
    Complex.exp (Real.pi * Complex.I * (z + (τ : ℂ))) *
        (1 - Complex.exp (-2 * Real.pi * Complex.I * (z + (τ : ℂ))))
      = Complex.exp (Real.pi * Complex.I * (z + (τ : ℂ))) -
          Complex.exp (Real.pi * Complex.I * (z + (τ : ℂ))) *
            Complex.exp (-2 * Real.pi * Complex.I * (z + (τ : ℂ))) := by ring
    _ = Complex.exp (-Real.pi * Complex.I * (z + (τ : ℂ))) *
          (Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * z)) -
          Complex.exp (-Real.pi * Complex.I * (z + (τ : ℂ))) := by
        rw [h3, ← h2]
    _ = -(Complex.exp (-Real.pi * Complex.I * (z + (τ : ℂ)))) *
          (1 - Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * z)) := by ring
    _ = -Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) + 2 * z)) *
          Complex.exp (Real.pi * Complex.I * z) *
          (1 - Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * z)) := by
        rw [← h1]
        ring

private theorem thetaOne_add_tau (z : ℂ) (τ : ℍ) :
    thetaOne (z + (τ : ℂ)) τ =
      -Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) + 2 * z)) * thetaOne z τ := by
  have hq : ‖qParam τ‖ < 1 := norm_qParam_lt_one τ
  let w : ℂ := Complex.exp (2 * Real.pi * Complex.I * z)
  let w' : ℂ := Complex.exp (-2 * Real.pi * Complex.I * z)
  have hexp_pos :
      Complex.exp (2 * Real.pi * Complex.I * (z + (τ : ℂ))) = qParam τ * w := by
    dsimp [qParam, w]
    rw [← Complex.exp_add]
    congr 1
    ring
  have hq_cancel :
      qParam τ * Complex.exp (-2 * Real.pi * Complex.I * (z + (τ : ℂ))) = w' := by
    dsimp [qParam, w']
    rw [← Complex.exp_add]
    congr 1
    ring
  have hprod_pos :
      (1 - qParam τ * w) * prodFactor (qParam τ * w) (qParam τ) =
        prodFactor w (qParam τ) :=
    one_sub_mul_prodFactor w hq
  have hprod_neg :
      prodFactor (Complex.exp (-2 * Real.pi * Complex.I * (z + (τ : ℂ)))) (qParam τ) =
        (1 - w') * prodFactor w' (qParam τ) := by
    have hstep :=
      (one_sub_mul_prodFactor
        (Complex.exp (-2 * Real.pi * Complex.I * (z + (τ : ℂ)))) hq).symm
    rwa [hq_cancel] at hstep
  have h2I_ne : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  apply mul_left_cancel₀ h2I_ne
  calc
    (2 * Complex.I) * thetaOne (z + (τ : ℂ)) τ
      = ((2 * Complex.I) * Complex.sin ((Real.pi : ℂ) * (z + (τ : ℂ)))) *
          prodFactor (Complex.exp (2 * Real.pi * Complex.I * (z + (τ : ℂ)))) (qParam τ) *
          prodFactor (Complex.exp (-2 * Real.pi * Complex.I * (z + (τ : ℂ)))) (qParam τ) := by
        unfold thetaOne
        ring
    _ = (-Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) + 2 * z)) *
          Complex.exp (Real.pi * Complex.I * z) * (1 - qParam τ * w)) *
          prodFactor (qParam τ * w) (qParam τ) *
          ((1 - w') * prodFactor w' (qParam τ)) := by
        rw [two_I_mul_sin_pi_add_tau, hexp_pos, hprod_neg]
    _ = -Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) + 2 * z)) *
          (Complex.exp (Real.pi * Complex.I * z) * (1 - w')) *
          ((1 - qParam τ * w) * prodFactor (qParam τ * w) (qParam τ)) *
          prodFactor w' (qParam τ) := by ring
    _ = -Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) + 2 * z)) *
          ((2 * Complex.I) * Complex.sin ((Real.pi : ℂ) * z)) *
          prodFactor w (qParam τ) * prodFactor w' (qParam τ) := by
        rw [← two_I_mul_sin_pi z, hprod_pos]
    _ = (2 * Complex.I) *
          (-Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) + 2 * z)) * thetaOne z τ) := by
        unfold thetaOne
        dsimp [w, w']
        ring

private theorem thetaOne_sub_tau (z : ℂ) (τ : ℍ) :
    thetaOne (z - (τ : ℂ)) τ =
      -Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) - 2 * z)) * thetaOne z τ := by
  have hstep :
      thetaOne ((z - (τ : ℂ)) + (τ : ℂ)) τ =
        -Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) + 2 * (z - (τ : ℂ)))) *
          thetaOne (z - (τ : ℂ)) τ :=
    thetaOne_add_tau (z - (τ : ℂ)) τ
  rw [sub_add_cancel] at hstep
  have hexp_inv :
      Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) - 2 * z)) *
          Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) + 2 * (z - (τ : ℂ)))) = 1 := by
    rw [← Complex.exp_add]
    have hzero :
        -Real.pi * Complex.I * ((τ : ℂ) - 2 * z) +
          (-Real.pi * Complex.I * ((τ : ℂ) + 2 * (z - (τ : ℂ)))) = 0 := by ring
    rw [hzero, Complex.exp_zero]
  calc
    thetaOne (z - (τ : ℂ)) τ
      = (Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) - 2 * z)) *
          Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) + 2 * (z - (τ : ℂ))))) *
          thetaOne (z - (τ : ℂ)) τ := by
        rw [hexp_inv, one_mul]
    _ = -Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) - 2 * z)) *
          (-Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) + 2 * (z - (τ : ℂ)))) *
            thetaOne (z - (τ : ℂ)) τ) := by ring
    _ = -Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) - 2 * z)) * thetaOne z τ := by
        rw [← hstep]

private theorem thetaOne_add_int_mul_tau (z : ℂ) (τ : ℍ) (u : ℤ) :
    thetaOne (z + (u : ℂ) * (τ : ℂ)) τ =
      (-1 : ℂ) ^ u *
        Complex.exp (-Real.pi * Complex.I * ((u : ℂ) ^ 2 * (τ : ℂ) + 2 * (u : ℂ) * z)) *
        thetaOne z τ := by
  induction u using Int.induction_on with
  | zero =>
    simp
  | succ k ih =>
    let m : ℤ := k
    change thetaOne (z + ((m + 1 : ℤ) : ℂ) * (τ : ℂ)) τ =
      (-1 : ℂ) ^ (m + 1) *
        Complex.exp (-Real.pi * Complex.I *
          (((m + 1 : ℤ) : ℂ) ^ 2 * (τ : ℂ) + 2 * ((m + 1 : ℤ) : ℂ) * z)) *
        thetaOne z τ
    have ih' :
        thetaOne (z + (m : ℂ) * (τ : ℂ)) τ =
          (-1 : ℂ) ^ m *
            Complex.exp (-Real.pi * Complex.I * ((m : ℂ) ^ 2 * (τ : ℂ) + 2 * (m : ℂ) * z)) *
            thetaOne z τ := ih
    have hcast : z + ((m + 1 : ℤ) : ℂ) * (τ : ℂ) = (z + (m : ℂ) * (τ : ℂ)) + (τ : ℂ) := by
      rw [Int.cast_add, Int.cast_one]
      ring
    have hzpow : (-1 : ℂ) ^ (m + 1) = -((-1 : ℂ) ^ m) := by
      rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one]
      ring
    have hexp :
        Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) + 2 * (z + (m : ℂ) * (τ : ℂ)))) *
            Complex.exp (-Real.pi * Complex.I * ((m : ℂ) ^ 2 * (τ : ℂ) + 2 * (m : ℂ) * z)) =
          Complex.exp
            (-Real.pi * Complex.I *
              (((m + 1 : ℤ) : ℂ) ^ 2 * (τ : ℂ) + 2 * ((m + 1 : ℤ) : ℂ) * z)) := by
      rw [← Complex.exp_add]
      congr 1
      rw [Int.cast_add, Int.cast_one]
      ring
    rw [hcast, thetaOne_add_tau, ih']
    calc
      -Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) + 2 * (z + (m : ℂ) * (τ : ℂ)))) *
          ((-1 : ℂ) ^ m *
            Complex.exp (-Real.pi * Complex.I * ((m : ℂ) ^ 2 * (τ : ℂ) + 2 * (m : ℂ) * z)) *
            thetaOne z τ)
        = (-((-1 : ℂ) ^ m)) *
            (Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) + 2 * (z + (m : ℂ) * (τ : ℂ)))) *
              Complex.exp (-Real.pi * Complex.I * ((m : ℂ) ^ 2 * (τ : ℂ) + 2 * (m : ℂ) * z))) *
            thetaOne z τ := by ring
      _ = (-1 : ℂ) ^ (m + 1) *
            Complex.exp
              (-Real.pi * Complex.I *
                (((m + 1 : ℤ) : ℂ) ^ 2 * (τ : ℂ) + 2 * ((m + 1 : ℤ) : ℂ) * z)) *
            thetaOne z τ := by rw [hzpow, hexp]
  | pred k ih =>
    let m : ℤ := -(k : ℤ)
    change thetaOne (z + ((m - 1 : ℤ) : ℂ) * (τ : ℂ)) τ =
      (-1 : ℂ) ^ (m - 1) *
        Complex.exp (-Real.pi * Complex.I *
          (((m - 1 : ℤ) : ℂ) ^ 2 * (τ : ℂ) + 2 * ((m - 1 : ℤ) : ℂ) * z)) *
        thetaOne z τ
    have ih' :
        thetaOne (z + (m : ℂ) * (τ : ℂ)) τ =
          (-1 : ℂ) ^ m *
            Complex.exp (-Real.pi * Complex.I * ((m : ℂ) ^ 2 * (τ : ℂ) + 2 * (m : ℂ) * z)) *
            thetaOne z τ := ih
    have hcast :
        z + ((m - 1 : ℤ) : ℂ) * (τ : ℂ) = (z + (m : ℂ) * (τ : ℂ)) - (τ : ℂ) := by
      rw [Int.cast_sub, Int.cast_one]
      ring
    have hzpow : (-1 : ℂ) ^ (m - 1) = -((-1 : ℂ) ^ m) := by
      have hsub : m - 1 = m + (-1 : ℤ) := by omega
      rw [hsub, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
      norm_num
    have hexp :
        Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) - 2 * (z + (m : ℂ) * (τ : ℂ)))) *
          Complex.exp (-Real.pi * Complex.I * ((m : ℂ) ^ 2 * (τ : ℂ) + 2 * (m : ℂ) * z)) =
          Complex.exp
            (-Real.pi * Complex.I *
              (((m - 1 : ℤ) : ℂ) ^ 2 * (τ : ℂ) + 2 * ((m - 1 : ℤ) : ℂ) * z)) := by
      rw [← Complex.exp_add]
      congr 1
      rw [Int.cast_sub, Int.cast_one]
      ring
    rw [hcast, thetaOne_sub_tau, ih']
    calc
      -Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) - 2 * (z + (m : ℂ) * (τ : ℂ)))) *
          ((-1 : ℂ) ^ m *
            Complex.exp (-Real.pi * Complex.I * ((m : ℂ) ^ 2 * (τ : ℂ) + 2 * (m : ℂ) * z)) *
            thetaOne z τ)
        = (-((-1 : ℂ) ^ m)) *
            (Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) - 2 * (z + (m : ℂ) * (τ : ℂ)))) *
              Complex.exp (-Real.pi * Complex.I * ((m : ℂ) ^ 2 * (τ : ℂ) + 2 * (m : ℂ) * z))) *
            thetaOne z τ := by ring
      _ = (-1 : ℂ) ^ (m - 1) *
            Complex.exp
              (-Real.pi * Complex.I *
                (((m - 1 : ℤ) : ℂ) ^ 2 * (τ : ℂ) + 2 * ((m - 1 : ℤ) : ℂ) * z)) *
            thetaOne z τ := by rw [hzpow, hexp]

private theorem thetaOne_quasiPeriodic (z : ℂ) (τ : ℍ) (u v : ℤ) :
    thetaOne (z + (u : ℂ) * (τ : ℂ) + (v : ℂ)) τ =
      (-1 : ℂ) ^ (u + v) *
        Complex.exp (-Real.pi * Complex.I * ((u : ℂ) ^ 2 * (τ : ℂ) + 2 * (u : ℂ) * z)) *
        thetaOne z τ := by
  rw [thetaOne_add_int (z + (u : ℂ) * (τ : ℂ)) τ v, thetaOne_add_int_mul_tau z τ u]
  have hzpow : (-1 : ℂ) ^ (u + v) = (-1 : ℂ) ^ u * (-1 : ℂ) ^ v :=
    zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0) u v
  rw [hzpow]
  ring

/-! ### 4. Exact Period-Lattice Zero Locus -/

private theorem exists_lattice_of_prodFactor_zero {z : ℂ} {τ : ℍ}
    (h : prodFactor (Complex.exp (2 * Real.pi * Complex.I * z)) (qParam τ) = 0) :
    ∃ u v : ℤ, z = (u : ℂ) * (τ : ℂ) + (v : ℂ) := by
  obtain ⟨n, hn⟩ := (prodFactor_eq_zero_iff _ (norm_qParam_lt_one τ)).mp h
  have hexp_one :
      Complex.exp ((((n + 1 : ℕ) : ℂ) * (τ : ℂ) + z) * (2 * Real.pi * Complex.I)) = 1 := by
    have hmul :
        (qParam τ) ^ (n + 1) * Complex.exp (2 * Real.pi * Complex.I * z) = 1 :=
      (sub_eq_zero.mp hn).symm
    dsimp [qParam] at hmul
    rw [← Complex.exp_nat_mul, ← Complex.exp_add] at hmul
    convert hmul using 2
    ring
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp_one
  have h2piI : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hlin : ((n + 1 : ℕ) : ℂ) * (τ : ℂ) + z = (k : ℂ) :=
    mul_right_cancel₀ h2piI hk
  refine ⟨-((n : ℤ) + 1), k, ?_⟩
  push_cast
  push_cast at hlin
  linear_combination hlin

private theorem thetaOne_eq_zero_iff (z : ℂ) (τ : ℍ) :
    thetaOne z τ = 0 ↔ ∃ u v : ℤ, z = (u : ℂ) * (τ : ℂ) + (v : ℂ) := by
  constructor
  · intro hz
    unfold thetaOne at hz
    rcases mul_eq_zero.mp hz with hleft | hp2
    · rcases mul_eq_zero.mp hleft with hsin | hp1
      · obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp hsin
        have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hzk : z = (k : ℂ) := by
          apply mul_left_cancel₀ hpi_ne
          linear_combination hk
        exact ⟨0, k, by simp [hzk]⟩
      · exact exists_lattice_of_prodFactor_zero hp1
    · have hp2' :
          prodFactor (Complex.exp (2 * Real.pi * Complex.I * (-z))) (qParam τ) = 0 := by
        have harg : 2 * (Real.pi : ℂ) * Complex.I * (-z) =
            -2 * (Real.pi : ℂ) * Complex.I * z := by ring
        rwa [harg]
      obtain ⟨u, v, huv⟩ := exists_lattice_of_prodFactor_zero hp2'
      refine ⟨-u, -v, ?_⟩
      push_cast
      linear_combination -huv
  · rintro ⟨u, v, rfl⟩
    have h0 : thetaOne 0 τ = 0 := by simp [thetaOne]
    have hshift := thetaOne_quasiPeriodic 0 τ u v
    simpa [h0] using hshift

/-! ### 5. Main Existence Theorem and Classical Structural Corollaries -/

/-- Existence of the odd Jacobi theta function `θ₁ : ℂ → ℍ → ℂ`, entire in `z`, odd,
transforming with multiplier `(-1)^(u + v) exp(-π i (u^2 τ + 2 u z))` under `z ↦ z + u τ + v`,
and vanishing precisely on the lattice `ℤ τ + ℤ`. -/
theorem exists_odd_jacobiTheta_quasiPeriodic :
    ∃ θ₁ : ℂ → ℍ → ℂ,
      (∀ τ : ℍ, Differentiable ℂ (fun z : ℂ ↦ θ₁ z τ)) ∧
      (∀ (z : ℂ) (τ : ℍ), θ₁ (-z) τ = -θ₁ z τ) ∧
      (∀ (z : ℂ) (τ : ℍ) (u v : ℤ),
        θ₁ (z + (u : ℂ) * (τ : ℂ) + (v : ℂ)) τ =
          (-1 : ℂ) ^ (u + v) *
            Complex.exp (-Real.pi * Complex.I * ((u : ℂ) ^ 2 * (τ : ℂ) + 2 * (u : ℂ) * z)) *
            θ₁ z τ) ∧
      (∀ (z : ℂ) (τ : ℍ), θ₁ z τ = 0 ↔ ∃ u v : ℤ, z = (u : ℂ) * (τ : ℂ) + (v : ℂ)) := by
  exact ⟨thetaOne, differentiable_thetaOne, thetaOne_neg, thetaOne_quasiPeriodic,
    thetaOne_eq_zero_iff⟩

private theorem not_mem_lattice_half_one (τ : ℍ) :
    ¬ ∃ u v : ℤ, (1 / 2 : ℂ) = (u : ℂ) * (τ : ℂ) + (v : ℂ) := by
  rintro ⟨u, v, huv⟩
  have hmul : (1 : ℂ) = ((2 * u : ℤ) : ℂ) * (τ : ℂ) + ((2 * v : ℤ) : ℂ) := by
    push_cast
    linear_combination 2 * huv
  have him : (1 : ℂ).im = (((2 * u : ℤ) : ℂ) * (τ : ℂ) + ((2 * v : ℤ) : ℂ)).im :=
    congrArg Complex.im hmul
  simp only [Complex.one_im, Complex.add_im, Complex.mul_im, Complex.intCast_im,
    Complex.intCast_re, zero_mul, add_zero, UpperHalfPlane.coe_im] at him
  have hu0_real : ((2 * u : ℤ) : ℝ) = 0 := by
    rcases mul_eq_zero.mp him.symm with hu0 | hτ0
    · exact hu0
    · exact False.elim (τ.im_ne_zero hτ0)
  have htwo_u : 2 * u = 0 := Int.cast_eq_zero.mp hu0_real
  have hu0 : u = 0 := by omega
  subst hu0
  have hre : (1 : ℂ).re = (((2 * (0 : ℤ) : ℤ) : ℂ) * (τ : ℂ) + ((2 * v : ℤ) : ℂ)).re :=
    congrArg Complex.re hmul
  simp only [mul_zero, Int.cast_zero, zero_mul, zero_add, Complex.one_re,
    Complex.intCast_re] at hre
  have hv_two : 2 * v = 1 := by exact_mod_cast hre.symm
  omega

private theorem not_mem_lattice_half_tau (τ : ℍ) (δ : ℤ) :
    ¬ ∃ u v : ℤ, ((τ : ℂ) + (δ : ℂ)) / 2 = (u : ℂ) * (τ : ℂ) + (v : ℂ) := by
  rintro ⟨u, v, huv⟩
  have hmul : (τ : ℂ) + (δ : ℂ) = ((2 * u : ℤ) : ℂ) * (τ : ℂ) + ((2 * v : ℤ) : ℂ) := by
    push_cast
    linear_combination 2 * huv
  have him : ((τ : ℂ) + (δ : ℂ)).im = (((2 * u : ℤ) : ℂ) * (τ : ℂ) + ((2 * v : ℤ) : ℂ)).im :=
    congrArg Complex.im hmul
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_im, Complex.intCast_re,
    zero_mul, add_zero, UpperHalfPlane.coe_im] at him
  have htwo_u_real : (((2 * u : ℤ) : ℝ) - 1) * τ.im = 0 := by linarith
  have htwo_u_one : ((2 * u : ℤ) : ℝ) = 1 := by
    rcases mul_eq_zero.mp htwo_u_real with h1 | h2
    · linarith
    · exact False.elim (τ.im_ne_zero h2)
  have htwo_u_int : 2 * u = 1 := by exact_mod_cast htwo_u_one
  omega

/-- Any function `θ : ℂ → ℍ → ℂ` whose `z`-zeros are the lattice `ℤ τ + ℤ` vanishes at `0`, `1`,
and `τ`, and is nonzero at the three primitive half-periods `1 / 2`, `τ / 2`, and
`(τ + 1) / 2`. -/
theorem half_periods_ne_zero
    (θ : ℂ → ℍ → ℂ)
    (hzero : ∀ (z : ℂ) (τ : ℍ), θ z τ = 0 ↔ ∃ u v : ℤ, z = (u : ℂ) * (τ : ℂ) + (v : ℂ))
    (τ : ℍ) :
    θ 0 τ = 0 ∧
      θ 1 τ = 0 ∧
      θ (τ : ℂ) τ = 0 ∧
      θ (1 / 2 : ℂ) τ ≠ 0 ∧
      θ ((τ : ℂ) / 2) τ ≠ 0 ∧
      θ (((τ : ℂ) + 1) / 2) τ ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hzero 0 τ).mpr ⟨0, 0, by simp⟩
  · exact (hzero 1 τ).mpr ⟨0, 1, by simp⟩
  · exact (hzero (τ : ℂ) τ).mpr ⟨1, 0, by simp⟩
  · intro h
    exact not_mem_lattice_half_one τ ((hzero (1 / 2 : ℂ) τ).mp h)
  · intro h
    have hmem : ∃ u v : ℤ, ((τ : ℂ) + ((0 : ℤ) : ℂ)) / 2 = (u : ℂ) * (τ : ℂ) + (v : ℂ) := by
      simpa using (hzero ((τ : ℂ) / 2) τ).mp h
    exact not_mem_lattice_half_tau τ 0 hmem
  · intro h
    have hmem : ∃ u v : ℤ, ((τ : ℂ) + ((1 : ℤ) : ℂ)) / 2 = (u : ℂ) * (τ : ℂ) + (v : ℂ) := by
      simpa using (hzero (((τ : ℂ) + 1) / 2) τ).mp h
    exact not_mem_lattice_half_tau τ 1 hmem

/-- For any odd function `θ : ℂ → ℍ → ℂ` satisfying the Jacobi quasi-periodicity law, reflection
across `1 / 2` is symmetric while reflection across `τ / 2` multiplies by `exp(2 π i z)`. -/
theorem half_period_reflection
    (θ : ℂ → ℍ → ℂ)
    (hodd : ∀ (z : ℂ) (τ : ℍ), θ (-z) τ = -θ z τ)
    (hqp : ∀ (z : ℂ) (τ : ℍ) (u v : ℤ),
      θ (z + (u : ℂ) * (τ : ℂ) + (v : ℂ)) τ =
        (-1 : ℂ) ^ (u + v) *
          Complex.exp (-Real.pi * Complex.I * ((u : ℂ) ^ 2 * (τ : ℂ) + 2 * (u : ℂ) * z)) *
          θ z τ)
    (z : ℂ) (τ : ℍ) :
    θ ((1 / 2 : ℂ) - z) τ = θ ((1 / 2 : ℂ) + z) τ ∧
      θ ((τ : ℂ) / 2 - z) τ =
        Complex.exp (2 * Real.pi * Complex.I * z) * θ ((τ : ℂ) / 2 + z) τ := by
  constructor
  · have harg : ((1 / 2 : ℂ) - z) = -((1 / 2 : ℂ) + z) + ((0 : ℤ) : ℂ) * (τ : ℂ) + ((1 : ℤ) : ℂ) :=
      by
      push_cast
      ring
    rw [harg, hqp (-((1 / 2 : ℂ) + z)) τ 0 1, hodd ((1 / 2 : ℂ) + z) τ]
    simp
  · have harg :
        ((τ : ℂ) / 2 - z) = -((τ : ℂ) / 2 + z) + ((1 : ℤ) : ℂ) * (τ : ℂ) + ((0 : ℤ) : ℂ) := by
      push_cast
      ring
    rw [harg, hqp (-((τ : ℂ) / 2 + z)) τ 1 0, hodd ((τ : ℂ) / 2 + z) τ]
    have hexp :
        -Real.pi * Complex.I *
            (((1 : ℤ) : ℂ) ^ 2 * (τ : ℂ) + 2 * ((1 : ℤ) : ℂ) * (-((τ : ℂ) / 2 + z))) =
          2 * Real.pi * Complex.I * z := by
      push_cast
      ring
    rw [hexp]
    norm_num

/-- At `z = 1 / 2`, any lattice shift `u τ + v` with `u ≠ 0` strictly increases the norm of a
Jacobi quasi-periodic function with lattice zero set `ℤ τ + ℤ`. -/
theorem norm_shift_gt
    (θ : ℂ → ℍ → ℂ)
    (hqp : ∀ (z : ℂ) (τ : ℍ) (u v : ℤ),
      θ (z + (u : ℂ) * (τ : ℂ) + (v : ℂ)) τ =
        (-1 : ℂ) ^ (u + v) *
          Complex.exp (-Real.pi * Complex.I * ((u : ℂ) ^ 2 * (τ : ℂ) + 2 * (u : ℂ) * z)) *
          θ z τ)
    (hzero : ∀ (z : ℂ) (τ : ℍ), θ z τ = 0 ↔ ∃ u v : ℤ, z = (u : ℂ) * (τ : ℂ) + (v : ℂ))
    (τ : ℍ) (u v : ℤ) (hu : u ≠ 0) :
    ‖θ (1 / 2 : ℂ) τ‖ < ‖θ ((1 / 2 : ℂ) + (u : ℂ) * (τ : ℂ) + (v : ℂ)) τ‖ := by
  have hne : θ (1 / 2 : ℂ) τ ≠ 0 := (half_periods_ne_zero θ hzero τ).2.2.2.1
  have hnorm_pos : 0 < ‖θ (1 / 2 : ℂ) τ‖ := norm_pos_iff.mpr hne
  rw [hqp (1 / 2 : ℂ) τ u v, norm_mul, norm_mul]
  have hsign : ‖(-1 : ℂ) ^ (u + v)‖ = 1 := by
    rw [norm_zpow]
    norm_num
  have hre :
      (-Real.pi * Complex.I * ((u : ℂ) ^ 2 * (τ : ℂ) + 2 * (u : ℂ) * (1 / 2 : ℂ))).re =
        Real.pi * (u : ℝ) ^ 2 * τ.im := by
    have hsimp :
        -Real.pi * Complex.I * ((u : ℂ) ^ 2 * (τ : ℂ) + 2 * (u : ℂ) * (1 / 2 : ℂ)) =
          (((-Real.pi * (u : ℝ) ^ 2 : ℝ) : ℂ) * (τ : ℂ)) * Complex.I +
            (((-Real.pi * (u : ℝ) : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [hsimp, Complex.add_re, Complex.mul_I_re, Complex.mul_I_re,
      Complex.im_ofReal_mul, Complex.ofReal_im, UpperHalfPlane.coe_im]
    ring
  have hu_real_ne : (u : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hu
  have hu_sq_pos : 0 < (u : ℝ) ^ 2 := sq_pos_of_ne_zero hu_real_ne
  have hexp_gt_one :
      1 < ‖Complex.exp (-Real.pi * Complex.I *
        ((u : ℂ) ^ 2 * (τ : ℂ) + 2 * (u : ℂ) * (1 / 2 : ℂ)))‖ := by
    rw [Complex.norm_exp, hre, Real.one_lt_exp_iff]
    exact mul_pos (mul_pos Real.pi_pos hu_sq_pos) τ.im_pos
  rw [hsign, one_mul]
  exact lt_mul_of_one_lt_left hnorm_pos hexp_gt_one

/-- Specialization to the Gaussian square-lattice modulus `τ = i`: there exists an odd entire
function `f : ℂ → ℂ` vanishing precisely on `ℤ i + ℤ`, nonvanishing at `1 / 2`, and satisfying
`f (z + 1) = -f z` and `f (z + i) = -exp(π - 2 π i z) f z`. -/
theorem gaussian_theta_exists :
    ∃ f : ℂ → ℂ,
      Differentiable ℂ f ∧
      (∀ z : ℂ, f (-z) = -f z) ∧
      (∀ z : ℂ, f (z + 1) = -f z) ∧
      (∀ z : ℂ,
        f (z + Complex.I) =
          -Complex.exp ((Real.pi : ℂ) - 2 * Real.pi * Complex.I * z) * f z) ∧
      (∀ z : ℂ, f z = 0 ↔ ∃ u v : ℤ, z = (u : ℂ) * Complex.I + (v : ℂ)) ∧
      f (1 / 2 : ℂ) ≠ 0 := by
  obtain ⟨θ₁, hdiff, hodd, hqp, hzero⟩ := exists_odd_jacobiTheta_quasiPeriodic
  let τI : ℍ := _root_.UpperHalfPlane.I
  refine ⟨fun z ↦ θ₁ z τI, hdiff τI, fun z ↦ hodd z τI, ?_, ?_, ?_, ?_⟩
  · intro z
    have h1 := hqp z τI 0 1
    simpa using h1
  · intro z
    have hI := hqp z τI 1 0
    have hcoe : (τI : ℂ) = Complex.I := rfl
    rw [hcoe] at hI
    have hexp :
        -Real.pi * Complex.I * (((1 : ℤ) : ℂ) ^ 2 * Complex.I + 2 * ((1 : ℤ) : ℂ) * z) =
          (Real.pi : ℂ) - 2 * Real.pi * Complex.I * z := by
      push_cast
      calc
        -(Real.pi : ℂ) * Complex.I * (1 ^ 2 * Complex.I + 2 * 1 * z)
          = -(Real.pi : ℂ) * (Complex.I ^ 2) - 2 * (Real.pi : ℂ) * Complex.I * z := by ring
        _ = (Real.pi : ℂ) - 2 * Real.pi * Complex.I * z := by
          rw [Complex.I_sq]
          ring
    have hlhs : z + (((1 : ℤ) : ℂ) * Complex.I) + ((0 : ℤ) : ℂ) = z + Complex.I := by
      push_cast
      ring
    rw [hlhs, hexp] at hI
    simpa using hI
  · intro z
    exact hzero z τI
  · exact (half_periods_ne_zero θ₁ hzero τI).2.2.2.1

end PaperLib.NumberTheory.EulerSystems.Kato.JacobiThetaPeriodicity

end
