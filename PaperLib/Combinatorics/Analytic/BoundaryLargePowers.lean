module

public import PaperLib.Combinatorics.Analytic.LargePowers
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Closed-Disc $C^2$ Boundary Large-Powers Saddle-Point Asymptotics

Extends `PaperLib.Combinatorics.Analytic.LargePowers` from open-disc analytic series to real
power series converging absolutely on the closed disc `|z| ≤ t₀` with `C^2` regularity along the
boundary circle `|z| = t₀`, i.e., `Summable (fun n ↦ (n : ℝ) ^ 2 * ‖coeff n φ‖ * t₀ ^ n)`.

Under this `C^2` boundary moment condition, the circle evaluation `θ ↦ φ(t₀ e^{iθ})` is of class
`ContDiff ℝ 2`, and the centered tilted characteristic function admits a quadratic Taylor expansion
`1 - (φ.tiltedVar t₀ / 2) θ^2 + o(θ^2)` as `θ → 0`. Combined with the closed-disc polar Cauchy
integral formula and strict off-axis circle dominance for aperiodic nonnegative series, this yields
the Gaussian saddle-point asymptotic for `[z^{j_n}] (W(z) φ(z)^n)` at a boundary point `t₀`
whenever `∑ ‖coeff n W‖ * t₀ ^ n < ∞` and `W(t₀) ≠ 0`.

## Main declarations

* Closed-disc summability, continuity, `HasDerivWithinAt`, and polar Cauchy integral:
  `PowerSeries.summable_norm_coeff_mul_pow_of_summable_sq`,
  `PowerSeries.summable_mul_norm_coeff_mul_pow_of_summable_sq`,
  `PowerSeries.summable_norm_coeff_derivative_mul_pow_of_summable_sq`,
  `PowerSeries.summable_norm_coeff_derivative_derivative_mul_pow_of_summable_sq`,
  `PowerSeries.summable_norm_coeff_mul_pow_mul`,
  `PowerSeries.summable_norm_coeff_mul_pow_pow`,
  `PowerSeries.evalAt_pow_of_summable_norm`,
  `PowerSeries.evalAt_deflate_pow_of_summable`,
  `PowerSeries.continuous_evalAt_circle_of_summable`,
  `PowerSeries.continuousOn_evalAt_closedBall_of_summable`,
  `PowerSeries.hasDerivWithinAt_evalAt_closedBall_of_summable`,
  `PowerSeries.hasDerivWithinAt_evalAt_Icc_of_summable`,
  `PowerSeries.coeff_eq_polar_integral_complex_of_summable`.
* Closed-disc moments, tilted variance positivity, deflation scaling, and strict circle dominance:
  `PowerSeries.hasSum_mul_coeff_mul_pow_of_summable_sq`,
  `PowerSeries.hasSum_sq_mul_coeff_mul_pow_of_summable_sq`,
  `PowerSeries.hasSum_sq_sub_tiltedMean_mul_coeff_mul_pow_of_summable_sq`,
  `PowerSeries.tiltedMean_eq_mul_deflate_of_summable_sq`,
  `PowerSeries.tiltedVar_eq_sq_mul_deflate_of_summable_sq`,
  `PowerSeries.tiltedVar_pos_of_summable_sq_of_coeffPeriod_eq_one`,
  `PowerSeries.norm_evalAt_complex_lt_of_summable_of_coeffPeriod_eq_one`,
  `PowerSeries.exists_lt_one_norm_div_evalAt_of_summable_of_coeffPeriod_eq_one`.
* `C^2` boundary circle regularity, large-powers saddle-point asymptotic, and quartic witness:
  `PowerSeries.contDiff_evalAt_circle_of_summable_sq`,
  `PowerSeries.isEquivalent_coeff_mul_pow_of_summable_sq_of_coeffPeriod_eq_one`,
  `PowerSeries.isEquivalent_coeff_inv_quartic_large_powers`.
-/

public section

open scoped ENNReal PowerSeries Topology
open Asymptotics Filter MeasureTheory

namespace PowerSeries

/-! ### Closed-Disc Moment Summability, Continuity, and Boundary Differentiation -/

section ClosedDiscCalculus

private lemma norm_mul_cexp_I_ofReal' {r : ℝ} (hr0 : 0 ≤ r) (θ : ℝ) :
    ‖(r : ℂ) * Complex.exp (Complex.I * θ)‖ = r := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, Complex.norm_exp_I_mul_ofReal, mul_one]

/-- If `∑ n^2 ‖coeff n f‖ t₀^n < ∞` with `0 ≤ t₀`, then `∑ ‖coeff n f‖ t₀^n < ∞`. -/
theorem summable_norm_coeff_mul_pow_of_summable_sq {f : ℝ⟦X⟧} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hf : Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖coeff n f‖ * t₀ ^ n) :
    Summable fun n : ℕ ↦ ‖coeff n f‖ * t₀ ^ n := by
  rw [← summable_nat_add_iff 1] at hf ⊢
  refine hf.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (n + 1 : ℕ) := Nat.one_le_cast.mpr (Nat.succ_pos n)
    nlinarith
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hn1 (norm_nonneg _)) (pow_nonneg ht₀ _)

/-- If `∑ n^2 ‖coeff n f‖ t₀^n < ∞` with `0 ≤ t₀`, then `∑ n ‖coeff n f‖ t₀^n < ∞`. -/
theorem summable_mul_norm_coeff_mul_pow_of_summable_sq {f : ℝ⟦X⟧} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hf : Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖coeff n f‖ * t₀ ^ n) :
    Summable fun n : ℕ ↦ (n : ℝ) * ‖coeff n f‖ * t₀ ^ n := by
  refine hf.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  cases n with
  | zero => simp
  | succ m =>
    have hn1 : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (m + 1 : ℕ) := Nat.one_le_cast.mpr (Nat.succ_pos m)
      nlinarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn1 (norm_nonneg _))
      (pow_nonneg ht₀ _)

/-- If `∑ n^2 ‖coeff n f‖ t₀^n < ∞` with `0 ≤ t₀`, then `∑ ‖coeff n (d⁄dX f)‖ t₀^n < ∞`. -/
theorem summable_norm_coeff_derivative_mul_pow_of_summable_sq {f : ℝ⟦X⟧} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hf : Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖coeff n f‖ * t₀ ^ n) :
    Summable fun n : ℕ ↦ ‖coeff n (d⁄dX f)‖ * t₀ ^ n := by
  rcases eq_or_lt_of_le ht₀ with rfl | ht₀_pos
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    simp only [Finset.mem_singleton] at hn
    simp [zero_pow hn]
  · rw [← summable_nat_add_iff 1] at hf
    refine (hf.mul_left t₀⁻¹).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    rw [coeff_derivative, norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
    have hc : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; rfl
    have hn1 : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (n + 1 : ℕ) := Nat.one_le_cast.mpr (Nat.succ_pos n)
      nlinarith
    calc ‖coeff (n + 1) f‖ * ((n : ℝ) + 1) * t₀ ^ n
        = t₀⁻¹ * (((n + 1 : ℕ) : ℝ) * ‖coeff (n + 1) f‖ * t₀ ^ (n + 1)) := by
          rw [hc, pow_succ]; field_simp [ht₀_pos.ne']
      _ ≤ t₀⁻¹ * (((n + 1 : ℕ) : ℝ) ^ 2 * ‖coeff (n + 1) f‖ * t₀ ^ (n + 1)) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn1 (norm_nonneg _))
              (pow_nonneg ht₀_pos.le _)) (inv_nonneg.mpr ht₀_pos.le)

/-- If `∑ n^2 ‖coeff n f‖ t₀^n < ∞` with `0 ≤ t₀`, then
`∑ ‖coeff n (d⁄dX (d⁄dX f))‖ t₀^n < ∞`. -/
theorem summable_norm_coeff_derivative_derivative_mul_pow_of_summable_sq {f : ℝ⟦X⟧} {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) (hf : Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖coeff n f‖ * t₀ ^ n) :
    Summable fun n : ℕ ↦ ‖coeff n (d⁄dX (d⁄dX f))‖ * t₀ ^ n := by
  rcases eq_or_lt_of_le ht₀ with rfl | ht₀_pos
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    simp only [Finset.mem_singleton] at hn
    simp [zero_pow hn]
  · rw [← summable_nat_add_iff 2] at hf
    refine (hf.mul_left (t₀ ^ 2)⁻¹).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    rw [coeff_derivative, coeff_derivative, norm_mul, norm_mul,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 1),
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
    have hc : (((n : ℝ) + 1 + 1) * ((n : ℝ) + 1)) ≤ ((n + 2 : ℕ) : ℝ) ^ 2 := by
      have : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; rfl
      rw [this]; nlinarith
    have hcoeff : coeff (n + 1 + 1) f = coeff (n + 2) f := rfl
    have hrew : ‖coeff (n + 1 + 1) f‖ * (((n + 1 : ℕ) : ℝ) + 1) * ((n : ℝ) + 1) * t₀ ^ n =
        (t₀ ^ 2)⁻¹ * ((((n : ℝ) + 1 + 1) * ((n : ℝ) + 1)) *
          ‖coeff (n + 2) f‖ * t₀ ^ (n + 2)) := by
      rw [hcoeff, pow_add]; push_cast; field_simp [ht₀_pos.ne']
    rw [hrew]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
        (pow_nonneg ht₀_pos.le _)) (inv_nonneg.mpr (sq_nonneg t₀))

private lemma summable_norm_coeff_of_derivative_summable {f : ℝ⟦X⟧} {R : ℝ} (hR : 0 ≤ R)
    (hf' : Summable fun n : ℕ ↦ ‖coeff n (d⁄dX f)‖ * R ^ n) :
    Summable fun n : ℕ ↦ ‖coeff n f‖ * R ^ n := by
  rw [← summable_nat_add_iff 1]
  refine (hf'.mul_left R).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  rw [coeff_derivative, norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1),
    pow_succ]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  calc ‖coeff (n + 1) f‖ * (R ^ n * R)
      ≤ (‖coeff (n + 1) f‖ * ((n : ℝ) + 1)) * (R ^ n * R) := by
        gcongr; exact le_mul_of_one_le_right (norm_nonneg _) hn1
    _ = R * (‖coeff (n + 1) f‖ * ((n : ℝ) + 1) * R ^ n) := by ring

/-- Closure of boundary absolute summability under multiplication: if `∑ ‖coeff k W‖ * t₀ ^ k < ∞`
and `∑ ‖coeff k F‖ * t₀ ^ k < ∞` with `0 ≤ t₀`, then `∑ ‖coeff k (W * F)‖ * t₀ ^ k < ∞`. -/
theorem summable_norm_coeff_mul_pow_mul {R : Type*} [NormedRing R] {W F : R⟦X⟧} {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) (hW : Summable fun k : ℕ ↦ ‖coeff k W‖ * t₀ ^ k)
    (hF : Summable fun k : ℕ ↦ ‖coeff k F‖ * t₀ ^ k) :
    Summable fun k : ℕ ↦ ‖coeff k (W * F)‖ * t₀ ^ k := by
  let a : ℕ → ℝ := fun k ↦ ‖coeff k W‖ * t₀ ^ k
  let b : ℕ → ℝ := fun k ↦ ‖coeff k F‖ * t₀ ^ k
  have hmul : Summable fun p : ℕ × ℕ ↦ a p.1 * b p.2 :=
    hW.mul_of_nonneg hF (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hanti := summable_sum_mul_antidiagonal_of_summable_mul hmul
  refine hanti.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
  rw [coeff_mul]
  calc ‖∑ p ∈ Finset.antidiagonal k, coeff p.1 W * coeff p.2 F‖ * t₀ ^ k
      ≤ (∑ p ∈ Finset.antidiagonal k, ‖coeff p.1 W‖ * ‖coeff p.2 F‖) * t₀ ^ k := by
        gcongr
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
        exact norm_mul_le _ _
    _ = ∑ p ∈ Finset.antidiagonal k, a p.1 * b p.2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [← Finset.mem_antidiagonal.mp hp, pow_add]
        dsimp [a, b]; ring

/-- Closure of boundary absolute summability under powers `φ ^ n` when `0 ≤ t₀`. -/
theorem summable_norm_coeff_mul_pow_pow {R : Type*} [NormedRing R] {φ : R⟦X⟧}
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hφ : Summable fun k : ℕ ↦ ‖coeff k φ‖ * t₀ ^ k) :
    ∀ n : ℕ, Summable fun k : ℕ ↦ ‖coeff k (φ ^ n)‖ * t₀ ^ k
  | 0 => by
    refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    simp only [Finset.mem_singleton] at hk
    rw [pow_zero, coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h hk, norm_zero, zero_mul]
  | n + 1 =>
    (pow_succ φ n).symm ▸
      summable_norm_coeff_mul_pow_mul ht₀ (summable_norm_coeff_mul_pow_pow ht₀ hφ n) hφ

/-- Multiplicativity of `evalAt` on powers `f ^ n` under closed-disc absolute summability. -/
theorem evalAt_pow_of_summable_norm {R A : Type*} [NormedCommRing R] [NormedRing A]
    [Algebra R A] [IsBoundedSMul R A] [CompleteSpace A] {f : R⟦X⟧} {b : A}
    (hf : Summable fun k : ℕ ↦ ‖coeff k f‖ * ‖b‖ ^ k) :
    ∀ n : ℕ, (f ^ n).evalAt b = (f.evalAt b) ^ n
  | 0 => by simp
  | n + 1 => by
    have hf_norm := summable_norm_coeff_mul_pow_pow (norm_nonneg b) hf n
    have hn : Summable fun k : ℕ ↦ ‖coeff k (f ^ n) • b ^ k‖ :=
      summable_norm_smul_pow_of_summable_norm_mul_pow hf_norm
    have h1 : Summable fun k : ℕ ↦ ‖coeff k f • b ^ k‖ :=
      summable_norm_smul_pow_of_summable_norm_mul_pow hf
    rw [pow_succ, pow_succ, evalAt_mul_of_summable_norm hn h1,
      evalAt_pow_of_summable_norm hf n]

/-- Evaluating `f.deflate q` at `b ^ q` agrees with `f.evalAt b` over any complete normed algebra
when `f` is supported on multiples of `q` and `∑ ‖coeff n f‖ * ‖b‖ ^ n < ∞`. -/
theorem evalAt_deflate_pow_of_summable {R A : Type*} [NormedCommRing R] [NormedRing A]
    [Algebra R A] [IsBoundedSMul R A] [CompleteSpace A] {f : R⟦X⟧} {q : ℕ} (hq : 0 < q)
    (hdvd : ∀ n : ℕ, coeff n f ≠ 0 → q ∣ n) {b : A}
    (hf : Summable fun n : ℕ ↦ ‖coeff n f‖ * ‖b‖ ^ n) :
    (f.deflate q).evalAt (b ^ q) = f.evalAt b := by
  have hzero : ∀ m : ℕ, m ∉ Set.range (fun n : ℕ ↦ q * n) → coeff m f • b ^ m = 0 := fun m hm ↦ by
    rw [show coeff m f = 0 by by_contra h; exact hm (let ⟨k, hk⟩ := hdvd m h; ⟨k, hk.symm⟩),
      zero_smul]
  have hf_sum : Summable fun n : ℕ ↦ ‖coeff n f • b ^ n‖ :=
    summable_norm_smul_pow_of_summable_norm_mul_pow hf
  have hdef_sum : Summable fun n : ℕ ↦ ‖coeff n (f.deflate q)‖ * ‖b ^ q‖ ^ n := by
    refine (hf.comp_injective (mul_right_injective₀ hq.ne')).of_nonneg_of_le
      (fun _ ↦ by positivity) fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [coeff_deflate, pow_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_pow_le' b hq) n)
      (norm_nonneg _)
  have hdef_smul : Summable fun n : ℕ ↦ ‖coeff n (f.deflate q) • (b ^ q) ^ n‖ :=
    summable_norm_smul_pow_of_summable_norm_mul_pow hdef_sum
  exact (hasSum_evalAt_of_summable_norm hdef_smul).unique
    ((((mul_right_injective₀ hq.ne').hasSum_iff hzero).mpr
      (hasSum_evalAt_of_summable_norm hf_sum)).congr_fun fun n ↦ by
        dsimp only [Function.comp_apply]; rw [coeff_deflate, pow_mul])

/-- Continuity of `θ ↦ f.evalAt (r * exp (i θ))` assuming absolute summability at `r ≥ 0`. -/
theorem continuous_evalAt_circle_of_summable {f : ℝ⟦X⟧} {r : ℝ} (hr0 : 0 ≤ r)
    (hf : Summable fun n : ℕ ↦ ‖coeff n f‖ * r ^ n) :
    Continuous fun θ : ℝ ↦ f.evalAt ((r : ℂ) * Complex.exp (Complex.I * θ)) := by
  have heq : (fun θ : ℝ ↦ f.evalAt ((r : ℂ) * Complex.exp (Complex.I * θ))) = fun θ : ℝ ↦
      ∑' k : ℕ, ((coeff k f : ℝ) : ℂ) * ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ k := by
    ext θ
    have hsum : Summable fun k : ℕ ↦
        ‖coeff k f • ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ k‖ :=
      summable_norm_smul_pow_of_summable_norm_mul_pow
        (by simpa only [norm_mul_cexp_I_ofReal' hr0 θ] using hf)
    simpa only [Algebra.smul_def, Complex.coe_algebraMap] using
      (hasSum_evalAt_of_summable_norm hsum).tsum_eq.symm
  rw [heq]
  refine continuous_tsum (fun k ↦ by fun_prop) hf fun k θ ↦ ?_
  rw [norm_mul, Complex.norm_real, norm_pow, norm_mul_cexp_I_ofReal' hr0 θ]

/-- Continuity of `f.evalAt` on the closed disc `Metric.closedBall 0 r` over any complete normed
`ℝ`-field whenever `∑ ‖coeff n f‖ * r ^ n < ∞`. -/
theorem continuousOn_evalAt_closedBall_of_summable {A : Type*} [NormedField A] [NormedAlgebra ℝ A]
    [CompleteSpace A] {f : ℝ⟦X⟧} {r : ℝ} (hf : Summable fun n : ℕ ↦ ‖coeff n f‖ * r ^ n) :
    ContinuousOn (fun z : A ↦ f.evalAt z) (Metric.closedBall (0 : A) r) := by
  have hunif : TendstoUniformlyOn
      (fun N z ↦ ∑ n ∈ Finset.range N, coeff n f • z ^ n)
      (fun z ↦ f.evalAt z) atTop (Metric.closedBall (0 : A) r) := by
    refine (tendstoUniformlyOn_tsum_nat hf fun n z hz ↦ ?_).congr_right fun z _ ↦ by
      rw [evalAt_def]
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [norm_smul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz n) (norm_nonneg _)
  exact hunif.continuousOn (Eventually.of_forall fun N ↦ by fun_prop).frequently

private lemma mul_sum_pow_range_eq_sub_pow {w z : ℂ} :
    ∀ n : ℕ, (w - z) * (∑ j ∈ Finset.range n, w ^ j * z ^ (n - 1 - j)) = w ^ n - z ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hsub : ∀ j ∈ Finset.range n, w ^ j * z ^ (n - j) = z * (w ^ j * z ^ (n - 1 - j)) := by
      intro j hj
      have hjn : j < n := Finset.mem_range.mp hj
      rw [← mul_left_comm, ← pow_succ', show n - 1 - j + 1 = n - j by omega]
    rw [Finset.sum_congr rfl hsub, ← Finset.mul_sum, mul_add, mul_left_comm,
      mul_sum_pow_range_eq_sub_pow n]
    ring

/-- Complex differentiation of `f.evalAt` within the closed disc `Metric.closedBall 0 R` assuming
`∑ ‖coeff n (d⁄dX f)‖ * R ^ n < ∞` (`R ≥ 0`). -/
theorem hasDerivWithinAt_evalAt_closedBall_of_summable {f : ℝ⟦X⟧} {R : ℝ} (hR : 0 ≤ R)
    (hf' : Summable fun n : ℕ ↦ ‖coeff n (d⁄dX f)‖ * R ^ n) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) R) :
    HasDerivWithinAt (fun w : ℂ ↦ f.evalAt w) ((d⁄dX f).evalAt z)
      (Metric.closedBall (0 : ℂ) R) z := by
  have hf := summable_norm_coeff_of_derivative_summable hR hf'
  have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  let S : Set ℂ := Metric.closedBall (0 : ℂ) R
  let g : ℕ → ℂ → ℂ := fun n w ↦
    ((coeff n f : ℝ) : ℂ) * ∑ j ∈ Finset.range n, w ^ j * z ^ (n - 1 - j)
  let u : ℕ → ℝ
    | 0 => 0
    | m + 1 => ‖coeff m (d⁄dX f)‖ * R ^ m
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact hf'
  have hg_bnd : ∀ n : ℕ, ∀ w ∈ S, ‖g n w‖ ≤ u n := by
    intro n w hw
    have hwR : ‖w‖ ≤ R := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hw
    cases n with
    | zero => simp [g, u]
    | succ m =>
      have hsum_le :
          ‖∑ j ∈ Finset.range (m + 1), w ^ j * z ^ (m - j)‖ ≤ ((m : ℝ) + 1) * R ^ m := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ j ∈ Finset.range (m + 1), ‖w ^ j * z ^ (m - j)‖
            ≤ ∑ j ∈ Finset.range (m + 1), R ^ m := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              rw [norm_mul, norm_pow, norm_pow,
                show R ^ m = R ^ j * R ^ (m - j) by rw [← pow_add, Nat.add_sub_cancel' hjm]]
              exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg w) hwR j)
                (pow_le_pow_left₀ (norm_nonneg z) hzR _) (by positivity) (pow_nonneg hR j)
          _ = ((m : ℝ) + 1) * R ^ m := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
      simp only [g, u, Nat.add_sub_cancel, norm_mul, Complex.norm_real, coeff_derivative]
      rw [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
      calc ‖coeff (m + 1) f‖ * ‖∑ j ∈ Finset.range (m + 1), w ^ j * z ^ (m - j)‖
          ≤ ‖coeff (m + 1) f‖ * (((m : ℝ) + 1) * R ^ m) :=
            mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)
        _ = ‖coeff (m + 1) f‖ * ((m : ℝ) + 1) * R ^ m := by ring
  let D : ℂ → ℂ := fun w ↦ ∑' n : ℕ, g n w
  have hD_cont : ContinuousOn D S :=
    continuousOn_tsum (fun n ↦ by fun_prop) hu fun n w hw ↦ hg_bnd n w hw
  have hDz : D z = (d⁄dX f).evalAt z := by
    have hD_sum : Summable (fun n ↦ g n z) := .of_norm_bounded hu fun n ↦ hg_bnd n z hz
    dsimp only [D]
    rw [hD_sum.tsum_eq_zero_add, show g 0 z = 0 by simp [g], zero_add, evalAt_def]
    refine tsum_congr fun m ↦ ?_
    simp only [g, Nat.add_sub_cancel, coeff_derivative, Complex.real_smul]
    have hterm : ∑ j ∈ Finset.range (m + 1), z ^ j * z ^ (m - j) = ((m : ℂ) + 1) * z ^ m := by
      calc ∑ j ∈ Finset.range (m + 1), z ^ j * z ^ (m - j)
          = ∑ _j ∈ Finset.range (m + 1), z ^ m := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [← pow_add, Nat.add_sub_cancel' hjm]
        _ = ((m : ℂ) + 1) * z ^ m := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
    rw [hterm]
    push_cast
    ring
  have hdiff_eq : ∀ w ∈ S, f.evalAt w - f.evalAt z - (w - z) • ((d⁄dX f).evalAt z) =
      (w - z) * (D w - D z) := by
    intro w hw
    have hwR : ‖w‖ ≤ R := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hw
    have hsum_w : Summable (fun n : ℕ ↦ coeff n f • w ^ n) := by
      refine .of_norm (hf.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
      rw [norm_smul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hwR n) (norm_nonneg _)
    have hsum_z : Summable (fun n : ℕ ↦ coeff n f • z ^ n) := by
      refine .of_norm (hf.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
      rw [norm_smul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzR n) (norm_nonneg _)
    have hsum_gw : Summable (fun n : ℕ ↦ g n w) := .of_norm_bounded hu fun n ↦ hg_bnd n w hw
    have hmul_D : (w - z) * D w = f.evalAt w - f.evalAt z := by
      dsimp only [D]
      rw [← tsum_mul_left, evalAt_def, evalAt_def, ← hsum_w.tsum_sub hsum_z]
      refine tsum_congr fun n ↦ ?_
      simp only [g, Complex.real_smul, mul_left_comm (w - z), mul_sum_pow_range_eq_sub_pow n]
      ring
    rw [← hDz, smul_eq_mul, ← hmul_D]
    ring
  rw [hasDerivWithinAt_iff_isLittleO]
  have ho : (fun w : ℂ ↦ (w - z) * (D w - D z)) =o[𝓝[S] z] fun w : ℂ ↦ w - z := by
    have hlim : Tendsto (fun w : ℂ ↦ D w - D z) (𝓝[S] z) (𝓝 0) :=
      sub_self (D z) ▸ ((hD_cont z hz).tendsto.sub tendsto_const_nhds)
    simpa only [mul_one] using
      (Asymptotics.isBigO_refl (fun w : ℂ ↦ w - z) (𝓝[S] z)).mul_isLittleO
        ((Asymptotics.isLittleO_one_iff ℂ).mpr hlim)
  exact ho.congr' (eventually_mem_nhdsWithin.mono fun w hw ↦ (hdiff_eq w hw).symm)
    (Eventually.of_forall fun _ ↦ rfl)

/-- Real differentiation of `f.evalAt` within `Set.Icc (-R) R` assuming
`∑ ‖coeff n (d⁄dX f)‖ * R ^ n < ∞` (`R ≥ 0`). -/
theorem hasDerivWithinAt_evalAt_Icc_of_summable {f : ℝ⟦X⟧} {R : ℝ} (hR : 0 ≤ R)
    (hf' : Summable fun n : ℕ ↦ ‖coeff n (d⁄dX f)‖ * R ^ n) {x : ℝ}
    (hx : x ∈ Set.Icc (-R) R) :
    HasDerivWithinAt f.evalAt ((d⁄dX f).evalAt x) (Set.Icc (-R) R) x := by
  have hxC : (x : ℂ) ∈ Metric.closedBall (0 : ℂ) R := by
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact hx
  have hC := hasDerivWithinAt_evalAt_closedBall_of_summable hR hf' hxC
  have hmaps : Set.MapsTo Complex.ofRealCLM (Set.Icc (-R) R) (Metric.closedBall (0 : ℂ) R) := by
    intro t ht
    rw [Metric.mem_closedBall, dist_zero_right, Complex.ofRealCLM_apply, Complex.norm_real,
      Real.norm_eq_abs, abs_le]
    exact ht
  have hcomp := hC.comp x (Complex.ofRealCLM.hasDerivWithinAt) hmaps
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt x hcomp
  refine (hre.congr_deriv ?_).congr_of_eventuallyEq ?_ ?_
  · simp [Complex.ofRealCLM_apply, evalAt_complex_ofReal]
  · filter_upwards with t
    simp [evalAt_complex_ofReal]
  · simp [evalAt_complex_ofReal]

private lemma intervalIntegral_cexp_sub_mul_I' (k n : ℕ) :
    (∫ θ in (-Real.pi)..Real.pi, Complex.exp (((k : ℂ) - (n : ℂ)) * Complex.I * θ)) =
      if k = n then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hkn
  · subst hkn; simp [sub_eq_add_neg, two_mul]
  · rw [integral_exp_mul_complex
      (mul_ne_zero (sub_ne_zero.mpr (Nat.cast_injective.ne hkn)) Complex.I_ne_zero)]
    let d : ℤ := (k : ℤ) - (n : ℤ)
    rw [show (((k : ℂ) - (n : ℂ)) * Complex.I * (Real.pi : ℂ)) =
      (((k : ℂ) - (n : ℂ)) * Complex.I * ((-Real.pi : ℝ) : ℂ)) +
        (d : ℂ) * (2 * Real.pi * Complex.I) by
      rw [show (d : ℂ) = (k : ℂ) - (n : ℂ) by dsimp only [d]; push_cast; rfl]; push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I d, mul_one, sub_self, zero_div]

/-- **Polar Cauchy coefficient integral formula on closed discs**: for `f : ℝ⟦X⟧`, `0 < r`,
`∑ ‖coeff k f‖ * r ^ k < ∞`, and `n : ℕ`,
`((coeff n f : ℝ) : ℂ) = ((r : ℂ) ^ n)⁻¹ / (2 * π) * ∫_{-π}^{π} f(r e^{iθ}) e^{-inθ} dθ`. -/
theorem coeff_eq_polar_integral_complex_of_summable {f : ℝ⟦X⟧} {r : ℝ} (hr0 : 0 < r)
    (hf : Summable fun k : ℕ ↦ ‖coeff k f‖ * r ^ k) (n : ℕ) :
    ((coeff n f : ℝ) : ℂ) = ((r : ℂ) ^ n)⁻¹ / (2 * Real.pi) *
      ∫ θ in (-Real.pi)..Real.pi, f.evalAt ((r : ℂ) * Complex.exp (Complex.I * θ)) *
        Complex.exp (-(n : ℂ) * Complex.I * θ) := by
  let F : ℕ → ℝ → ℂ := fun k θ ↦
    ((coeff k f : ℝ) : ℂ) * (r : ℂ) ^ k * Complex.exp (((k : ℂ) - (n : ℂ)) * Complex.I * θ)
  have hF_sum : HasSum (fun k ↦ ∫ θ in (-Real.pi)..Real.pi, F k θ)
      (∫ θ in (-Real.pi)..Real.pi, f.evalAt ((r : ℂ) * Complex.exp (Complex.I * θ)) *
        Complex.exp (-(n : ℂ) * Complex.I * θ)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k _ ↦ ‖coeff k f‖ * r ^ k)
      (fun k ↦ (by fun_prop : Continuous fun θ : ℝ ↦ F k θ).aestronglyMeasurable)
      (fun k ↦ ae_of_all _ fun θ _ ↦ ?_) (ae_of_all _ fun _ _ ↦ hf) intervalIntegrable_const
      (ae_of_all _ fun θ _ ↦ ?_)
    · dsimp only [F]
      rw [norm_mul, norm_mul, Complex.norm_real, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hr0.le, show ((k : ℂ) - (n : ℂ)) * Complex.I * (θ : ℂ) =
          Complex.I * (((k : ℝ) - (n : ℝ)) * θ : ℝ) by push_cast; ring,
        Complex.norm_exp_I_mul_ofReal, mul_one]
    · have hsum_z : Summable fun k : ℕ ↦
          ‖coeff k f • ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ k‖ :=
        summable_norm_smul_pow_of_summable_norm_mul_pow
          (by simpa only [norm_mul_cexp_I_ofReal' hr0.le θ] using hf)
      refine ((hasSum_evalAt_of_summable_norm hsum_z).mul_right
        (Complex.exp (-(n : ℂ) * Complex.I * θ))).congr_fun fun k ↦ ?_
      dsimp only [F]
      rw [Algebra.smul_def, Complex.coe_algebraMap, mul_pow, ← Complex.exp_nat_mul]
      rw [show Complex.exp (((k : ℂ) - (n : ℂ)) * Complex.I * (θ : ℂ)) =
        Complex.exp ((k : ℂ) * (Complex.I * (θ : ℂ))) *
          Complex.exp (-(n : ℂ) * Complex.I * (θ : ℂ)) by rw [← Complex.exp_add]; congr 1; ring]
      ring
  have hF_eval : ∀ k : ℕ, (if k = n then ((coeff n f : ℝ) : ℂ) * (r : ℂ) ^ n * (2 * Real.pi : ℂ)
      else 0) = ∫ θ in (-Real.pi)..Real.pi, F k θ := fun k ↦ by
    dsimp only [F]
    rw [intervalIntegral.integral_const_mul, intervalIntegral_cexp_sub_mul_I']
    split_ifs with hkn
    · subst hkn; rfl
    · simp
  rw [(hF_sum.congr_fun hF_eval).unique (hasSum_ite_eq n _)]
  field_simp [pow_ne_zero n (Complex.ofReal_ne_zero.mpr hr0.ne'),
    mul_ne_zero (two_ne_zero (α := ℂ)) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]

end ClosedDiscCalculus

/-! ### Closed-Disc Moments, Tilted Variance Positivity, and Circle Dominance -/

section MomentsAndDominance

/-- First moment identity on the boundary: `∑ k * coeff k f * t₀^k = t₀ * (d⁄dX f).evalAt t₀`. -/
theorem hasSum_mul_coeff_mul_pow_of_summable_sq {f : ℝ⟦X⟧} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hf : Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖coeff n f‖ * t₀ ^ n) :
    HasSum (fun k : ℕ ↦ (k : ℝ) * coeff k f * t₀ ^ k) (t₀ * (d⁄dX f).evalAt t₀) := by
  have hd_norm := summable_norm_coeff_derivative_mul_pow_of_summable_sq ht₀ hf
  have hsum_d : Summable fun n : ℕ ↦ ‖coeff n (d⁄dX f) • t₀ ^ n‖ :=
    summable_norm_smul_pow_of_summable_norm_mul_pow
      (by simpa only [Real.norm_of_nonneg ht₀] using hd_norm)
  have hdf := (hasSum_evalAt_of_summable_norm hsum_d).mul_left t₀
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  refine hdf.congr_fun fun k ↦ ?_
  rw [coeff_derivative, smul_eq_mul]
  push_cast
  ring

/-- Second raw moment identity on the boundary:
`∑ k^2 * coeff k f * t₀^k = t₀^2 * (d⁄dX (d⁄dX f)).evalAt t₀ + t₀ * (d⁄dX f).evalAt t₀`. -/
theorem hasSum_sq_mul_coeff_mul_pow_of_summable_sq {f : ℝ⟦X⟧} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hf : Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖coeff n f‖ * t₀ ^ n) :
    HasSum (fun k : ℕ ↦ (k : ℝ) ^ 2 * coeff k f * t₀ ^ k)
      (t₀ ^ 2 * (d⁄dX (d⁄dX f)).evalAt t₀ + t₀ * (d⁄dX f).evalAt t₀) := by
  have h1 := hasSum_mul_coeff_mul_pow_of_summable_sq ht₀ hf
  have hdd_norm := summable_norm_coeff_derivative_derivative_mul_pow_of_summable_sq ht₀ hf
  have hsum_dd : Summable fun n : ℕ ↦ ‖coeff n (d⁄dX (d⁄dX f)) • t₀ ^ n‖ :=
    summable_norm_smul_pow_of_summable_norm_mul_pow
      (by simpa only [Real.norm_of_nonneg ht₀] using hdd_norm)
  have h2 := (hasSum_evalAt_of_summable_norm hsum_dd).mul_left (t₀ ^ 2)
  have h2' : HasSum (fun k : ℕ ↦ (k : ℝ) * ((k : ℝ) - 1) * coeff k f * t₀ ^ k)
      (t₀ ^ 2 * (d⁄dX (d⁄dX f)).evalAt t₀) := by
    rw [← hasSum_nat_add_iff' 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
      Nat.cast_one, sub_self, mul_zero, zero_mul, sub_zero]
    refine h2.congr_fun fun k ↦ ?_
    rw [coeff_derivative, coeff_derivative, smul_eq_mul]
    push_cast
    ring
  refine (h2'.add h1).congr_fun fun k ↦ ?_
  ring

/-- Centered second moment series at a boundary point `t₀`:
`∑ (k - f.tiltedMean t₀)^2 * coeff k f * t₀^k = f.evalAt t₀ * f.tiltedVar t₀`. -/
theorem hasSum_sq_sub_tiltedMean_mul_coeff_mul_pow_of_summable_sq {f : ℝ⟦X⟧} {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) (hf : Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖coeff n f‖ * t₀ ^ n)
    (hft : f.evalAt t₀ ≠ 0) :
    HasSum (fun k : ℕ ↦ ((k : ℝ) - f.tiltedMean t₀) ^ 2 * coeff k f * t₀ ^ k)
      (f.evalAt t₀ * f.tiltedVar t₀) := by
  have hf0 := summable_norm_coeff_mul_pow_of_summable_sq ht₀ hf
  have hsum0 : Summable fun n : ℕ ↦ ‖coeff n f • t₀ ^ n‖ :=
    summable_norm_smul_pow_of_summable_norm_mul_pow
      (by simpa only [Real.norm_of_nonneg ht₀] using hf0)
  have h0 : HasSum (fun k : ℕ ↦ coeff k f * t₀ ^ k) (f.evalAt t₀) := by
    simpa only [smul_eq_mul] using hasSum_evalAt_of_summable_norm hsum0
  have h1 := hasSum_mul_coeff_mul_pow_of_summable_sq ht₀ hf
  have h2 := hasSum_sq_mul_coeff_mul_pow_of_summable_sq ht₀ hf
  set μ := f.tiltedMean t₀ with hμ
  have hcomb := (h2.sub (h1.mul_left (2 * μ))).add (h0.mul_left (μ ^ 2))
  have hval : (t₀ ^ 2 * (d⁄dX (d⁄dX f)).evalAt t₀ + t₀ * (d⁄dX f).evalAt t₀ -
      2 * μ * (t₀ * (d⁄dX f).evalAt t₀)) + μ ^ 2 * f.evalAt t₀ =
      f.evalAt t₀ * f.tiltedVar t₀ := by
    have hμf : t₀ * (d⁄dX f).evalAt t₀ = μ * f.evalAt t₀ := by
      rw [hμ, tiltedMean_def, div_mul_cancel₀ _ hft]
    rw [tiltedVar_def, ← hμ, mul_sub, mul_div_cancel₀ _ hft, hμf]
    ring
  rw [hval] at hcomb
  refine hcomb.congr_fun fun k ↦ ?_
  ring

private lemma summable_norm_coeff_sq_deflate {f : ℝ⟦X⟧} {q : ℕ} (hq : 0 < q) {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) (hf : Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖coeff n f‖ * t₀ ^ n) :
    Summable fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖coeff k (f.deflate q)‖ * (t₀ ^ q) ^ k := by
  refine (hf.comp_injective (mul_right_injective₀ hq.ne')).of_nonneg_of_le
    (fun _ ↦ by positivity) fun k ↦ ?_
  dsimp only [Function.comp_apply]
  rw [coeff_deflate, ← pow_mul]
  have h1 : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq
  have hkq0 : (k : ℝ) ≤ (q : ℝ) * (k : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg k) h1
  have hkq : (k : ℝ) ^ 2 ≤ ((q * k : ℕ) : ℝ) ^ 2 := by
    push_cast
    exact pow_le_pow_left₀ (Nat.cast_nonneg k) hkq0 2
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkq (norm_nonneg _))
    (pow_nonneg ht₀ _)

/-- Hayman's tilted mean scales by `q` at a boundary point `t₀ ≥ 0` under finite second moment. -/
theorem tiltedMean_eq_mul_deflate_of_summable_sq {f : ℝ⟦X⟧} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hf : Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖coeff n f‖ * t₀ ^ n) {q : ℕ} (hq : 0 < q)
    (hdvd : ∀ n : ℕ, coeff n f ≠ 0 → q ∣ n) :
    f.tiltedMean t₀ = (q : ℝ) * (f.deflate q).tiltedMean (t₀ ^ q) := by
  have hf0 : Summable fun n : ℕ ↦ ‖coeff n f‖ * ‖t₀‖ ^ n := by
    simpa only [Real.norm_of_nonneg ht₀] using summable_norm_coeff_mul_pow_of_summable_sq ht₀ hf
  have h0 : (f.deflate q).evalAt (t₀ ^ q) = f.evalAt t₀ :=
    evalAt_deflate_pow_of_summable hq hdvd hf0
  have h1 := hasSum_mul_coeff_mul_pow_of_summable_sq ht₀ hf
  have h1_def := (hasSum_mul_coeff_mul_pow_of_summable_sq (pow_nonneg ht₀ q)
    (summable_norm_coeff_sq_deflate hq ht₀ hf)).mul_left (q : ℝ)
  have hzero : ∀ m : ℕ, m ∉ Set.range (fun k : ℕ ↦ q * k) →
      (m : ℝ) * coeff m f * t₀ ^ m = 0 := fun m hm ↦ by
    have hcm : coeff m f = 0 := by
      by_contra h
      exact hm (let ⟨k, hk⟩ := hdvd m h; ⟨k, hk.symm⟩)
    rw [hcm, mul_zero, zero_mul]
  have h1_eq : t₀ * (d⁄dX f).evalAt t₀ =
      (q : ℝ) * (t₀ ^ q * (d⁄dX (f.deflate q)).evalAt (t₀ ^ q)) :=
    (((mul_right_injective₀ hq.ne').hasSum_iff hzero).mpr h1).unique
      (h1_def.congr_fun fun k ↦ by
        dsimp only [Function.comp_apply]; rw [coeff_deflate, ← pow_mul]; push_cast; ring)
  rw [tiltedMean_def, tiltedMean_def, h0, h1_eq, mul_div_assoc]

/-- Hayman's tilted variance scales by `q ^ 2` at a boundary point `t₀ ≥ 0` under finite second
moment. -/
theorem tiltedVar_eq_sq_mul_deflate_of_summable_sq {f : ℝ⟦X⟧} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hf : Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖coeff n f‖ * t₀ ^ n) {q : ℕ} (hq : 0 < q)
    (hdvd : ∀ n : ℕ, coeff n f ≠ 0 → q ∣ n) :
    f.tiltedVar t₀ = (q : ℝ) ^ 2 * (f.deflate q).tiltedVar (t₀ ^ q) := by
  have hf0 : Summable fun n : ℕ ↦ ‖coeff n f‖ * ‖t₀‖ ^ n := by
    simpa only [Real.norm_of_nonneg ht₀] using summable_norm_coeff_mul_pow_of_summable_sq ht₀ hf
  have h0 : (f.deflate q).evalAt (t₀ ^ q) = f.evalAt t₀ :=
    evalAt_deflate_pow_of_summable hq hdvd hf0
  have h2 := hasSum_sq_mul_coeff_mul_pow_of_summable_sq ht₀ hf
  have h2_def := (hasSum_sq_mul_coeff_mul_pow_of_summable_sq (pow_nonneg ht₀ q)
    (summable_norm_coeff_sq_deflate hq ht₀ hf)).mul_left ((q : ℝ) ^ 2)
  have hzero : ∀ m : ℕ, m ∉ Set.range (fun k : ℕ ↦ q * k) →
      (m : ℝ) ^ 2 * coeff m f * t₀ ^ m = 0 := fun m hm ↦ by
    have hcm : coeff m f = 0 := by
      by_contra h
      exact hm (let ⟨k, hk⟩ := hdvd m h; ⟨k, hk.symm⟩)
    rw [hcm, mul_zero, zero_mul]
  have h2_eq : t₀ ^ 2 * (d⁄dX (d⁄dX f)).evalAt t₀ + t₀ * (d⁄dX f).evalAt t₀ =
      (q : ℝ) ^ 2 * ((t₀ ^ q) ^ 2 * (d⁄dX (d⁄dX (f.deflate q))).evalAt (t₀ ^ q) +
        t₀ ^ q * (d⁄dX (f.deflate q)).evalAt (t₀ ^ q)) :=
    (((mul_right_injective₀ hq.ne').hasSum_iff hzero).mpr h2).unique
      (h2_def.congr_fun fun k ↦ by
        dsimp only [Function.comp_apply]; rw [coeff_deflate, ← pow_mul]; push_cast; ring)
  rw [tiltedVar_def, tiltedVar_def, h0, h2_eq,
    tiltedMean_eq_mul_deflate_of_summable_sq ht₀ hf hq hdvd]
  ring

/-- Positivity of `f.tiltedVar t₀` at a boundary point `t₀ > 0` for an aperiodic nonnegative
series with `constantCoeff f > 0` and `∑ n^2 * coeff n f * t₀^n < ∞`. -/
theorem tiltedVar_pos_of_summable_sq_of_coeffPeriod_eq_one {f : ℝ⟦X⟧} [HasNonnegCoeffs f]
    (hf0 : 0 < constantCoeff f) (hper : f.coeffPeriod = 1) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hf : Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * coeff n f * t₀ ^ n) :
    0 < f.tiltedVar t₀ := by
  have hf_norm : Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖coeff n f‖ * t₀ ^ n := by
    refine hf.congr fun n ↦ ?_
    rw [Real.norm_of_nonneg (coeff_nonneg f n)]
  have hf_sum0 := summable_norm_coeff_mul_pow_of_summable_sq ht₀.le hf_norm
  have h0_sum : HasSum (fun n : ℕ ↦ coeff n f * t₀ ^ n) (f.evalAt t₀) := by
    have hsum0 : Summable fun n : ℕ ↦ ‖coeff n f • t₀ ^ n‖ :=
      summable_norm_smul_pow_of_summable_norm_mul_pow
        (by simpa only [Real.norm_of_nonneg ht₀.le] using hf_sum0)
    simpa only [smul_eq_mul] using hasSum_evalAt_of_summable_norm hsum0
  have hfr : 0 < f.evalAt t₀ := by
    have h0 : 0 < coeff 0 f * t₀ ^ 0 := by
      simpa [coeff_zero_eq_constantCoeff] using hf0
    rw [← h0_sum.tsum_eq]
    exact h0.trans_le (h0_sum.summable.le_tsum 0 fun k _ ↦
      mul_nonneg (coeff_nonneg f k) (pow_nonneg ht₀.le k))
  have hsum := hasSum_sq_sub_tiltedMean_mul_coeff_mul_pow_of_summable_sq ht₀.le hf_norm hfr.ne'
  have : HasTwoPosCoeffs f := hasTwoPosCoeffs_of_coeffPeriod_eq_one hf0 hper
  obtain ⟨_, ⟨i, j, hij, hi, hj⟩⟩ := hasTwoPosCoeffs_iff.mp this
  have hex : ∃ m : ℕ, (m : ℝ) ≠ f.tiltedMean t₀ ∧ 0 < coeff m f := by
    by_cases him : (i : ℝ) = f.tiltedMean t₀
    · refine ⟨j, fun hjm ↦ hij ?_, hj⟩
      exact Nat.cast_injective (him.trans hjm.symm)
    · exact ⟨i, him, hi⟩
  obtain ⟨m, hm_ne, hm_pos⟩ := hex
  have hterm_pos : 0 < ((m : ℝ) - f.tiltedMean t₀) ^ 2 * coeff m f * t₀ ^ m := by
    have hsq : 0 < ((m : ℝ) - f.tiltedMean t₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hm_ne)
    positivity
  have hle : ((m : ℝ) - f.tiltedMean t₀) ^ 2 * coeff m f * t₀ ^ m ≤ f.evalAt t₀ * f.tiltedVar t₀ :=
    hsum.tsum_eq ▸ hsum.summable.le_tsum m fun k _ ↦
      mul_nonneg (mul_nonneg (sq_nonneg _) (coeff_nonneg f k)) (pow_nonneg ht₀.le k)
  exact pos_of_mul_pos_right (hterm_pos.trans_le hle) hfr.le

private lemma inv_norm_smul_term' {z : ℂ} (hz0 : 0 < ‖z‖) {a : ℝ} (ha : 0 < a) (p : ℕ) :
    ‖a • z ^ p‖⁻¹ • (a • z ^ p) = z ^ p / (‖z‖ : ℂ) ^ p := by
  rw [norm_smul, norm_pow, Real.norm_of_nonneg ha.le, mul_inv, mul_smul,
    Complex.real_smul, Complex.real_smul, Complex.real_smul]
  push_cast
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hzp : (‖z‖ : ℂ) ^ p ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hz0.ne')
  field_simp

private lemma norm_evalAt_complex_lt_of_unit_pow_ne_of_summable {f : ℝ⟦X⟧} [HasNonnegCoeffs f]
    {z : ℂ} (hz0 : 0 < ‖z‖) (hf : Summable fun n : ℕ ↦ coeff n f * ‖z‖ ^ n) {p q : ℕ}
    (hp : 0 < coeff p f) (hq : 0 < coeff q f)
    (hne : z ^ p / (‖z‖ : ℂ) ^ p ≠ z ^ q / (‖z‖ : ℂ) ^ q) :
    ‖f.evalAt z‖ < f.evalAt ‖z‖ := by
  have hpq : p ≠ q := fun h ↦ hne (h ▸ rfl)
  have hnot_ray : ¬SameRay ℝ (coeff p f • z ^ p) (coeff q f • z ^ q) := by
    rw [sameRay_iff_inv_norm_smul_eq]
    push Not
    have hup : 0 < ‖coeff p f • z ^ p‖ := by
      rw [norm_smul, norm_pow, Real.norm_of_nonneg hp.le]; positivity
    have hvq : 0 < ‖coeff q f • z ^ q‖ := by
      rw [norm_smul, norm_pow, Real.norm_of_nonneg hq.le]; positivity
    refine ⟨norm_pos_iff.mp hup, norm_pos_iff.mp hvq, ?_⟩
    rwa [inv_norm_smul_term' hz0 hp p, inv_norm_smul_term' hz0 hq q]
  have hlt : ‖coeff p f • z ^ p + coeff q f • z ^ q‖ <
      ‖coeff p f • z ^ p‖ + ‖coeff q f • z ^ q‖ :=
    not_sameRay_iff_norm_add_lt.mp hnot_ray
  let s : Finset ℕ := {p, q}
  have hsum_z : Summable fun n ↦ ‖coeff n f • z ^ n‖ :=
    summable_norm_smul_pow_of_summable_norm_mul_pow
      (hf.congr fun n ↦ by rw [Real.norm_of_nonneg (coeff_nonneg f n)])
  have hsum_r : Summable fun n ↦ coeff n f • ‖z‖ ^ n :=
    hf.congr fun n ↦ (smul_eq_mul _ _).symm
  rw [evalAt_def f z, ← hsum_z.of_norm.sum_add_tsum_compl (s := s),
    evalAt_def f ‖z‖, ← hsum_r.sum_add_tsum_compl (s := s),
    Finset.sum_pair hpq, Finset.sum_pair hpq]
  have hs_r : coeff p f • ‖z‖ ^ p + coeff q f • ‖z‖ ^ q =
      ‖coeff p f • z ^ p‖ + ‖coeff q f • z ^ q‖ := by
    rw [norm_smul, norm_pow, Real.norm_of_nonneg hp.le,
      norm_smul, norm_pow, Real.norm_of_nonneg hq.le, smul_eq_mul, smul_eq_mul]
  have htail : ‖∑' n : ((s : Set ℕ)ᶜ : Set ℕ), coeff (n : ℕ) f • z ^ (n : ℕ)‖ ≤
      ∑' n : ((s : Set ℕ)ᶜ : Set ℕ), coeff (n : ℕ) f • ‖z‖ ^ (n : ℕ) := by
    refine (norm_tsum_le_tsum_norm (hsum_z.subtype _)).trans_eq ?_
    refine tsum_congr fun n ↦ ?_
    rw [norm_smul, norm_pow, Real.norm_of_nonneg (coeff_nonneg f n), smul_eq_mul]
  rw [hs_r]
  exact (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le hlt htail)

/-- **Strict off-axis circle dominance on closed discs**: for an aperiodic nonnegative series
`f` with `0 < constantCoeff f`, `0 < r`, and `∑ coeff n f * r ^ n < ∞`,
`‖f(r e^{iθ})‖ < f(r)` for every `θ ∈ [-π, π] \ {0}`. -/
theorem norm_evalAt_complex_lt_of_summable_of_coeffPeriod_eq_one {f : ℝ⟦X⟧} [HasNonnegCoeffs f]
    (hf0 : 0 < constantCoeff f) (hper : f.coeffPeriod = 1) {r θ : ℝ} (hr0 : 0 < r)
    (hf : Summable fun n : ℕ ↦ coeff n f * r ^ n) (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi)
    (hθ0 : θ ≠ 0) :
    ‖f.evalAt ((r : ℂ) * Complex.exp (Complex.I * θ))‖ < f.evalAt r := by
  set S : Set ℕ := {k : ℕ | 0 < k ∧ 0 < coeff k f}
  have hex : ∃ k ∈ S, Complex.exp (Complex.I * (k : ℂ) * θ) ≠ 1 := by
    by_contra hall; push Not at hall
    let A : Ideal ℤ :=
      { carrier := {a : ℤ | ∃ m : ℤ, (a : ℝ) * θ = (m : ℝ) * (2 * Real.pi)}
        zero_mem' := ⟨0, by simp⟩
        add_mem' := fun ⟨m₁, h₁⟩ ⟨m₂, h₂⟩ ↦ ⟨m₁ + m₂, by push_cast; linarith⟩
        smul_mem' := fun c _ ⟨m, hm⟩ ↦ ⟨c * m, by
          change ((c * _ : ℤ) : ℝ) * θ = ((c * m : ℤ) : ℝ) * (2 * Real.pi)
          push_cast; linear_combination (c : ℝ) * hm⟩ }
    have hsub : Ideal.span (((↑) : ℕ → ℤ) '' S) ≤ A := Ideal.span_le.mpr fun _ ⟨k, hk, h⟩ ↦ by
      subst h; obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp (hall k hk)
      have him := congrArg Complex.im hm; simp [Complex.mul_im, Complex.mul_re] at him
      exact ⟨m, by push_cast; linarith⟩
    obtain ⟨m, hm⟩ : (1 : ℤ) ∈ A := hsub <| by
      rw [← Nat.span_singleton_setGcd S,
        show Nat.setGcd S = 1 from (coeffPeriod_def f).symm.trans hper]
      exact Ideal.subset_span (Set.mem_singleton (1 : ℤ))
    simp only [Int.cast_one, one_mul] at hm
    rcases eq_or_ne m 0 with rfl | hm0
    · exact hθ0 (by simpa using hm)
    · have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
      have : |θ| = |(m : ℝ)| * (2 * Real.pi) := by
        rw [hm, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      nlinarith [abs_le.mpr hθ, Real.pi_pos]
  obtain ⟨k, ⟨_, hk_pos⟩, hk_ne⟩ := hex
  set z : ℂ := (r : ℂ) * Complex.exp (Complex.I * θ)
  have hz : ‖z‖ = r := norm_mul_cexp_I_ofReal' hr0.le θ
  have hne : z ^ 0 / (‖z‖ : ℂ) ^ 0 ≠ z ^ k / (‖z‖ : ℂ) ^ k := by
    rw [pow_zero, pow_zero, div_one, hz, mul_pow,
      mul_div_cancel_left₀ _ (pow_ne_zero k (Complex.ofReal_ne_zero.mpr hr0.ne')),
      ← Complex.exp_nat_mul]
    exact fun h ↦ hk_ne <| by
      rwa [show Complex.I * (k : ℂ) * θ = (k : ℂ) * (Complex.I * θ) by ring, eq_comm]
  simpa only [hz] using norm_evalAt_complex_lt_of_unit_pow_ne_of_summable (hz.symm ▸ hr0)
    (hz.symm ▸ hf) (by rwa [coeff_zero_eq_constantCoeff]) hk_pos hne

/-- **Uniform off-arc contraction on closed discs**: for `0 < r`, `∑ coeff n f * r ^ n < ∞`, and
`δ ∈ (0, π]`, there exists `η ∈ (0, 1)` such that `‖f(r e^{iθ})‖ ≤ η * f(r)` for
`δ ≤ |θ| ≤ π`. -/
theorem exists_lt_one_norm_div_evalAt_of_summable_of_coeffPeriod_eq_one {f : ℝ⟦X⟧}
    [HasNonnegCoeffs f] (hf0 : 0 < constantCoeff f) (hper : f.coeffPeriod = 1) {r δ : ℝ}
    (hr0 : 0 < r) (hf : Summable fun n : ℕ ↦ coeff n f * r ^ n) (hδ0 : 0 < δ) (hδpi : δ ≤ Real.pi) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ θ : ℝ, δ ≤ |θ| → |θ| ≤ Real.pi →
      ‖f.evalAt ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ≤ η * f.evalAt r := by
  let K : Set ℝ := Set.Icc (-Real.pi) (-δ) ∪ Set.Icc δ Real.pi
  let g : ℝ → ℝ := fun θ ↦ ‖f.evalAt ((r : ℂ) * Complex.exp (Complex.I * θ))‖
  have hf_norm : Summable fun n : ℕ ↦ ‖coeff n f‖ * r ^ n :=
    hf.congr fun n ↦ by rw [Real.norm_of_nonneg (coeff_nonneg f n)]
  obtain ⟨θ₀, hθ₀K, hθ₀max⟩ := (isCompact_Icc.union isCompact_Icc : IsCompact K).exists_isMaxOn
    ⟨δ, Or.inr ⟨le_rfl, hδpi⟩⟩
    (continuous_evalAt_circle_of_summable hr0.le hf_norm).norm.continuousOn
  have hfr : 0 < f.evalAt r := by
    have h0 : 0 < coeff 0 f * r ^ 0 := by simpa [coeff_zero_eq_constantCoeff] using hf0
    have hsum_r : Summable fun n : ℕ ↦ ‖coeff n f • r ^ n‖ :=
      summable_norm_smul_pow_of_summable_norm_mul_pow
        (by simpa only [Real.norm_of_nonneg hr0.le] using hf_norm)
    rw [← (hasSum_evalAt_of_summable_norm hsum_r).tsum_eq]
    exact h0.trans_le (hf.le_tsum 0 fun k _ ↦ mul_nonneg (coeff_nonneg f k) (pow_nonneg hr0.le k))
  have hlt := norm_evalAt_complex_lt_of_summable_of_coeffPeriod_eq_one hf0 hper hr0 hf
    (hθ₀K.elim (fun h ↦ ⟨h.1, h.2.trans (by linarith)⟩)
      (fun h ↦ ⟨(by linarith : -Real.pi ≤ δ).trans h.1, h.2⟩))
    (by rcases hθ₀K with h | h <;> linarith [h.1, h.2])
  refine ⟨max (1 / 2) (g θ₀ / f.evalAt r), by positivity,
    max_lt (by norm_num) ((div_lt_one hfr).mpr hlt), fun θ hlo hhi ↦ ?_⟩
  have hθK : θ ∈ K := (le_total 0 θ).elim
    (fun h ↦ by rw [abs_of_nonneg h] at hlo hhi; exact Or.inr ⟨hlo, hhi⟩)
    (fun h ↦ by rw [abs_of_nonpos h] at hlo hhi; exact Or.inl ⟨by linarith, by linarith⟩)
  exact (hθ₀max hθK).trans <| (div_mul_cancel₀ (g θ₀) hfr.ne').ge.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hfr.le)

end MomentsAndDominance

/-! ### `C^2` Smoothness and Local Taylor Expansion of `tiltedCharFun` on the Boundary -/

section BoundaryTiltedCharFun

private lemma evalAt_circle_eq_tsum (φ : ℝ⟦X⟧) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hφ0 : Summable fun n : ℕ ↦ ‖coeff n φ‖ * t₀ ^ n) (θ : ℝ) :
    φ.evalAt ((t₀ : ℂ) * Complex.exp (Complex.I * θ)) =
      ∑' n : ℕ, ((coeff n φ : ℝ) : ℂ) * (t₀ : ℂ) ^ n * Complex.exp (Complex.I * (n : ℂ) * θ) := by
  have hsum : Summable fun n : ℕ ↦
      ‖coeff n φ • ((t₀ : ℂ) * Complex.exp (Complex.I * θ)) ^ n‖ :=
    summable_norm_smul_pow_of_summable_norm_mul_pow
      (by simpa only [norm_mul_cexp_I_ofReal' ht₀ θ] using hφ0)
  rw [← (hasSum_evalAt_of_summable_norm hsum).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [Algebra.smul_def, Complex.coe_algebraMap, mul_pow, ← Complex.exp_nat_mul]
  ring_nf

private lemma iteratedDeriv_cexp_const_mul (c a : ℂ) (k : ℕ) :
    iteratedDeriv k (fun θ : ℝ ↦ c * Complex.exp (a * (θ : ℂ))) =
      fun θ : ℝ ↦ c * a ^ k * Complex.exp (a * (θ : ℂ)) := by
  induction k with
  | zero => ext θ; simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    ext θ
    have harg : HasDerivAt (fun t : ℝ ↦ a * (t : ℂ)) a θ := by
      simpa only [Complex.ofReal_one, mul_one] using ((hasDerivAt_id' θ).ofReal_comp).const_mul a
    have h1 : HasDerivAt (fun t : ℝ ↦ Complex.exp (a * (t : ℂ)))
        (a * Complex.exp (a * (θ : ℂ))) θ := by
      have harg : HasDerivAt (fun t : ℝ ↦ a * (t : ℂ)) a θ := by
        simpa only [Complex.ofReal_one, mul_one] using
          ((hasDerivAt_id' θ).ofReal_comp).const_mul a
      simpa only [Function.comp_def, mul_comm] using (Complex.hasDerivAt_exp _).comp θ harg
    have hd : HasDerivAt (fun t : ℝ ↦ c * a ^ k * Complex.exp (a * (t : ℂ)))
        (c * a ^ (k + 1) * Complex.exp (a * (θ : ℂ))) θ := by
      simpa [pow_succ, mul_assoc] using h1.const_mul (c * a ^ k)
    exact hd.deriv

/-- `C^2` regularity of `θ ↦ φ.evalAt (t₀ e^{iθ})` on `ℝ` when `t₀ ≥ 0` and
`∑ n^2 ‖coeff n φ‖ t₀^n < ∞`. -/
theorem contDiff_evalAt_circle_of_summable_sq {φ : ℝ⟦X⟧} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hφ : Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖coeff n φ‖ * t₀ ^ n) :
    ContDiff ℝ 2 (fun θ : ℝ ↦ φ.evalAt ((t₀ : ℂ) * Complex.exp (Complex.I * θ))) := by
  have hφ0 := summable_norm_coeff_mul_pow_of_summable_sq ht₀ hφ
  rw [show (fun θ : ℝ ↦ φ.evalAt ((t₀ : ℂ) * Complex.exp (Complex.I * θ))) =
      fun θ : ℝ ↦ ∑' n : ℕ, ((coeff n φ : ℝ) : ℂ) * (t₀ : ℂ) ^ n *
        Complex.exp (Complex.I * (n : ℂ) * θ) from funext (evalAt_circle_eq_tsum φ ht₀ hφ0)]
  let v : ℕ → ℕ → ℝ := fun _ n ↦ ‖coeff n φ‖ * t₀ ^ n * (1 + (n : ℝ) ^ 2)
  refine contDiff_tsum (v := v) (fun n ↦ ?_) (fun k _ ↦ ?_) (fun k n θ hk ↦ ?_)
  · have he : ContDiff ℝ 2 (fun θ : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))) :=
      ((Complex.contDiff_exp (n := 2)).restrict_scalars (𝕜' := ℂ) ℝ).comp
        (contDiff_const.mul Complex.ofRealCLM.contDiff)
    exact contDiff_const.mul he
  · exact (hφ0.add hφ).congr fun n ↦ by dsimp only [v]; ring
  · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hit := congrFun (iteratedDeriv_cexp_const_mul (((coeff n φ : ℝ) : ℂ) * (t₀ : ℂ) ^ n)
      (Complex.I * (n : ℂ)) k) θ
    rw [show (fun t : ℝ ↦ ((coeff n φ : ℝ) : ℂ) * (t₀ : ℂ) ^ n *
        Complex.exp (Complex.I * (n : ℂ) * (t : ℂ))) =
        fun t : ℝ ↦ (((coeff n φ : ℝ) : ℂ) * (t₀ : ℂ) ^ n *
          Complex.exp (Complex.I * (n : ℂ) * t)) from rfl] at hit
    rw [hit, norm_mul, norm_mul, norm_mul, Complex.norm_real, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg ht₀, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast,
      show Complex.I * (n : ℂ) * (θ : ℂ) = Complex.I * (((n : ℝ) * θ : ℝ) : ℂ) by
        push_cast; ring,
      Complex.norm_exp_I_mul_ofReal, mul_one]
    have hk2 : k ≤ 2 := Nat.cast_le.mp hk
    have hpow : (n : ℝ) ^ k ≤ 1 + (n : ℝ) ^ 2 := by
      interval_cases k
      · simp
      · simp; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      · simp
    exact mul_le_mul_of_nonneg_left hpow (mul_nonneg (norm_nonneg _) (pow_nonneg ht₀ n))

private noncomputable def bdyCharFun (φ : ℝ⟦X⟧) (t₀ θ : ℝ) : ℂ :=
  φ.evalAt ((t₀ : ℂ) * Complex.exp (Complex.I * θ)) / ((φ.evalAt t₀ : ℝ) : ℂ) *
    Complex.exp (-Complex.I * (φ.tiltedMean t₀ : ℂ) * θ)

private lemma bdyCharFun_zero {φ : ℝ⟦X⟧} {t₀ : ℝ} (hφt : φ.evalAt t₀ ≠ 0) :
    bdyCharFun φ t₀ 0 = 1 := by
  simp [bdyCharFun, evalAt_complex_ofReal, Complex.ofReal_ne_zero.mpr hφt]

private lemma contDiff_bdyCharFun_of_summable_sq {φ : ℝ⟦X⟧} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hφ : Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖coeff n φ‖ * t₀ ^ n) :
    ContDiff ℝ 2 (bdyCharFun φ t₀) := by
  have hcexp : ContDiff ℝ 2 (fun θ : ℝ ↦ Complex.exp (-Complex.I * (φ.tiltedMean t₀ : ℂ) * θ)) :=
    ((Complex.contDiff_exp (n := 2)).restrict_scalars (𝕜' := ℂ) ℝ).comp
      (contDiff_const.mul Complex.ofRealCLM.contDiff)
  exact ((contDiff_evalAt_circle_of_summable_sq ht₀ hφ).div_const
    ((φ.evalAt t₀ : ℝ) : ℂ)).mul hcexp

private lemma deriv_evalAt_circle_pair {φ : ℝ⟦X⟧} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hφ : Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖coeff n φ‖ * t₀ ^ n) :
    (∀ θ : ℝ, HasDerivAt (fun t : ℝ ↦ φ.evalAt ((t₀ : ℂ) * Complex.exp (Complex.I * t)))
      (∑' n : ℕ, ((coeff n φ : ℝ) : ℂ) * (t₀ : ℂ) ^ n * (Complex.I * (n : ℂ)) *
        Complex.exp (Complex.I * (n : ℂ) * θ)) θ) ∧
    deriv (fun t : ℝ ↦ φ.evalAt ((t₀ : ℂ) * Complex.exp (Complex.I * t))) 0 =
      Complex.I * (((t₀ * (d⁄dX φ).evalAt t₀ : ℝ) : ℂ)) ∧
    deriv (deriv (fun t : ℝ ↦ φ.evalAt ((t₀ : ℂ) * Complex.exp (Complex.I * t)))) 0 =
      -(((t₀ ^ 2 * (d⁄dX (d⁄dX φ)).evalAt t₀ + t₀ * (d⁄dX φ).evalAt t₀ : ℝ) : ℂ)) := by
  have hφ0 := summable_norm_coeff_mul_pow_of_summable_sq ht₀ hφ
  have hφ1 := summable_mul_norm_coeff_mul_pow_of_summable_sq ht₀ hφ
  let g : ℕ → ℝ → ℂ := fun n θ ↦
    ((coeff n φ : ℝ) : ℂ) * (t₀ : ℂ) ^ n * Complex.exp (Complex.I * (n : ℂ) * θ)
  let g₁ : ℕ → ℝ → ℂ := fun n θ ↦
    ((coeff n φ : ℝ) : ℂ) * (t₀ : ℂ) ^ n * (Complex.I * (n : ℂ)) *
      Complex.exp (Complex.I * (n : ℂ) * θ)
  let g₂ : ℕ → ℝ → ℂ := fun n θ ↦
    ((coeff n φ : ℝ) : ℂ) * (t₀ : ℂ) ^ n * (Complex.I * (n : ℂ)) ^ 2 *
      Complex.exp (Complex.I * (n : ℂ) * θ)
  have hexp_deriv : ∀ a : ℂ, ∀ θ : ℝ,
      HasDerivAt (fun t : ℝ ↦ Complex.exp (a * (t : ℂ))) (a * Complex.exp (a * (θ : ℂ))) θ := by
    intro a θ
    have harg : HasDerivAt (fun t : ℝ ↦ a * (t : ℂ)) a θ := by
      simpa only [Complex.ofReal_one, mul_one] using
        ((hasDerivAt_id' θ).ofReal_comp).const_mul a
    simpa only [Function.comp_def, mul_comm] using (Complex.hasDerivAt_exp _).comp θ harg
  have hg_deriv : ∀ n θ, HasDerivAt (g n) (g₁ n θ) θ := fun n θ ↦ by
    simpa only [g, g₁, mul_assoc] using
      (hexp_deriv (Complex.I * (n : ℂ)) θ).const_mul (((coeff n φ : ℝ) : ℂ) * (t₀ : ℂ) ^ n)
  have hg₁_deriv : ∀ n θ, HasDerivAt (g₁ n) (g₂ n θ) θ := fun n θ ↦ by
    simpa only [g₁, g₂, sq, mul_assoc] using
      (hexp_deriv (Complex.I * (n : ℂ)) θ).const_mul
        (((coeff n φ : ℝ) : ℂ) * (t₀ : ℂ) ^ n * (Complex.I * (n : ℂ)))
  have hg₁_bnd : ∀ n θ, ‖g₁ n θ‖ ≤ (n : ℝ) * ‖coeff n φ‖ * t₀ ^ n := fun n θ ↦ by
    dsimp only [g₁]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg ht₀, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast,
      show Complex.I * (n : ℂ) * (θ : ℂ) = Complex.I * (((n : ℝ) * θ : ℝ) : ℂ) by
        push_cast; ring,
      Complex.norm_exp_I_mul_ofReal, mul_one]
    ring_nf; exact le_rfl
  have hg₂_bnd : ∀ n θ, ‖g₂ n θ‖ ≤ (n : ℝ) ^ 2 * ‖coeff n φ‖ * t₀ ^ n := fun n θ ↦ by
    dsimp only [g₂]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg ht₀, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast,
      show Complex.I * (n : ℂ) * (θ : ℂ) = Complex.I * (((n : ℝ) * θ : ℝ) : ℂ) by
        push_cast; ring,
      Complex.norm_exp_I_mul_ofReal, mul_one]
    ring_nf; exact le_rfl
  have hg_sum0 : Summable fun n : ℕ ↦ g n 0 := by
    refine .of_norm (hφ0.congr fun n ↦ ?_)
    dsimp only [g]
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, norm_mul, Complex.norm_real,
      norm_pow, Complex.norm_real, Real.norm_of_nonneg ht₀]
  have hg₁_sum0 : Summable fun n : ℕ ↦ g₁ n 0 := .of_norm_bounded hφ1 (fun n ↦ hg₁_bnd n 0)
  have htsum1 : ∀ θ : ℝ, HasDerivAt (fun t : ℝ ↦ φ.evalAt ((t₀ : ℂ) * Complex.exp (Complex.I * t)))
      (∑' n : ℕ, g₁ n θ) θ := fun θ ↦ by
    rw [show (fun t : ℝ ↦ φ.evalAt ((t₀ : ℂ) * Complex.exp (Complex.I * t))) =
        fun t : ℝ ↦ ∑' n : ℕ, g n t from funext (evalAt_circle_eq_tsum φ ht₀ hφ0)]
    exact hasDerivAt_tsum hφ1 hg_deriv hg₁_bnd hg_sum0 θ
  have htsum2 : HasDerivAt (deriv fun t : ℝ ↦ φ.evalAt ((t₀ : ℂ) * Complex.exp (Complex.I * t)))
      (∑' n : ℕ, g₂ n 0) 0 := by
    rw [show deriv (fun t : ℝ ↦ φ.evalAt ((t₀ : ℂ) * Complex.exp (Complex.I * t))) =
        fun θ : ℝ ↦ ∑' n : ℕ, g₁ n θ from funext fun θ ↦ (htsum1 θ).deriv]
    exact hasDerivAt_tsum hφ hg₁_deriv hg₂_bnd hg₁_sum0 0
  have hd1 : (∑' n : ℕ, g₁ n 0) = Complex.I * (((t₀ * (d⁄dX φ).evalAt t₀ : ℝ) : ℂ)) := by
    have hsum1 := hasSum_mul_coeff_mul_pow_of_summable_sq ht₀ hφ
    have hC := (Complex.ofRealCLM.hasSum hsum1).mul_left Complex.I
    refine (hC.congr_fun fun n ↦ ?_).tsum_eq
    simp only [g₁, Complex.ofRealCLM_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      mul_one]
    push_cast; ring
  have hd2 : (∑' n : ℕ, g₂ n 0) =
      -(((t₀ ^ 2 * (d⁄dX (d⁄dX φ)).evalAt t₀ + t₀ * (d⁄dX φ).evalAt t₀ : ℝ) : ℂ)) := by
    have hsum2 := hasSum_sq_mul_coeff_mul_pow_of_summable_sq ht₀ hφ
    have hC := (Complex.ofRealCLM.hasSum hsum2).neg
    refine (hC.congr_fun fun n ↦ ?_).tsum_eq
    simp only [g₂, Complex.ofRealCLM_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      mul_one, mul_pow, Complex.I_sq]
    push_cast; ring
  exact ⟨htsum1, by rw [(htsum1 0).deriv, hd1], by rw [htsum2.deriv, hd2]⟩

private lemma deriv_bdyCharFun_pair_of_summable_sq {φ : ℝ⟦X⟧} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hφ : Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖coeff n φ‖ * t₀ ^ n) (hφt : φ.evalAt t₀ ≠ 0) :
    deriv (bdyCharFun φ t₀) 0 = 0 ∧
    deriv (deriv (bdyCharFun φ t₀)) 0 = -(φ.tiltedVar t₀ : ℂ) := by
  let ψ : ℝ → ℂ := fun θ ↦ φ.evalAt ((t₀ : ℂ) * Complex.exp (Complex.I * θ))
  let m : ℂ := (φ.tiltedMean t₀ : ℂ)
  let e : ℝ → ℂ := fun θ ↦ Complex.exp (-Complex.I * m * θ)
  obtain ⟨hψ_all, hψ0_1, hψ0_2⟩ := deriv_evalAt_circle_pair ht₀ hφ
  have hψ2 : ContDiff ℝ 2 ψ := contDiff_evalAt_circle_of_summable_sq ht₀ hφ
  have hψ1_diff : DifferentiableAt ℝ ψ 0 := (hψ_all 0).differentiableAt
  have hψ2_diff : DifferentiableAt ℝ (deriv ψ) 0 :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hψ2).2.2.differentiable (by simp) |>.differentiableAt
  have he : ∀ θ : ℝ, HasDerivAt e (-Complex.I * m * e θ) θ := fun θ ↦
    ((Complex.hasDerivAt_exp _).comp θ (by
      simpa only [Complex.ofReal_one, mul_one] using
        (hasDerivAt_id' θ).ofReal_comp.const_mul (-Complex.I * m))).congr_deriv (mul_comm _ _)
  have hF : ∀ θ : ℝ, HasDerivAt (bdyCharFun φ t₀)
      ((deriv ψ θ - Complex.I * m * ψ θ) / ((φ.evalAt t₀ : ℝ) : ℂ) * e θ) θ := fun θ ↦
    ((((hψ_all θ).congr_deriv (hψ_all θ).deriv.symm).div_const _).mul (he θ)).congr_deriv
      (by ring)
  have hne : ((φ.evalAt t₀ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hφt
  constructor
  · rw [(hF 0).deriv]
    simp only [ψ, e, m, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      evalAt_complex_ofReal, hψ0_1, tiltedMean_def]
    push_cast; field_simp; ring
  · have hnum2 : HasDerivAt (fun θ ↦ deriv ψ θ - Complex.I * m * ψ θ)
        (deriv (deriv ψ) 0 - Complex.I * m * deriv ψ 0) 0 :=
      hψ2_diff.hasDerivAt.sub (hψ1_diff.hasDerivAt.const_mul (Complex.I * m))
    have hF2 := (hnum2.div_const ((φ.evalAt t₀ : ℝ) : ℂ)).fun_mul (he 0)
    rw [show deriv (bdyCharFun φ t₀) = fun θ ↦ (deriv ψ θ - Complex.I * m * ψ θ) /
      ((φ.evalAt t₀ : ℝ) : ℂ) * e θ from funext fun θ ↦ (hF θ).deriv, hF2.deriv]
    simp only [ψ, e, m, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      evalAt_complex_ofReal, hψ0_1, hψ0_2, tiltedVar_def, tiltedMean_def]
    push_cast; field_simp; rw [Complex.I_sq]; ring

private lemma bdyCharFun_sub_quad_isLittleO_of_summable_sq {φ : ℝ⟦X⟧} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hφ : Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖coeff n φ‖ * t₀ ^ n) (hφt : φ.evalAt t₀ ≠ 0) :
    (fun θ : ℝ ↦ bdyCharFun φ t₀ θ - (1 - ((φ.tiltedVar t₀ : ℂ) / 2) * (θ : ℂ) ^ 2))
      =o[𝓝 0] (fun θ : ℝ ↦ θ ^ 2) := by
  have htay := taylor_isLittleO_univ (x₀ := (0 : ℝ)) (n := 2)
    (contDiff_bdyCharFun_of_summable_sq ht₀ hφ)
  have hpair := deriv_bdyCharFun_pair_of_summable_sq ht₀ hφ hφt
  refine (htay.congr_left fun θ ↦ ?_).congr_right fun θ ↦ by simp
  simp only [taylorWithinEval_succ, taylor_within_zero_eval, sub_zero, iteratedDerivWithin_univ,
    Nat.factorial, iteratedDeriv_succ, iteratedDeriv_zero, bdyCharFun_zero hφt,
    hpair.1, hpair.2, Complex.real_smul]
  push_cast; ring

private lemma exists_norm_bdyCharFun_le_exp_neg_sq_of_summable_sq {φ : ℝ⟦X⟧} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hφ : Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖coeff n φ‖ * t₀ ^ n) (hφt : φ.evalAt t₀ ≠ 0)
    (hσ : 0 < φ.tiltedVar t₀) :
    ∃ δ : ℝ, 0 < δ ∧ δ < Real.pi ∧ ∀ θ : ℝ, |θ| ≤ δ →
      ‖bdyCharFun φ t₀ θ‖ ≤ Real.exp (-(φ.tiltedVar t₀ / 4) * θ ^ 2) := by
  set σ2 : ℝ := φ.tiltedVar t₀
  have ho := (bdyCharFun_sub_quad_isLittleO_of_summable_sq ht₀ hφ hφt).bound
    (show 0 < σ2 / 4 by positivity)
  obtain ⟨r, hr0, hr⟩ := Metric.eventually_nhds_iff.mp ho
  set δ : ℝ := min (r / 2) (min (Real.pi / 2) (Real.sqrt (2 / σ2)))
  have hδ0 : 0 < δ := by positivity
  refine ⟨δ, hδ0, ((min_le_right _ _).trans (min_le_left _ _)).trans_lt
    (half_lt_self Real.pi_pos), fun θ hθ ↦ ?_⟩
  have h1 : |θ| < r := (hθ.trans (min_le_left _ _)).trans_lt (half_lt_self hr0)
  have h2 : |θ| ≤ Real.sqrt (2 / σ2) := hθ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hrem : ‖bdyCharFun φ t₀ θ - (1 - ((σ2 : ℂ) / 2) * (θ : ℂ) ^ 2)‖ ≤
      (σ2 / 4) * θ ^ 2 := by
    have h := hr (by rwa [dist_zero_right, Real.norm_eq_abs])
    rwa [Real.norm_of_nonneg (sq_nonneg θ)] at h
  have hq : ‖(1 : ℂ) - ((σ2 : ℂ) / 2) * (θ : ℂ) ^ 2‖ = 1 - (σ2 / 2) * θ ^ 2 := by
    have hsq : θ ^ 2 ≤ 2 / σ2 := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg θ) h2 2).trans_eq (Real.sq_sqrt (by positivity))
    have hnn : 0 ≤ 1 - (σ2 / 2) * θ ^ 2 := by
      linarith [(mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq
        (by field_simp [hσ.ne'] : (σ2 / 2) * (2 / σ2) = 1)]
    rw [show (1 : ℂ) - ((σ2 : ℂ) / 2) * (θ : ℂ) ^ 2 = ((1 - (σ2 / 2) * θ ^ 2 : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_real, Real.norm_of_nonneg hnn]
  have htri := norm_add_le (bdyCharFun φ t₀ θ - (1 - ((σ2 : ℂ) / 2) * (θ : ℂ) ^ 2))
    ((1 : ℂ) - ((σ2 : ℂ) / 2) * (θ : ℂ) ^ 2)
  rw [sub_add_cancel] at htri
  exact (by linarith : ‖bdyCharFun φ t₀ θ‖ ≤ -(σ2 / 4) * θ ^ 2 + 1).trans (Real.add_one_le_exp _)

private lemma tendsto_bdyCharFun_div_sqrt_pow_of_summable_sq {φ : ℝ⟦X⟧} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hφ : Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖coeff n φ‖ * t₀ ^ n) (hφt : φ.evalAt t₀ ≠ 0)
    (u : ℝ) :
    Tendsto (fun n : ℕ ↦ (bdyCharFun φ t₀ (u / Real.sqrt n)) ^ n)
      atTop (𝓝 (Complex.exp (-((φ.tiltedVar t₀ * u ^ 2 / 2 : ℝ) : ℂ)))) := by
  have hinv : Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hθ0 : Tendsto (fun n : ℕ ↦ u / Real.sqrt n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul u
  have ho := bdyCharFun_sub_quad_isLittleO_of_summable_sq ht₀ hφ hφt
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℂ) * (bdyCharFun φ t₀ (u / Real.sqrt n) - 1))
      atTop (𝓝 (-((φ.tiltedVar t₀ * u ^ 2 / 2 : ℝ) : ℂ))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Eventually.exists_forall_of_atTop <|
      (hθ0.eventually (ho.bound (show 0 < ε / (2 * (u ^ 2 + 1)) by positivity))).and
        (eventually_ge_atTop 1)
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hCn, hn1⟩ := hN n hn
    have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    set θn : ℝ := u / Real.sqrt n
    have hrew : (n : ℂ) * (bdyCharFun φ t₀ θn - 1) - (-((φ.tiltedVar t₀ * u ^ 2 / 2 : ℝ) : ℂ)) =
        (n : ℂ) * (bdyCharFun φ t₀ θn - (1 - ((φ.tiltedVar t₀ : ℂ) / 2) * (θn : ℂ) ^ 2)) := by
      rw [show (θn : ℂ) ^ 2 = (u : ℂ) ^ 2 / (n : ℂ) by
        rw [← Complex.ofReal_pow, div_pow, Real.sq_sqrt hnr.le]; push_cast; rfl]
      push_cast; field_simp [hnc]; ring
    rw [dist_eq_norm, hrew, norm_mul, Complex.norm_natCast]
    rw [Real.norm_of_nonneg (sq_nonneg θn)] at hCn
    have hθsq : (n : ℝ) * θn ^ 2 = u ^ 2 := by
      rw [show θn = u / Real.sqrt n from rfl, div_pow, Real.sq_sqrt hnr.le]
      field_simp [hnr.ne']
    have hle : (n : ℝ) * (ε / (2 * (u ^ 2 + 1)) * θn ^ 2) = (ε / 2) * (u ^ 2 / (u ^ 2 + 1)) := by
      rw [show (n : ℝ) * (ε / (2 * (u ^ 2 + 1)) * θn ^ 2) =
        ε / (2 * (u ^ 2 + 1)) * ((n : ℝ) * θn ^ 2) by ring, hθsq]
      field_simp
    have hlt1 : u ^ 2 / (u ^ 2 + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    calc (n : ℝ) * ‖bdyCharFun φ t₀ θn - (1 - ((φ.tiltedVar t₀ : ℂ) / 2) * (θn : ℂ) ^ 2)‖
        ≤ (n : ℝ) * (ε / (2 * (u ^ 2 + 1)) * θn ^ 2) := mul_le_mul_of_nonneg_left hCn hnr.le
      _ = (ε / 2) * (u ^ 2 / (u ^ 2 + 1)) := hle
      _ < (ε / 2) * 1 := mul_lt_mul_of_pos_left hlt1 (half_pos hε)
      _ < ε := by linarith
  simpa only [add_sub_cancel] using Complex.tendsto_one_add_pow_exp_of_tendsto hlim

end BoundaryTiltedCharFun

/-! ### Closed-Disc `C^2` Boundary Large-Powers Saddle-Point Theorem -/

section BoundaryMain

private lemma tendsto_sqrt_mul_pow_zero' {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    Tendsto (fun n : ℕ ↦ Real.sqrt n * η ^ n) atTop (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
    (eventually_ge_atTop 1 |>.mono fun n hn ↦ mul_le_mul_of_nonneg_right
      (by have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
          simpa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ n)] using
            Real.sqrt_le_sqrt (show (n : ℝ) ≤ (n : ℝ) ^ 2 by nlinarith)) (pow_nonneg hη0.le n))
    (tendsto_self_mul_const_pow_of_lt_one hη0.le hη1)

private lemma norm_cexp_neg_I_mul_ofReal' (a θ : ℝ) :
    ‖Complex.exp (-Complex.I * (a : ℂ) * (θ : ℂ))‖ = 1 := by
  rw [show -Complex.I * (a : ℂ) * (θ : ℂ) = Complex.I * ((-a * θ : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal]

private noncomputable def bdyLpIntegrand (φ W : ℝ⟦X⟧) (t₀ : ℝ) (j : ℕ → ℕ) (n : ℕ) (θ : ℝ) : ℂ :=
  W.evalAt ((t₀ : ℂ) * Complex.exp (Complex.I * θ)) * (bdyCharFun φ t₀ θ) ^ n *
    Complex.exp (-Complex.I * (((j n : ℝ) - (n : ℝ) * φ.tiltedMean t₀ : ℝ) : ℂ) * θ)

private lemma continuous_bdyLpIntegrand {φ W : ℝ⟦X⟧} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hφ : Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖coeff n φ‖ * t₀ ^ n)
    (hW : Summable fun n : ℕ ↦ ‖coeff n W‖ * t₀ ^ n) (j : ℕ → ℕ) (n : ℕ) :
    Continuous (bdyLpIntegrand φ W t₀ j n) :=
  ((continuous_evalAt_circle_of_summable ht₀ hW).mul
    ((contDiff_bdyCharFun_of_summable_sq ht₀ hφ).continuous.pow n)).mul
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))

private lemma tendsto_bdyLpIntegrand_main {φ W : ℝ⟦X⟧} {t₀ δ M_W : ℝ} {j : ℕ → ℕ}
    (ht₀ : 0 ≤ t₀) (hφ : Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖coeff n φ‖ * t₀ ^ n)
    (hW : Summable fun n : ℕ ↦ ‖coeff n W‖ * t₀ ^ n)
    (hφt : φ.evalAt t₀ ≠ 0) (hσ : 0 < φ.tiltedVar t₀) (hδ0 : 0 < δ)
    (hW_bnd : ∀ θ : ℝ, ‖W.evalAt ((t₀ : ℂ) * Complex.exp (Complex.I * θ))‖ ≤ M_W)
    (hloc : ∀ θ : ℝ, |θ| ≤ δ → ‖bdyCharFun φ t₀ θ‖ ≤ Real.exp (-(φ.tiltedVar t₀ / 4) * θ ^ 2))
    (hj : Tendsto (fun n : ℕ ↦ ((j n : ℝ) - (n : ℝ) * φ.tiltedMean t₀) / Real.sqrt n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ((Real.sqrt n : ℝ) : ℂ) * ∫ θ in (-δ)..δ, bdyLpIntegrand φ W t₀ j n θ)
      atTop (𝓝 (((W.evalAt t₀ : ℝ) : ℂ) * (Real.sqrt (2 * Real.pi / φ.tiltedVar t₀) : ℂ))) := by
  set σ2 : ℝ := φ.tiltedVar t₀; set m : ℝ := φ.tiltedMean t₀; let G := bdyLpIntegrand φ W t₀ j
  have hM : 0 ≤ M_W := (norm_nonneg _).trans (hW_bnd 0)
  let H : ℕ → ℝ → ℂ := fun n u ↦
    (Set.Ioc (-δ * Real.sqrt n) (δ * Real.sqrt n)).indicator (fun v ↦ G n (v / Real.sqrt n)) u
  let L : ℝ → ℂ := fun u ↦ ((W.evalAt t₀ : ℝ) : ℂ) * Complex.exp (-((σ2 * u ^ 2 / 2 : ℝ) : ℂ))
  have hmain : Tendsto (fun n : ℕ ↦ ∫ u : ℝ, H n u) atTop (𝓝 (∫ u : ℝ, L u)) := by
    refine tendsto_integral_of_dominated_convergence (fun u ↦ M_W * Real.exp (-(σ2 / 4) * u ^ 2))
      (fun n ↦ ((continuous_bdyLpIntegrand ht₀ hφ hW j n).comp
        (continuous_id.div_const _)).aestronglyMeasurable.indicator measurableSet_Ioc)
      ((integrable_exp_neg_mul_sq (by positivity : 0 < σ2 / 4)).const_mul M_W)
      (fun n ↦ ae_of_all _ fun u ↦ ?_) (ae_of_all _ fun u ↦ ?_)
    · dsimp only [H]; by_cases hu : u ∈ Set.Ioc (-δ * Real.sqrt n) (δ * Real.sqrt n)
      · rw [Set.indicator_of_mem hu]
        have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h ↦ by simp [h] at hu)
        have hsp : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnr
        have habs : |u / Real.sqrt n| ≤ δ := by
          rw [abs_div, abs_of_pos hsp, div_le_iff₀ hsp, abs_le]; exact ⟨by linarith [hu.1], hu.2⟩
        simp only [G, bdyLpIntegrand, norm_mul, norm_pow, norm_cexp_neg_I_mul_ofReal', mul_one]
        exact mul_le_mul (hW_bnd _) ((pow_le_pow_left₀ (norm_nonneg _) (hloc _ habs) n).trans_eq <|
          by rw [← Real.exp_nat_mul]; congr 1; rw [div_pow, Real.sq_sqrt hnr.le]
             field_simp [hnr.ne']) (by positivity) hM
      · rw [Set.indicator_of_notMem hu, norm_zero]; positivity
    · let θn : ℕ → ℝ := fun n ↦ u / Real.sqrt n
      have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      have hW_lim : Tendsto (fun n ↦ W.evalAt ((t₀ : ℂ) * Complex.exp (Complex.I * (θn n : ℂ))))
          atTop (𝓝 ((W.evalAt t₀ : ℝ) : ℂ)) := by
        simpa only [Function.comp_def, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
          evalAt_complex_ofReal] using
            ((continuous_evalAt_circle_of_summable ht₀ hW).tendsto 0).comp
              (by simpa only [Function.comp_apply, θn, div_eq_mul_inv, mul_zero] using
                (tendsto_inv_atTop_zero.comp hsqrt).const_mul u)
      have hphase : Tendsto (fun n ↦ Complex.exp (-Complex.I *
          (((j n : ℝ) - (n : ℝ) * m : ℝ) : ℂ) * (θn n : ℂ))) atTop (𝓝 1) := by
        have harg := ((Complex.continuous_ofReal.tendsto 0).comp
          (by simpa only [zero_mul] using hj.mul_const u)).const_mul (-Complex.I)
        simp only [Function.comp_def, mul_zero, Complex.ofReal_zero] at harg
        simpa only [Function.comp_def, Complex.exp_zero] using (Complex.continuous_exp.tendsto 0
          ).comp (harg.congr fun n ↦ by dsimp [θn]; push_cast; ring)
      have hGlim : Tendsto (fun n ↦ G n (θn n)) atTop (𝓝 (L u)) := by
        simpa only [G, bdyLpIntegrand, L, mul_one] using
          (hW_lim.mul (tendsto_bdyCharFun_div_sqrt_pow_of_summable_sq ht₀ hφ hφt u)).mul hphase
      refine hGlim.congr' <| ((hsqrt.const_mul_atTop hδ0).eventually
        (eventually_gt_atTop (|u|))).mono fun n hn ↦ (Set.indicator_of_mem
          (⟨by linarith [(abs_lt.mp hn).1], by linarith [(abs_lt.mp hn).2]⟩ :
            u ∈ Set.Ioc (-δ * Real.sqrt n) (δ * Real.sqrt n)) _).symm
  have hL : ∫ u : ℝ, L u = ((W.evalAt t₀ : ℝ) : ℂ) * (Real.sqrt (2 * Real.pi / σ2) : ℂ) := by
    have hc : ∀ u : ℝ, Complex.exp (-((σ2 * u ^ 2 / 2 : ℝ) : ℂ)) =
        Complex.ofRealCLM (Real.exp (-(σ2 / 2) * u ^ 2)) := fun u ↦ by
      change _ = ((Real.exp _ : ℝ) : ℂ); rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    simp only [L, hc]; rw [integral_const_mul, Complex.ofRealCLM.integral_comp_comm
      (integrable_exp_neg_mul_sq (by positivity : 0 < σ2 / 2)), integral_gaussian (σ2 / 2),
      Complex.ofRealCLM_apply]; congr 2; field_simp [hσ.ne']
  refine (hL ▸ hmain).congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
  have hsp : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  rw [integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (by nlinarith : -δ * Real.sqrt n ≤ δ * Real.sqrt n),
    intervalIntegral.integral_comp_div (f := G n) hsp.ne', neg_mul, neg_div,
    mul_div_cancel_right₀ _ hsp.ne', Complex.real_smul]

/-- **Boundary large-powers saddle-point asymptotic** (`C^2` closed-disc form): for a nonnegative
aperiodic series `φ : ℝ⟦X⟧` with `0 < constantCoeff φ`, `φ.coeffPeriod = 1`, `0 < t₀`, and
`∑ n^2 * coeff n φ * t₀^n < ∞`, together with `W : ℝ⟦X⟧` satisfying `∑ ‖coeff n W‖ * t₀^n < ∞`,
`W.evalAt t₀ ≠ 0`, and `(j n - n * φ.tiltedMean t₀) / √n → 0`,
`coeff (j n) (W * φ ^ n) ~ W.evalAt t₀ * φ.evalAt t₀ ^ n / (t₀ ^ (j n) * √(2π n · φ.tiltedVar t₀))`.
-/
theorem isEquivalent_coeff_mul_pow_of_summable_sq_of_coeffPeriod_eq_one {φ W : ℝ⟦X⟧}
    [HasNonnegCoeffs φ] (hφ0 : 0 < constantCoeff φ) (hper : φ.coeffPeriod = 1) {t₀ : ℝ}
    (ht₀ : 0 < t₀) (hφ : Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * coeff n φ * t₀ ^ n)
    (hW : Summable fun n : ℕ ↦ ‖coeff n W‖ * t₀ ^ n) (hWt₀ : W.evalAt t₀ ≠ 0) {j : ℕ → ℕ}
    (hj : Tendsto (fun n : ℕ ↦ ((j n : ℝ) - (n : ℝ) * φ.tiltedMean t₀) / Real.sqrt n) atTop (𝓝 0)) :
    (fun n : ℕ ↦ coeff (j n) (W * φ ^ n)) ~[atTop] fun n : ℕ ↦
      W.evalAt t₀ * φ.evalAt t₀ ^ n /
        (t₀ ^ (j n) * Real.sqrt (2 * Real.pi * (n : ℝ) * φ.tiltedVar t₀)) := by
  have hφ_norm : Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖coeff n φ‖ * t₀ ^ n :=
    hφ.congr fun n ↦ by rw [Real.norm_of_nonneg (coeff_nonneg φ n)]
  have hφ0_sum_real := summable_norm_coeff_mul_pow_of_summable_sq ht₀.le hφ_norm
  have hφ0_sum : Summable fun n : ℕ ↦ coeff n φ * t₀ ^ n :=
    hφ0_sum_real.congr fun n ↦ by rw [Real.norm_of_nonneg (coeff_nonneg φ n)]
  set c₀ : ℝ := φ.evalAt t₀; set m : ℝ := φ.tiltedMean t₀; set σ2 : ℝ := φ.tiltedVar t₀
  let G := bdyLpIntegrand φ W t₀ j
  let I : ℕ → ℝ := fun n ↦ (∫ θ in (-Real.pi)..Real.pi, G n θ).re
  have hc₀ : 0 < c₀ := by
    have hsum0 : Summable fun n : ℕ ↦ ‖coeff n φ • t₀ ^ n‖ :=
      summable_norm_smul_pow_of_summable_norm_mul_pow
        (by simpa only [Real.norm_of_nonneg ht₀.le] using hφ0_sum_real)
    have h0 : 0 < coeff 0 φ * t₀ ^ 0 := by simpa [coeff_zero_eq_constantCoeff] using hφ0
    rw [show c₀ = φ.evalAt t₀ from rfl, ← (hasSum_evalAt_of_summable_norm hsum0).tsum_eq]
    exact h0.trans_le
      (hφ0_sum.le_tsum 0 fun k _ ↦ mul_nonneg (coeff_nonneg φ k) (pow_nonneg ht₀.le k))
  have hσ2 : 0 < σ2 :=
    tiltedVar_pos_of_summable_sq_of_coeffPeriod_eq_one hφ0 hper ht₀ hφ
  obtain ⟨δ, hδ0, hδpi, hloc⟩ :=
    exists_norm_bdyCharFun_le_exp_neg_sq_of_summable_sq ht₀.le hφ_norm hc₀.ne' hσ2
  obtain ⟨η, hη0, hη1, htb⟩ :=
    exists_lt_one_norm_div_evalAt_of_summable_of_coeffPeriod_eq_one hφ0 hper ht₀ hφ0_sum
      hδ0 hδpi.le
  set M_W : ℝ := ∑' k : ℕ, ‖coeff k W‖ * t₀ ^ k
  have hM : 0 ≤ M_W := tsum_nonneg fun _ ↦ by positivity
  have hW_bnd : ∀ θ : ℝ, ‖W.evalAt ((t₀ : ℂ) * Complex.exp (Complex.I * θ))‖ ≤ M_W := fun θ ↦ by
    have hsum_z : Summable fun k : ℕ ↦ ‖coeff k W • ((t₀ : ℂ) * Complex.exp (Complex.I * θ)) ^ k‖ :=
      summable_norm_smul_pow_of_summable_norm_mul_pow
        (by simpa only [norm_mul_cexp_I_ofReal' ht₀.le θ] using hW)
    rw [evalAt_def]
    exact (norm_tsum_le_tsum_norm hsum_z).trans_eq
      (tsum_congr fun k ↦ by rw [norm_smul, norm_pow, norm_mul_cexp_I_ofReal' ht₀.le θ])
  have htail : ∀ a b : ℝ, (∀ θ ∈ Set.uIoc a b, δ ≤ |θ| ∧ |θ| ≤ Real.pi) →
      Tendsto (fun n : ℕ ↦ ((Real.sqrt n : ℝ) : ℂ) * ∫ θ in a..b, G n θ) atTop (𝓝 0) :=
    fun a b hab ↦ squeeze_zero_norm (a := fun n : ℕ ↦ M_W * |b - a| * (Real.sqrt n * η ^ n))
      (fun n ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg n)]
        have hint := intervalIntegral.norm_integral_le_of_norm_le_const (C := M_W * η ^ n)
          (f := G n) (a := a) (b := b) fun θ hθ ↦ by
            have hF : ‖bdyCharFun φ t₀ θ‖ ≤ η := by
              rw [bdyCharFun, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hc₀.le,
                norm_cexp_neg_I_mul_ofReal', mul_one]
              exact (div_le_iff₀ hc₀).mpr (htb θ (hab θ hθ).1 (hab θ hθ).2)
            simp only [G, bdyLpIntegrand, norm_mul, norm_pow, norm_cexp_neg_I_mul_ofReal', mul_one]
            exact mul_le_mul (hW_bnd θ) (pow_le_pow_left₀ (norm_nonneg _) hF n) (by positivity) hM
        linarith [mul_le_mul_of_nonneg_left hint (Real.sqrt_nonneg n)])
      (by
        simpa only [mul_zero] using
          (tendsto_sqrt_mul_pow_zero' hη0 hη1).const_mul (M_W * |b - a|))
  have htl := htail (-Real.pi) (-δ) fun θ hθ ↦ by
    rw [Set.uIoc_of_le (by linarith)] at hθ
    rw [abs_of_neg (hθ.2.trans_lt (neg_lt_zero.mpr hδ0))]
    exact ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have htr := htail δ Real.pi fun θ hθ ↦ by
    rw [Set.uIoc_of_le hδpi.le] at hθ
    rw [abs_of_pos (hδ0.trans hθ.1)]
    exact ⟨hθ.1.le, hθ.2⟩
  have hfull : Tendsto (fun n : ℕ ↦ ((Real.sqrt n : ℝ) : ℂ) * ∫ θ in (-Real.pi)..Real.pi, G n θ)
      atTop (𝓝 (((W.evalAt t₀ : ℝ) : ℂ) * (Real.sqrt (2 * Real.pi / σ2) : ℂ))) := by
    have hsum := (htl.add (tendsto_bdyLpIntegrand_main ht₀.le hφ_norm hW hc₀.ne' hσ2 hδ0 hW_bnd
      hloc hj)).add htr
    simp only [zero_add, add_zero] at hsum
    exact hsum.congr fun n ↦ by
      have hi := fun x y ↦ (continuous_bdyLpIntegrand ht₀.le hφ_norm hW j n).intervalIntegrable
        (μ := volume) x y
      rw [← mul_add, ← mul_add, intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
        intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]
  have hne4 : Real.sqrt (2 * Real.pi / σ2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hre := (Complex.continuous_re.tendsto _).comp hfull
  simp only [Function.comp_def, Complex.re_ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    at hre
  have hdiv : Tendsto (fun n : ℕ ↦ Real.sqrt n * I n / (W.evalAt t₀ * Real.sqrt (2 * Real.pi / σ2)))
      atTop (𝓝 1) := by
    simpa only [I, div_self (mul_ne_zero hWt₀ hne4)] using
      hre.div_const (W.evalAt t₀ * Real.sqrt (2 * Real.pi / σ2))
  refine isEquivalent_of_tendsto_one (hdiv.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_))
  have hre_coeff : coeff (j n) (W * φ ^ n) = (t₀ ^ (j n))⁻¹ / (2 * Real.pi) * c₀ ^ n * I n := by
    have hpow_sum := summable_norm_coeff_mul_pow_pow ht₀.le hφ0_sum_real n
    have hprod_sum := summable_norm_coeff_mul_pow_mul ht₀.le hW hpow_sum
    have hc := congrArg Complex.re
      (coeff_eq_polar_integral_complex_of_summable ht₀ hprod_sum (j n))
    have hc₀C : ((φ.evalAt t₀ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₀.ne'
    have hint_eq : ∀ θ : ℝ, (W * φ ^ n).evalAt ((t₀ : ℂ) * Complex.exp (Complex.I * θ)) *
        Complex.exp (-(j n : ℂ) * Complex.I * θ) = ((c₀ : ℂ) ^ n) * G n θ := fun θ ↦ by
      have hz_norm : ‖(t₀ : ℂ) * Complex.exp (Complex.I * θ)‖ = t₀ :=
        norm_mul_cexp_I_ofReal' ht₀.le θ
      have hWz : Summable fun k : ℕ ↦ ‖coeff k W • ((t₀ : ℂ) * Complex.exp (Complex.I * θ)) ^ k‖ :=
        summable_norm_smul_pow_of_summable_norm_mul_pow (by simpa only [hz_norm] using hW)
      have hFnz : Summable fun k : ℕ ↦
          ‖coeff k (φ ^ n) • ((t₀ : ℂ) * Complex.exp (Complex.I * θ)) ^ k‖ :=
        summable_norm_smul_pow_of_summable_norm_mul_pow (by simpa only [hz_norm] using hpow_sum)
      rw [evalAt_mul_of_summable_norm hWz hFnz,
        evalAt_pow_of_summable_norm (by simpa only [hz_norm] using hφ0_sum_real) n]
      simp only [G, bdyLpIntegrand, bdyCharFun, mul_pow, div_pow, ← Complex.exp_nat_mul]
      rw [← show Complex.exp ((n : ℂ) * (-Complex.I * (m : ℂ) * (θ : ℂ))) *
          Complex.exp (-Complex.I * (((j n : ℝ) - (n : ℝ) * m : ℝ) : ℂ) * (θ : ℂ)) =
          Complex.exp (-(j n : ℂ) * Complex.I * (θ : ℂ)) by
            rw [← Complex.exp_add]; congr 1; push_cast; ring]
      dsimp only [c₀, m]; field_simp [pow_ne_zero n hc₀C]
    simp_rw [hint_eq] at hc
    rwa [intervalIntegral.integral_const_mul, Complex.ofReal_re,
      show ((t₀ : ℂ) ^ j n)⁻¹ / (2 * (Real.pi : ℂ)) * ((c₀ : ℂ) ^ n *
        ∫ θ in (-Real.pi)..Real.pi, G n θ) = (((t₀ ^ j n)⁻¹ / (2 * Real.pi) * c₀ ^ n : ℝ) : ℂ) *
        ∫ θ in (-Real.pi)..Real.pi, G n θ by push_cast; ring, Complex.re_ofReal_mul] at hc
  have hsqrt_id : Real.sqrt (2 * Real.pi * (n : ℝ) * σ2) * Real.sqrt (2 * Real.pi / σ2) =
      2 * Real.pi * Real.sqrt n := by
    rw [← Real.sqrt_mul (by positivity), show 2 * Real.pi * (n : ℝ) * σ2 * (2 * Real.pi / σ2) =
      (2 * Real.pi) ^ 2 * (n : ℝ) by field_simp [hσ2.ne'],
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  simp only [Pi.div_apply, hre_coeff]
  rw [show (t₀ ^ j n)⁻¹ / (2 * Real.pi) * c₀ ^ n * I n /
      (W.evalAt t₀ * c₀ ^ n / (t₀ ^ j n * Real.sqrt (2 * Real.pi * (n : ℝ) * σ2))) =
      I n * Real.sqrt (2 * Real.pi * (n : ℝ) * σ2) / (2 * Real.pi * W.evalAt t₀) by
        field_simp [hWt₀, pow_ne_zero n hc₀.ne', pow_ne_zero (j n) ht₀.ne',
          (Real.sqrt_pos.mpr (by positivity) : 0 < Real.sqrt (2 * Real.pi * n * σ2)).ne',
          Real.pi_ne_zero],
    div_eq_div_iff (mul_ne_zero hWt₀ hne4) (mul_ne_zero (by positivity) hWt₀)]
  linear_combination I n * W.evalAt t₀ * hsqrt_id.symm

/-- **Quartic boundary large-powers witness**: for the unit-radius series
`φ(z) = ∑_{k ≥ 0} (k + 1)⁻⁴ z^k` evaluated on the boundary `t₀ = 1` with `W = 1` and
`j n = ⌊n · φ.tiltedMean 1⌋`,
`coeff (j n) (φ ^ n) ~ φ.evalAt 1 ^ n / √(2π n · φ.tiltedVar 1)`. -/
theorem isEquivalent_coeff_inv_quartic_large_powers :
    let φ : ℝ⟦X⟧ := mk fun k ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 4
    let j : ℕ → ℕ := fun n ↦ Nat.floor ((n : ℝ) * φ.tiltedMean 1)
    (fun n : ℕ ↦ coeff (j n) (φ ^ n)) ~[atTop] fun n : ℕ ↦
      φ.evalAt 1 ^ n / Real.sqrt (2 * Real.pi * (n : ℝ) * φ.tiltedVar 1) := by
  let φ : ℝ⟦X⟧ := mk fun k ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 4
  let j : ℕ → ℕ := fun n ↦ Nat.floor ((n : ℝ) * φ.tiltedMean 1)
  have hnn : HasNonnegCoeffs φ := hasNonnegCoeffs_mk_iff.mpr fun k ↦ by positivity
  have h0 : 0 < constantCoeff φ := by
    rw [← coeff_zero_eq_constantCoeff, coeff_mk]; norm_num
  have hper : φ.coeffPeriod = 1 :=
    coeffPeriod_eq_one_of_coeff_one_pos (by rw [coeff_mk]; norm_num)
  have hp2 : Summable fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2 := by
    have hp := Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
    rw [← summable_nat_add_iff 1] at hp
    exact hp.congr fun k ↦ by push_cast; rfl
  have hφ2 : Summable fun k : ℕ ↦ (k : ℝ) ^ 2 * coeff k φ * (1 : ℝ) ^ k := by
    refine hp2.of_nonneg_of_le (fun k ↦ mul_nonneg (mul_nonneg (sq_nonneg _)
      (hnn.coeff_nonneg k)) (pow_nonneg zero_le_one k)) fun k ↦ ?_
    rw [coeff_mk, one_pow, mul_one]
    have hk : (k : ℝ) ^ 2 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    calc (k : ℝ) ^ 2 * (1 / ((k : ℝ) + 1) ^ 4)
        ≤ ((k : ℝ) + 1) ^ 2 * (1 / ((k : ℝ) + 1) ^ 4) := by gcongr
      _ = 1 / ((k : ℝ) + 1) ^ 2 := by field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]
  have hW1 : Summable fun k : ℕ ↦ ‖coeff k (1 : ℝ⟦X⟧)‖ * (1 : ℝ) ^ k :=
    summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
      simp only [Finset.mem_singleton] at hk; simp [coeff_one, hk]
  have hφ_norm : Summable fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖coeff k φ‖ * (1 : ℝ) ^ k :=
    hφ2.congr fun k ↦ by rw [Real.norm_of_nonneg (hnn.coeff_nonneg k)]
  have hm_nn : 0 ≤ φ.tiltedMean 1 := by
    have hsum1 := hasSum_mul_coeff_mul_pow_of_summable_sq zero_le_one hφ_norm
    have hsum0_real := summable_norm_coeff_mul_pow_of_summable_sq zero_le_one hφ_norm
    have h0_sum : HasSum (fun k : ℕ ↦ coeff k φ * (1 : ℝ) ^ k) (φ.evalAt (1 : ℝ)) := by
      have hs : Summable fun k : ℕ ↦ ‖coeff k φ • (1 : ℝ) ^ k‖ :=
        summable_norm_smul_pow_of_summable_norm_mul_pow (by simpa using hsum0_real)
      simpa only [smul_eq_mul] using hasSum_evalAt_of_summable_norm hs
    have hnum_nn : 0 ≤ (1 : ℝ) * (d⁄dX φ).evalAt (1 : ℝ) := by
      rw [← hsum1.tsum_eq]
      exact tsum_nonneg fun k ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (hnn.coeff_nonneg k))
        (pow_nonneg zero_le_one k)
    have hden_nn : 0 ≤ φ.evalAt (1 : ℝ) := by
      rw [← h0_sum.tsum_eq]
      exact tsum_nonneg fun k ↦ mul_nonneg (hnn.coeff_nonneg k) (pow_nonneg zero_le_one k)
    rw [tiltedMean_def]
    exact div_nonneg hnum_nn hden_nn
  have hj : Tendsto (fun n : ℕ ↦ ((j n : ℝ) - (n : ℝ) * φ.tiltedMean 1) / Real.sqrt n)
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero_norm' ?_ (by simpa using hinv)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hsp : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hfl1 : (j n : ℝ) ≤ (n : ℝ) * φ.tiltedMean 1 :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hm_nn)
    have hfl2 : (n : ℝ) * φ.tiltedMean 1 - 1 < (j n : ℝ) := by
      linarith [Nat.lt_floor_add_one ((n : ℝ) * φ.tiltedMean 1)]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hsp, div_eq_mul_inv]
    refine (mul_le_mul_of_nonneg_right
      (abs_le.mpr ⟨by linarith, by linarith⟩ : |(j n : ℝ) - (n : ℝ) * φ.tiltedMean 1| ≤ 1)
      (inv_nonneg.mpr hsp.le)).trans_eq (one_mul _)
  have hres := isEquivalent_coeff_mul_pow_of_summable_sq_of_coeffPeriod_eq_one h0 hper
    zero_lt_one hφ2 hW1 (by simp : (1 : ℝ⟦X⟧).evalAt (1 : ℝ) ≠ 0) hj
  refine (hres.congr_left (Eventually.of_forall fun n ↦ ?_)).trans
    (EventuallyEq.isEquivalent (Eventually.of_forall fun n ↦ ?_))
  · dsimp only [φ, j]; rw [one_mul]
  · dsimp only [φ, j]; simp [evalAt_one]

end BoundaryMain

end PowerSeries
