/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import PaperLib.NumberTheory.Transcendental.Hypergeometric.Interlacing
public import PaperLib.NumberTheory.Transcendental.Hypergeometric.StarLinearODE

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Euler Operator and Power-Series Tools for the Hypergeometric ODE

This module provides the power-series convergence, branch-logarithm, and Euler-operator toolkit for
the `m`-th order generalized hypergeometric differential equation
`∏_j (θ + β_j - 1) y - z ∏_i (θ + α_i) y = 0` (`θ = z d/dz`)
for arbitrary complex parameter tuples `α, β : Fin m → ℂ`.

## Main definitions and results

* `PaperLib.Hypergeometric.HasRadius`: absolute convergence radius predicate for complex power
  series, closed under polynomial shifts in `n`, termwise differentiation, local uniform
  convergence, and iterated derivatives at `0`.
* `PaperLib.Hypergeometric.thetaOp`, `PaperLib.Hypergeometric.polyThetaOp`, and
  `PaperLib.Hypergeometric.diffPolyCoeff`: the Euler operator `θ = z d/dz`, polynomial Euler
  operators `P(θ)`, and the expansion `polyThetaOp_eq_sum_iteratedDeriv` into ordinary derivatives
  via `Nat.stirlingSecond`, together with `HasRadius.polyThetaOp_exp_log_mul` and
  `HasRadius.polyThetaOp_exp_log_inv_mul` for Frobenius series at `0` and `∞`.
* `PaperLib.Hypergeometric.hypergeomPolyA` and `PaperLib.Hypergeometric.hypergeomPolyB`: the upper
  and lower indicial Euler polynomials `∏_i (X + α_i)` and `∏_j (X + β_j - 1)` for arbitrary
  `α β : Fin m → ℂ`, together with `diffPolyCoeff_B_sub_A_pred` (and its `InterlacingPair`
  specialization `InterlacingPair.diffPolyCoeff_B_sub_A_pred`).
* `PaperLib.Hypergeometric.hypergeomCoeffs`, `PaperLib.Hypergeometric.hypergeomMatrix`: the
  rational ODE coefficients and holomorphic companion matrix on `ℂ \ {0, 1}`, and the ODE
  equivalence `hypergeomODE_iff_polyThetaOp`.

## References

* F. Beukers and G. Heckman, *Monodromy for the hypergeometric function ${}_n F_{n-1}$*,
  Inventiones Mathematicae 95 (1989), 325–354.
* G. E. Andrews, R. Askey, and R. Roy, *Special Functions*, Cambridge University Press, 1999,
  Chapter 2.
* E. A. Coddington and N. Levinson, *Theory of Ordinary Differential Equations*, McGraw-Hill,
  New York, 1955, Chapter 4.
-/

public section

open Filter Finset Metric Polynomial Set Topology
open scoped Nat Polynomial

namespace PaperLib.Hypergeometric

section PowerSeriesTools

/-- A complex coefficient sequence `a : ℕ → ℂ` has convergence radius at least `R` if
`∑' n, ‖a n‖ * r^n` converges for every `0 ≤ r < R`. -/
@[expose] def HasRadius (a : ℕ → ℂ) (R : ℝ) : Prop :=
  ∀ r : ℝ, 0 ≤ r → r < R → Summable (fun n : ℕ ↦ ‖a n‖ * r ^ n)

lemma HasRadius.mono {a : ℕ → ℂ} {R₁ R₂ : ℝ} (h : HasRadius a R₂) (hR : R₁ ≤ R₂) :
    HasRadius a R₁ :=
  fun r hr hr1 ↦ h r hr (lt_of_lt_of_le hr1 hR)

lemma HasRadius.of_bound {a : ℕ → ℂ} {M K R : ℝ} (hK : 0 < K) (hR : R ≤ 1 / K)
    (hb : ∀ n : ℕ, ‖a n‖ ≤ M * K ^ n) : HasRadius a R := by
  intro r hr hrR
  have hKr : K * r < 1 := by
    have h1 : r < 1 / K := lt_of_lt_of_le hrR hR
    have h2 := mul_lt_mul_of_pos_left h1 hK
    rwa [mul_one_div_cancel (ne_of_gt hK)] at h2
  have hsum : Summable (fun n : ℕ ↦ max M 0 * (K * r) ^ n) :=
    (summable_geometric_of_lt_one (by positivity) hKr).mul_left (max M 0)
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hsum
  calc
    ‖a n‖ * r ^ n ≤ (M * K ^ n) * r ^ n :=
      mul_le_mul_of_nonneg_right (hb n) (pow_nonneg hr n)
    _ ≤ (max M 0 * K ^ n) * r ^ n := by
      gcongr; exact le_max_left M 0
    _ = max M 0 * (K * r) ^ n := by rw [mul_pow, mul_assoc]

lemma HasRadius.mul_const {a : ℕ → ℂ} {R : ℝ} (h : HasRadius a R) (c : ℂ) :
    HasRadius (fun n ↦ c * a n) R := by
  intro r hr hrR
  simpa [norm_mul, mul_assoc] using (h r hr hrR).mul_left ‖c‖

lemma HasRadius.add {a b : ℕ → ℂ} {R : ℝ} (ha : HasRadius a R) (hb : HasRadius b R) :
    HasRadius (fun n ↦ a n + b n) R := by
  intro r hr hrR
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    ((ha r hr hrR).add (hb r hr hrR))
  calc
    ‖a n + b n‖ * r ^ n ≤ (‖a n‖ + ‖b n‖) * r ^ n :=
      mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hr n)
    _ = ‖a n‖ * r ^ n + ‖b n‖ * r ^ n := add_mul _ _ _

lemma HasRadius.mul_nat {a : ℕ → ℂ} {R : ℝ} (h : HasRadius a R) :
    HasRadius (fun n ↦ (n : ℂ) * a n) R := by
  intro r hr hrR
  let r' : ℝ := (r + R) / 2
  have hr_lt : r < r' := by dsimp [r']; linarith
  have hr'_pos : 0 < r' := lt_of_le_of_lt hr hr_lt
  have hr'_lt : r' < R := by dsimp [r']; linarith
  let q : ℝ := r / r'
  have hq0 : 0 ≤ q := div_nonneg hr hr'_pos.le
  have hq1 : q < 1 := (div_lt_one hr'_pos).mpr hr_lt
  have hq_bdd : ∃ C : ℝ, ∀ n : ℕ, (n : ℝ) * q ^ n ≤ C := by
    have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) * q ^ n) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (1 : ℕ)) * q ^ n) atTop (nhds 0) :=
        tendsto_pow_const_mul_const_pow_of_lt_one 1 hq0 hq1
      simpa using h1
    have hbdd : BddAbove (Set.range (fun n : ℕ ↦ (n : ℝ) * q ^ n)) :=
      htend.bddAbove_range
    obtain ⟨C, hC⟩ := hbdd
    exact ⟨C, fun n ↦ hC ⟨n, rfl⟩⟩
  obtain ⟨C, hC⟩ := hq_bdd
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    ((h r' hr'_pos.le hr'_lt).mul_left (max C 0))
  have hr_eq : r = q * r' := by dsimp [q]; field_simp [ne_of_gt hr'_pos]
  rw [norm_mul, Complex.norm_natCast, hr_eq, mul_pow]
  calc
    (n : ℝ) * ‖a n‖ * (q ^ n * r' ^ n) = ((n : ℝ) * q ^ n) * (‖a n‖ * r' ^ n) := by ring
    _ ≤ max C 0 * (‖a n‖ * r' ^ n) :=
      mul_le_mul_of_nonneg_right ((hC n).trans (le_max_left C 0)) (by positivity)

lemma HasRadius.mul_add_nat {a : ℕ → ℂ} {R : ℝ} (h : HasRadius a R) (ρ : ℂ) :
    HasRadius (fun n ↦ (ρ + (n : ℂ)) * a n) R := by
  simpa [add_mul] using (h.mul_const ρ).add h.mul_nat

lemma HasRadius.mul_sub_nat {a : ℕ → ℂ} {R : ℝ} (h : HasRadius a R) (ρ : ℂ) :
    HasRadius (fun n ↦ (ρ - (n : ℂ)) * a n) R := by
  have h1 : (fun n : ℕ ↦ (ρ - (n : ℂ)) * a n) =
      fun n ↦ ρ * a n + (-1 : ℂ) * ((n : ℂ) * a n) := by
    ext n; ring
  rw [h1]
  exact (h.mul_const ρ).add (h.mul_nat.mul_const (-1))

lemma HasRadius.mul_poly_add {a : ℕ → ℂ} {R : ℝ} (h : HasRadius a R) (P : ℂ[X]) (ρ : ℂ) :
    HasRadius (fun n ↦ P.eval (ρ + (n : ℂ)) * a n) R := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa [Polynomial.eval_add, add_mul] using hp.add hq
  | monomial k c =>
    have hpow : ∀ k : ℕ, HasRadius (fun n ↦ (ρ + (n : ℂ)) ^ k * a n) R := by
      intro k
      induction k with
      | zero => simpa using h
      | succ k ih =>
        have heq : (fun n : ℕ ↦ (ρ + (n : ℂ)) ^ (k + 1) * a n) =
            fun n : ℕ ↦ (ρ + (n : ℂ)) * ((ρ + (n : ℂ)) ^ k * a n) := by
          ext n; rw [pow_succ']; ring
        rw [heq]
        exact ih.mul_add_nat ρ
    have heq : (fun n : ℕ ↦ (Polynomial.monomial k c).eval (ρ + (n : ℂ)) * a n) =
        fun n : ℕ ↦ c * ((ρ + (n : ℂ)) ^ k * a n) := by
      ext n; simp [Polynomial.eval_monomial, mul_assoc]
    rw [heq]
    exact (hpow k).mul_const c

lemma HasRadius.mul_poly_sub {a : ℕ → ℂ} {R : ℝ} (h : HasRadius a R) (P : ℂ[X]) (ρ : ℂ) :
    HasRadius (fun n ↦ P.eval (ρ - (n : ℂ)) * a n) R := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa [Polynomial.eval_add, add_mul] using hp.add hq
  | monomial k c =>
    have hpow : ∀ k : ℕ, HasRadius (fun n ↦ (ρ - (n : ℂ)) ^ k * a n) R := by
      intro k
      induction k with
      | zero => simpa using h
      | succ k ih =>
        have heq : (fun n : ℕ ↦ (ρ - (n : ℂ)) ^ (k + 1) * a n) =
            fun n : ℕ ↦ (ρ - (n : ℂ)) * ((ρ - (n : ℂ)) ^ k * a n) := by
          ext n; rw [pow_succ']; ring
        rw [heq]
        exact ih.mul_sub_nat ρ
    have heq : (fun n : ℕ ↦ (Polynomial.monomial k c).eval (ρ - (n : ℂ)) * a n) =
        fun n : ℕ ↦ c * ((ρ - (n : ℂ)) ^ k * a n) := by
      ext n; simp [Polynomial.eval_monomial, mul_assoc]
    rw [heq]
    exact (hpow k).mul_const c

lemma HasRadius.shift {a : ℕ → ℂ} {R : ℝ} (h : HasRadius a R) :
    HasRadius (fun n ↦ a (n + 1)) R := by
  intro r hr hrR
  by_cases hr0 : r = 0
  · subst hr0
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    have hn0 : n ≠ 0 := by simpa using hn
    simp [zero_pow hn0]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    have h1 := ((h r hr hrR).comp_injective Nat.succ_injective).mul_right r⁻¹
    refine h1.congr fun n ↦ ?_
    simp [pow_succ, mul_assoc, mul_inv_cancel₀ (ne_of_gt hr_pos)]

lemma HasRadius.summable_apply {a : ℕ → ℂ} {R : ℝ} (h : HasRadius a R) {z : ℂ}
    (hz : ‖z‖ < R) : Summable (fun n : ℕ ↦ a n * z ^ n) := by
  refine Summable.of_norm ?_
  simpa [norm_mul, norm_pow] using h ‖z‖ (norm_nonneg z) hz

lemma HasRadius.tendstoLocallyUniformlyOn {a : ℕ → ℂ} {R : ℝ} (h : HasRadius a R) :
    TendstoLocallyUniformlyOn (fun N z ↦ ∑ n ∈ Finset.range N, a n * z ^ n)
      (fun z ↦ ∑' n : ℕ, a n * z ^ n) atTop (ball 0 R) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
  intro K hK_sub hK
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [tendstoUniformlyOn_empty]
  obtain ⟨z₀, hz₀K, hz₀_max⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
  have hz₀_lt : ‖z₀‖ < R := by simpa [mem_ball_zero_iff] using hK_sub hz₀K
  have hsum : Summable (fun n : ℕ ↦ ‖a n‖ * ‖z₀‖ ^ n) := h ‖z₀‖ (norm_nonneg z₀) hz₀_lt
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have htail : Tendsto (fun N : ℕ ↦ ∑' n : ℕ, ‖a (n + N)‖ * ‖z₀‖ ^ (n + N)) atTop (nhds 0) := by
    have h2 : Tendsto (fun N : ℕ ↦ (∑' n : ℕ, ‖a n‖ * ‖z₀‖ ^ n) -
        ∑ n ∈ Finset.range N, ‖a n‖ * ‖z₀‖ ^ n) atTop (nhds 0) := by
      simpa [sub_self] using
        (tendsto_const_nhds (x := ∑' n : ℕ, ‖a n‖ * ‖z₀‖ ^ n)).sub hsum.hasSum.tendsto_sum_nat
    refine h2.congr fun N ↦ ?_
    have hsplit := hsum.sum_add_tsum_nat_add N
    linarith
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htail ε hε
  rw [Filter.eventually_atTop]
  refine ⟨N₀, fun N hN z hzK ↦ ?_⟩
  have hz_le : ‖z‖ ≤ ‖z₀‖ := hz₀_max hzK
  have hz_lt : ‖z‖ < R := lt_of_le_of_lt hz_le hz₀_lt
  have hsz : Summable (fun n : ℕ ↦ a n * z ^ n) := h.summable_apply hz_lt
  rw [dist_eq_norm, ← hsz.sum_add_tsum_nat_add N, add_sub_cancel_left]
  have hsz_shift : Summable (fun n : ℕ ↦ a (n + N) * z ^ (n + N)) :=
    hsz.comp_injective (add_left_injective N)
  have hbound_shift : Summable (fun n : ℕ ↦ ‖a (n + N)‖ * ‖z₀‖ ^ (n + N)) :=
    hsum.comp_injective (add_left_injective N)
  have hle : ‖∑' n : ℕ, a (n + N) * z ^ (n + N)‖ ≤
      ∑' n : ℕ, ‖a (n + N)‖ * ‖z₀‖ ^ (n + N) := by
    refine (norm_tsum_le_tsum_norm hsz_shift.norm).trans ?_
    refine hsz_shift.norm.tsum_le_tsum (fun n ↦ ?_) hbound_shift
    rw [norm_mul, norm_pow]
    gcongr
  have hlt : ∑' n : ℕ, ‖a (n + N)‖ * ‖z₀‖ ^ (n + N) < ε := by
    have hnn : 0 ≤ ∑' n : ℕ, ‖a (n + N)‖ * ‖z₀‖ ^ (n + N) :=
      tsum_nonneg fun n ↦ by positivity
    simpa [Real.dist_eq, abs_of_nonneg hnn] using hN₀ N hN
  exact lt_of_le_of_lt hle hlt

lemma HasRadius.differentiableOn {a : ℕ → ℂ} {R : ℝ} (h : HasRadius a R) :
    DifferentiableOn ℂ (fun z ↦ ∑' n : ℕ, a n * z ^ n) (ball 0 R) := by
  refine h.tendstoLocallyUniformlyOn.differentiableOn ?_ isOpen_ball
  refine Eventually.of_forall fun N ↦ ?_
  exact DifferentiableOn.fun_sum fun n _ ↦
    (differentiableOn_const _).mul (differentiableOn_id.pow n)

lemma HasRadius.deriv_eq {a : ℕ → ℂ} {R : ℝ} (h : HasRadius a R) {z : ℂ}
    (hz : z ∈ ball 0 R) :
    deriv (fun w ↦ ∑' n : ℕ, a n * w ^ n) z =
      ∑' n : ℕ, ((n + 1 : ℂ) * a (n + 1)) * z ^ n := by
  have hdiff : ∀ᶠ N : ℕ in atTop,
      DifferentiableOn ℂ (fun w ↦ ∑ n ∈ Finset.range N, a n * w ^ n) (ball 0 R) :=
    Eventually.of_forall fun N ↦ DifferentiableOn.fun_sum fun n _ ↦
      (differentiableOn_const _).mul (differentiableOn_id.pow n)
  have hderiv_lim := (h.tendstoLocallyUniformlyOn.deriv hdiff isOpen_ball).tendsto_at hz
  have hderiv_eq : ∀ N : ℕ,
      deriv (fun w ↦ ∑ n ∈ Finset.range (N + 1), a n * w ^ n) z =
        ∑ n ∈ Finset.range N, ((n + 1 : ℂ) * a (n + 1)) * z ^ n := by
    intro N
    have hhd : HasDerivAt (fun w ↦ ∑ n ∈ Finset.range (N + 1), a n * w ^ n)
        (∑ n ∈ Finset.range (N + 1), a n * ((n : ℂ) * z ^ (n - 1))) z := by
      simpa using HasDerivAt.fun_sum (u := Finset.range (N + 1))
        (fun n _ ↦ (hasDerivAt_pow n z).const_mul (a n))
    rw [hhd.deriv, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    push_cast; ring
  have h1 : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, ((n + 1 : ℂ) * a (n + 1)) * z ^ n)
      atTop (nhds (deriv (fun w ↦ ∑' n : ℕ, a n * w ^ n) z)) := by
    have hcomp := hderiv_lim.comp (tendsto_add_atTop_nat 1)
    exact hcomp.congr fun N ↦ hderiv_eq N
  have hrad_d : HasRadius (fun n ↦ (n + 1 : ℂ) * a (n + 1)) R := by
    have h0 := h.mul_nat.shift
    refine fun r hr hrR ↦ (h0 r hr hrR).congr fun n ↦ ?_
    push_cast; rfl
  have h2 := (hrad_d.summable_apply (mem_ball_zero_iff.mp hz)).hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique h1 h2

lemma HasRadius.mul_deriv_eq {a : ℕ → ℂ} {R : ℝ} (h : HasRadius a R) {z : ℂ}
    (hz : z ∈ ball 0 R) :
    z * deriv (fun w ↦ ∑' n : ℕ, a n * w ^ n) z =
      ∑' n : ℕ, ((n : ℂ) * a n) * z ^ n := by
  rw [h.deriv_eq hz, ← tsum_mul_left]
  have hs : Summable (fun n : ℕ ↦ ((n : ℂ) * a n) * z ^ n) :=
    h.mul_nat.summable_apply (mem_ball_zero_iff.mp hz)
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  refine tsum_congr fun n ↦ ?_
  push_cast; rw [pow_succ]; ring

lemma HasRadius.iteratedDeriv_zero {a : ℕ → ℂ} {R : ℝ} (hR : 0 < R) (h : HasRadius a R) :
    ∀ k : ℕ, iteratedDeriv k (fun w ↦ ∑' n : ℕ, a n * w ^ n) 0 = (k.factorial : ℂ) * a k := by
  intro k
  induction k generalizing a with
  | zero =>
    simp only [_root_.iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
    rw [tsum_eq_single 0]
    · simp
    · intro n hn; simp [zero_pow hn]
  | succ k ih =>
    rw [iteratedDeriv_succ']
    have hev : deriv (fun w ↦ ∑' n : ℕ, a n * w ^ n) =ᶠ[nhds 0]
        fun w ↦ ∑' n : ℕ, ((n + 1 : ℂ) * a (n + 1)) * w ^ n :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hR))
        fun w hw ↦ h.deriv_eq hw
    have hiter : iteratedDeriv k (deriv (fun w ↦ ∑' n : ℕ, a n * w ^ n)) 0 =
        iteratedDeriv k (fun w ↦ ∑' n : ℕ, ((n + 1 : ℂ) * a (n + 1)) * w ^ n) 0 :=
      (hev.iteratedDeriv k).eq_of_nhds
    rw [hiter]
    have hrad_d : HasRadius (fun n ↦ (n + 1 : ℂ) * a (n + 1)) R := by
      have h0 := h.mul_nat.shift
      refine fun r hr hrR ↦ (h0 r hr hrR).congr fun n ↦ ?_
      push_cast; rfl
    rw [ih hrad_d, Nat.factorial_succ]
    push_cast; ring

lemma HasRadius.bddOn_closedBall {a : ℕ → ℂ} {R r : ℝ} (h : HasRadius a R)
    (hr0 : 0 ≤ r) (hrR : r < R) :
    ∃ C : ℝ, ∀ z : ℂ, ‖z‖ ≤ r → ‖∑' n : ℕ, a n * z ^ n‖ ≤ C := by
  refine ⟨∑' n : ℕ, ‖a n‖ * r ^ n, fun z hz ↦ ?_⟩
  have hzR : ‖z‖ < R := lt_of_le_of_lt hz hrR
  have hs := h.summable_apply hzR
  refine (norm_tsum_le_tsum_norm hs.norm).trans ?_
  refine hs.norm.tsum_le_tsum (fun n ↦ ?_) (h r hr0 hrR)
  rw [norm_mul, norm_pow]
  gcongr

lemma norm_exp_mul_log_eq_rpow (r : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ‖Complex.exp ((r : ℂ) * Complex.log z)‖ = ‖z‖ ^ r := by
  rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.log_re, Real.rpow_def_of_pos (norm_pos_iff.mpr hz), mul_comm]

private lemma arg_pos_of_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < z.arg := by
  have h1 : ¬ z.arg < 0 := by rw [Complex.arg_neg_iff]; linarith
  have h2 : z.arg ≠ 0 := by
    intro h0
    have := (Complex.arg_eq_zero_iff.mp h0).2
    linarith
  exact lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)

lemma log_neg_add_I_pi_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    Complex.log (-z) + Complex.I * Real.pi = Complex.log z := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hnz0 : -z ≠ 0 := neg_ne_zero.mpr hz0
  have hexp : Complex.exp (Complex.log (-z) + Complex.I * Real.pi) =
      Complex.exp (Complex.log z) := by
    rw [Complex.exp_add, Complex.exp_log hnz0, Complex.exp_log hz0,
      mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
    ring
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have him := congrArg Complex.im hk
  simp only [Complex.add_im, Complex.log_im, Complex.mul_im, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
    Complex.re_ofNat, Complex.im_ofNat] at him
  have h1 : (-z).arg < 0 := Complex.arg_neg_iff.mpr (by simp [hz])
  have h2 : -Real.pi < (-z).arg := Complex.neg_pi_lt_arg (-z)
  have h3 : 0 < z.arg := arg_pos_of_im_pos hz
  have h4 : z.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr (ne_of_gt hz))
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk_eq : k = 0 := by
    have hlt1 : (k : ℝ) < 1 := by nlinarith
    have hgt1 : (-1 : ℝ) < (k : ℝ) := by nlinarith
    have hlt : k < 1 := by exact_mod_cast hlt1
    have hgt : -1 < k := by exact_mod_cast hgt1
    omega
  simpa [hk_eq] using hk

lemma log_neg_add_I_pi_of_im_neg {z : ℂ} (hz : z.im < 0) :
    Complex.log (-z) + Complex.I * Real.pi = Complex.log z + 2 * Real.pi * Complex.I := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hnz0 : -z ≠ 0 := neg_ne_zero.mpr hz0
  have hexp : Complex.exp (Complex.log (-z) + Complex.I * Real.pi) =
      Complex.exp (Complex.log z) := by
    rw [Complex.exp_add, Complex.exp_log hnz0, Complex.exp_log hz0,
      mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
    ring
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have him := congrArg Complex.im hk
  simp only [Complex.add_im, Complex.log_im, Complex.mul_im, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
    Complex.re_ofNat, Complex.im_ofNat] at him
  have h1 : z.arg < 0 := Complex.arg_neg_iff.mpr hz
  have h2 : -Real.pi < z.arg := Complex.neg_pi_lt_arg z
  have h3 : 0 < (-z).arg := arg_pos_of_im_pos (by simp [hz])
  have h4 : (-z).arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr (by simp [ne_of_lt hz]))
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk_eq : k = 1 := by
    have hlt2 : (k : ℝ) < 2 := by nlinarith
    have hgt0 : (0 : ℝ) < (k : ℝ) := by nlinarith
    have hlt : k < 2 := by exact_mod_cast hlt2
    have hgt : 0 < k := by exact_mod_cast hgt0
    omega
  rw [hk, hk_eq]
  push_cast; ring

lemma log_sub_one_sub_I_pi_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    Complex.log (z - 1) - Complex.I * Real.pi = Complex.log (1 - z) := by
  have him : (1 - z).im < 0 := by simp [hz]
  have h := log_neg_add_I_pi_of_im_neg him
  have hneg : -(1 - z) = z - 1 := by ring
  rw [hneg] at h
  linear_combination h

lemma log_sub_one_sub_I_pi_of_im_neg {z : ℂ} (hz : z.im < 0) :
    Complex.log (z - 1) - Complex.I * Real.pi = Complex.log (1 - z) - 2 * Real.pi * Complex.I := by
  have him : 0 < (1 - z).im := by simp [hz]
  have h := log_neg_add_I_pi_of_im_pos him
  have hneg : -(1 - z) = z - 1 := by ring
  rw [hneg] at h
  linear_combination h

end PowerSeriesTools

section EulerOperator

/-- The Euler differential operator `(θ f)(z) = z f'(z)`. -/
noncomputable def thetaOp (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  z * deriv f z

/-- Evaluation of `thetaOp`. -/
lemma thetaOp_apply (f : ℂ → ℂ) (z : ℂ) : thetaOp f z = z * deriv f z := by rw [thetaOp]

/-- Polynomial in the Euler operator: `P(θ) f = ∑ k, P.coeff k * θ^[k] f`. -/
noncomputable def polyThetaOp (P : ℂ[X]) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * (thetaOp^[k] f z)

/-- Evaluation of `polyThetaOp`. -/
lemma polyThetaOp_apply (P : ℂ[X]) (f : ℂ → ℂ) (z : ℂ) :
    polyThetaOp P f z =
      ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * (thetaOp^[k] f z) := by
  rw [polyThetaOp]

/-- Coefficient of `z^r f^{(r)}(z)` when expanding `P(θ) f` into ordinary derivatives. -/
def diffPolyCoeff (P : ℂ[X]) (r : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * (Nat.stirlingSecond k r : ℂ)

/-- Definitional expansion of `diffPolyCoeff`. -/
lemma diffPolyCoeff_apply (P : ℂ[X]) (r : ℕ) :
    diffPolyCoeff P r =
      ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * (Nat.stirlingSecond k r : ℂ) := by
  rw [diffPolyCoeff]

lemma thetaOp_iter_eq_sum_iteratedDeriv {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) :
    ∀ k : ℕ, ∀ z ∈ U,
      thetaOp^[k] f z =
        ∑ r ∈ Finset.range (k + 1),
          (Nat.stirlingSecond k r : ℂ) * z ^ r * iteratedDeriv r f z := by
  have han : AnalyticOnNhd ℂ f U := (Complex.analyticOnNhd_iff_differentiableOn hU).mpr hf
  have hiter_an : ∀ r : ℕ, AnalyticOnNhd ℂ (iteratedDeriv r f) U := fun r ↦ by
    induction r with
    | zero => simpa [iteratedDeriv_zero] using han
    | succ r ih => simpa [iteratedDeriv_succ] using ih.deriv
  intro k
  induction k with
  | zero =>
    intro z _
    simp [Nat.stirlingSecond_zero]
  | succ k ih =>
    intro z hz
    rw [Function.iterate_succ_apply', thetaOp]
    have hev : thetaOp^[k] f =ᶠ[nhds z] fun w ↦
        ∑ r ∈ Finset.range (k + 1),
          (Nat.stirlingSecond k r : ℂ) * w ^ r * iteratedDeriv r f w :=
      Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ ih w hw
    rw [hev.deriv_eq]
    have hhd : HasDerivAt
        (fun w ↦ ∑ r ∈ Finset.range (k + 1),
          (Nat.stirlingSecond k r : ℂ) * w ^ r * iteratedDeriv r f w)
        (∑ r ∈ Finset.range (k + 1),
          ((Nat.stirlingSecond k r : ℂ) * ((r : ℂ) * z ^ (r - 1)) * iteratedDeriv r f z +
            (Nat.stirlingSecond k r : ℂ) * z ^ r * iteratedDeriv (r + 1) f z)) z := by
      refine HasDerivAt.fun_sum fun r _ ↦ ?_
      have h1 : HasDerivAt (fun w ↦ (Nat.stirlingSecond k r : ℂ) * w ^ r)
          ((Nat.stirlingSecond k r : ℂ) * ((r : ℂ) * z ^ (r - 1))) z :=
        (hasDerivAt_pow r z).const_mul _
      have h2 : HasDerivAt (iteratedDeriv r f) (iteratedDeriv (r + 1) f z) z := by
        rw [iteratedDeriv_succ]
        exact ((hiter_an r).differentiableOn.differentiableAt (hU.mem_nhds hz)).hasDerivAt
      simpa [mul_assoc] using h1.fun_mul h2
    rw [hhd.deriv, Finset.mul_sum]
    have hsplit : ∑ r ∈ Finset.range (k + 1),
        z * ((Nat.stirlingSecond k r : ℂ) * ((r : ℂ) * z ^ (r - 1)) * iteratedDeriv r f z +
          (Nat.stirlingSecond k r : ℂ) * z ^ r * iteratedDeriv (r + 1) f z) =
        (∑ r ∈ Finset.range (k + 1),
          (r : ℂ) * (Nat.stirlingSecond k r : ℂ) * z ^ r * iteratedDeriv r f z) +
        (∑ r ∈ Finset.range (k + 1),
          (Nat.stirlingSecond k r : ℂ) * z ^ (r + 1) * iteratedDeriv (r + 1) f z) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      cases r with
      | zero => simp [pow_succ]; ring
      | succ r => simp only [Nat.add_sub_cancel]; rw [pow_succ]; ring
    rw [hsplit]
    have h1 : ∑ r ∈ Finset.range (k + 1),
        (r : ℂ) * (Nat.stirlingSecond k r : ℂ) * z ^ r * iteratedDeriv r f z =
        ∑ r ∈ Finset.range (k + 1),
          ((r + 1 : ℂ) * (Nat.stirlingSecond k (r + 1) : ℂ)) * z ^ (r + 1) *
            iteratedDeriv (r + 1) f z := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      rw [Finset.sum_range_succ]
      simp [Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self k)]
    rw [h1, ← Finset.sum_add_distrib]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Nat.stirlingSecond_succ_succ]
    push_cast; ring

lemma polyThetaOp_eq_sum_iteratedDeriv {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (P : ℂ[X]) {z : ℂ} (hz : z ∈ U) :
    polyThetaOp P f z =
      ∑ r ∈ Finset.range (P.natDegree + 1), diffPolyCoeff P r * z ^ r * iteratedDeriv r f z := by
  dsimp only [polyThetaOp, diffPolyCoeff]
  have h1 : ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * thetaOp^[k] f z =
      ∑ k ∈ Finset.range (P.natDegree + 1),
        ∑ r ∈ Finset.range (P.natDegree + 1),
          P.coeff k * (Nat.stirlingSecond k r : ℂ) * z ^ r * iteratedDeriv r f z := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [thetaOp_iter_eq_sum_iteratedDeriv hU hf k z hz, Finset.mul_sum]
    have hk_le : k + 1 ≤ P.natDegree + 1 := by
      have := Finset.mem_range.mp hk; omega
    rw [← Finset.sum_subset (Finset.range_mono hk_le)]
    · refine Finset.sum_congr rfl fun r _ ↦ by ring
    · intro r hr hnot
      have hkr : k < r := by
        have := Finset.mem_range.mp hr
        have : ¬ r < k + 1 := fun h ↦ hnot (Finset.mem_range.mpr h)
        omega
      simp [Nat.stirlingSecond_eq_zero_of_lt hkr]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_mul]

/-- The upper Euler polynomial `P_A(X) = ∏ i, (X + α i)` in `ℂ[X]`. -/
@[expose] noncomputable def hypergeomPolyA {m : ℕ} (α : Fin m → ℂ) : ℂ[X] :=
  ∏ i : Fin m, (Polynomial.X + Polynomial.C (α i))

/-- The lower Euler polynomial `P_B(X) = ∏ j, (X + β j - 1)` in `ℂ[X]`. -/
@[expose] noncomputable def hypergeomPolyB {m : ℕ} (β : Fin m → ℂ) : ℂ[X] :=
  ∏ j : Fin m, (Polynomial.X + Polynomial.C (β j - 1))

@[simp]
lemma hypergeomPolyA_eval {m : ℕ} (α : Fin m → ℂ) (x : ℂ) :
    (hypergeomPolyA α).eval x = ∏ i : Fin m, (x + α i) := by
  dsimp only [hypergeomPolyA]
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp

@[simp]
lemma hypergeomPolyB_eval {m : ℕ} (β : Fin m → ℂ) (x : ℂ) :
    (hypergeomPolyB β).eval x = ∏ j : Fin m, (x + (β j - 1)) := by
  dsimp only [hypergeomPolyB]
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp

lemma hypergeomPolyA_monic {m : ℕ} (α : Fin m → ℂ) : (hypergeomPolyA α).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_add_C _

lemma hypergeomPolyB_monic {m : ℕ} (β : Fin m → ℂ) : (hypergeomPolyB β).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_add_C _

lemma hypergeomPolyA_natDegree {m : ℕ} (α : Fin m → ℂ) : (hypergeomPolyA α).natDegree = m := by
  dsimp only [hypergeomPolyA]
  rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_add_C _]
  simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]

lemma hypergeomPolyB_natDegree {m : ℕ} (β : Fin m → ℂ) : (hypergeomPolyB β).natDegree = m := by
  dsimp only [hypergeomPolyB]
  rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_add_C _]
  simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]

lemma diffPolyCoeff_self_of_monic {P : ℂ[X]} (hP : P.Monic) :
    diffPolyCoeff P P.natDegree = 1 := by
  dsimp only [diffPolyCoeff]
  rw [Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp [Nat.stirlingSecond_self, hP.coeff_natDegree]
  · intro k hk
    have hlt : k < P.natDegree := Finset.mem_range.mp hk
    simp [Nat.stirlingSecond_eq_zero_of_lt hlt]

lemma diffPolyCoeff_pred_of_monic {P : ℂ[X]} (hP : P.Monic) (hdeg : 0 < P.natDegree) :
    diffPolyCoeff P (P.natDegree - 1) =
      P.coeff (P.natDegree - 1) + (Nat.stirlingSecond P.natDegree (P.natDegree - 1) : ℂ) := by
  dsimp only [diffPolyCoeff]
  rw [Finset.sum_range_succ]
  have hzero : ∑ k ∈ Finset.range (P.natDegree - 1),
      P.coeff k * (Nat.stirlingSecond k (P.natDegree - 1) : ℂ) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      simp [Nat.stirlingSecond_eq_zero_of_lt (Finset.mem_range.mp hk)]
  have hm1 : P.natDegree - 1 + 1 = P.natDegree := Nat.sub_add_cancel hdeg
  conv_lhs => arg 1; arg 1; rw [← hm1]
  rw [Finset.sum_range_succ, hzero, zero_add, Nat.stirlingSecond_self, Nat.cast_one, mul_one,
    hP.coeff_natDegree, one_mul]

private lemma coeff_prod_X_add_C_pred {ι : Type*} (s : Finset ι) (a : ι → ℂ)
    (hs : 0 < s.card) :
    (∏ i ∈ s, (Polynomial.X + Polynomial.C (a i))).coeff (s.card - 1) = ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, Finset.card_insert_of_notMem hx]
    simp only [Nat.add_sub_cancel]
    have hmon : (∏ i ∈ s, (Polynomial.X + Polynomial.C (a i))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_add_C _
    have hdeg : (∏ i ∈ s, (Polynomial.X + Polynomial.C (a i))).natDegree = s.card := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_add_C _]
      simp
    rcases Nat.eq_zero_or_pos s.card with h0 | hpos
    · have hs_emp : s = ∅ := Finset.card_eq_zero.mp h0
      subst hs_emp
      simp
    · rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
      have hc1 : (∏ i ∈ s, (Polynomial.X + Polynomial.C (a i))).coeff s.card = 1 := by
        rw [← hdeg]; exact hmon.coeff_natDegree
      have hpos' : s.card - 1 + 1 = s.card := by omega
      have hc2 : (∏ i ∈ s, (Polynomial.X + Polynomial.C (a i))).coeff (s.card - 1) =
          ∑ i ∈ s, a i := ih hpos
      have hX : (Polynomial.X * ∏ i ∈ s, (Polynomial.X + Polynomial.C (a i))).coeff s.card =
          (∏ i ∈ s, (Polynomial.X + Polynomial.C (a i))).coeff (s.card - 1) := by
        conv_lhs => rw [← hpos']
        exact Polynomial.coeff_X_mul _ _
      rw [hX, hc1, hc2, mul_one, add_comm]

lemma diffPolyCoeff_B_sub_A_pred {m : ℕ} (hm : 0 < m) (α β : Fin m → ℂ) :
    diffPolyCoeff (hypergeomPolyB β) (m - 1) -
      diffPolyCoeff (hypergeomPolyA α) (m - 1) = (∑ j, β j - ∑ i, α i) - (m : ℂ) := by
  have hBdeg : 0 < (hypergeomPolyB β).natDegree := by
    rw [hypergeomPolyB_natDegree]; exact hm
  have hAdeg : 0 < (hypergeomPolyA α).natDegree := by
    rw [hypergeomPolyA_natDegree]; exact hm
  have hdiffB := diffPolyCoeff_pred_of_monic (hypergeomPolyB_monic β) hBdeg
  have hdiffA := diffPolyCoeff_pred_of_monic (hypergeomPolyA_monic α) hAdeg
  rw [hypergeomPolyB_natDegree] at hdiffB
  rw [hypergeomPolyA_natDegree] at hdiffA
  rw [hdiffB, hdiffA, add_sub_add_right_eq_sub]
  have hcard : (Finset.univ : Finset (Fin m)).card = m := by simp
  have hB : (hypergeomPolyB β).coeff (m - 1) = ∑ j : Fin m, (β j - 1) := by
    simpa [hypergeomPolyB, hcard] using
      coeff_prod_X_add_C_pred (Finset.univ : Finset (Fin m))
        (fun j ↦ β j - 1) (by simpa [hcard] using hm)
  have hA : (hypergeomPolyA α).coeff (m - 1) = ∑ i : Fin m, α i := by
    simpa [hypergeomPolyA, hcard] using
      coeff_prod_X_add_C_pred (Finset.univ : Finset (Fin m))
        α (by simpa [hcard] using hm)
  rw [hB, hA, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  ring

lemma InterlacingPair.diffPolyCoeff_B_sub_A_pred (D : InterlacingPair) :
    diffPolyCoeff (hypergeomPolyB (fun j ↦ (D.β j : ℂ))) (D.m - 1) -
      diffPolyCoeff (hypergeomPolyA (fun i ↦ (D.α i : ℂ))) (D.m - 1) =
        (1 / 2 : ℂ) - (D.m : ℂ) := by
  rw [PaperLib.Hypergeometric.diffPolyCoeff_B_sub_A_pred D.hm]
  have hsub_c : (∑ j : Fin D.m, (D.β j : ℂ)) - (∑ i : Fin D.m, (D.α i : ℂ)) = 1 / 2 := by
    have := congrArg (fun q : ℚ ↦ (q : ℂ)) D.sum_β_sub_sum_α
    simpa using this
  rw [hsub_c]

/-- Scalar ODE coefficients `c_r(z)` such that the generalized hypergeometric ODE is
`f^{(m)}(z) = ∑ r, hypergeomCoeffs α β r z * f^{(r)}(z)`. -/
@[expose] noncomputable def hypergeomCoeffs {m : ℕ} (α β : Fin m → ℂ) (r : Fin m)
    (z : ℂ) : ℂ :=
  -((diffPolyCoeff (hypergeomPolyB β) r.1 - z * diffPolyCoeff (hypergeomPolyA α) r.1) *
    z ^ r.1) / ((1 - z) * z ^ m)

/-- The holomorphic `m × m` companion matrix of the generalized hypergeometric ODE on
`ℂ \ {0, 1}`. -/
@[expose] noncomputable def hypergeomMatrix {m : ℕ} (α β : Fin m → ℂ) :
    ℂ → Matrix (Fin m) (Fin m) ℂ :=
  odeCompanionMatrix (hypergeomCoeffs α β)

lemma hypergeomCoeffs_diffOn {m : ℕ} (α β : Fin m → ℂ) (r : Fin m) :
    DifferentiableOn ℂ (hypergeomCoeffs α β r) ({0, 1}ᶜ : Set ℂ) := by
  refine DifferentiableOn.div ?_ ?_ fun z hz ↦ ?_
  · refine (((differentiableOn_const _).sub
      (differentiableOn_id.mul (differentiableOn_const _))).mul
      (differentiableOn_id.pow r.1)).neg
  · exact ((differentiableOn_const _).sub differentiableOn_id).mul (differentiableOn_id.pow m)
  · have hz0 : z ≠ 0 := fun h ↦ hz (by simp [h])
    have hz1 : z ≠ 1 := fun h ↦ hz (by simp [h])
    exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hz1)) (pow_ne_zero m hz0)

lemma hypergeomMatrix_diffOn {m : ℕ} (α β : Fin m → ℂ) :
    MatrixDiffOn (hypergeomMatrix α β) ({0, 1}ᶜ : Set ℂ) :=
  odeCompanionMatrix_diffOn (hypergeomCoeffs_diffOn α β)

lemma hypergeomODE_of_preconnected {m : ℕ} (α β : Fin m → ℂ) {U : Set ℂ} (hU_open : IsOpen U)
    (hU_sub : U ⊆ ({0, 1}ᶜ : Set ℂ)) (hU_conn : IsPreconnected U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    (hev : ∀ᶠ w in nhds z₀,
      iteratedDeriv m f w = ∑ r : Fin m, hypergeomCoeffs α β r w * iteratedDeriv r.1 f w)
    {z : ℂ} (hz : z ∈ U) :
    iteratedDeriv m f z = ∑ r : Fin m, hypergeomCoeffs α β r z * iteratedDeriv r.1 f z := by
  have han : AnalyticOnNhd ℂ f U := (Complex.analyticOnNhd_iff_differentiableOn hU_open).mpr hf
  have hiter_diff : ∀ k : ℕ, DifferentiableOn ℂ (iteratedDeriv k f) U := fun k ↦ by
    have ha : AnalyticOnNhd ℂ (iteratedDeriv k f) U := by
      induction k with
      | zero => simpa [iteratedDeriv_zero] using han
      | succ k ih => simpa [iteratedDeriv_succ] using ih.deriv
    exact ha.differentiableOn
  let g : ℂ → ℂ := fun w ↦
    iteratedDeriv m f w - ∑ r : Fin m, hypergeomCoeffs α β r w * iteratedDeriv r.1 f w
  have hg_diff : DifferentiableOn ℂ g U :=
    (hiter_diff m).sub (DifferentiableOn.fun_sum fun r _ ↦
      ((hypergeomCoeffs_diffOn α β r).mono hU_sub).mul (hiter_diff r.1))
  have hg_an : AnalyticOnNhd ℂ g U :=
    (Complex.analyticOnNhd_iff_differentiableOn hU_open).mpr hg_diff
  have hg_zero : g =ᶠ[nhds z₀] 0 := by
    filter_upwards [hev] with w hw
    exact sub_eq_zero.mpr hw
  exact sub_eq_zero.mp (hg_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_conn hz₀ hg_zero hz)

lemma hypergeomODE_iff_polyThetaOp {m : ℕ} (α β : Fin m → ℂ) {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {z : ℂ} (hz : z ∈ U) (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    iteratedDeriv m f z =
        ∑ r : Fin m, hypergeomCoeffs α β r z * iteratedDeriv r.1 f z ↔
      polyThetaOp (hypergeomPolyB β) f z - z * polyThetaOp (hypergeomPolyA α) f z = 0 := by
  rw [polyThetaOp_eq_sum_iteratedDeriv hU hf (hypergeomPolyB β) hz,
    polyThetaOp_eq_sum_iteratedDeriv hU hf (hypergeomPolyA α) hz,
    hypergeomPolyB_natDegree, hypergeomPolyA_natDegree]
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hBm : diffPolyCoeff (hypergeomPolyB β) m = 1 := by
    simpa [hypergeomPolyB_natDegree] using diffPolyCoeff_self_of_monic (hypergeomPolyB_monic β)
  have hAm : diffPolyCoeff (hypergeomPolyA α) m = 1 := by
    simpa [hypergeomPolyA_natDegree] using diffPolyCoeff_self_of_monic (hypergeomPolyA_monic α)
  dsimp only [hypergeomCoeffs]
  rw [hBm, hAm, one_mul, Fin.sum_univ_eq_sum_range
    (fun r ↦ -((diffPolyCoeff (hypergeomPolyB β) r - z * diffPolyCoeff (hypergeomPolyA α) r) *
      z ^ r) / ((1 - z) * z ^ m) * iteratedDeriv r f z)]
  have hdenom : (1 - z) * z ^ m ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (Ne.symm hz1)) (pow_ne_zero m hz0)
  have hlhs :
      (∑ r ∈ Finset.range m, diffPolyCoeff (hypergeomPolyB β) r * z ^ r * iteratedDeriv r f z +
          z ^ m * iteratedDeriv m f z) -
        z * (∑ r ∈ Finset.range m,
          diffPolyCoeff (hypergeomPolyA α) r * z ^ r * iteratedDeriv r f z +
          z ^ m * iteratedDeriv m f z) =
      ((1 - z) * z ^ m) * iteratedDeriv m f z +
        ∑ r ∈ Finset.range m,
          ((diffPolyCoeff (hypergeomPolyB β) r - z * diffPolyCoeff (hypergeomPolyA α) r) *
            z ^ r) * iteratedDeriv r f z := by
    rw [mul_add, Finset.mul_sum]
    have hsum : (∑ r ∈ Finset.range m,
          diffPolyCoeff (hypergeomPolyB β) r * z ^ r * iteratedDeriv r f z) -
        (∑ r ∈ Finset.range m,
          z * (diffPolyCoeff (hypergeomPolyA α) r * z ^ r * iteratedDeriv r f z)) =
        ∑ r ∈ Finset.range m,
          ((diffPolyCoeff (hypergeomPolyB β) r - z * diffPolyCoeff (hypergeomPolyA α) r) *
            z ^ r) * iteratedDeriv r f z := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    linear_combination hsum
  rw [hlhs]
  have hsum_div :
      (∑ r ∈ Finset.range m,
        -((diffPolyCoeff (hypergeomPolyB β) r - z * diffPolyCoeff (hypergeomPolyA α) r) *
          z ^ r) / ((1 - z) * z ^ m) * iteratedDeriv r f z) =
      -(∑ r ∈ Finset.range m,
        ((diffPolyCoeff (hypergeomPolyB β) r - z * diffPolyCoeff (hypergeomPolyA α) r) *
          z ^ r) * iteratedDeriv r f z) / ((1 - z) * z ^ m) := by
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hsum_div]
  constructor
  · intro h
    rw [h]
    field_simp [hdenom]
    ring
  · intro h
    have h1 : ((1 - z) * z ^ m) * iteratedDeriv m f z =
        -(∑ r ∈ Finset.range m,
          ((diffPolyCoeff (hypergeomPolyB β) r - z * diffPolyCoeff (hypergeomPolyA α) r) *
            z ^ r) * iteratedDeriv r f z) := eq_neg_of_add_eq_zero_left h
    rw [← h1]
    field_simp [hdenom]

lemma HasRadius.thetaOp_exp_log_mul {a : ℕ → ℂ} {R : ℝ} (h : HasRadius a R) (ρ : ℂ)
    {z : ℂ} (hzR : z ∈ ball 0 R) (hzs : z ∈ Complex.slitPlane) :
    thetaOp (fun w ↦ Complex.exp (ρ * Complex.log w) * ∑' n : ℕ, a n * w ^ n) z =
      Complex.exp (ρ * Complex.log z) * ∑' n : ℕ, ((ρ + (n : ℂ)) * a n) * z ^ n := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hzs
  have hlog : HasDerivAt (fun w ↦ Complex.exp (ρ * Complex.log w))
      (Complex.exp (ρ * Complex.log z) * (ρ * z⁻¹)) z :=
    ((Complex.hasDerivAt_log hzs).const_mul ρ).cexp
  have hg : HasDerivAt (fun w ↦ ∑' n : ℕ, a n * w ^ n)
      (deriv (fun w ↦ ∑' n : ℕ, a n * w ^ n) z) z :=
    (h.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hzR)).hasDerivAt
  have hprod := hlog.fun_mul hg
  dsimp only [thetaOp]
  rw [hprod.deriv, mul_add]
  have hterm1 : z * (Complex.exp (ρ * Complex.log z) * (ρ * z⁻¹) * ∑' n : ℕ, a n * z ^ n) =
      Complex.exp (ρ * Complex.log z) * ∑' n : ℕ, (ρ * a n) * z ^ n := by
    have hmul : z * (Complex.exp (ρ * Complex.log z) * (ρ * z⁻¹)) =
        Complex.exp (ρ * Complex.log z) * ρ := by
      have : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0
      linear_combination (Complex.exp (ρ * Complex.log z) * ρ) * this
    rw [← mul_assoc, hmul, mul_assoc, ← tsum_mul_left]
    congr 1; exact tsum_congr fun n ↦ by ring
  have hterm2 : z * (Complex.exp (ρ * Complex.log z) *
        deriv (fun w ↦ ∑' n : ℕ, a n * w ^ n) z) =
      Complex.exp (ρ * Complex.log z) * ∑' n : ℕ, ((n : ℂ) * a n) * z ^ n := by
    rw [mul_left_comm, h.mul_deriv_eq hzR]
  rw [hterm1, hterm2, ← mul_add]
  congr 1
  have hs1 := (h.mul_const ρ).summable_apply (mem_ball_zero_iff.mp hzR)
  have hs2 := h.mul_nat.summable_apply (mem_ball_zero_iff.mp hzR)
  rw [← hs1.tsum_add hs2]
  exact tsum_congr fun n ↦ by ring

lemma HasRadius.thetaOp_iter_exp_log_mul {a : ℕ → ℂ} {R : ℝ} (h : HasRadius a R) (ρ : ℂ) :
    ∀ k : ℕ, ∀ {z : ℂ}, z ∈ ball 0 R → z ∈ Complex.slitPlane →
      thetaOp^[k] (fun w ↦ Complex.exp (ρ * Complex.log w) * ∑' n : ℕ, a n * w ^ n) z =
        Complex.exp (ρ * Complex.log z) * ∑' n : ℕ, ((ρ + (n : ℂ)) ^ k * a n) * z ^ n := by
  intro k
  induction k with
  | zero => intro z _ _; simp
  | succ k ih =>
    intro z hzR hzs
    rw [Function.iterate_succ_apply']
    have hopen : IsOpen (ball (0 : ℂ) R ∩ Complex.slitPlane) :=
      isOpen_ball.inter Complex.isOpen_slitPlane
    have hev : thetaOp^[k] (fun w ↦ Complex.exp (ρ * Complex.log w) * ∑' n : ℕ, a n * w ^ n)
        =ᶠ[nhds z]
        fun w ↦ Complex.exp (ρ * Complex.log w) *
          ∑' n : ℕ, ((ρ + (n : ℂ)) ^ k * a n) * w ^ n :=
      Filter.eventually_of_mem (hopen.mem_nhds ⟨hzR, hzs⟩) fun w hw ↦ ih hw.1 hw.2
    dsimp only [thetaOp]
    rw [hev.deriv_eq]
    have hrad : HasRadius (fun n ↦ (ρ + (n : ℂ)) ^ k * a n) R := by
      simpa [Polynomial.eval_X] using h.mul_poly_add (Polynomial.X ^ k) ρ
    have hstep := hrad.thetaOp_exp_log_mul ρ hzR hzs
    dsimp only [thetaOp] at hstep
    rw [hstep]
    congr 1
    exact tsum_congr fun n ↦ by rw [pow_succ']; ring

lemma HasRadius.polyThetaOp_exp_log_mul {a : ℕ → ℂ} {R : ℝ} (h : HasRadius a R) (ρ : ℂ)
    (P : ℂ[X]) {z : ℂ} (hzR : z ∈ ball 0 R) (hzs : z ∈ Complex.slitPlane) :
    polyThetaOp P (fun w ↦ Complex.exp (ρ * Complex.log w) * ∑' n : ℕ, a n * w ^ n) z =
      Complex.exp (ρ * Complex.log z) * ∑' n : ℕ, (P.eval (ρ + (n : ℂ)) * a n) * z ^ n := by
  dsimp only [polyThetaOp]
  have h1 : ∑ k ∈ Finset.range (P.natDegree + 1),
      P.coeff k * thetaOp^[k] (fun w ↦ Complex.exp (ρ * Complex.log w) * ∑' n : ℕ, a n * w ^ n) z =
      Complex.exp (ρ * Complex.log z) *
        ∑ k ∈ Finset.range (P.natDegree + 1),
          ∑' n : ℕ, (P.coeff k * (ρ + (n : ℂ)) ^ k * a n) * z ^ n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [h.thetaOp_iter_exp_log_mul ρ k hzR hzs, mul_left_comm, ← tsum_mul_left]
    congr 1; exact tsum_congr fun n ↦ by ring
  rw [h1]
  congr 1
  have hsum : ∀ k ∈ Finset.range (P.natDegree + 1),
      Summable (fun n : ℕ ↦ (P.coeff k * (ρ + (n : ℂ)) ^ k * a n) * z ^ n) := fun k _ ↦ by
    have hrad : HasRadius (fun n ↦ (P.coeff k * (ρ + (n : ℂ)) ^ k) * a n) R := by
      have h0 := h.mul_poly_add (Polynomial.monomial k (P.coeff k)) ρ
      simpa [Polynomial.eval_monomial] using h0
    simpa [mul_assoc] using hrad.summable_apply (mem_ball_zero_iff.mp hzR)
  rw [← Summable.tsum_finsetSum hsum]
  refine tsum_congr fun n ↦ ?_
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul, Finset.sum_mul]

lemma HasRadius.thetaOp_exp_log_inv_mul {a : ℕ → ℂ} {R : ℝ} (h : HasRadius a R) (ρ : ℂ)
    {z : ℂ} (hzR : ‖z⁻¹‖ < R) (hzs : z ∈ Complex.slitPlane) :
    thetaOp (fun w ↦ Complex.exp (ρ * Complex.log w) * ∑' n : ℕ, a n * (w⁻¹) ^ n) z =
      Complex.exp (ρ * Complex.log z) * ∑' n : ℕ, ((ρ - (n : ℂ)) * a n) * (z⁻¹) ^ n := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hzs
  have hlog : HasDerivAt (fun w ↦ Complex.exp (ρ * Complex.log w))
      (Complex.exp (ρ * Complex.log z) * (ρ * z⁻¹)) z :=
    ((Complex.hasDerivAt_log hzs).const_mul ρ).cexp
  have hinv_mem : z⁻¹ ∈ ball (0 : ℂ) R := by simpa [mem_ball_zero_iff] using hzR
  have hg_at : HasDerivAt (fun w ↦ ∑' n : ℕ, a n * w ^ n)
      (deriv (fun w ↦ ∑' n : ℕ, a n * w ^ n) z⁻¹) z⁻¹ :=
    (h.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hinv_mem)).hasDerivAt
  have hg : HasDerivAt (fun w ↦ ∑' n : ℕ, a n * (w⁻¹) ^ n)
      (deriv (fun w ↦ ∑' n : ℕ, a n * w ^ n) z⁻¹ * (-(z ^ 2)⁻¹)) z :=
    hg_at.comp z (hasDerivAt_inv hz0)
  have hprod := hlog.fun_mul hg
  dsimp only [thetaOp]
  rw [hprod.deriv, mul_add]
  have hterm1 : z * (Complex.exp (ρ * Complex.log z) * (ρ * z⁻¹) * ∑' n : ℕ, a n * (z⁻¹) ^ n) =
      Complex.exp (ρ * Complex.log z) * ∑' n : ℕ, (ρ * a n) * (z⁻¹) ^ n := by
    have hmul : z * (Complex.exp (ρ * Complex.log z) * (ρ * z⁻¹)) =
        Complex.exp (ρ * Complex.log z) * ρ := by
      have : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0
      linear_combination (Complex.exp (ρ * Complex.log z) * ρ) * this
    rw [← mul_assoc, hmul, mul_assoc, ← tsum_mul_left]
    congr 1; exact tsum_congr fun n ↦ by ring
  have hterm2 : z * (Complex.exp (ρ * Complex.log z) *
        (deriv (fun w ↦ ∑' n : ℕ, a n * w ^ n) z⁻¹ * (-(z ^ 2)⁻¹))) =
      Complex.exp (ρ * Complex.log z) * ∑' n : ℕ, (-(n : ℂ) * a n) * (z⁻¹) ^ n := by
    have hstep : z * (Complex.exp (ρ * Complex.log z) *
          (deriv (fun w ↦ ∑' n : ℕ, a n * w ^ n) z⁻¹ * (-(z ^ 2)⁻¹))) =
        Complex.exp (ρ * Complex.log z) *
          (-(z⁻¹ * deriv (fun w ↦ ∑' n : ℕ, a n * w ^ n) z⁻¹)) := by
      have hzz : z * (z ^ 2)⁻¹ = z⁻¹ := by field_simp [hz0]
      linear_combination
        -(Complex.exp (ρ * Complex.log z) * deriv (fun w ↦ ∑' n : ℕ, a n * w ^ n) z⁻¹) * hzz
    rw [hstep, h.mul_deriv_eq hinv_mem, ← tsum_neg]
    congr 1; exact tsum_congr fun n ↦ by ring
  rw [hterm1, hterm2, ← mul_add]
  congr 1
  have hs1 := (h.mul_const ρ).summable_apply hzR
  have hs2 : Summable (fun n : ℕ ↦ (-(n : ℂ) * a n) * (z⁻¹) ^ n) := by
    simpa [neg_mul] using (h.mul_nat.mul_const (-1)).summable_apply hzR
  rw [← hs1.tsum_add hs2]
  exact tsum_congr fun n ↦ by ring

lemma HasRadius.thetaOp_iter_exp_log_inv_mul {a : ℕ → ℂ} {R : ℝ} (h : HasRadius a R) (ρ : ℂ) :
    ∀ k : ℕ, ∀ {z : ℂ}, ‖z⁻¹‖ < R → z ∈ Complex.slitPlane →
      thetaOp^[k] (fun w ↦ Complex.exp (ρ * Complex.log w) * ∑' n : ℕ, a n * (w⁻¹) ^ n) z =
        Complex.exp (ρ * Complex.log z) * ∑' n : ℕ, ((ρ - (n : ℂ)) ^ k * a n) * (z⁻¹) ^ n := by
  intro k
  induction k with
  | zero => intro z _ _; simp
  | succ k ih =>
    intro z hzR hzs
    rw [Function.iterate_succ_apply']
    have hopen : IsOpen ({w : ℂ | ‖w⁻¹‖ < R} ∩ Complex.slitPlane) := by
      have hcont : ContinuousOn (fun w : ℂ ↦ ‖w⁻¹‖) {w : ℂ | w ≠ 0} :=
        continuousOn_inv₀.norm
      have h1 : IsOpen ({w : ℂ | w ≠ 0} ∩ {w : ℂ | ‖w⁻¹‖ < R}) :=
        hcont.isOpen_inter_preimage isOpen_ne (isOpen_Iio (a := R))
      have heq : {w : ℂ | ‖w⁻¹‖ < R} ∩ Complex.slitPlane =
          ({w : ℂ | w ≠ 0} ∩ {w : ℂ | ‖w⁻¹‖ < R}) ∩ Complex.slitPlane := by
        ext w
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨Complex.slitPlane_ne_zero h2, h1⟩, h2⟩,
          fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
      rw [heq]
      exact h1.inter Complex.isOpen_slitPlane
    have hev : thetaOp^[k] (fun w ↦ Complex.exp (ρ * Complex.log w) * ∑' n : ℕ, a n * (w⁻¹) ^ n)
        =ᶠ[nhds z]
        fun w ↦ Complex.exp (ρ * Complex.log w) *
          ∑' n : ℕ, ((ρ - (n : ℂ)) ^ k * a n) * (w⁻¹) ^ n :=
      Filter.eventually_of_mem (hopen.mem_nhds ⟨hzR, hzs⟩) fun w hw ↦ ih hw.1 hw.2
    dsimp only [thetaOp]
    rw [hev.deriv_eq]
    have hrad : HasRadius (fun n ↦ (ρ - (n : ℂ)) ^ k * a n) R := by
      simpa [Polynomial.eval_X] using h.mul_poly_sub (Polynomial.X ^ k) ρ
    have hstep := hrad.thetaOp_exp_log_inv_mul ρ hzR hzs
    dsimp only [thetaOp] at hstep
    rw [hstep]
    congr 1
    exact tsum_congr fun n ↦ by rw [pow_succ']; ring

lemma HasRadius.polyThetaOp_exp_log_inv_mul {a : ℕ → ℂ} {R : ℝ} (h : HasRadius a R) (ρ : ℂ)
    (P : ℂ[X]) {z : ℂ} (hzR : ‖z⁻¹‖ < R) (hzs : z ∈ Complex.slitPlane) :
    polyThetaOp P (fun w ↦ Complex.exp (ρ * Complex.log w) * ∑' n : ℕ, a n * (w⁻¹) ^ n) z =
      Complex.exp (ρ * Complex.log z) * ∑' n : ℕ, (P.eval (ρ - (n : ℂ)) * a n) * (z⁻¹) ^ n := by
  dsimp only [polyThetaOp]
  have h1 : ∑ k ∈ Finset.range (P.natDegree + 1),
      P.coeff k * thetaOp^[k] (fun w ↦ Complex.exp (ρ * Complex.log w) *
        ∑' n : ℕ, a n * (w⁻¹) ^ n) z =
      Complex.exp (ρ * Complex.log z) *
        ∑ k ∈ Finset.range (P.natDegree + 1),
          ∑' n : ℕ, (P.coeff k * (ρ - (n : ℂ)) ^ k * a n) * (z⁻¹) ^ n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [h.thetaOp_iter_exp_log_inv_mul ρ k hzR hzs, mul_left_comm, ← tsum_mul_left]
    congr 1; exact tsum_congr fun n ↦ by ring
  rw [h1]
  congr 1
  have hsum : ∀ k ∈ Finset.range (P.natDegree + 1),
      Summable (fun n : ℕ ↦ (P.coeff k * (ρ - (n : ℂ)) ^ k * a n) * (z⁻¹) ^ n) := fun k _ ↦ by
    have hrad : HasRadius (fun n ↦ (P.coeff k * (ρ - (n : ℂ)) ^ k) * a n) R := by
      have h0 := h.mul_poly_sub (Polynomial.monomial k (P.coeff k)) ρ
      simpa [Polynomial.eval_monomial] using h0
    simpa [mul_assoc] using hrad.summable_apply hzR
  rw [← Summable.tsum_finsetSum hsum]
  refine tsum_congr fun n ↦ ?_
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul, Finset.sum_mul]

lemma HasRadius.pow_mul_iteratedDeriv_exp_log_mul {a : ℕ → ℂ} {R : ℝ} (h : HasRadius a R)
    (ρ : ℂ) :
    ∀ k : ℕ, ∀ {w : ℂ}, w ∈ ball 0 R → w ∈ Complex.slitPlane →
      w ^ k * iteratedDeriv k
          (fun u ↦ Complex.exp (ρ * Complex.log u) * ∑' n : ℕ, a n * u ^ n) w =
        Complex.exp (ρ * Complex.log w) *
          ∑' n : ℕ, ((descPochhammer ℂ k).eval (ρ + (n : ℂ)) * a n) * w ^ n := by
  let f : ℂ → ℂ := fun u ↦ Complex.exp (ρ * Complex.log u) * ∑' n : ℕ, a n * u ^ n
  have hopen : IsOpen (ball (0 : ℂ) R ∩ Complex.slitPlane) :=
    isOpen_ball.inter Complex.isOpen_slitPlane
  have hf_diff : DifferentiableOn ℂ f (ball 0 R ∩ Complex.slitPlane) := by
    refine DifferentiableOn.mul ?_ (h.differentiableOn.mono Set.inter_subset_left)
    intro w hw
    exact (((Complex.hasDerivAt_log hw.2).const_mul ρ).cexp).differentiableAt.differentiableWithinAt
  have han : AnalyticOnNhd ℂ f (ball 0 R ∩ Complex.slitPlane) :=
    (Complex.analyticOnNhd_iff_differentiableOn hopen).mpr hf_diff
  have hiter_an : ∀ k : ℕ, AnalyticOnNhd ℂ (iteratedDeriv k f) (ball 0 R ∩ Complex.slitPlane) := by
    intro k
    induction k with
    | zero => simpa [iteratedDeriv_zero] using han
    | succ k ih => simpa [iteratedDeriv_succ] using ih.deriv
  intro k
  induction k with
  | zero => intro w _ _; simp
  | succ k ih =>
    intro w hwR hws
    have hhd : HasDerivAt (fun u ↦ u ^ k * iteratedDeriv k f u)
        (((k : ℂ) * w ^ (k - 1)) * iteratedDeriv k f w +
          w ^ k * iteratedDeriv (k + 1) f w) w := by
      have h1 : HasDerivAt (fun u ↦ u ^ k) ((k : ℂ) * w ^ (k - 1)) w := hasDerivAt_pow k w
      have h2 : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f w) w := by
        rw [iteratedDeriv_succ]
        exact ((hiter_an k).differentiableOn.differentiableAt
          (hopen.mem_nhds ⟨hwR, hws⟩)).hasDerivAt
      exact h1.fun_mul h2
    have hstep_lhs : w ^ (k + 1) * iteratedDeriv (k + 1) f w =
        thetaOp (fun u ↦ u ^ k * iteratedDeriv k f u) w -
          (k : ℂ) * (w ^ k * iteratedDeriv k f w) := by
      dsimp only [thetaOp]
      rw [hhd.deriv]
      cases k with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel]; rw [pow_succ]; ring
    have hev : (fun u ↦ u ^ k * iteratedDeriv k f u) =ᶠ[nhds w]
        fun u ↦ Complex.exp (ρ * Complex.log u) *
          ∑' n : ℕ, ((descPochhammer ℂ k).eval (ρ + (n : ℂ)) * a n) * u ^ n :=
      Filter.eventually_of_mem (hopen.mem_nhds ⟨hwR, hws⟩) fun u hu ↦ ih hu.1 hu.2
    have hrad : HasRadius (fun n ↦ (descPochhammer ℂ k).eval (ρ + (n : ℂ)) * a n) R :=
      h.mul_poly_add (descPochhammer ℂ k) ρ
    rw [hstep_lhs]
    dsimp only [thetaOp]
    rw [hev.deriv_eq]
    have hth := hrad.thetaOp_exp_log_mul ρ hwR hws
    dsimp only [thetaOp] at hth
    rw [hth, ih hwR hws, mul_left_comm, ← mul_sub, ← tsum_mul_left]
    congr 1
    have hs1 := (hrad.mul_add_nat ρ).summable_apply (mem_ball_zero_iff.mp hwR)
    have hs2 := (hrad.mul_const (k : ℂ)).summable_apply (mem_ball_zero_iff.mp hwR)
    have hs2' : Summable (fun n : ℕ ↦ (k : ℂ) * (((descPochhammer ℂ k).eval (ρ + (n : ℂ)) * a n) *
        w ^ n)) := by
      simpa [mul_assoc] using hs2
    rw [← hs1.tsum_sub hs2']
    refine tsum_congr fun n ↦ ?_
    rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_natCast]
    ring

end EulerOperator

section LimitHelpers

lemma tendsto_rpow_zero_right {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x : ℝ ↦ x ^ p) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hcont : Continuous (fun x : ℝ ↦ x ^ p) := Real.continuous_rpow_const hp.le
  have hval : (0 : ℝ) ^ p = 0 := Real.zero_rpow (ne_of_gt hp)
  simpa [hval] using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))

end LimitHelpers

end PaperLib.Hypergeometric
