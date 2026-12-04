/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Nat

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaMellinKernel
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Halász–Montgomery Large-Values Inequality for Dirichlet Polynomials

This module proves the Halász–Montgomery large-values inequality for dyadic Dirichlet polynomials
at $1$-well-spaced points in $[-T, T]$, using the rational-weight Mellin kernel
`ExplicitPrimeAbundancy.ratKernel 4` and the imaginary-axis convexity bound
`RiemannZeta.exists_norm_riemannZeta_im_le`.

## Main results

- `PaperLib.Pretentious.exists_halasz_montgomery_large_values`: dyadic Halász–Montgomery
  large-values bound on `Finset.Ioc M (2 * M)`.
- `PaperLib.Pretentious.exists_halasz_montgomery_Ioc_four`: variant on `Finset.Ioc M (4 * M)`.
- `PaperLib.Pretentious.exists_halasz_montgomery_dyadic_unit`: $n^{-1 - it}$-normalized variant
  on `Finset.Ioc M (4 * M)`.
-/

open Complex Real MeasureTheory Set Filter Topology
open scoped BigOperators ComplexConjugate

namespace PaperLib.Pretentious

public section

noncomputable section

/-! ### 1. Smooth rational weight and its elementary bounds -/

private lemma sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  linarith [Real.exp_lt_exp.mpr (by linarith : -x < x)]

/-- Smooth positive dyadic weight `w_M(n) = f_4(log(2M/n)) - f_4(log(M/n))`. -/
private def smoothWeight (M : ℝ) (n : ℕ) : ℝ :=
  ExplicitPrimeAbundancy.ratWeight0 4 (Real.log (2 * M / (n : ℝ))) -
    ExplicitPrimeAbundancy.ratWeight0 4 (Real.log (M / (n : ℝ)))

private lemma ratWeight0_four_log_div {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) :
    ExplicitPrimeAbundancy.ratWeight0 4 (Real.log (c / (n : ℝ))) =
      1 / (1 + ((n : ℝ) / c) ^ 4) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [ExplicitPrimeAbundancy.ratWeight0_eq]
  congr 2
  have hexp : Real.exp (-(4 : ℝ) * Real.log (c / (n : ℝ))) =
      (Real.exp (-Real.log (c / (n : ℝ)))) ^ (4 : ℕ) := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [hexp, Real.exp_neg, Real.exp_log (div_pos hc hn_pos), inv_div]

private lemma smoothWeight_eq {M : ℝ} (hM : 0 < M) {n : ℕ} (hn : 1 ≤ n) :
    smoothWeight M n =
      1 / (1 + ((n : ℝ) / (2 * M)) ^ 4) - 1 / (1 + ((n : ℝ) / M) ^ 4) := by
  rw [smoothWeight, ratWeight0_four_log_div (by positivity) hn, ratWeight0_four_log_div hM hn]

private lemma smoothWeight_pos {M : ℝ} (hM : 0 < M) {n : ℕ} (hn : 1 ≤ n) :
    0 < smoothWeight M n := by
  rw [smoothWeight_eq hM hn]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlt : ((n : ℝ) / (2 * M)) ^ 4 < ((n : ℝ) / M) ^ 4 :=
    pow_lt_pow_left₀ (div_lt_div_of_pos_left hn_pos hM (by linarith)) (by positivity) (by norm_num)
  have h1 : 1 / (1 + ((n : ℝ) / M) ^ 4) < 1 / (1 + ((n : ℝ) / (2 * M)) ^ 4) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  linarith

private lemma smoothWeight_le_one {M : ℝ} (hM : 0 < M) {n : ℕ} (hn : 1 ≤ n) :
    smoothWeight M n ≤ 1 := by
  rw [smoothWeight_eq hM hn]
  have h1 : 1 / (1 + ((n : ℝ) / (2 * M)) ^ 4) ≤ 1 :=
    div_le_one_of_le₀
      (by linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) / (2 * M)) 4])
      (by positivity)
  have h2 : 0 ≤ 1 / (1 + ((n : ℝ) / M) ^ 4) := by positivity
  linarith

private lemma smoothWeight_le_pow_four {M : ℝ} (hM : 0 < M) {n : ℕ} (hn : 1 ≤ n) :
    smoothWeight M n ≤ (2 * M / (n : ℝ)) ^ 4 := by
  rw [smoothWeight_eq hM hn]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h2 : 0 ≤ 1 / (1 + ((n : ℝ) / M) ^ 4) := by positivity
  have h1 : 1 / (1 + ((n : ℝ) / (2 * M)) ^ 4) ≤ (2 * M / (n : ℝ)) ^ 4 := by
    calc 1 / (1 + ((n : ℝ) / (2 * M)) ^ 4)
        ≤ 1 / ((n : ℝ) / (2 * M)) ^ 4 := one_div_le_one_div_of_le (by positivity) (by linarith)
      _ = (2 * M / (n : ℝ)) ^ 4 := by rw [one_div, ← inv_pow, inv_div]
  linarith

private lemma one_div_forty_le_smoothWeight {M : ℝ} (hM : 0 < M) {n : ℕ}
    (hlo : M < (n : ℝ)) (hhi : (n : ℝ) ≤ 2 * M) :
    (1 / 40 : ℝ) ≤ smoothWeight M n := by
  have hn1 : 1 ≤ n := by
    by_contra h; push Not at h
    have hn0 : n = 0 := by omega
    subst hn0; simp at hlo; linarith
  rw [smoothWeight_eq hM hn1]
  set u : ℝ := ((n : ℝ) / M) ^ 4
  have hdiv_ge : 1 ≤ (n : ℝ) / M := (one_le_div hM).mpr hlo.le
  have hdiv_le : (n : ℝ) / M ≤ 2 := (div_le_iff₀ hM).mpr (by linarith)
  have hu_ge : 1 ≤ u := by simpa [u] using pow_le_pow_left₀ zero_le_one hdiv_ge 4
  have hu_le : u ≤ 16 := by
    have := pow_le_pow_left₀ (by positivity : 0 ≤ (n : ℝ) / M) hdiv_le 4
    norm_num at this; exact this
  have hhalf : ((n : ℝ) / (2 * M)) ^ 4 = u / 16 := by
    dsimp only [u]; rw [show (n : ℝ) / (2 * M) = ((n : ℝ) / M) / 2 by ring, div_pow]; norm_num
  rw [hhalf]
  have hd1 : 0 < 1 + u / 16 := by linarith
  have hd2 : 0 < 1 + u := by linarith
  have hdiff : 1 / (1 + u / 16) - 1 / (1 + u) =
      (15 * u / 16) / ((1 + u / 16) * (1 + u)) := by
    field_simp [hd1.ne', hd2.ne']; ring
  rw [hdiff, div_le_div_iff₀ (by norm_num) (mul_pos hd1 hd2)]
  nlinarith

private lemma hasSum_tele_inv (a : ℝ) (ha : 0 < a) :
    HasSum (fun k : ℕ ↦ 1 / ((a + (k : ℝ)) * (a + (k : ℝ) + 1))) (1 / a) := by
  have hterm : ∀ k : ℕ, 1 / ((a + (k : ℝ)) * (a + (k : ℝ) + 1)) =
      1 / (a + (k : ℝ)) - 1 / (a + (k : ℝ) + 1) := fun k ↦ by
    have h1 : a + (k : ℝ) ≠ 0 := by positivity
    have h2 : a + (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [h1, h2]; ring
  simp_rw [hterm]
  refine (hasSum_iff_tendsto_nat_of_nonneg
    (fun k ↦ by rw [← hterm k]; positivity) (1 / a)).mpr ?_
  have hpar : ∀ N : ℕ, ∑ k ∈ Finset.range N, (1 / (a + (k : ℝ)) - 1 / (a + (k : ℝ) + 1)) =
      1 / a - 1 / (a + (N : ℝ)) := by
    intro N
    induction N with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring
  simp_rw [hpar]
  have hlim : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (a + (N : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_left atTop a tendsto_natCast_atTop_atTop)
  simpa using tendsto_const_nhds.sub hlim

private lemma summable_smoothWeight {M : ℝ} (hM : 0 < M) :
    Summable (fun n : ℕ ↦ smoothWeight M (n + 1)) := by
  have hsum2 : Summable (fun n : ℕ ↦
      (2 * (2 * M) ^ 4) * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)))) :=
    ((hasSum_tele_inv 1 zero_lt_one).summable.congr fun k ↦ by
      congr 1; ring).mul_left (2 * (2 * M) ^ 4)
  refine Summable.of_nonneg_of_le (fun n ↦ (smoothWeight_pos hM (Nat.succ_pos n)).le)
    (fun n ↦ ?_) hsum2
  refine (smoothWeight_le_pow_four hM (Nat.succ_pos n)).trans ?_
  rw [Nat.cast_succ, div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hden : ((n : ℝ) + 1) * ((n : ℝ) + 2) ≤ 2 * ((n : ℝ) + 1) ^ 4 := by
    have h1 : (n : ℝ) + 2 ≤ 2 * ((n : ℝ) + 1) := by linarith
    have h2 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith
  nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 2 * M) 4]

private lemma tsum_smoothWeight_le {M : ℕ} (hM : 1 ≤ M) :
    ∑' n : ℕ, smoothWeight (M : ℝ) (n + 1) ≤ 4 * (M : ℝ) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hsum := summable_smoothWeight hM_pos
  rw [← hsum.sum_add_tsum_nat_add (2 * M)]
  have hhead : ∑ n ∈ Finset.range (2 * M), smoothWeight (M : ℝ) (n + 1) ≤ 2 * (M : ℝ) := by
    calc ∑ n ∈ Finset.range (2 * M), smoothWeight (M : ℝ) (n + 1)
        ≤ ∑ _n ∈ Finset.range (2 * M), (1 : ℝ) :=
          Finset.sum_le_sum fun n _ ↦ smoothWeight_le_one hM_pos (Nat.succ_pos n)
      _ = 2 * (M : ℝ) := by simp [Nat.cast_mul]
  have htele := (hasSum_tele_inv (2 * (M : ℝ)) (by positivity)).mul_left ((2 * (M : ℝ)) ^ 2)
  have hshift : Summable (fun k : ℕ ↦ smoothWeight (M : ℝ) (k + 2 * M + 1)) :=
    (summable_nat_add_iff (2 * M)).mpr hsum
  have htail : ∑' k : ℕ, smoothWeight (M : ℝ) (k + 2 * M + 1) ≤ 2 * (M : ℝ) := by
    have hval : (2 * (M : ℝ)) ^ 2 * (1 / (2 * (M : ℝ))) = 2 * (M : ℝ) := by
      field_simp [hM_pos.ne']
    rw [← hval, ← htele.tsum_eq]
    refine Summable.tsum_le_tsum (fun k ↦ ?_) hshift htele.summable
    refine (smoothWeight_le_pow_four hM_pos (by omega)).trans ?_
    rw [div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hcast : ((k + 2 * M + 1 : ℕ) : ℝ) = 2 * (M : ℝ) + (k : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h1 : (2 * (M : ℝ) + (k : ℝ)) * (2 * (M : ℝ) + (k : ℝ) + 1) ≤
        (2 * (M : ℝ) + (k : ℝ) + 1) ^ 2 := by nlinarith
    have h2 : (2 * (M : ℝ)) ^ 2 ≤ (2 * (M : ℝ) + (k : ℝ) + 1) ^ 2 := by nlinarith
    have h3 := mul_le_mul h2 h1 (by positivity) (by positivity)
    nlinarith [sq_nonneg (2 * (M : ℝ))]
  linarith

/-! ### 2. Smooth Dirichlet sum `H_M(τ)` -/

/-- Smooth Dirichlet sum `H_M(τ) = ∑_{n ≥ 1} w_M(n) n^{-i τ}`. -/
private def smoothDirichletSum (M : ℝ) (τ : ℝ) : ℂ :=
  ∑' n : ℕ, (smoothWeight M (n + 1) : ℂ) * (((n + 1 : ℕ) : ℂ) ^ (-(τ : ℂ) * I))

private lemma norm_nat_add_one_cpow_neg_mul_I (n : ℕ) (τ : ℝ) :
    ‖(((n + 1 : ℕ) : ℂ) ^ (-(τ : ℂ) * I))‖ = 1 := by
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  rw [show (((n + 1 : ℕ) : ℂ)) = ((((n + 1 : ℕ) : ℝ) : ℂ)) by simp,
    Complex.norm_cpow_eq_rpow_re_of_pos hn]
  simp

private lemma summable_smoothDirichletSum_term {M : ℝ} (hM : 0 < M) (τ : ℝ) :
    Summable (fun n : ℕ ↦
      (smoothWeight M (n + 1) : ℂ) * (((n + 1 : ℕ) : ℂ) ^ (-(τ : ℂ) * I))) := by
  refine Summable.of_norm ((summable_smoothWeight hM).congr fun n ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (smoothWeight_pos hM (Nat.succ_pos n)).le,
    norm_nat_add_one_cpow_neg_mul_I, mul_one]

private lemma conj_nat_add_one_cpow_neg_mul_I (n : ℕ) (τ : ℝ) :
    conj ((((n + 1 : ℕ) : ℂ)) ^ (-(τ : ℂ) * I)) =
      (((n + 1 : ℕ) : ℂ)) ^ (-((-τ : ℝ) : ℂ) * I) := by
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hne : (((n + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [Complex.cpow_def_of_ne_zero hne, Complex.cpow_def_of_ne_zero hne,
    ← Complex.exp_conj, map_mul]
  congr 1
  have hlog : Complex.log (((n + 1 : ℕ) : ℂ)) = ((Real.log ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
    rw [show (((n + 1 : ℕ) : ℂ)) = ((((n + 1 : ℕ) : ℝ) : ℂ)) by simp,
      Complex.ofReal_log hn_pos.le]
  rw [hlog, Complex.conj_ofReal]; simp [Complex.conj_I]

private lemma norm_smoothDirichletSum_neg (M : ℝ) (τ : ℝ) :
    ‖smoothDirichletSum M (-τ)‖ = ‖smoothDirichletSum M τ‖ := by
  have hconj : conj (smoothDirichletSum M τ) = smoothDirichletSum M (-τ) := by
    rw [smoothDirichletSum, smoothDirichletSum, Complex.conj_tsum]
    congr 1; ext n
    rw [map_mul, Complex.conj_ofReal, conj_nat_add_one_cpow_neg_mul_I]
  rw [← hconj, Complex.norm_conj]

private lemma norm_smoothDirichletSum_zero_le {M : ℕ} (hM : 1 ≤ M) :
    ‖smoothDirichletSum (M : ℝ) 0‖ ≤ 4 * (M : ℝ) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [smoothDirichletSum]
  refine (norm_tsum_le_tsum_norm (summable_smoothDirichletSum_term hM_pos 0).norm).trans ?_
  have heq : (fun n : ℕ ↦ ‖(smoothWeight (M : ℝ) (n + 1) : ℂ) *
      (((n + 1 : ℕ) : ℂ) ^ (-((0 : ℝ) : ℂ) * I))‖) =
      fun n : ℕ ↦ smoothWeight (M : ℝ) (n + 1) := by
    ext n
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (smoothWeight_pos hM_pos (Nat.succ_pos n)).le,
      norm_nat_add_one_cpow_neg_mul_I, mul_one]
  rw [heq]
  exact tsum_smoothWeight_le hM

/-! ### 3. Removable-singularity kernel `h(w)` -/

/-- The kernel `h(w) = (2^w - 1) * ratKernel 4 w` with removable singularity filled at `w = 0`. -/
private def diffKernel (w : ℂ) : ℂ :=
  if w = 0 then (Real.log 2 : ℂ)
  else (Complex.exp ((Real.log 2 : ℂ) * w) - 1) * ExplicitPrimeAbundancy.ratKernel 4 w

private lemma sin_pi_div_four_ne_zero {w : ℂ} (hlo : -2 ≤ w.re) (hhi : w.re ≤ 2) (hw : w ≠ 0) :
    Complex.sin (((π / 4 : ℝ) : ℂ) * w) ≠ 0 := by
  intro h0
  have hsplit : ((π / 4 : ℝ) : ℂ) * w =
      (((π / 4) * w.re : ℝ) : ℂ) + (((π / 4) * w.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [hsplit] at h0
  rcases lt_trichotomy w.re 0 with hneg | hzero | hpos
  · have h1 := ExplicitPrimeAbundancy.abs_sin_le_norm_sin_add_mul_I
      ((π / 4) * w.re) ((π / 4) * w.im)
    rw [h0, norm_zero] at h1
    have hpos_sin : 0 < Real.sin (-(π / 4) * w.re) :=
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    have habs : |Real.sin ((π / 4) * w.re)| = Real.sin (-(π / 4) * w.re) := by
      rw [show (π / 4) * w.re = -(-(π / 4) * w.re) by ring, Real.sin_neg, abs_neg,
        abs_of_pos hpos_sin]
    linarith
  · have him : w.im ≠ 0 := fun h ↦ hw (Complex.ext hzero h)
    have h1 := ExplicitPrimeAbundancy.abs_sinh_le_norm_sin_add_mul_I
      ((π / 4) * w.re) ((π / 4) * w.im)
    rw [h0, norm_zero, ExplicitPrimeAbundancy.abs_sinh_eq_sinh_abs] at h1
    linarith [sinh_pos_of_pos (abs_pos.mpr (mul_ne_zero (by positivity : π / 4 ≠ 0) him))]
  · have h1 := ExplicitPrimeAbundancy.abs_sin_le_norm_sin_add_mul_I
      ((π / 4) * w.re) ((π / 4) * w.im)
    rw [h0, norm_zero] at h1
    have hpos_sin : 0 < Real.sin ((π / 4) * w.re) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    rw [abs_of_pos hpos_sin] at h1
    linarith

private lemma differentiableAt_diffKernel_of_ne_zero {w : ℂ}
    (hlo : -2 ≤ w.re) (hhi : w.re ≤ 2) (hw : w ≠ 0) :
    DifferentiableAt ℂ diffKernel w := by
  have hraw : DifferentiableAt ℂ
      (fun z ↦ (Complex.exp ((Real.log 2 : ℂ) * z) - 1) *
        ExplicitPrimeAbundancy.ratKernel 4 z) w := by
    refine ((differentiableAt_const _ |>.mul differentiableAt_id).cexp.sub_const 1).mul ?_
    have hfun : ExplicitPrimeAbundancy.ratKernel 4 =
        fun z ↦ ((π / 4 : ℝ) : ℂ) / Complex.sin (((π / 4 : ℝ) : ℂ) * z) := by
      ext z; exact ExplicitPrimeAbundancy.ratKernel_eq 4 z
    rw [hfun]
    exact (differentiableAt_const _).div
      ((Complex.differentiable_sin _).comp w (differentiableAt_const _ |>.mul differentiableAt_id))
      (sin_pi_div_four_ne_zero hlo hhi hw)
  refine hraw.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hw] with z hz
  simp [diffKernel, hz]

private lemma continuousAt_diffKernel_zero : ContinuousAt diffKernel 0 := by
  rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
  have hval : diffKernel 0 = (Real.log 2 : ℂ) := by simp [diffKernel]
  rw [hval]
  have hnum : Tendsto (fun z : ℂ ↦ (Complex.exp ((Real.log 2 : ℂ) * z) - 1) / z)
      (𝓝[≠] (0 : ℂ)) (𝓝 (Real.log 2 : ℂ)) := by
    have hd : HasDerivAt (fun z : ℂ ↦ Complex.exp ((Real.log 2 : ℂ) * z)) (Real.log 2 : ℂ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (Real.log 2 : ℂ)).cexp
    refine (hasDerivAt_iff_tendsto_slope.mp hd).congr'
      (eventually_nhdsWithin_of_forall fun z _ ↦ by simp [slope_def_field])
  have hden : Tendsto (fun z : ℂ ↦ Complex.sin (((π / 4 : ℝ) : ℂ) * z) / (((π / 4 : ℝ) : ℂ) * z))
      (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    have hc_ne : ((π / 4 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hd : HasDerivAt (fun z : ℂ ↦ Complex.sin (((π / 4 : ℝ) : ℂ) * z))
        ((π / 4 : ℝ) : ℂ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul ((π / 4 : ℝ) : ℂ)).csin
    have hs := (hasDerivAt_iff_tendsto_slope.mp hd).div_const ((π / 4 : ℝ) : ℂ)
    rw [div_self hc_ne] at hs
    refine hs.congr' (eventually_nhdsWithin_of_forall fun z _ ↦ by simp [slope_def_field]; ring)
  have hquot := hnum.div hden one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ ?_)
  have hz' : z ≠ 0 := Set.mem_compl_singleton_iff.mp hz
  dsimp only [Pi.div_apply]
  simp only [diffKernel, hz', ↓reduceIte, ExplicitPrimeAbundancy.ratKernel_eq]
  field_simp [hz']

private lemma differentiableAt_diffKernel {w : ℂ} (hlo : -2 ≤ w.re) (hhi : w.re ≤ 2) :
    DifferentiableAt ℂ diffKernel w := by
  by_cases hw : w = 0
  · subst hw
    refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
      continuousAt_diffKernel_zero).differentiableAt
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_two),
      self_mem_nhdsWithin] with z hz hzne
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hre : |z.re| < 2 := (Complex.abs_re_le_norm z).trans_lt hz
    exact differentiableAt_diffKernel_of_ne_zero (by linarith [(abs_lt.mp hre).1])
      (by linarith [(abs_lt.mp hre).2]) hzne
  · exact differentiableAt_diffKernel_of_ne_zero hlo hhi hw

private lemma norm_exp_log2_sub_one_le {x v : ℝ} (hx2 : x ≤ 2) :
    ‖Complex.exp ((Real.log 2 : ℂ) * ((x : ℂ) + (v : ℂ) * I)) - 1‖ ≤ 5 := by
  have hre : ((Real.log 2 : ℂ) * ((x : ℂ) + (v : ℂ) * I)).re = Real.log 2 * x := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero]
  have htri := norm_sub_le (Complex.exp ((Real.log 2 : ℂ) * ((x : ℂ) + (v : ℂ) * I))) 1
  rw [Complex.norm_exp, hre, norm_one] at htri
  have hexp_le : Real.exp (Real.log 2 * x) ≤ 4 := by
    calc Real.exp (Real.log 2 * x)
        ≤ Real.exp (Real.log 2 * 2) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx2 (Real.log_nonneg one_le_two))
      _ = (Real.exp (Real.log 2)) ^ (2 : ℕ) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ = 4 := by rw [Real.exp_log zero_lt_two]; norm_num
  linarith

private lemma norm_diffKernel_le_of_one_le_abs_im {x v : ℝ}
    (hx2 : x ≤ 2) (hv : 1 ≤ |v|) :
    ‖diffKernel ((x : ℂ) + (v : ℂ) * I)‖ ≤ 20 * Real.exp (-(π / 4) * |v|) := by
  have hne : (x : ℂ) + (v : ℂ) * I ≠ 0 := fun h ↦ by
    have hv0 : v = 0 := by simpa using congrArg Complex.im h
    rw [hv0, abs_zero] at hv; linarith
  simp only [diffKernel, hne, ↓reduceIte, ExplicitPrimeAbundancy.ratKernel_eq, norm_mul, norm_div,
    Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ π / 4)]
  have hnum := norm_exp_log2_sub_one_le (x := x) (v := v) hx2
  set u : ℝ := (π / 4) * |v|
  have hu_ge : 3 / 4 < u := by dsimp only [u]; nlinarith [Real.pi_gt_three]
  have hu_pos : 0 < u := by linarith
  have hsplit : ((π / 4 : ℝ) : ℂ) * ((x : ℂ) + (v : ℂ) * I) =
      (((π / 4) * x : ℝ) : ℂ) + (((π / 4) * v : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  have hsin_ge : Real.sinh u ≤ ‖Complex.sin (((π / 4 : ℝ) : ℂ) * ((x : ℂ) + (v : ℂ) * I))‖ := by
    rw [hsplit]
    have h1 := ExplicitPrimeAbundancy.abs_sinh_le_norm_sin_add_mul_I ((π / 4) * x) ((π / 4) * v)
    rwa [ExplicitPrimeAbundancy.abs_sinh_eq_sinh_abs, abs_mul,
      abs_of_pos (by positivity : 0 < π / 4)] at h1
  have hinv_sin :
      ‖Complex.sin (((π / 4 : ℝ) : ℂ) * ((x : ℂ) + (v : ℂ) * I))‖⁻¹ ≤
        (10 / 3 : ℝ) * Real.exp (-(π / 4) * |v|) := by
    refine (inv_anti₀ (sinh_pos_of_pos hu_pos) hsin_ge).trans ?_
    refine (ExplicitPrimeAbundancy.inv_sinh_le_of_pos hu_pos).trans ?_
    have hu_inv : u⁻¹ ≤ 4 / 3 := by rw [inv_le_iff_one_le_mul₀' hu_pos]; linarith
    rw [show -u = -(π / 4) * |v| by dsimp only [u]; ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hpi4 : π / 4 ≤ 1 := by linarith [Real.pi_lt_four]
  rw [div_eq_mul_inv]
  calc ‖Complex.exp ((Real.log 2 : ℂ) * ((x : ℂ) + (v : ℂ) * I)) - 1‖ *
        ((π / 4) * ‖Complex.sin (((π / 4 : ℝ) : ℂ) * ((x : ℂ) + (v : ℂ) * I))‖⁻¹)
      ≤ 5 * (1 * ((10 / 3 : ℝ) * Real.exp (-(π / 4) * |v|))) := by gcongr
    _ ≤ 20 * Real.exp (-(π / 4) * |v|) := by nlinarith [Real.exp_pos (-(π / 4) * |v|)]

private lemma continuous_diffKernel_line {x : ℝ} (hlo : -2 ≤ x) (hhi : x ≤ 2) :
    Continuous (fun v : ℝ ↦ diffKernel ((x : ℂ) + (v : ℂ) * I)) := by
  rw [continuous_iff_continuousAt]
  intro v
  exact (differentiableAt_diffKernel (by simpa using hlo) (by simpa using hhi)).continuousAt.comp
    (f := fun u : ℝ ↦ (x : ℂ) + (u : ℂ) * I)
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt

private lemma exists_norm_diffKernel_im_le :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, ‖diffKernel ((v : ℂ) * I)‖ ≤ C * Real.exp (-(π / 4) * |v|) := by
  have hcont : Continuous (fun v : ℝ ↦ diffKernel ((v : ℂ) * I)) := by
    simpa using continuous_diffKernel_line (x := 0) (by norm_num) (by norm_num)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.continuousOn (s := Set.Icc (-1 : ℝ) 1))
  set C : ℝ := max 20 (max B 0 * Real.exp 1)
  refine ⟨C, by positivity, fun v ↦ ?_⟩
  rcases le_or_gt 1 |v| with hv | hv
  · have h1 := norm_diffKernel_le_of_one_le_abs_im (x := 0) (by norm_num) hv
    simp only [Complex.ofReal_zero, zero_add] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have hexp_ge : 1 ≤ Real.exp 1 * Real.exp (-(π / 4) * |v|) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have hpi4 : π / 4 ≤ 1 := by linarith [Real.pi_lt_four]
      nlinarith [abs_nonneg v]
    calc ‖diffKernel ((v : ℂ) * I)‖
        ≤ max B 0 := (hB v (abs_le.mp hv.le)).trans (le_max_left B 0)
      _ = max B 0 * 1 := (mul_one _).symm
      _ ≤ max B 0 * (Real.exp 1 * Real.exp (-(π / 4) * |v|)) :=
          mul_le_mul_of_nonneg_left hexp_ge (le_max_right B 0)
      _ = (max B 0 * Real.exp 1) * Real.exp (-(π / 4) * |v|) := by ring
      _ ≤ C * Real.exp (-(π / 4) * |v|) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

private lemma norm_diffKernel_two_le (v : ℝ) :
    ‖diffKernel ((2 : ℂ) + (v : ℂ) * I)‖ ≤
      (5 * (π / 4) * (Real.exp 1 + 3)) * Real.exp (-(π / 4) * |v|) := by
  have hne : (2 : ℂ) + (v : ℂ) * I ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this
  simp only [diffKernel, hne, ↓reduceIte, norm_mul]
  have hnum := norm_exp_log2_sub_one_le (x := 2) (v := v) le_rfl
  rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num] at hnum
  have hk := ExplicitPrimeAbundancy.norm_ratKernel_le_decay (A := 4) (σ := 2)
    (by norm_num) (by norm_num) (by norm_num) v
  have hsin : Real.sin (π * 2 / 4) = 1 := by
    rw [show π * 2 / 4 = π / 2 by ring, Real.sin_pi_div_two]
  rw [hsin, div_one, show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num] at hk
  calc ‖Complex.exp ((Real.log 2 : ℂ) * ((2 : ℂ) + (v : ℂ) * I)) - 1‖ *
        ‖ExplicitPrimeAbundancy.ratKernel 4 ((2 : ℂ) + (v : ℂ) * I)‖
      ≤ 5 * ((π / 4) * (Real.exp 1 + 3) * Real.exp (-(π / 4) * |v|)) :=
        mul_le_mul hnum hk (norm_nonneg _) (by norm_num)
    _ = (5 * (π / 4) * (Real.exp 1 + 3)) * Real.exp (-(π / 4) * |v|) := by ring

/-! ### 4. Mellin integral representation of `H_M(τ)` on `Re w = 2` -/

private lemma smoothWeight_mul_cpow_eq_integral {M : ℝ} (hM : 0 < M) (n : ℕ) (τ : ℝ) :
    (smoothWeight M (n + 1) : ℂ) * (((n + 1 : ℕ) : ℂ) ^ (-(τ : ℂ) * I)) =
      ((2 * π : ℝ) : ℂ)⁻¹ * ∫ v : ℝ,
        Complex.exp ((Real.log M : ℂ) * ((2 : ℂ) + (v : ℂ) * I)) *
          diffKernel ((2 : ℂ) + (v : ℂ) * I) *
          ((1 : ℂ) / (((n : ℂ) + 1) ^ ((2 : ℂ) + ((v + τ : ℝ) : ℂ) * I))) := by
  have hm_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hm_ne : (((n + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hint_exp : ∀ y : ℝ,
      Integrable (fun v : ℝ ↦
        Complex.exp ((y : ℂ) * ((2 : ℂ) + (v : ℂ) * I)) *
          ExplicitPrimeAbundancy.ratKernel 4 ((2 : ℂ) + (v : ℂ) * I)) volume := by
    intro y
    have hmap : Continuous (fun v : ℝ ↦ (2 : ℂ) + (v : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hcont : Continuous (fun v : ℝ ↦
        Complex.exp ((y : ℂ) * ((2 : ℂ) + (v : ℂ) * I)) *
          ExplicitPrimeAbundancy.ratKernel 4 ((2 : ℂ) + (v : ℂ) * I)) := by
      have hrat : ExplicitPrimeAbundancy.ratKernel 4 =
          fun z ↦ ((π / 4 : ℝ) : ℂ) / Complex.sin (((π / 4 : ℝ) : ℂ) * z) := by
        ext z; exact ExplicitPrimeAbundancy.ratKernel_eq 4 z
      rw [hrat]
      exact (Complex.continuous_exp.comp (continuous_const.mul hmap)).mul
        (continuous_const.div (Complex.continuous_sin.comp (continuous_const.mul hmap))
          fun v ↦ ExplicitPrimeAbundancy.ratKernel_sin_ne_zero (by norm_num)
            (by simp) (by simp; norm_num))
    set C0 : ℝ := Real.exp (y * 2) * ((π / 4) * (Real.exp 1 + 3))
    refine Integrable.mono' (g := fun v : ℝ ↦ C0 * Real.exp (-(π / 4) * |v|))
      ((ExplicitPrimeAbundancy.integrable_exp_neg_mul_abs (by positivity)).const_mul C0)
      hcont.aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
    rw [norm_mul, Complex.norm_exp, show ((y : ℂ) * ((2 : ℂ) + (v : ℂ) * I)).re = y * 2 by simp]
    have hk := ExplicitPrimeAbundancy.norm_ratKernel_le_decay (A := 4) (σ := 2)
      (by norm_num) (by norm_num) (by norm_num) v
    have hsin : Real.sin (π * 2 / 4) = 1 := by
      rw [show π * 2 / 4 = π / 2 by ring, Real.sin_pi_div_two]
    rw [hsin, div_one, show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num] at hk
    calc Real.exp (y * 2) * ‖ExplicitPrimeAbundancy.ratKernel 4 ((2 : ℂ) + (v : ℂ) * I)‖
        ≤ Real.exp (y * 2) * ((π / 4) * (Real.exp 1 + 3) * Real.exp (-(π / 4) * |v|)) :=
          mul_le_mul_of_nonneg_left hk (Real.exp_pos _).le
      _ = C0 * Real.exp (-(π / 4) * |v|) := by simp only [C0]; ring
  have hI1 := ExplicitPrimeAbundancy.integral_ratKernel_exp (A := 4) (σ₀ := 2)
    (by norm_num) (by norm_num) (by norm_num) (Real.log (2 * M / ((n + 1 : ℕ) : ℝ)))
  have hI2 := ExplicitPrimeAbundancy.integral_ratKernel_exp (A := 4) (σ₀ := 2)
    (by norm_num) (by norm_num) (by norm_num) (Real.log (M / ((n + 1 : ℕ) : ℝ)))
  rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num] at hI1 hI2
  have hw_eq : (smoothWeight M (n + 1) : ℂ) =
      ((2 * π : ℝ) : ℂ)⁻¹ * ∫ v : ℝ,
        (Complex.exp ((Real.log (2 * M / ((n + 1 : ℕ) : ℝ)) : ℂ) * ((2 : ℂ) + (v : ℂ) * I)) -
          Complex.exp ((Real.log (M / ((n + 1 : ℕ) : ℝ)) : ℂ) * ((2 : ℂ) + (v : ℂ) * I))) *
          ExplicitPrimeAbundancy.ratKernel 4 ((2 : ℂ) + (v : ℂ) * I) := by
    rw [smoothWeight, Complex.ofReal_sub, ← hI1, ← hI2, ← mul_sub,
      ← MeasureTheory.integral_sub (hint_exp _) (hint_exp _)]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun v ↦ by ring)
  rw [hw_eq, mul_assoc, ← MeasureTheory.integral_mul_const]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  have hne : (2 : ℂ) + (v : ℂ) * I ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this
  simp only [diffKernel, hne, ↓reduceIte]
  have hlog1 : Real.log (2 * M / ((n + 1 : ℕ) : ℝ)) =
      Real.log 2 + Real.log M - Real.log ((n + 1 : ℕ) : ℝ) := by
    rw [Real.log_div (by positivity) hm_pos.ne', Real.log_mul two_ne_zero hM.ne']
  have hlog2 : Real.log (M / ((n + 1 : ℕ) : ℝ)) =
      Real.log M - Real.log ((n + 1 : ℕ) : ℝ) :=
    Real.log_div hM.ne' hm_pos.ne'
  have hpow1 : (((n + 1 : ℕ) : ℂ) ^ (-(τ : ℂ) * I)) =
      Complex.exp ((Real.log ((n + 1 : ℕ) : ℝ) : ℂ) * (-(τ : ℂ) * I)) := by
    rw [Complex.cpow_def_of_ne_zero hm_ne,
      show (((n + 1 : ℕ) : ℂ)) = ((((n + 1 : ℕ) : ℝ) : ℂ)) by simp,
      Complex.ofReal_log hm_pos.le]
  have hpow2 : (1 : ℂ) / (((n : ℂ) + 1) ^ ((2 : ℂ) + ((v + τ : ℝ) : ℂ) * I)) =
      Complex.exp (-(Real.log ((n + 1 : ℕ) : ℝ) : ℂ) * ((2 : ℂ) + ((v + τ : ℝ) : ℂ) * I)) := by
    have hn1 : (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [hn1, one_div, Complex.cpow_def_of_ne_zero hm_ne, ← Complex.exp_neg,
      show (((n + 1 : ℕ) : ℂ)) = ((((n + 1 : ℕ) : ℝ) : ℂ)) by simp,
      Complex.ofReal_log hm_pos.le, neg_mul]
  rw [hlog1, hlog2, hpow1, hpow2]
  set w : ℂ := (2 : ℂ) + (v : ℂ) * I
  have hexp_a :
      Complex.exp (((Real.log 2 + Real.log M - Real.log ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * w) =
        Complex.exp ((Real.log M : ℂ) * w) * Complex.exp ((Real.log 2 : ℂ) * w) *
          Complex.exp (-(Real.log ((n + 1 : ℕ) : ℝ) : ℂ) * w) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have hexp_b :
      Complex.exp (((Real.log M - Real.log ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * w) =
        Complex.exp ((Real.log M : ℂ) * w) *
          Complex.exp (-(Real.log ((n + 1 : ℕ) : ℝ) : ℂ) * w) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hexp_c :
      Complex.exp (-(Real.log ((n + 1 : ℕ) : ℝ) : ℂ) * w) *
        Complex.exp ((Real.log ((n + 1 : ℕ) : ℝ) : ℂ) * (-(τ : ℂ) * I)) =
      Complex.exp (-(Real.log ((n + 1 : ℕ) : ℝ) : ℂ) * ((2 : ℂ) + ((v + τ : ℝ) : ℂ) * I)) := by
    rw [← Complex.exp_add]; congr 1; dsimp only [w]; push_cast; ring
  rw [hexp_a, hexp_b]
  linear_combination
    Complex.exp ((Real.log M : ℂ) * w) * (Complex.exp ((Real.log 2 : ℂ) * w) - 1) *
      ExplicitPrimeAbundancy.ratKernel 4 w * hexp_c

private lemma smoothDirichletSum_eq_mellin_two {M : ℝ} (hM : 0 < M) (τ : ℝ) :
    smoothDirichletSum M τ =
      ((2 * π : ℝ) : ℂ)⁻¹ * ∫ v : ℝ,
        Complex.exp ((Real.log M : ℂ) * ((2 : ℂ) + (v : ℂ) * I)) *
          diffKernel ((2 : ℂ) + (v : ℂ) * I) *
          riemannZeta ((2 : ℂ) + ((v + τ : ℝ) : ℂ) * I) := by
  set F : ℕ → ℝ → ℂ := fun n v ↦
    Complex.exp ((Real.log M : ℂ) * ((2 : ℂ) + (v : ℂ) * I)) *
      diffKernel ((2 : ℂ) + (v : ℂ) * I) *
      ((1 : ℂ) / (((n : ℂ) + 1) ^ ((2 : ℂ) + ((v + τ : ℝ) : ℂ) * I)))
  have hnorm_F : ∀ n : ℕ, ∀ v : ℝ,
      ‖F n v‖ ≤ M ^ 2 * (5 * (π / 4) * (Real.exp 1 + 3)) *
        (((n : ℝ) + 1) ^ (-2 : ℝ)) * Real.exp (-(π / 4) * |v|) := by
    intro n v
    dsimp only [F]
    rw [norm_mul, norm_mul, Complex.norm_exp]
    have hre : ((Real.log M : ℂ) * ((2 : ℂ) + (v : ℂ) * I)).re = 2 * Real.log M := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.add_im, Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, zero_mul, sub_zero, add_zero]
      ring
    rw [hre, show 2 * Real.log M = (2 : ℕ) * Real.log M by norm_num, Real.exp_nat_mul,
      Real.exp_log hM]
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    have hterm : ‖(1 : ℂ) / (((n : ℂ) + 1) ^ ((2 : ℂ) + ((v + τ : ℝ) : ℂ) * I))‖ =
        ((n : ℝ) + 1) ^ (-2 : ℝ) := by
      rw [hcast, one_div, norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
        Real.rpow_neg hn_pos.le]
      simp
    rw [hterm]
    have hk := norm_diffKernel_two_le v
    calc M ^ 2 * ‖diffKernel ((2 : ℂ) + (v : ℂ) * I)‖ * ((n : ℝ) + 1) ^ (-2 : ℝ)
        ≤ M ^ 2 * ((5 * (π / 4) * (Real.exp 1 + 3)) * Real.exp (-(π / 4) * |v|)) *
            ((n : ℝ) + 1) ^ (-2 : ℝ) := by gcongr
      _ = M ^ 2 * (5 * (π / 4) * (Real.exp 1 + 3)) *
            ((n : ℝ) + 1) ^ (-2 : ℝ) * Real.exp (-(π / 4) * |v|) := by ring
  have hF_int : ∀ n : ℕ, Integrable (F n) volume := by
    intro n
    have hmap : Continuous (fun v : ℝ ↦ (2 : ℂ) + (v : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hdk_cont : Continuous (fun v : ℝ ↦ diffKernel ((2 : ℂ) + (v : ℂ) * I)) := by
      simpa using continuous_diffKernel_line (x := 2) (by norm_num) le_rfl
    have hpow_cont : Continuous (fun v : ℝ ↦
        (1 : ℂ) / (((n : ℂ) + 1) ^ ((2 : ℂ) + ((v + τ : ℝ) : ℂ) * I))) := by
      have hn_ne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      refine continuous_const.div (Continuous.const_cpow (by fun_prop) (Or.inl hn_ne)) (fun v ↦ ?_)
      rw [Complex.cpow_def_of_ne_zero hn_ne]; exact Complex.exp_ne_zero _
    have hcont : Continuous (F n) :=
      ((Complex.continuous_exp.comp (continuous_const.mul hmap)).mul hdk_cont).mul hpow_cont
    set Cn : ℝ := M ^ 2 * (5 * (π / 4) * (Real.exp 1 + 3)) * ((n : ℝ) + 1) ^ (-2 : ℝ)
    refine Integrable.mono' (g := fun v : ℝ ↦ Cn * Real.exp (-(π / 4) * |v|))
      ((ExplicitPrimeAbundancy.integrable_exp_neg_mul_abs (by positivity)).const_mul Cn)
      hcont.aestronglyMeasurable (Eventually.of_forall (hnorm_F n))
  have hsum_int : Summable (fun n : ℕ ↦ ∫ v : ℝ, ‖F n v‖) := by
    have hexp_int := ExplicitPrimeAbundancy.integrable_exp_neg_mul_abs (by positivity : 0 < π / 4)
    set I0 : ℝ := ∫ v : ℝ, Real.exp (-(π / 4) * |v|)
    have hsum_p : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-2 : ℝ)) := by
      have h := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
      refine ((summable_nat_add_iff 1).mpr h).congr fun n ↦ ?_
      rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity)]
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (hsum_p.mul_left (M ^ 2 * (5 * (π / 4) * (Real.exp 1 + 3)) * I0))
    calc ∫ v : ℝ, ‖F n v‖
        ≤ ∫ v : ℝ, (M ^ 2 * (5 * (π / 4) * (Real.exp 1 + 3)) *
            ((n : ℝ) + 1) ^ (-2 : ℝ)) * Real.exp (-(π / 4) * |v|) :=
          integral_mono (hF_int n).norm (hexp_int.const_mul _) (hnorm_F n)
      _ = M ^ 2 * (5 * (π / 4) * (Real.exp 1 + 3)) * I0 * ((n : ℝ) + 1) ^ (-2 : ℝ) := by
          rw [MeasureTheory.integral_const_mul]; dsimp only [I0]; ring
  rw [smoothDirichletSum]
  simp_rw [smoothWeight_mul_cpow_eq_integral hM _ τ]
  rw [tsum_mul_left]
  congr 1
  change ∑' n : ℕ, ∫ v : ℝ, F n v = _
  rw [MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hsum_int]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  dsimp only [F]
  rw [tsum_mul_left, ← zeta_eq_tsum_one_div_nat_add_one_cpow (by simp)]

/-! ### 5. Contour shift from `Re w = 2` to `Re w = 0` and pointwise bound on `H_M(τ)` -/

private lemma norm_exp_log_mul_le {M : ℝ} (hM : 1 ≤ M) {x v : ℝ} (hx : x ≤ 2) :
    ‖Complex.exp ((Real.log M : ℂ) * ((x : ℂ) + (v : ℂ) * I))‖ ≤ M ^ 2 := by
  have hM_pos : 0 < M := by linarith
  rw [Complex.norm_exp, show ((Real.log M : ℂ) * ((x : ℂ) + (v : ℂ) * I)).re =
      Real.log M * x by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero]]
  calc Real.exp (Real.log M * x)
      ≤ Real.exp (Real.log M * 2) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx (Real.log_nonneg hM))
    _ = (Real.exp (Real.log M)) ^ (2 : ℕ) := by
        rw [show Real.log M * 2 = (2 : ℕ) * Real.log M by ring, Real.exp_nat_mul]
    _ = M ^ 2 := by rw [Real.exp_log hM_pos]

private lemma tendsto_add_rpow_mul_exp_neg_zero (c A b : ℝ) (hc : 0 < c) :
    Tendsto (fun V : ℝ ↦ (b + V) ^ A * Real.exp (-c * V)) atTop (𝓝 0) := by
  set k : ℕ := Nat.ceil A
  have hAk : A ≤ (k : ℝ) := Nat.le_ceil A
  set K : ℝ := (2 : ℝ) ^ k * ((k + 1).factorial : ℝ) / c ^ (k + 1)
  have hK_lim : Tendsto (fun V : ℝ ↦ K * V⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.const_mul K)
  refine squeeze_zero_norm' ?_ hK_lim
  filter_upwards [eventually_ge_atTop (|b| + 1)] with V hV
  have hV_pos : 0 < V := by linarith [abs_nonneg b]
  have hbV_ge1 : 1 ≤ b + V := by linarith [neg_abs_le b]
  have hbV_le : b + V ≤ 2 * V := by linarith [le_abs_self b]
  rw [Real.norm_of_nonneg (by positivity)]
  have hpow1 : (b + V) ^ A ≤ (2 * V) ^ k := by
    calc (b + V) ^ A
        ≤ (b + V) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hbV_ge1 hAk
      _ = (b + V) ^ k := Real.rpow_natCast (b + V) k
      _ ≤ (2 * V) ^ k := pow_le_pow_left₀ (by linarith) hbV_le k
  have hexp_le : Real.exp (-c * V) ≤ ((k + 1).factorial : ℝ) / (c * V) ^ (k + 1) := by
    have h1 := Real.pow_div_factorial_le_exp (c * V) (by positivity) (k + 1)
    have hfac : (0 : ℝ) < ((k + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hcpow : 0 < (c * V) ^ (k + 1) := by positivity
    rw [show -c * V = -(c * V) by ring, Real.exp_neg, ← one_div,
      div_le_div_iff₀ (Real.exp_pos _) hcpow]
    have h2 := mul_le_mul_of_nonneg_left h1 hfac.le
    rw [mul_div_cancel₀ _ hfac.ne'] at h2
    linarith
  calc (b + V) ^ A * Real.exp (-c * V)
      ≤ (2 * V) ^ k * (((k + 1).factorial : ℝ) / (c * V) ^ (k + 1)) :=
        mul_le_mul hpow1 hexp_le (Real.exp_pos _).le (by positivity)
    _ = K * V⁻¹ := by
        dsimp only [K]
        rw [mul_pow, mul_pow, pow_succ c, pow_succ V]
        field_simp [hV_pos.ne', hc.ne']

/-- Pointwise bound and integrability for the `Re w = 0` vertical integrand. -/
private lemma im_integrand_bound_and_integrable {Ch Cζ : ℝ} (hCh : 0 < Ch) (hCζ : 0 < Cζ)
    (hdk0 : ∀ v : ℝ, ‖diffKernel ((v : ℂ) * I)‖ ≤ Ch * Real.exp (-(π / 4) * |v|))
    (hζ0 : ∀ t : ℝ, ‖riemannZeta ((t : ℂ) * I)‖ ≤ Cζ * (1 + |t|) ^ (1 / 2 : ℝ) * Real.log (2 + |t|))
    (M τ : ℝ) :
    (∀ v : ℝ,
      ‖Complex.exp ((Real.log M : ℂ) * ((v : ℂ) * I)) *
        diffKernel ((v : ℂ) * I) * riemannZeta (((v + τ : ℝ) : ℂ) * I)‖ ≤
        (Ch * Cζ * 5 * (1 + |τ|) ^ (1 / 2 : ℝ) * Real.log (2 + |τ|)) *
          ((|v| + 1) ^ 2 * Real.exp (-(π / 4) * |v|))) ∧
    Integrable (fun v : ℝ ↦
      Complex.exp ((Real.log M : ℂ) * ((v : ℂ) * I)) *
        diffKernel ((v : ℂ) * I) * riemannZeta (((v + τ : ℝ) : ℂ) * I)) volume := by
  have hbd : ∀ v : ℝ,
      ‖Complex.exp ((Real.log M : ℂ) * ((v : ℂ) * I)) *
        diffKernel ((v : ℂ) * I) * riemannZeta (((v + τ : ℝ) : ℂ) * I)‖ ≤
        (Ch * Cζ * 5 * (1 + |τ|) ^ (1 / 2 : ℝ) * Real.log (2 + |τ|)) *
          ((|v| + 1) ^ 2 * Real.exp (-(π / 4) * |v|)) := by
    intro v
    rw [norm_mul, norm_mul, Complex.norm_exp,
      show ((Real.log M : ℂ) * ((v : ℂ) * I)).re = 0 by simp, Real.exp_zero, one_mul]
    have hpow : (1 + |v + τ|) ^ (1 / 2 : ℝ) ≤ (1 + |τ|) ^ (1 / 2 : ℝ) * (|v| + 1) := by
      have h1 : 1 + |v + τ| ≤ (1 + |τ|) * (|v| + 1) := by
        nlinarith [abs_add_le v τ, abs_nonneg v, abs_nonneg τ]
      calc (1 + |v + τ|) ^ (1 / 2 : ℝ)
          ≤ ((1 + |τ|) * (|v| + 1)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        _ = (1 + |τ|) ^ (1 / 2 : ℝ) * (|v| + 1) ^ (1 / 2 : ℝ) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ ≤ (1 + |τ|) ^ (1 / 2 : ℝ) * (|v| + 1) := by
            gcongr
            exact (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg v])
              (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
    have hlog : Real.log (2 + |v + τ|) ≤ 5 * Real.log (2 + |τ|) * (|v| + 1) := by
      have hprod : 2 + |v + τ| ≤ (2 + |τ|) * (2 + |v|) := by
        nlinarith [abs_add_le v τ, abs_nonneg v, abs_nonneg τ]
      have hlog1 : Real.log (2 + |v + τ|) ≤ Real.log (2 + |τ|) + Real.log (2 + |v|) := by
        calc Real.log (2 + |v + τ|)
            ≤ Real.log ((2 + |τ|) * (2 + |v|)) := Real.log_le_log (by positivity) hprod
          _ = Real.log (2 + |τ|) + Real.log (2 + |v|) :=
              Real.log_mul (by positivity) (by positivity)
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log (2 + |τ|) :=
        (show (1 / 2 : ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9]).trans
          (Real.log_le_log zero_lt_two (by linarith [abs_nonneg τ]))
      have hlogv : Real.log (2 + |v|) ≤ 2 + |v| :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      nlinarith [abs_nonneg v]
    have hlog_nn : 0 ≤ Real.log (2 + |v + τ|) := Real.log_nonneg (by linarith [abs_nonneg (v + τ)])
    have hζv : ‖riemannZeta (((v + τ : ℝ) : ℂ) * I)‖ ≤
        Cζ * ((1 + |τ|) ^ (1 / 2 : ℝ) * (|v| + 1)) * (5 * Real.log (2 + |τ|) * (|v| + 1)) :=
      (hζ0 (v + τ)).trans (by gcongr)
    calc ‖diffKernel ((v : ℂ) * I)‖ * ‖riemannZeta (((v + τ : ℝ) : ℂ) * I)‖
        ≤ (Ch * Real.exp (-(π / 4) * |v|)) *
            (Cζ * ((1 + |τ|) ^ (1 / 2 : ℝ) * (|v| + 1)) * (5 * Real.log (2 + |τ|) * (|v| + 1))) :=
          mul_le_mul (hdk0 v) hζv (norm_nonneg _) (by positivity)
      _ = (Ch * Cζ * 5 * (1 + |τ|) ^ (1 / 2 : ℝ) * Real.log (2 + |τ|)) *
            ((|v| + 1) ^ 2 * Real.exp (-(π / 4) * |v|)) := by ring
  refine ⟨hbd, ?_⟩
  have hdk_cont : Continuous (fun v : ℝ ↦ diffKernel ((v : ℂ) * I)) := by
    simpa using continuous_diffKernel_line (x := 0) (by norm_num) (by norm_num)
  have hzeta_cont : Continuous (fun v : ℝ ↦ riemannZeta (((v + τ : ℝ) : ℂ) * I)) := by
    rw [continuous_iff_continuousAt]
    intro v
    have hne1 : ((v + τ : ℝ) : ℂ) * I ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; simp at this
    exact (differentiableAt_riemannZeta hne1).continuousAt.comp
      (f := fun u : ℝ ↦ ((u + τ : ℝ) : ℂ) * I)
      ((Complex.continuous_ofReal.comp (continuous_id.add continuous_const)).mul
        continuous_const).continuousAt
  have hcont : Continuous (fun v : ℝ ↦
      Complex.exp ((Real.log M : ℂ) * ((v : ℂ) * I)) *
        diffKernel ((v : ℂ) * I) * riemannZeta (((v + τ : ℝ) : ℂ) * I)) :=
    ((Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.mul continuous_const))).mul
      hdk_cont).mul hzeta_cont
  have hdom := (ExplicitPrimeAbundancy.integrable_add_abs_pow_mul_exp_neg
    (by positivity : 0 < π / 4) zero_le_one 2).const_mul
    (Ch * Cζ * 5 * (1 + |τ|) ^ (1 / 2 : ℝ) * Real.log (2 + |τ|))
  exact Integrable.mono' hdom hcont.aestronglyMeasurable (Eventually.of_forall hbd)

private lemma smoothDirichletSum_contour_shift {M : ℝ} (hM : 1 ≤ M) {τ : ℝ} (hτ : 1 ≤ |τ|) :
    smoothDirichletSum M τ =
      Complex.exp ((Real.log M : ℂ) * ((1 : ℂ) - (τ : ℂ) * I)) *
        diffKernel ((1 : ℂ) - (τ : ℂ) * I) +
      ((2 * π : ℝ) : ℂ)⁻¹ * ∫ v : ℝ,
        Complex.exp ((Real.log M : ℂ) * ((v : ℂ) * I)) *
          diffKernel ((v : ℂ) * I) *
          riemannZeta (((v + τ : ℝ) : ℂ) * I) := by
  have hM_pos : 0 < M := by linarith
  set f : ℂ → ℂ := fun w ↦
    Complex.exp ((Real.log M : ℂ) * w) * diffKernel w * riemannZeta (w + (τ : ℂ) * I)
  set p : ℂ := (1 : ℂ) - (τ : ℂ) * I
  set r : ℂ := Complex.exp ((Real.log M : ℂ) * p) * diffKernel p
  -- Integrability on Re w = 2
  have hf_int_two : Integrable (fun v : ℝ ↦ f ((2 : ℂ) + (v : ℂ) * I)) volume := by
    have hmap : Continuous (fun v : ℝ ↦ (2 : ℂ) + (v : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hdk_cont : Continuous (fun v : ℝ ↦ diffKernel ((2 : ℂ) + (v : ℂ) * I)) := by
      simpa using continuous_diffKernel_line (x := 2) (by norm_num) le_rfl
    have hzeta_cont :
        Continuous (fun v : ℝ ↦ riemannZeta ((2 : ℂ) + (v : ℂ) * I + (τ : ℂ) * I)) := by
      rw [continuous_iff_continuousAt]
      intro v
      have hne1 : (2 : ℂ) + (v : ℂ) * I + (τ : ℂ) * I ≠ 1 := fun h ↦ by
        have := congrArg Complex.re h; simp at this
      exact (differentiableAt_riemannZeta hne1).continuousAt.comp
        (f := fun u : ℝ ↦ (2 : ℂ) + (u : ℂ) * I + (τ : ℂ) * I)
        (hmap.add continuous_const).continuousAt
    have hcont : Continuous (fun v : ℝ ↦ f ((2 : ℂ) + (v : ℂ) * I)) :=
      ((Complex.continuous_exp.comp (continuous_const.mul hmap)).mul hdk_cont).mul hzeta_cont
    set C2 : ℝ := M ^ 2 * (5 * (π / 4) * (Real.exp 1 + 3)) * 2
    refine Integrable.mono' (g := fun v : ℝ ↦ C2 * Real.exp (-(π / 4) * |v|))
      ((ExplicitPrimeAbundancy.integrable_exp_neg_mul_abs (by positivity)).const_mul C2)
      hcont.aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
    dsimp only [f]; rw [norm_mul, norm_mul]
    have hζ : ‖riemannZeta ((2 : ℂ) + (v : ℂ) * I + (τ : ℂ) * I)‖ ≤ 2 := by
      have h := RiemannZeta.norm_riemannZeta_le_one_add_inv
        (s := (2 : ℂ) + (v : ℂ) * I + (τ : ℂ) * I) (by simp)
      simp only [add_re, re_ofNat, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero] at h
      norm_num at h; exact h
    have hexp : ‖Complex.exp ((Real.log M : ℂ) * ((2 : ℂ) + (v : ℂ) * I))‖ ≤ M ^ 2 := by
      simpa using norm_exp_log_mul_le hM (x := 2) (v := v) le_rfl
    calc _ ≤ M ^ 2 * ((5 * (π / 4) * (Real.exp 1 + 3)) * Real.exp (-(π / 4) * |v|)) * 2 :=
          mul_le_mul (mul_le_mul hexp (norm_diffKernel_two_le v) (norm_nonneg _) (by positivity)) hζ
            (norm_nonneg _) (by positivity)
      _ = C2 * Real.exp (-(π / 4) * |v|) := by simp only [C2]; ring
  -- Integrability on Re w = 0
  obtain ⟨Ch, hCh, hdk0⟩ := exists_norm_diffKernel_im_le
  obtain ⟨Cζ, hCζ, hζ0⟩ := RiemannZeta.exists_norm_riemannZeta_im_le
  have hf_int_zero : Integrable (fun v : ℝ ↦ f ((0 : ℂ) + (v : ℂ) * I)) volume :=
    (im_integrand_bound_and_integrable hCh hCζ hdk0 hζ0 M τ).2.congr
      (Eventually.of_forall fun v ↦ by dsimp only [f]; rw [zero_add]; congr 2; push_cast; ring)
  set B : ℝ → ℂ := fun V ↦
    (∫ x : ℝ in (0 : ℝ)..2, f ((x : ℂ) + (-V : ℂ) * I)) -
      (∫ x : ℝ in (0 : ℝ)..2, f ((x : ℂ) + (V : ℂ) * I)) +
      I * (∫ v : ℝ in (-V)..V, f ((2 : ℂ) + (v : ℂ) * I)) -
      I * (∫ v : ℝ in (-V)..V, f ((0 : ℂ) + (v : ℂ) * I))
  -- Residue theorem on rectangle [0, 2] × [-V, V] for V ≥ |τ| + 2
  have hrect : ∀ V : ℝ, |τ| + 2 ≤ V → B V = 2 * (π : ℂ) * I * r := by
    intro V hV
    set z : ℂ := (0 : ℂ) + (-V : ℂ) * I
    set w : ℂ := (2 : ℂ) + (V : ℂ) * I
    have hp : p ∈ Set.Ioo z.re w.re ×ℂ Set.Ioo z.im w.im := by
      refine ⟨by simp [z, w, p], ?_⟩
      have hzim : z.im = -V := by simp [z]
      have hwim : w.im = V := by simp [w]
      have hpim : p.im = -τ := by simp [p]
      rw [hzim, hwim, Set.mem_preimage, Set.mem_Ioo, hpim]
      constructor <;> linarith [neg_abs_le τ, le_abs_self τ]
    have hdiff : ∀ u ∈ Complex.Rectangle z w, u ≠ p → DifferentiableAt ℂ f u := by
      intro u hu hup
      have hre : u.re ∈ Set.Icc (0 : ℝ) 2 := by
        simpa [z, w, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] using hu.1
      have hne1 : u + (τ : ℂ) * I ≠ 1 := fun h ↦ hup (by dsimp only [p]; linear_combination h)
      exact (((differentiableAt_const _ |>.mul differentiableAt_id).cexp).mul
        (differentiableAt_diffKernel (by linarith [hre.1]) hre.2)).mul
        ((differentiableAt_riemannZeta hne1).comp u (differentiableAt_id.add_const _))
    set F : ℂ → ℂ := fun u ↦
      Complex.exp ((Real.log M : ℂ) * u) * diffKernel u * riemannZeta₁ (u + (τ : ℂ) * I)
    have hF_diff : DifferentiableAt ℂ F p := by
      have hp_re : p.re = 1 := by simp [p]
      exact (((differentiableAt_const _ |>.mul differentiableAt_id).cexp).mul
        (differentiableAt_diffKernel (by linarith) (by linarith))).mul
        ((differentiable_riemannZeta₁ _).comp p (differentiableAt_id.add_const _))
    have hFp : F p = r := by
      have hp_add : p + (τ : ℂ) * I = 1 := by simp [p]
      simp [F, r, hp_add, riemannZeta₁_one]
    have htend : Tendsto (fun u ↦ f u - r * (u - p)⁻¹) (𝓝[≠] p) (𝓝 (deriv F p)) := by
      refine (hasDerivAt_iff_tendsto_slope.mp hF_diff.hasDerivAt).congr'
        (eventually_nhdsWithin_of_forall fun u hu ↦ ?_)
      have hup : u ≠ p := Set.mem_compl_singleton_iff.mp hu
      have hne1 : u + (τ : ℂ) * I ≠ 1 := fun h ↦ hup (by dsimp only [p]; linear_combination h)
      rw [slope_def_field, hFp]; dsimp only [f, F]
      rw [riemannZeta_eq_inv_sub_mul hne1, show u + (τ : ℂ) * I - 1 = u - p by dsimp only [p]; ring]
      ring
    simpa [B, z, w] using
      ExplicitPrimeAbundancy.integral_boundary_rect_eq_of_simple_pole hp hdiff htend
  -- Horizontal edges vanish as V → ∞
  obtain ⟨Cs, As, hCs, hAs, hstrip⟩ := RiemannZeta.exists_norm_riemannZeta_le_on_strip 0 2
  have hhoriz : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun V : ℝ ↦ ∫ x : ℝ in (0 : ℝ)..2, f ((x : ℂ) + ((sgn * V : ℝ) : ℂ) * I))
        atTop (𝓝 0) := by
    intro sgn hsgn
    set K : ℝ := 2 * (M ^ 2 * 20 * Cs)
    refine squeeze_zero_norm' ?_ (by
      simpa using (tendsto_add_rpow_mul_exp_neg_zero (π / 4) As (1 + |τ|)
        (by positivity)).const_mul K)
    filter_upwards [eventually_ge_atTop (|τ| + 2)] with V hV
    have hV_pos : 0 < V := by linarith [abs_nonneg τ]
    have hbd : ∀ x ∈ Set.uIoc (0 : ℝ) 2,
        ‖f ((x : ℂ) + ((sgn * V : ℝ) : ℂ) * I)‖ ≤
          M ^ 2 * 20 * Cs * (1 + |τ| + V) ^ As * Real.exp (-(π / 4) * V) := by
      intro x hx
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hx
      dsimp only [f]; rw [norm_mul, norm_mul]
      have hexp := norm_exp_log_mul_le hM (x := x) (v := sgn * V) hx.2
      have habs_sV : |sgn * V| = V := by rw [abs_mul, hsgn, one_mul, abs_of_pos hV_pos]
      have hdk := norm_diffKernel_le_of_one_le_abs_im hx.2
        (by rw [habs_sV]; linarith [abs_nonneg τ])
      rw [habs_sV] at hdk
      set s : ℂ := (x : ℂ) + ((sgn * V : ℝ) : ℂ) * I + (τ : ℂ) * I
      have hs_re : s.re = x := by simp [s]
      have hs_im : s.im = sgn * V + τ := by simp [s]
      have hs_im_ge : 1 ≤ |s.im| := by
        rw [hs_im]; have := abs_add_le (sgn * V + τ) (-τ)
        rw [add_neg_cancel_right, abs_neg] at this; linarith
      have hs_im_le : |s.im| ≤ |τ| + V := by rw [hs_im]; linarith [abs_add_le (sgn * V) τ]
      have hζ' : ‖riemannZeta s‖ ≤ Cs * (1 + |τ| + V) ^ As :=
        (hstrip s (by linarith [hx.1]) (by linarith [hx.2]) hs_im_ge).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) hAs) hCs.le)
      calc _ ≤ M ^ 2 * (20 * Real.exp (-(π / 4) * V)) * (Cs * (1 + |τ| + V) ^ As) :=
            mul_le_mul (mul_le_mul hexp hdk (norm_nonneg _) (by positivity)) hζ'
              (norm_nonneg _) (by positivity)
        _ = M ^ 2 * 20 * Cs * (1 + |τ| + V) ^ As * Real.exp (-(π / 4) * V) := by ring
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [sub_zero, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hnorm
    refine hnorm.trans_eq ?_
    simp only [K]; rw [neg_mul]; ring
  -- Take V → ∞ in the rectangle identity
  have hlim_lhs : Tendsto B atTop (𝓝 (I * (∫ v : ℝ, f ((2 : ℂ) + (v : ℂ) * I)) -
      I * (∫ v : ℝ, f ((0 : ℂ) + (v : ℂ) * I)))) := by
    have h1 : Tendsto (fun V : ℝ ↦ ∫ x : ℝ in (0 : ℝ)..2, f ((x : ℂ) + (-V : ℂ) * I))
        atTop (𝓝 0) := by simpa using hhoriz (-1) (by norm_num)
    have h2 : Tendsto (fun V : ℝ ↦ ∫ x : ℝ in (0 : ℝ)..2, f ((x : ℂ) + (V : ℂ) * I))
        atTop (𝓝 0) := by simpa using hhoriz 1 (by norm_num)
    have h3 := intervalIntegral_tendsto_integral hf_int_two tendsto_neg_atTop_atBot tendsto_id
    have h4 := intervalIntegral_tendsto_integral hf_int_zero tendsto_neg_atTop_atBot tendsto_id
    simpa [B] using ((h1.sub h2).add (h3.const_mul I)).sub (h4.const_mul I)
  have hlim_rhs : Tendsto B atTop (𝓝 (2 * (π : ℂ) * I * r)) :=
    tendsto_const_nhds.congr' (eventually_ge_atTop (|τ| + 2) |>.mono fun V hV ↦ (hrect V hV).symm)
  have heq2 : (∫ v : ℝ, f ((2 : ℂ) + (v : ℂ) * I)) =
      (2 * (π : ℂ)) * r + (∫ v : ℝ, f ((0 : ℂ) + (v : ℂ) * I)) := by
    have heq := tendsto_nhds_unique hlim_lhs hlim_rhs
    have hI : I * ((∫ v : ℝ, f ((2 : ℂ) + (v : ℂ) * I)) -
        (∫ v : ℝ, f ((0 : ℂ) + (v : ℂ) * I))) = I * (2 * (π : ℂ) * r) := by
      linear_combination heq
    linear_combination mul_left_cancel₀ I_ne_zero hI
  rw [smoothDirichletSum_eq_mellin_two hM_pos τ]
  have hrew2 : ∫ v : ℝ,
      Complex.exp ((Real.log M : ℂ) * ((2 : ℂ) + (v : ℂ) * I)) *
        diffKernel ((2 : ℂ) + (v : ℂ) * I) *
        riemannZeta ((2 : ℂ) + ((v + τ : ℝ) : ℂ) * I) =
      ∫ v : ℝ, f ((2 : ℂ) + (v : ℂ) * I) :=
    integral_congr_ae (Eventually.of_forall fun v ↦ by dsimp only [f]; congr 2; push_cast; ring)
  have hrew0 : ∫ v : ℝ, f ((0 : ℂ) + (v : ℂ) * I) =
      ∫ v : ℝ,
        Complex.exp ((Real.log M : ℂ) * ((v : ℂ) * I)) *
          diffKernel ((v : ℂ) * I) *
          riemannZeta (((v + τ : ℝ) : ℂ) * I) :=
    integral_congr_ae (Eventually.of_forall fun v ↦ by
      dsimp only [f]; rw [zero_add]; congr 2; push_cast; ring)
  rw [hrew2, heq2, mul_add, hrew0]
  have h2pi_ne : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [show ((2 * π : ℝ) : ℂ)⁻¹ * (2 * (π : ℂ) * r) = r by
    rw [show 2 * (π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring, ← mul_assoc,
      inv_mul_cancel₀ h2pi_ne, one_mul]]

private lemma exists_norm_smoothDirichletSum_le :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ M : ℝ, 1 ≤ M → ∀ τ : ℝ, 1 ≤ |τ| →
      ‖smoothDirichletSum M τ‖ ≤
        C₁ * M * Real.exp (-(π / 4) * |τ|) +
          C₂ * (1 + |τ|) ^ (1 / 2 : ℝ) * Real.log (2 + |τ|) := by
  obtain ⟨Ch, hCh, hdk0⟩ := exists_norm_diffKernel_im_le
  obtain ⟨Cζ, hCζ, hζ0⟩ := RiemannZeta.exists_norm_riemannZeta_im_le
  have hint_dom := ExplicitPrimeAbundancy.integrable_add_abs_pow_mul_exp_neg
    (by positivity : 0 < π / 4) zero_le_one 2
  set Idom : ℝ := ∫ v : ℝ, (|v| + 1) ^ 2 * Real.exp (-(π / 4) * |v|)
  have hIdom_nn : 0 ≤ Idom := integral_nonneg fun v ↦ by positivity
  set C₂ : ℝ := (2 * π)⁻¹ * (Ch * Cζ * 5 * Idom) + 1
  refine ⟨20, C₂, by norm_num, by positivity, fun M hM τ hτ ↦ ?_⟩
  have hM_pos : 0 < M := by linarith
  rw [smoothDirichletSum_contour_shift hM hτ]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_exp,
      show ((Real.log M : ℂ) * ((1 : ℂ) - (τ : ℂ) * I)).re = Real.log M by
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
          Complex.sub_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
          mul_zero, mul_one, zero_mul, sub_zero, zero_sub, mul_neg]; ring,
      Real.exp_log hM_pos]
    have hdk := norm_diffKernel_le_of_one_le_abs_im (x := 1) (v := -τ)
      (by norm_num) (by simpa using hτ)
    rw [show ((1 : ℝ) : ℂ) + ((-τ : ℝ) : ℂ) * I = (1 : ℂ) - (τ : ℂ) * I by push_cast; ring,
      abs_neg] at hdk
    calc M * ‖diffKernel ((1 : ℂ) - (τ : ℂ) * I)‖
        ≤ M * (20 * Real.exp (-(π / 4) * |τ|)) := mul_le_mul_of_nonneg_left hdk hM_pos.le
      _ = 20 * M * Real.exp (-(π / 4) * |τ|) := by ring
  · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    obtain ⟨hbd, hint_f⟩ := im_integrand_bound_and_integrable hCh hCζ hdk0 hζ0 M τ
    have hint_le : ‖∫ v : ℝ,
        Complex.exp ((Real.log M : ℂ) * ((v : ℂ) * I)) *
          diffKernel ((v : ℂ) * I) * riemannZeta (((v + τ : ℝ) : ℂ) * I)‖ ≤
        (Ch * Cζ * 5 * (1 + |τ|) ^ (1 / 2 : ℝ) * Real.log (2 + |τ|)) * Idom :=
      (norm_integral_le_integral_norm _).trans
        ((integral_mono hint_f.norm (hint_dom.const_mul _) hbd).trans_eq
          (MeasureTheory.integral_const_mul _ _))
    have hlog_nn : 0 ≤ Real.log (2 + |τ|) := Real.log_nonneg (by linarith [abs_nonneg τ])
    have h1 := mul_le_mul_of_nonneg_left hint_le (by positivity : (0 : ℝ) ≤ (2 * π)⁻¹)
    dsimp only [C₂]
    nlinarith [Real.rpow_nonneg (by positivity : 0 ≤ 1 + |τ|) (1 / 2 : ℝ)]

/-! ### 6. Halász duality and 1-well-spaced exponential sum -/

private lemma halasz_duality {M : ℕ} (hM : 1 ≤ M) (a : ℕ → ℂ) (S : Finset ℝ) {K : ℝ}
    (hK_nn : 0 ≤ K)
    (hK : ∀ t₁ ∈ S, ∑ t₂ ∈ S, ‖smoothDirichletSum (M : ℝ) (t₁ - t₂)‖ ≤ K) :
    ∑ t ∈ S, ‖∑ n ∈ Finset.Ioc M (2 * M), a n * ((n : ℂ) ^ (-(t : ℂ) * I))‖ ^ 2 ≤
      40 * K * ∑ n ∈ Finset.Ioc M (2 * M), ‖a n‖ ^ 2 := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  set L : ℝ := ∑ t ∈ S, ‖∑ n ∈ Finset.Ioc M (2 * M), a n * ((n : ℂ) ^ (-(t : ℂ) * I))‖ ^ 2
  set E : ℝ := ∑ n ∈ Finset.Ioc M (2 * M), ‖a n‖ ^ 2
  have hL_nn : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hE_nn : 0 ≤ E := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hL_nn with hL0 | hL_pos
  · rw [← hL0]; positivity
  set c : ℝ → ℂ := fun t ↦ conj (∑ n ∈ Finset.Ioc M (2 * M), a n * ((n : ℂ) ^ (-(t : ℂ) * I)))
  have hc_sq : ∑ t ∈ S, ‖c t‖ ^ 2 = L :=
    Finset.sum_congr rfl fun t _ ↦ by dsimp only [c]; rw [Complex.norm_conj]
  have hL_eq_norm :
      L = ‖∑ n ∈ Finset.Ioc M (2 * M), a n * ∑ t ∈ S, c t * ((n : ℂ) ^ (-(t : ℂ) * I))‖ := by
    have hsum_c : ((L : ℝ) : ℂ) =
        ∑ n ∈ Finset.Ioc M (2 * M), a n * ∑ t ∈ S, c t * ((n : ℂ) ^ (-(t : ℂ) * I)) := by
      calc ((L : ℝ) : ℂ)
          = ∑ t ∈ S, ((‖∑ n ∈ Finset.Ioc M (2 * M),
              a n * ((n : ℂ) ^ (-(t : ℂ) * I))‖ ^ 2 : ℝ) : ℂ) := by
            dsimp only [L]; push_cast; rfl
        _ = ∑ t ∈ S, c t * ∑ n ∈ Finset.Ioc M (2 * M), a n * ((n : ℂ) ^ (-(t : ℂ) * I)) :=
            Finset.sum_congr rfl fun t _ ↦ by
              dsimp only [c]; rw [Complex.conj_mul', Complex.ofReal_pow]
        _ = ∑ t ∈ S, ∑ n ∈ Finset.Ioc M (2 * M), c t * (a n * ((n : ℂ) ^ (-(t : ℂ) * I))) :=
            Finset.sum_congr rfl fun t _ ↦ Finset.mul_sum _ _ _
        _ = ∑ n ∈ Finset.Ioc M (2 * M), ∑ t ∈ S, c t * (a n * ((n : ℂ) ^ (-(t : ℂ) * I))) :=
            Finset.sum_comm
        _ = ∑ n ∈ Finset.Ioc M (2 * M), a n * ∑ t ∈ S, c t * ((n : ℂ) ^ (-(t : ℂ) * I)) :=
            Finset.sum_congr rfl fun n _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
    rw [← hsum_c, Complex.norm_real, Real.norm_of_nonneg hL_nn]
  have hL_le_sum :
      L ≤ ∑ n ∈ Finset.Ioc M (2 * M), ‖a n‖ * ‖∑ t ∈ S, c t * ((n : ℂ) ^ (-(t : ℂ) * I))‖ := by
    rw [hL_eq_norm]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ by rw [norm_mul])
  have hCS : L ^ 2 ≤ E * ∑ n ∈ Finset.Ioc M (2 * M),
      ‖∑ t ∈ S, c t * ((n : ℂ) ^ (-(t : ℂ) * I))‖ ^ 2 :=
    (pow_le_pow_left₀ hL_nn hL_le_sum 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  set G : ℕ → ℝ := fun k ↦
    smoothWeight (M : ℝ) (k + 1) * ‖∑ t ∈ S, c t * (((k + 1 : ℕ) : ℂ) ^ (-(t : ℂ) * I))‖ ^ 2
  have hG_nn : ∀ k : ℕ, 0 ≤ G k := fun k ↦
    mul_nonneg (smoothWeight_pos hM_pos (Nat.succ_pos k)).le (sq_nonneg _)
  have hG_sum : Summable G := by
    set B : ℝ := (∑ t ∈ S, ‖c t‖) ^ 2
    refine Summable.of_nonneg_of_le hG_nn (fun k ↦ ?_) ((summable_smoothWeight hM_pos).mul_right B)
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
      (smoothWeight_pos hM_pos (Nat.succ_pos k)).le
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ by
      rw [norm_mul, norm_nat_add_one_cpow_neg_mul_I, mul_one])
  have hwt_le :
      ∑ n ∈ Finset.Ioc M (2 * M), ‖∑ t ∈ S, c t * ((n : ℂ) ^ (-(t : ℂ) * I))‖ ^ 2 ≤
        40 * ∑' k : ℕ, G k := by
    have h1 : ∑ n ∈ Finset.Ioc M (2 * M), ‖∑ t ∈ S, c t * ((n : ℂ) ^ (-(t : ℂ) * I))‖ ^ 2 ≤
        40 * ∑ n ∈ Finset.Ioc M (2 * M),
          smoothWeight (M : ℝ) n * ‖∑ t ∈ S, c t * ((n : ℂ) ^ (-(t : ℂ) * I))‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hn' := Finset.mem_Ioc.mp hn
      have hw := one_div_forty_le_smoothWeight hM_pos (by exact_mod_cast hn'.1)
        (by exact_mod_cast hn'.2)
      nlinarith [sq_nonneg ‖∑ t ∈ S, c t * ((n : ℂ) ^ (-(t : ℂ) * I))‖]
    have hsub : Finset.Ioc M (2 * M) ⊆ (Finset.range (2 * M)).image (· + 1) := fun n hn ↦ by
      have hn' := Finset.mem_Ioc.mp hn
      exact Finset.mem_image.mpr ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩
    have h2 : ∑ n ∈ Finset.Ioc M (2 * M),
        smoothWeight (M : ℝ) n * ‖∑ t ∈ S, c t * ((n : ℂ) ^ (-(t : ℂ) * I))‖ ^ 2 ≤
        ∑' k : ℕ, G k :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ ↦ by
        rcases Finset.mem_image.mp hn with ⟨k, _, rfl⟩; exact hG_nn k).trans
        (by rw [Finset.sum_image (fun a _ b _ hab ↦ by omega)]
            exact hG_sum.sum_le_tsum (Finset.range (2 * M)) (fun k _ ↦ hG_nn k))
    linarith
  have htsum_G_le : ∑' k : ℕ, G k ≤ L * K := by
    have hterm_eq : ∀ k : ℕ, ((G k : ℝ) : ℂ) =
        ∑ t₁ ∈ S, ∑ t₂ ∈ S, c t₁ * conj (c t₂) *
          ((smoothWeight (M : ℝ) (k + 1) : ℂ) *
            (((k + 1 : ℕ) : ℂ) ^ (-((t₁ - t₂ : ℝ) : ℂ) * I))) := by
      intro k
      have hne : (((k + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      dsimp only [G]
      rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj',
        map_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
      rw [map_mul, conj_nat_add_one_cpow_neg_mul_I]
      have hcpow : (((k + 1 : ℕ) : ℂ) ^ (-(t₁ : ℂ) * I)) *
          (((k + 1 : ℕ) : ℂ) ^ (-((-t₂ : ℝ) : ℂ) * I)) =
          (((k + 1 : ℕ) : ℂ) ^ (-((t₁ - t₂ : ℝ) : ℂ) * I)) := by
        rw [← Complex.cpow_add _ _ hne]; congr 1; push_cast; ring
      linear_combination (smoothWeight (M : ℝ) (k + 1) : ℂ) * c t₁ * conj (c t₂) * hcpow
    have hcast_eq : ((∑' k : ℕ, G k : ℝ) : ℂ) =
        ∑ t₁ ∈ S, ∑ t₂ ∈ S, c t₁ * conj (c t₂) * smoothDirichletSum (M : ℝ) (t₁ - t₂) := by
      rw [Complex.ofReal_tsum]; simp_rw [hterm_eq]
      rw [Summable.tsum_finsetSum (fun t₁ _ ↦ summable_sum fun t₂ _ ↦
        (summable_smoothDirichletSum_term hM_pos (t₁ - t₂)).mul_left _)]
      refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
      rw [Summable.tsum_finsetSum (fun t₂ _ ↦
        (summable_smoothDirichletSum_term hM_pos (t₁ - t₂)).mul_left _)]
      exact Finset.sum_congr rfl fun t₂ _ ↦ by rw [tsum_mul_left, smoothDirichletSum]
    have h1 : ∑' k : ℕ, G k ≤
        ∑ t₁ ∈ S, ∑ t₂ ∈ S, ‖c t₁‖ * ‖c t₂‖ * ‖smoothDirichletSum (M : ℝ) (t₁ - t₂)‖ := by
      rw [← Real.norm_of_nonneg (tsum_nonneg hG_nn), ← Complex.norm_real, hcast_eq]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t₁ _ ↦ ?_)
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun t₂ _ ↦ by
        rw [norm_mul, norm_mul, Complex.norm_conj (c t₂)])
    have h2 : ∑ t₁ ∈ S, ∑ t₂ ∈ S, ‖c t₁‖ * ‖c t₂‖ * ‖smoothDirichletSum (M : ℝ) (t₁ - t₂)‖ ≤
        ∑ t₁ ∈ S, ‖c t₁‖ ^ 2 * ∑ t₂ ∈ S, ‖smoothDirichletSum (M : ℝ) (t₁ - t₂)‖ := by
      have ham : ∑ t₁ ∈ S, ∑ t₂ ∈ S, ‖c t₁‖ * ‖c t₂‖ * ‖smoothDirichletSum (M : ℝ) (t₁ - t₂)‖ ≤
          ∑ t₁ ∈ S, ∑ t₂ ∈ S,
            ((‖c t₁‖ ^ 2 / 2) * ‖smoothDirichletSum (M : ℝ) (t₁ - t₂)‖ +
              (‖c t₂‖ ^ 2 / 2) * ‖smoothDirichletSum (M : ℝ) (t₁ - t₂)‖) :=
        Finset.sum_le_sum fun t₁ _ ↦ Finset.sum_le_sum fun t₂ _ ↦ by
          nlinarith [sq_nonneg (‖c t₁‖ - ‖c t₂‖),
            norm_nonneg (smoothDirichletSum (M : ℝ) (t₁ - t₂))]
      refine ham.trans_eq ?_
      simp_rw [Finset.sum_add_distrib]
      have hsymm :
          ∑ t₁ ∈ S, ∑ t₂ ∈ S, (‖c t₂‖ ^ 2 / 2) * ‖smoothDirichletSum (M : ℝ) (t₁ - t₂)‖ =
            ∑ t₁ ∈ S, ∑ t₂ ∈ S, (‖c t₁‖ ^ 2 / 2) * ‖smoothDirichletSum (M : ℝ) (t₁ - t₂)‖ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t₁ _ ↦ Finset.sum_congr rfl fun t₂ _ ↦ by
          rw [show t₂ - t₁ = -(t₁ - t₂) by ring, norm_smoothDirichletSum_neg]
      rw [hsymm, ← two_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t₁ _ ↦ by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun t₂ _ ↦ by ring
    calc ∑' k : ℕ, G k
        ≤ ∑ t₁ ∈ S, ‖c t₁‖ ^ 2 * ∑ t₂ ∈ S, ‖smoothDirichletSum (M : ℝ) (t₁ - t₂)‖ := h1.trans h2
      _ ≤ ∑ t₁ ∈ S, ‖c t₁‖ ^ 2 * K :=
          Finset.sum_le_sum fun t₁ ht₁ ↦ mul_le_mul_of_nonneg_left (hK t₁ ht₁) (sq_nonneg _)
      _ = L * K := by rw [← Finset.sum_mul, hc_sq]
  nlinarith [mul_le_mul_of_nonneg_left hwt_le hE_nn,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htsum_G_le (by norm_num : (0 : ℝ) ≤ 40))
      hE_nn]

private lemma sum_exp_neg_one_side {S : Finset ℝ} (t₁ : ℝ) (c : ℝ) (hc : 0 < c)
    (hsep : ∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|)
    (hpos : ∀ t ∈ S, t₁ < t) :
    ∑ t ∈ S, Real.exp (-c * (t - t₁)) ≤ (1 - Real.exp (-c))⁻¹ := by
  classical
  set r : ℝ := Real.exp (-c)
  have hr_nn : 0 ≤ r := (Real.exp_pos _).le
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1 : ∑ t ∈ S, Real.exp (-c * (t - t₁)) ≤ ∑ t ∈ S, r ^ ⌊t - t₁⌋₊ := by
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have hfl : (⌊t - t₁⌋₊ : ℝ) ≤ t - t₁ := Nat.floor_le (by linarith [hpos t ht])
    have hexp : Real.exp (-c * (⌊t - t₁⌋₊ : ℝ)) = r ^ ⌊t - t₁⌋₊ := by
      dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [← hexp]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hinj : Set.InjOn (fun t : ℝ ↦ ⌊t - t₁⌋₊) (S : Set ℝ) := by
    intro a ha b hb hab
    dsimp only at hab
    by_contra hne
    have hsep' := hsep a ha b hb hne
    have ha_lo := Nat.floor_le (by linarith [hpos a ha] : 0 ≤ a - t₁)
    have ha_hi := Nat.lt_floor_add_one (a - t₁)
    have hb_lo := Nat.floor_le (by linarith [hpos b hb] : 0 ≤ b - t₁)
    have hb_hi := Nat.lt_floor_add_one (b - t₁)
    rw [hab] at ha_lo ha_hi
    have hlt : |a - b| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  have h2 : ∑ t ∈ S, r ^ ⌊t - t₁⌋₊ = ∑ k ∈ S.image (fun t ↦ ⌊t - t₁⌋₊), r ^ k :=
    (Finset.sum_image (fun a ha b hb h ↦ hinj ha hb h)).symm
  have h3 : ∑ k ∈ S.image (fun t ↦ ⌊t - t₁⌋₊), r ^ k ≤ ∑' k : ℕ, r ^ k :=
    (summable_geometric_of_lt_one hr_nn hr_lt).sum_le_tsum _ (fun k _ ↦ pow_nonneg hr_nn k)
  rw [tsum_geometric_of_lt_one hr_nn hr_lt] at h3
  linarith

private lemma sum_exp_neg_well_spaced {S : Finset ℝ} {t₁ : ℝ} (c : ℝ) (hc : 0 < c)
    (hsep : ∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) :
    ∑ t₂ ∈ S.erase t₁, Real.exp (-c * |t₁ - t₂|) ≤ 2 * (1 - Real.exp (-c))⁻¹ := by
  classical
  set S_pos : Finset ℝ := (S.erase t₁).filter (fun t₂ ↦ t₁ < t₂)
  set S_neg : Finset ℝ := (S.erase t₁).filter (fun t₂ ↦ t₂ < t₁)
  have hdisj : Disjoint S_pos S_neg := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    linarith [(Finset.mem_filter.mp ht1).2, (Finset.mem_filter.mp ht2).2]
  have hunion : S.erase t₁ = S_pos ∪ S_neg := by
    ext t
    simp only [S_pos, S_neg, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · intro ⟨hne, ht⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨⟨hne, ht⟩, hlt⟩
      · exact Or.inl ⟨⟨hne, ht⟩, hgt⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  rw [hunion, Finset.sum_union hdisj]
  have h1 : ∑ t₂ ∈ S_pos, Real.exp (-c * |t₁ - t₂|) ≤ (1 - Real.exp (-c))⁻¹ := by
    have heq : ∑ t₂ ∈ S_pos, Real.exp (-c * |t₁ - t₂|) =
        ∑ t₂ ∈ S_pos, Real.exp (-c * (t₂ - t₁)) :=
      Finset.sum_congr rfl fun t₂ ht₂ ↦ by
        rw [abs_of_neg (by linarith [(Finset.mem_filter.mp ht₂).2]), neg_sub]
    rw [heq]
    exact sum_exp_neg_one_side t₁ c hc
      (fun t ht t' ht' hne ↦ hsep t (Finset.mem_of_mem_erase (Finset.mem_filter.mp ht).1)
        t' (Finset.mem_of_mem_erase (Finset.mem_filter.mp ht').1) hne)
      (fun t ht ↦ (Finset.mem_filter.mp ht).2)
  have h2 : ∑ t₂ ∈ S_neg, Real.exp (-c * |t₁ - t₂|) ≤ (1 - Real.exp (-c))⁻¹ := by
    set S_neg' : Finset ℝ := S_neg.image (fun t ↦ -t)
    have heq : ∑ t₂ ∈ S_neg, Real.exp (-c * |t₁ - t₂|) =
        ∑ u ∈ S_neg', Real.exp (-c * (u - (-t₁))) := by
      dsimp only [S_neg']
      rw [Finset.sum_image (fun a _ b _ hab ↦ by linarith)]
      refine Finset.sum_congr rfl fun t₂ ht₂ ↦ ?_
      rw [abs_of_pos (by linarith [(Finset.mem_filter.mp ht₂).2])]; congr 1; ring
    rw [heq]
    refine sum_exp_neg_one_side (-t₁) c hc ?_ ?_
    · intro u hu u' hu' hne
      rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hu' with ⟨b, hb, rfl⟩
      have h := hsep a (Finset.mem_of_mem_erase (Finset.mem_filter.mp ha).1)
        b (Finset.mem_of_mem_erase (Finset.mem_filter.mp hb).1) (fun h ↦ hne (by rw [h]))
      rwa [show -a - -b = -(a - b) by ring, abs_neg]
    · intro u hu
      rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
      linarith [(Finset.mem_filter.mp ha).2]
  linarith

/-! ### 7. Main Halász–Montgomery large-values theorems -/

/-- **Halász–Montgomery large-values inequality** for dyadic Dirichlet polynomials on
`Finset.Ioc M (2 * M)` at $1$-well-spaced points in $[-T, T]$. -/
theorem exists_halasz_montgomery_large_values :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 1 ≤ M → ∀ (T : ℝ), 1 ≤ T →
      ∀ (a : ℕ → ℂ), ∀ (S : Finset ℝ),
        (∀ t ∈ S, |t| ≤ T) →
        (∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
        ∑ t ∈ S, ‖∑ n ∈ Finset.Ioc M (2 * M), a n * ((n : ℂ) ^ (-(t : ℂ) * I))‖ ^ 2 ≤
          C * ((M : ℝ) + (S.card : ℝ) * (1 + T) ^ (1 / 2 : ℝ) * Real.log (2 + T)) *
            ∑ n ∈ Finset.Ioc M (2 * M), ‖a n‖ ^ 2 := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hH_bd⟩ := exists_norm_smoothDirichletSum_le
  set E_inv : ℝ := (1 - Real.exp (-(π / 4)))⁻¹
  have hE_inv_pos : 0 < E_inv := by
    dsimp only [E_inv]
    refine inv_pos.mpr ?_
    linarith [Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos] : -(π / 4) < 0)]
  set C₀ : ℝ := max (4 + 2 * C₁ * E_inv) (4 * C₂)
  refine ⟨40 * C₀, by positivity, fun M hM T hT a S hS_bd hS_sep ↦ ?_⟩
  classical
  have hM_real : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
  set K : ℝ := C₀ * ((M : ℝ) + (S.card : ℝ) * (1 + T) ^ (1 / 2 : ℝ) * Real.log (2 + T))
  have hlogT_nn : 0 ≤ Real.log (2 + T) := Real.log_nonneg (by linarith)
  have hK_nn : 0 ≤ K := by positivity
  have hK : ∀ t₁ ∈ S, ∑ t₂ ∈ S, ‖smoothDirichletSum (M : ℝ) (t₁ - t₂)‖ ≤ K := by
    intro t₁ ht₁
    rw [← Finset.add_sum_erase S _ ht₁, sub_self]
    have hdiag := norm_smoothDirichletSum_zero_le hM
    have hoff : ∑ t₂ ∈ S.erase t₁, ‖smoothDirichletSum (M : ℝ) (t₁ - t₂)‖ ≤
        (2 * C₁ * E_inv) * (M : ℝ) +
          (4 * C₂) * ((S.card : ℝ) * (1 + T) ^ (1 / 2 : ℝ) * Real.log (2 + T)) := by
      have hterm : ∑ t₂ ∈ S.erase t₁, ‖smoothDirichletSum (M : ℝ) (t₁ - t₂)‖ ≤
          ∑ t₂ ∈ S.erase t₁,
            (C₁ * (M : ℝ) * Real.exp (-(π / 4) * |t₁ - t₂|) +
              C₂ * (1 + |t₁ - t₂|) ^ (1 / 2 : ℝ) * Real.log (2 + |t₁ - t₂|)) :=
        Finset.sum_le_sum fun t₂ ht₂ ↦
          hH_bd (M : ℝ) hM_real (t₁ - t₂)
            (hS_sep t₁ ht₁ t₂ (Finset.mem_of_mem_erase ht₂) (Finset.mem_erase.mp ht₂).1.symm)
      rw [Finset.sum_add_distrib] at hterm
      refine hterm.trans (add_le_add ?_ ?_)
      · rw [← Finset.mul_sum]
        have hexp := sum_exp_neg_well_spaced (S := S) (t₁ := t₁) (π / 4) (by positivity) hS_sep
        calc C₁ * (M : ℝ) * ∑ t₂ ∈ S.erase t₁, Real.exp (-(π / 4) * |t₁ - t₂|)
            ≤ C₁ * (M : ℝ) * (2 * E_inv) := mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = (2 * C₁ * E_inv) * (M : ℝ) := by ring
      · have hpt : ∀ t₂ ∈ S.erase t₁,
            C₂ * (1 + |t₁ - t₂|) ^ (1 / 2 : ℝ) * Real.log (2 + |t₁ - t₂|) ≤
              4 * C₂ * ((1 + T) ^ (1 / 2 : ℝ) * Real.log (2 + T)) := by
          intro t₂ ht₂
          have hdiff_le : |t₁ - t₂| ≤ 2 * T := by
            linarith [abs_sub t₁ t₂, hS_bd t₁ ht₁, hS_bd t₂ (Finset.mem_of_mem_erase ht₂)]
          have hpow : (1 + |t₁ - t₂|) ^ (1 / 2 : ℝ) ≤ 2 * (1 + T) ^ (1 / 2 : ℝ) := by
            calc (1 + |t₁ - t₂|) ^ (1 / 2 : ℝ)
                ≤ (2 * (1 + T)) ^ (1 / 2 : ℝ) :=
                  Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
              _ = (2 : ℝ) ^ (1 / 2 : ℝ) * (1 + T) ^ (1 / 2 : ℝ) :=
                  Real.mul_rpow zero_le_two (by positivity)
              _ ≤ 2 * (1 + T) ^ (1 / 2 : ℝ) := by
                  gcongr
                  exact (Real.rpow_le_rpow_of_exponent_le one_le_two
                    (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 2)
          have hlog : Real.log (2 + |t₁ - t₂|) ≤ 2 * Real.log (2 + T) := by
            calc Real.log (2 + |t₁ - t₂|)
                ≤ Real.log ((2 + T) ^ 2) := Real.log_le_log (by positivity) (by nlinarith)
              _ = 2 * Real.log (2 + T) := by rw [Real.log_pow]; norm_num
          have hlog_nn : 0 ≤ Real.log (2 + |t₁ - t₂|) :=
            Real.log_nonneg (by linarith [abs_nonneg (t₁ - t₂)])
          calc C₂ * (1 + |t₁ - t₂|) ^ (1 / 2 : ℝ) * Real.log (2 + |t₁ - t₂|)
              ≤ C₂ * (2 * (1 + T) ^ (1 / 2 : ℝ)) * (2 * Real.log (2 + T)) := by gcongr
            _ = 4 * C₂ * ((1 + T) ^ (1 / 2 : ℝ) * Real.log (2 + T)) := by ring
        calc ∑ t₂ ∈ S.erase t₁,
              C₂ * (1 + |t₁ - t₂|) ^ (1 / 2 : ℝ) * Real.log (2 + |t₁ - t₂|)
            ≤ ∑ _t₂ ∈ S.erase t₁, 4 * C₂ * ((1 + T) ^ (1 / 2 : ℝ) * Real.log (2 + T)) :=
              Finset.sum_le_sum hpt
          _ = ((S.erase t₁).card : ℝ) * (4 * C₂ * ((1 + T) ^ (1 / 2 : ℝ) * Real.log (2 + T))) := by
              simp
          _ ≤ (S.card : ℝ) * (4 * C₂ * ((1 + T) ^ (1 / 2 : ℝ) * Real.log (2 + T))) := by
              gcongr; exact Finset.erase_subset t₁ S
          _ = (4 * C₂) * ((S.card : ℝ) * (1 + T) ^ (1 / 2 : ℝ) * Real.log (2 + T)) := by ring
    have hC0_1 : 4 + 2 * C₁ * E_inv ≤ C₀ := le_max_left _ _
    have hC0_2 : 4 * C₂ ≤ C₀ := le_max_right _ _
    have hR_nn : 0 ≤ (S.card : ℝ) * (1 + T) ^ (1 / 2 : ℝ) * Real.log (2 + T) := by positivity
    dsimp only [K]; nlinarith
  simpa only [K, mul_assoc] using halasz_duality hM a S hK_nn hK

/-- Halász–Montgomery large-values inequality on `Finset.Ioc M (4 * M)`, obtained by splitting
`Ioc M (4 * M)` into `Ioc M (2 * M)` and `Ioc (2 * M) (4 * M)`. -/
theorem exists_halasz_montgomery_Ioc_four :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 1 ≤ M → ∀ (T : ℝ), 1 ≤ T →
      ∀ (a : ℕ → ℂ), ∀ (S : Finset ℝ),
        (∀ t ∈ S, |t| ≤ T) →
        (∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
        ∑ t ∈ S, ‖∑ n ∈ Finset.Ioc M (4 * M), a n * ((n : ℂ) ^ (-(t : ℂ) * I))‖ ^ 2 ≤
          C * ((M : ℝ) + (S.card : ℝ) * (1 + T) ^ (1 / 2 : ℝ) * Real.log (2 + T)) *
            ∑ n ∈ Finset.Ioc M (4 * M), ‖a n‖ ^ 2 := by
  obtain ⟨C, hC, hHM⟩ := exists_halasz_montgomery_large_values
  refine ⟨4 * C, by positivity, fun M hM T hT a S hS_bd hS_sep ↦ ?_⟩
  have hdisj : Disjoint (Finset.Ioc M (2 * M)) (Finset.Ioc (2 * M) (4 * M)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      have := (Finset.mem_Ioc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
  have hunion : Finset.Ioc M (4 * M) = Finset.Ioc M (2 * M) ∪ Finset.Ioc (2 * M) (4 * M) := by
    ext n; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
  set R : ℝ := (S.card : ℝ) * (1 + T) ^ (1 / 2 : ℝ) * Real.log (2 + T)
  have hR_nn : 0 ≤ R := by
    have : 0 ≤ Real.log (2 + T) := Real.log_nonneg (by linarith); positivity
  have hsplit :
      ∑ t ∈ S, ‖∑ n ∈ Finset.Ioc M (4 * M), a n * ((n : ℂ) ^ (-(t : ℂ) * I))‖ ^ 2 ≤
        2 * ∑ t ∈ S, ‖∑ n ∈ Finset.Ioc M (2 * M), a n * ((n : ℂ) ^ (-(t : ℂ) * I))‖ ^ 2 +
        2 * ∑ t ∈ S, ‖∑ n ∈ Finset.Ioc (2 * M) (4 * M), a n * ((n : ℂ) ^ (-(t : ℂ) * I))‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    rw [hunion, Finset.sum_union hdisj]
    set x := ∑ n ∈ Finset.Ioc M (2 * M), a n * ((n : ℂ) ^ (-(t : ℂ) * I))
    set y := ∑ n ∈ Finset.Ioc (2 * M) (4 * M), a n * ((n : ℂ) ^ (-(t : ℂ) * I))
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2).trans
      (by nlinarith [sq_nonneg (‖x‖ - ‖y‖)])
  have h1 := hHM M hM T hT a S hS_bd hS_sep
  have h2 := hHM (2 * M) (by omega) T hT a S hS_bd hS_sep
  rw [show 2 * (2 * M) = 4 * M by ring, Nat.cast_mul, Nat.cast_ofNat] at h2
  have hE1_nn : 0 ≤ ∑ n ∈ Finset.Ioc M (2 * M), ‖a n‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hE2_nn : 0 ≤ ∑ n ∈ Finset.Ioc (2 * M) (4 * M), ‖a n‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine hsplit.trans ?_
  rw [hunion, Finset.sum_union hdisj]
  nlinarith [mul_nonneg hC.le (add_nonneg (Nat.cast_nonneg M) hR_nn),
    mul_nonneg hC.le hR_nn]

/-- $n^{-1 - it}$-normalized Halász–Montgomery large-values inequality on `Finset.Ioc M (4 * M)`. -/
theorem exists_halasz_montgomery_dyadic_unit :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 1 ≤ M → ∀ (T : ℝ), 1 ≤ T →
      ∀ (b : ℕ → ℂ), ∀ (S : Finset ℝ),
        (∀ t ∈ S, |t| ≤ T) →
        (∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
        ∑ t ∈ S, ‖∑ n ∈ Finset.Ioc M (4 * M),
            b n * ((n : ℂ) ^ (-(1 : ℂ) - (t : ℂ) * I))‖ ^ 2 ≤
          C * (1 + (S.card : ℝ) * (1 + T) ^ (1 / 2 : ℝ) * Real.log (2 + T) / (M : ℝ)) *
            (1 / (M : ℝ)) * ∑ n ∈ Finset.Ioc M (4 * M), ‖b n‖ ^ 2 := by
  obtain ⟨C, hC, hHM4⟩ := exists_halasz_montgomery_Ioc_four
  refine ⟨C, hC, fun M hM T hT b S hS_bd hS_sep ↦ ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  set a : ℕ → ℂ := fun n ↦ b n * ((n : ℂ) ^ (-(1 : ℂ)))
  have hrew : ∀ t ∈ S,
      ∑ n ∈ Finset.Ioc M (4 * M), b n * ((n : ℂ) ^ (-(1 : ℂ) - (t : ℂ) * I)) =
        ∑ n ∈ Finset.Ioc M (4 * M), a n * ((n : ℂ) ^ (-(t : ℂ) * I)) := by
    intro t _
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Ioc.mp hn).1; omega)
    dsimp only [a]; rw [mul_assoc, ← Complex.cpow_add _ _ hn_ne]; congr 2; ring
  rw [Finset.sum_congr rfl fun t ht ↦ by rw [hrew t ht]]
  have hbd := hHM4 M hM T hT a S hS_bd hS_sep
  have ha_le :
      ∑ n ∈ Finset.Ioc M (4 * M), ‖a n‖ ^ 2 ≤
        (1 / (M : ℝ) ^ 2) * ∑ n ∈ Finset.Ioc M (4 * M), ‖b n‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn_gt : (M : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (Finset.mem_Ioc.mp hn).1
    dsimp only [a]
    rw [norm_mul, Complex.cpow_neg, Complex.cpow_one, norm_inv, Complex.norm_natCast, mul_pow,
      inv_pow, one_div, mul_comm ((M : ℝ) ^ 2)⁻¹]
    exact mul_le_mul_of_nonneg_left
      (inv_anti₀ (sq_pos_of_pos hM_pos) (sq_le_sq' (by linarith) hn_gt.le)) (sq_nonneg _)
  have hlogT_nn : 0 ≤ Real.log (2 + T) := Real.log_nonneg (by linarith)
  have hfactor_nn : 0 ≤ C * ((M : ℝ) + (S.card : ℝ) * (1 + T) ^ (1 / 2 : ℝ) * Real.log (2 + T)) :=
    by positivity
  refine hbd.trans ?_
  calc C * ((M : ℝ) + (S.card : ℝ) * (1 + T) ^ (1 / 2 : ℝ) * Real.log (2 + T)) *
        ∑ n ∈ Finset.Ioc M (4 * M), ‖a n‖ ^ 2
      ≤ C * ((M : ℝ) + (S.card : ℝ) * (1 + T) ^ (1 / 2 : ℝ) * Real.log (2 + T)) *
          ((1 / (M : ℝ) ^ 2) * ∑ n ∈ Finset.Ioc M (4 * M), ‖b n‖ ^ 2) :=
        mul_le_mul_of_nonneg_left ha_le hfactor_nn
    _ = C * (1 + (S.card : ℝ) * (1 + T) ^ (1 / 2 : ℝ) * Real.log (2 + T) / (M : ℝ)) *
          (1 / (M : ℝ)) * ∑ n ∈ Finset.Ioc M (4 * M), ‖b n‖ ^ 2 := by
        field_simp [hM_pos.ne']

end

end

end PaperLib.Pretentious
