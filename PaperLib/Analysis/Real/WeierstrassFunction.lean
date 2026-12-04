/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Classical Weierstrass Cosine Function, Hölder Regularity, and Nowhere Differentiability

This module develops the classical Weierstrass cosine series
$$W_{\lambda, b}(x) = \sum_{k=0}^{\infty} \lambda^k \cos(2\pi b^k x)$$
for parameters $\lambda \in \mathbb{R}$ and $b \in \mathbb{N}$, together with its partial sums,
uniform convergence, continuity, boundedness, periodicity, exact Hölder exponent
$\gamma = -\log \lambda / \log b$, Hausdorff dimension upper bound $2 + \log \lambda / \log b$
for the graph over $[0, 1]$, and Weierstrass's 1872 nowhere-differentiability theorem for odd
frequencies satisfying $\lambda b > 1 + 3\pi / 2$.

## Main declarations

* `Real.weierstrassCos`, `Real.weierstrassCosPartial`: the Weierstrass cosine function and its
  finite partial sums, with `Real.weierstrassCos_def`, `Real.weierstrassCos_apply`,
  `Real.weierstrassCosPartial_def`, and `Real.weierstrassCosPartial_apply`.
* `Real.summable_weierstrassCos`, `Real.tendstoUniformly_weierstrassCosPartial`,
  `Real.continuous_weierstrassCos`, `Real.abs_weierstrassCos_le`: termwise summability, uniform
  convergence of partial sums, global continuity, and uniform bound `(1 - |lam|)⁻¹` for
  `|lam| < 1`.
* `Real.weierstrassCos_neg`, `Real.weierstrassCos_add_one`, `Real.weierstrassCos_periodic`,
  `Real.weierstrassCos_add_half_of_odd`: evenness, unit periodicity, and half-period
  antiperiodicity for odd `b`.
* `Real.holderWith_weierstrassCos`, `Real.hausdorffMeasure_graph_weierstrassCos_lt_top`,
  `Real.dimH_graph_weierstrassCos_le`: global Hölder continuity with exponent
  `-Real.log lam / Real.log b` and upper bound `2 + Real.log lam / Real.log b < 2` on the
  Hausdorff dimension of the graph over `[0, 1]` when `2 ≤ b`, `b⁻¹ < lam`, and `lam < 1`.
* `Real.not_differentiableAt_weierstrassCos`: nowhere differentiability of `weierstrassCos lam b`
  when `Odd b`, `0 < lam`, `lam < 1`, and `1 + 3 * Real.pi / 2 < lam * b`.
-/

public section

open Filter MeasureTheory Set
open scoped MeasureTheory NNReal ENNReal Topology

namespace Real

/-! ### Definition and partial sums -/

/-- The classical Weierstrass cosine function
`∑' k : ℕ, lam ^ k * Real.cos (2 * Real.pi * (b : ℝ) ^ k * x)`. -/
noncomputable def weierstrassCos (lam : ℝ) (b : ℕ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, lam ^ k * Real.cos (2 * Real.pi * (b : ℝ) ^ k * x)

/-- Unapplied definitional equality for `Real.weierstrassCos`. -/
theorem weierstrassCos_def (lam : ℝ) (b : ℕ) :
    weierstrassCos lam b = fun x ↦
      ∑' k : ℕ, lam ^ k * Real.cos (2 * Real.pi * (b : ℝ) ^ k * x) := by
  rfl

@[simp]
theorem weierstrassCos_apply (lam : ℝ) (b : ℕ) (x : ℝ) :
    weierstrassCos lam b x =
      ∑' k : ℕ, lam ^ k * Real.cos (2 * Real.pi * (b : ℝ) ^ k * x) := by
  rfl

/-- The `N`-th partial sum of the Weierstrass cosine series. -/
noncomputable def weierstrassCosPartial (lam : ℝ) (b N : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, lam ^ k * Real.cos (2 * Real.pi * (b : ℝ) ^ k * x)

/-- Unapplied definitional equality for `Real.weierstrassCosPartial`. -/
theorem weierstrassCosPartial_def (lam : ℝ) (b N : ℕ) :
    weierstrassCosPartial lam b N = fun x ↦
      ∑ k ∈ Finset.range N, lam ^ k * Real.cos (2 * Real.pi * (b : ℝ) ^ k * x) := by
  rfl

@[simp]
theorem weierstrassCosPartial_apply (lam : ℝ) (b N : ℕ) (x : ℝ) :
    weierstrassCosPartial lam b N x =
      ∑ k ∈ Finset.range N, lam ^ k * Real.cos (2 * Real.pi * (b : ℝ) ^ k * x) := by
  rfl

/-- The zeroth partial sum of the Weierstrass cosine series vanishes identically. -/
theorem weierstrassCosPartial_zero (lam : ℝ) (b : ℕ) (x : ℝ) :
    weierstrassCosPartial lam b 0 x = 0 := by
  simp

/-- Inductive step for partial sums of the Weierstrass cosine series over `Finset.range`. -/
theorem weierstrassCosPartial_succ (lam : ℝ) (b N : ℕ) (x : ℝ) :
    weierstrassCosPartial lam b (N + 1) x =
      weierstrassCosPartial lam b N x + lam ^ N * Real.cos (2 * Real.pi * (b : ℝ) ^ N * x) := by
  simp [Finset.sum_range_succ]

/-- Each partial sum of the Weierstrass cosine series is continuous on `ℝ`. -/
theorem continuous_weierstrassCosPartial (lam : ℝ) (b N : ℕ) :
    Continuous (weierstrassCosPartial lam b N) := by
  rw [weierstrassCosPartial_def]
  fun_prop

/-! ### Summability, uniform convergence, continuity, boundedness, and periodicity -/

private lemma abs_weierstrass_term_le (lam : ℝ) (b k : ℕ) (x : ℝ) :
    |lam ^ k * Real.cos (2 * Real.pi * (b : ℝ) ^ k * x)| ≤ |lam| ^ k := by
  rw [abs_mul, abs_pow]
  exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg lam) k) (Real.abs_cos_le_one _)

/-- Termwise summability of the Weierstrass cosine series whenever `|lam| < 1`. -/
theorem summable_weierstrassCos {lam : ℝ} (hlam : |lam| < 1) (b : ℕ) (x : ℝ) :
    Summable fun k : ℕ ↦ lam ^ k * Real.cos (2 * Real.pi * (b : ℝ) ^ k * x) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg lam) hlam) fun k ↦ ?_
  simpa [Real.norm_eq_abs] using abs_weierstrass_term_le lam b k x

/-- `HasSum` formulation of the Weierstrass cosine series for `|lam| < 1`. -/
theorem hasSum_weierstrassCos {lam : ℝ} (hlam : |lam| < 1) (b : ℕ) (x : ℝ) :
    HasSum (fun k : ℕ ↦ lam ^ k * Real.cos (2 * Real.pi * (b : ℝ) ^ k * x))
      (weierstrassCos lam b x) :=
  (summable_weierstrassCos hlam b x).hasSum

/-- Pointwise convergence of the partial sums of the Weierstrass cosine series. -/
theorem tendsto_weierstrassCosPartial {lam : ℝ} (hlam : |lam| < 1) (b : ℕ) (x : ℝ) :
    Tendsto (fun N ↦ weierstrassCosPartial lam b N x) atTop (𝓝 (weierstrassCos lam b x)) := by
  simpa [weierstrassCosPartial_apply, weierstrassCos_apply] using
    (hasSum_weierstrassCos hlam b x).tendsto_sum_nat

/-- Uniform tail estimate for the partial sums of the Weierstrass cosine series. -/
theorem abs_weierstrassCos_sub_partial_le {lam : ℝ} (hlam : |lam| < 1) (b N : ℕ) (x : ℝ) :
    |weierstrassCos lam b x - weierstrassCosPartial lam b N x| ≤ |lam| ^ N / (1 - |lam|) := by
  let f : ℕ → ℝ := fun k ↦ lam ^ k * Real.cos (2 * Real.pi * (b : ℝ) ^ k * x)
  have hf : Summable f := summable_weierstrassCos hlam b x
  have hdiff : weierstrassCos lam b x - weierstrassCosPartial lam b N x = ∑' k, f (k + N) := by
    rw [weierstrassCos_apply, weierstrassCosPartial_apply]
    linarith [Summable.sum_add_tsum_nat_add N hf]
  have hf_shift : Summable fun k ↦ ‖f (k + N)‖ := ((summable_nat_add_iff N).2 hf).norm
  have hgeom : Summable fun k : ℕ ↦ |lam| ^ N * |lam| ^ k :=
    (summable_geometric_of_lt_one (abs_nonneg lam) hlam).mul_left (|lam| ^ N)
  have hbound : ∑' k : ℕ, |f (k + N)| ≤ ∑' k : ℕ, |lam| ^ N * |lam| ^ k := by
    refine Summable.tsum_le_tsum (fun k ↦ ?_) ((summable_nat_add_iff N).2 hf.abs) hgeom
    exact (abs_weierstrass_term_le lam b (k + N) x).trans_eq (by rw [pow_add, mul_comm])
  calc
    |weierstrassCos lam b x - weierstrassCosPartial lam b N x|
        = ‖∑' k, f (k + N)‖ := by rw [hdiff, Real.norm_eq_abs]
    _ ≤ ∑' k, ‖f (k + N)‖ := norm_tsum_le_tsum_norm hf_shift
    _ = ∑' k, |f (k + N)| := by simp [Real.norm_eq_abs]
    _ ≤ ∑' k, |lam| ^ N * |lam| ^ k := hbound
    _ = |lam| ^ N / (1 - |lam|) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (abs_nonneg lam) hlam, div_eq_mul_inv]

/-- Uniform convergence of the partial sums of the Weierstrass cosine series on `ℝ`. -/
theorem tendstoUniformly_weierstrassCosPartial {lam : ℝ} (hlam : |lam| < 1) (b : ℕ) :
    TendstoUniformly (weierstrassCosPartial lam b) (weierstrassCos lam b) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have htend : Tendsto (fun N : ℕ ↦ |lam| ^ N / (1 - |lam|)) atTop (𝓝 0) := by
    simpa [zero_div] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg lam) hlam).div_const (1 - |lam|)
  filter_upwards [htend (Iio_mem_nhds hε)] with N hN x
  rw [Real.dist_eq]
  exact (abs_weierstrassCos_sub_partial_le hlam b N x).trans_lt hN

/-- Global continuity of the Weierstrass cosine function for `|lam| < 1`. -/
theorem continuous_weierstrassCos {lam : ℝ} (hlam : |lam| < 1) (b : ℕ) :
    Continuous (weierstrassCos lam b) :=
  (tendstoUniformly_weierstrassCosPartial hlam b).continuous
    (Frequently.of_forall fun N ↦ continuous_weierstrassCosPartial lam b N)

/-- Global uniform bound `|weierstrassCos lam b x| ≤ (1 - |lam|)⁻¹` for `|lam| < 1`. -/
theorem abs_weierstrassCos_le {lam : ℝ} (hlam : |lam| < 1) (b : ℕ) (x : ℝ) :
    |weierstrassCos lam b x| ≤ (1 - |lam|)⁻¹ := by
  simpa [weierstrassCosPartial_zero, pow_zero, one_div] using
    abs_weierstrassCos_sub_partial_le hlam b 0 x

/-- Evenness of the Weierstrass cosine function. -/
theorem weierstrassCos_neg (lam : ℝ) (b : ℕ) (x : ℝ) :
    weierstrassCos lam b (-x) = weierstrassCos lam b x := by
  simp only [weierstrassCos_apply, mul_neg, Real.cos_neg]

/-- Unit shift invariance of the Weierstrass cosine function for every natural frequency `b`. -/
theorem weierstrassCos_add_one (lam : ℝ) (b : ℕ) (x : ℝ) :
    weierstrassCos lam b (x + 1) = weierstrassCos lam b x := by
  simp only [weierstrassCos_apply]
  refine tsum_congr fun k ↦ ?_
  have harg : 2 * Real.pi * (b : ℝ) ^ k * (x + 1) =
      2 * Real.pi * (b : ℝ) ^ k * x + ((b ^ k : ℕ) : ℝ) * (2 * Real.pi) := by
    push_cast; ring
  rw [harg, Real.cos_add_nat_mul_two_pi]

/-- Unit periodicity of `weierstrassCos lam b`. -/
theorem weierstrassCos_periodic (lam : ℝ) (b : ℕ) : Function.Periodic (weierstrassCos lam b) 1 :=
  weierstrassCos_add_one lam b

/-- Half-period antiperiodicity of the Weierstrass cosine function for odd `b`. -/
theorem weierstrassCos_add_half_of_odd {b : ℕ} (hb : Odd b) (lam x : ℝ) :
    weierstrassCos lam b (x + 1 / 2) = -weierstrassCos lam b x := by
  simp only [weierstrassCos_apply, ← tsum_neg]
  refine tsum_congr fun k ↦ ?_
  rcases hb.pow (n := k) with ⟨m, hm⟩
  have hpow : (b : ℝ) ^ k = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
  have harg : 2 * Real.pi * (b : ℝ) ^ k * (x + 1 / 2) =
      (2 * Real.pi * (b : ℝ) ^ k * x + (m : ℝ) * (2 * Real.pi)) + Real.pi := by
    calc
      2 * Real.pi * (b : ℝ) ^ k * (x + 1 / 2)
          = 2 * Real.pi * (b : ℝ) ^ k * x + Real.pi * (b : ℝ) ^ k := by ring
      _ = 2 * Real.pi * (b : ℝ) ^ k * x + Real.pi * (2 * (m : ℝ) + 1) := by rw [hpow]
      _ = (2 * Real.pi * (b : ℝ) ^ k * x + (m : ℝ) * (2 * Real.pi)) + Real.pi := by ring
  rw [harg, Real.cos_add_pi, Real.cos_add_nat_mul_two_pi]
  ring

/-! ### Hölder regularity and Hausdorff dimension upper bound -/

private lemma one_lt_cast_of_two_le {b : ℕ} (hb : 2 ≤ b) : (1 : ℝ) < (b : ℝ) := by
  exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hb)

private lemma log_base_pos {b : ℕ} (hb : 2 ≤ b) : 0 < Real.log (b : ℝ) :=
  Real.log_pos (one_lt_cast_of_two_le hb)

private lemma lam_pos_of_inv_lt {lam : ℝ} {b : ℕ} (hb : 2 ≤ b)
    (hlam_lo : (b : ℝ)⁻¹ < lam) : 0 < lam :=
  lt_trans (inv_pos.mpr (lt_trans zero_lt_one (one_lt_cast_of_two_le hb))) hlam_lo

private lemma holderExp_pos {lam : ℝ} {b : ℕ} (hb : 2 ≤ b)
    (hlam_lo : (b : ℝ)⁻¹ < lam) (hlam_hi : lam < 1) :
    0 < -Real.log lam / Real.log (b : ℝ) :=
  div_pos (neg_pos.mpr (Real.log_neg (lam_pos_of_inv_lt hb hlam_lo) hlam_hi)) (log_base_pos hb)

private lemma holderExp_lt_one {lam : ℝ} {b : ℕ} (hb : 2 ≤ b)
    (hlam_lo : (b : ℝ)⁻¹ < lam) :
    -Real.log lam / Real.log (b : ℝ) < 1 := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := lt_trans zero_lt_one (one_lt_cast_of_two_le hb)
  have hlog : Real.log ((b : ℝ)⁻¹) < Real.log lam := Real.log_lt_log (inv_pos.mpr hb_pos) hlam_lo
  rw [Real.log_inv] at hlog
  rw [div_lt_one (log_base_pos hb)]
  linarith

private lemma rpow_neg_holderExp {lam : ℝ} {b : ℕ} (hb : 2 ≤ b)
    (hlam_lo : (b : ℝ)⁻¹ < lam) :
    (b : ℝ) ^ (-(-Real.log lam / Real.log (b : ℝ))) = lam := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := lt_trans zero_lt_one (one_lt_cast_of_two_le hb)
  rw [Real.rpow_def_of_pos hb_pos]
  have harg : Real.log (b : ℝ) * -(-Real.log lam / Real.log (b : ℝ)) = Real.log lam := by
    field_simp [(log_base_pos hb).ne']
  rw [harg, Real.exp_log (lam_pos_of_inv_lt hb hlam_lo)]

private lemma weierstrass_tail_diff_le {lam : ℝ} {b : ℕ} (hlam_pos : 0 < lam) (hlam_hi : lam < 1)
    (m : ℕ) (x y : ℝ) :
    |∑' k : ℕ, lam ^ (k + m) *
        (Real.cos (2 * Real.pi * (b : ℝ) ^ (k + m) * x) -
          Real.cos (2 * Real.pi * (b : ℝ) ^ (k + m) * y))| ≤
      (2 / (1 - lam)) * lam ^ m := by
  let g : ℕ → ℝ := fun k ↦ lam ^ (k + m) *
    (Real.cos (2 * Real.pi * (b : ℝ) ^ (k + m) * x) -
      Real.cos (2 * Real.pi * (b : ℝ) ^ (k + m) * y))
  have hgeom : Summable fun k : ℕ ↦ 2 * lam ^ m * lam ^ k :=
    (summable_geometric_of_lt_one hlam_pos.le hlam_hi).mul_left (2 * lam ^ m)
  have hg_abs : ∀ k, |g k| ≤ 2 * lam ^ m * lam ^ k := fun k ↦ by
    have hcos : |Real.cos (2 * Real.pi * (b : ℝ) ^ (k + m) * x) -
        Real.cos (2 * Real.pi * (b : ℝ) ^ (k + m) * y)| ≤ 2 := by
      have h1 := Real.abs_cos_le_one (2 * Real.pi * (b : ℝ) ^ (k + m) * x)
      have h2 := Real.abs_cos_le_one (2 * Real.pi * (b : ℝ) ^ (k + m) * y)
      exact (abs_sub _ _).trans (by linarith)
    calc
      |g k| = lam ^ (k + m) * |Real.cos (2 * Real.pi * (b : ℝ) ^ (k + m) * x) -
          Real.cos (2 * Real.pi * (b : ℝ) ^ (k + m) * y)| := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hlam_pos.le _)]
      _ ≤ lam ^ (k + m) * 2 := mul_le_mul_of_nonneg_left hcos (pow_nonneg hlam_pos.le _)
      _ = 2 * lam ^ m * lam ^ k := by rw [pow_add]; ring
  have hg_norm : Summable fun k ↦ ‖g k‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ by simpa [Real.norm_eq_abs] using hg_abs k) hgeom
  calc
    |∑' k, g k| = ‖∑' k, g k‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k, ‖g k‖ := norm_tsum_le_tsum_norm hg_norm
    _ = ∑' k, |g k| := by simp [Real.norm_eq_abs]
    _ ≤ ∑' k, 2 * lam ^ m * lam ^ k :=
        Summable.tsum_le_tsum hg_abs (by simpa [Real.norm_eq_abs] using hg_norm) hgeom
    _ = (2 / (1 - lam)) * lam ^ m := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hlam_pos.le hlam_hi]; ring

private lemma weierstrass_head_diff_le {lam : ℝ} {b : ℕ} (hb : 2 ≤ b)
    (hlam_lo : (b : ℝ)⁻¹ < lam) (m : ℕ) (x y : ℝ) :
    |∑ k ∈ Finset.range m, lam ^ k *
        (Real.cos (2 * Real.pi * (b : ℝ) ^ k * x) -
          Real.cos (2 * Real.pi * (b : ℝ) ^ k * y))| ≤
      (2 * Real.pi / (lam * (b : ℝ) - 1)) * (lam * (b : ℝ)) ^ m * |x - y| := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := lt_trans zero_lt_one (one_lt_cast_of_two_le hb)
  have hlam_pos : 0 < lam := lam_pos_of_inv_lt hb hlam_lo
  have hlb_gt : 1 < lam * (b : ℝ) := by
    calc
      1 = (b : ℝ)⁻¹ * (b : ℝ) := (inv_mul_cancel₀ hb_pos.ne').symm
      _ < lam * (b : ℝ) := mul_lt_mul_of_pos_right hlam_lo hb_pos
  have hterm : ∀ k ∈ Finset.range m,
      |lam ^ k * (Real.cos (2 * Real.pi * (b : ℝ) ^ k * x) -
        Real.cos (2 * Real.pi * (b : ℝ) ^ k * y))| ≤
      2 * Real.pi * |x - y| * (lam * (b : ℝ)) ^ k := fun k _ ↦ by
    have hdiff : |2 * Real.pi * (b : ℝ) ^ k * x - 2 * Real.pi * (b : ℝ) ^ k * y| =
        2 * Real.pi * (b : ℝ) ^ k * |x - y| := by
      rw [show 2 * Real.pi * (b : ℝ) ^ k * x - 2 * Real.pi * (b : ℝ) ^ k * y =
        (2 * Real.pi * (b : ℝ) ^ k) * (x - y) by ring, abs_mul, abs_of_nonneg (by positivity)]
    calc
      |lam ^ k * (Real.cos (2 * Real.pi * (b : ℝ) ^ k * x) -
          Real.cos (2 * Real.pi * (b : ℝ) ^ k * y))|
          = lam ^ k * |Real.cos (2 * Real.pi * (b : ℝ) ^ k * x) -
              Real.cos (2 * Real.pi * (b : ℝ) ^ k * y)| := by
            rw [abs_mul, abs_of_nonneg (pow_nonneg hlam_pos.le k)]
      _ ≤ lam ^ k * (2 * Real.pi * (b : ℝ) ^ k * |x - y|) := by
            gcongr; exact hdiff ▸ Real.abs_cos_sub_cos_le _ _
      _ = 2 * Real.pi * |x - y| * (lam * (b : ℝ)) ^ k := by rw [mul_pow]; ring
  have hgeom_sum : ∑ k ∈ Finset.range m, (lam * (b : ℝ)) ^ k ≤
      (lam * (b : ℝ)) ^ m / (lam * (b : ℝ) - 1) := by
    rw [geom_sum_eq hlb_gt.ne']
    exact div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (sub_pos.mpr hlb_gt).le
  calc
    |∑ k ∈ Finset.range m, lam ^ k *
        (Real.cos (2 * Real.pi * (b : ℝ) ^ k * x) -
          Real.cos (2 * Real.pi * (b : ℝ) ^ k * y))|
        ≤ ∑ k ∈ Finset.range m, |lam ^ k *
            (Real.cos (2 * Real.pi * (b : ℝ) ^ k * x) -
              Real.cos (2 * Real.pi * (b : ℝ) ^ k * y))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range m, 2 * Real.pi * |x - y| * (lam * (b : ℝ)) ^ k :=
        Finset.sum_le_sum hterm
    _ = 2 * Real.pi * |x - y| * ∑ k ∈ Finset.range m, (lam * (b : ℝ)) ^ k := by
        rw [← Finset.mul_sum]
    _ ≤ 2 * Real.pi * |x - y| * ((lam * (b : ℝ)) ^ m / (lam * (b : ℝ) - 1)) := by gcongr
    _ = (2 * Real.pi / (lam * (b : ℝ) - 1)) * (lam * (b : ℝ)) ^ m * |x - y| := by ring

private lemma abs_weierstrassCos_sub_le_split {lam : ℝ} {b : ℕ} (hb : 2 ≤ b)
    (hlam_lo : (b : ℝ)⁻¹ < lam) (hlam_hi : lam < 1) (m : ℕ) (x y : ℝ) :
    |weierstrassCos lam b x - weierstrassCos lam b y| ≤
      (2 * Real.pi / (lam * (b : ℝ) - 1)) * (lam * (b : ℝ)) ^ m * |x - y| +
        (2 / (1 - lam)) * lam ^ m := by
  have hlam_pos : 0 < lam := lam_pos_of_inv_lt hb hlam_lo
  have hlam_abs : |lam| < 1 := by rwa [abs_of_pos hlam_pos]
  let fx : ℕ → ℝ := fun k ↦ lam ^ k * Real.cos (2 * Real.pi * (b : ℝ) ^ k * x)
  let fy : ℕ → ℝ := fun k ↦ lam ^ k * Real.cos (2 * Real.pi * (b : ℝ) ^ k * y)
  have hfx : Summable fx := summable_weierstrassCos hlam_abs b x
  have hfy : Summable fy := summable_weierstrassCos hlam_abs b y
  have hdiff_sum : weierstrassCos lam b x - weierstrassCos lam b y = ∑' k, (fx k - fy k) := by
    simp only [weierstrassCos_apply]
    exact (hfx.tsum_sub hfy).symm
  rw [hdiff_sum, ← Summable.sum_add_tsum_nat_add m (hfx.sub hfy)]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa [fx, fy, mul_sub] using weierstrass_head_diff_le hb hlam_lo m x y
  · simpa [fx, fy, mul_sub] using weierstrass_tail_diff_le hlam_pos hlam_hi m x y

private lemma exists_nat_pow_bracket {b : ℕ} (hb : 2 ≤ b) {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1) :
    ∃ m : ℕ, ((b : ℝ) ^ (m + 1))⁻¹ < δ ∧ δ ≤ ((b : ℝ) ^ m)⁻¹ := by
  have hb_gt : (1 : ℝ) < (b : ℝ) := one_lt_cast_of_two_le hb
  have hinv_gt : 1 < δ⁻¹ := (one_lt_inv₀ hδ_pos).mpr hδ_lt
  have htend : Tendsto (fun n : ℕ ↦ (b : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hb_gt
  have hex : ∃ n : ℕ, δ⁻¹ < (b : ℝ) ^ n := (htend.eventually_gt_atTop δ⁻¹).exists
  classical
  let k := Nat.find hex
  have hk : δ⁻¹ < (b : ℝ) ^ k := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := Nat.eq_zero_of_not_pos hk0
    rw [hk_eq, pow_zero] at hk
    linarith
  refine ⟨k - 1, ?_, ?_⟩
  · rw [Nat.sub_add_cancel hk_pos]
    exact (inv_lt_comm₀ hδ_pos (by positivity)).mp hk
  · have hle : (b : ℝ) ^ (k - 1) ≤ δ⁻¹ := by
      by_contra hgt
      push Not at hgt
      exact Nat.find_min hex (Nat.sub_lt hk_pos Nat.one_pos) hgt
    exact (le_inv_comm₀ hδ_pos (by positivity)).mpr hle

private lemma abs_weierstrassCos_sub_le_holder {lam : ℝ} {b : ℕ} (hb : 2 ≤ b)
    (hlam_lo : (b : ℝ)⁻¹ < lam) (hlam_hi : lam < 1) (x y : ℝ) :
    |weierstrassCos lam b x - weierstrassCos lam b y| ≤
      ((2 * Real.pi / (lam * (b : ℝ) - 1) + 2 / (1 - lam)) / lam) *
        |x - y| ^ (-Real.log lam / Real.log (b : ℝ)) := by
  have hlam_pos : 0 < lam := lam_pos_of_inv_lt hb hlam_lo
  have hlam_abs : |lam| < 1 := by rwa [abs_of_pos hlam_pos]
  have hb_gt : (1 : ℝ) < (b : ℝ) := one_lt_cast_of_two_le hb
  have hb_pos : (0 : ℝ) < (b : ℝ) := lt_trans zero_lt_one hb_gt
  have hγ_pos : 0 < -Real.log lam / Real.log (b : ℝ) := holderExp_pos hb hlam_lo hlam_hi
  have hlb_sub : 0 < lam * (b : ℝ) - 1 := sub_pos.mpr (by
    calc 1 = (b : ℝ)⁻¹ * (b : ℝ) := (inv_mul_cancel₀ hb_pos.ne').symm
      _ < lam * (b : ℝ) := mul_lt_mul_of_pos_right hlam_lo hb_pos)
  let γ : ℝ := -Real.log lam / Real.log (b : ℝ)
  let C : ℝ := (2 * Real.pi / (lam * (b : ℝ) - 1) + 2 / (1 - lam)) / lam
  rcases eq_or_ne x y with rfl | hxy
  · simp [Real.zero_rpow hγ_pos.ne']
  have hδ_pos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
  rcases le_or_gt 1 |x - y| with hge | hlt
  · have hdiff : |weierstrassCos lam b x - weierstrassCos lam b y| ≤ 2 / (1 - lam) := by
      calc |weierstrassCos lam b x - weierstrassCos lam b y|
          ≤ |weierstrassCos lam b x| + |weierstrassCos lam b y| := abs_sub _ _
        _ ≤ (1 - |lam|)⁻¹ + (1 - |lam|)⁻¹ :=
          add_le_add (abs_weierstrassCos_le hlam_abs b x) (abs_weierstrassCos_le hlam_abs b y)
        _ = 2 / (1 - lam) := by rw [abs_of_pos hlam_pos]; ring
    have h2C : 2 / (1 - lam) ≤ C := (le_div_self (by positivity) hlam_pos hlam_hi.le).trans
      (by dsimp [C]; gcongr; exact le_add_of_nonneg_left (by positivity))
    calc |weierstrassCos lam b x - weierstrassCos lam b y| ≤ C := hdiff.trans h2C
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * |x - y| ^ γ :=
          mul_le_mul_of_nonneg_left (Real.one_le_rpow hge hγ_pos.le) (by positivity)
  · rcases exists_nat_pow_bracket hb hδ_pos hlt with ⟨m, hm_lo, hm_hi⟩
    have hprod_le : (b : ℝ) ^ m * |x - y| ≤ 1 :=
      (mul_le_mul_of_nonneg_left hm_hi (pow_nonneg hb_pos.le m)).trans_eq
        (mul_inv_cancel₀ (pow_ne_zero m hb_pos.ne'))
    have hhead_le : (lam * (b : ℝ)) ^ m * |x - y| ≤ lam ^ m := by
      rw [mul_pow, mul_assoc]
      exact (mul_le_mul_of_nonneg_left hprod_le (pow_nonneg hlam_pos.le m)).trans_eq (mul_one _)
    have hlam_pow_le : lam ^ m ≤ |x - y| ^ γ / lam := by
      have hbase : ((b : ℝ) ^ (m + 1))⁻¹ ^ γ ≤ |x - y| ^ γ :=
        Real.rpow_le_rpow (by positivity) hm_lo.le hγ_pos.le
      have hpow_eq : ((b : ℝ) ^ (m + 1))⁻¹ ^ γ = lam ^ (m + 1) := by
        rw [show ((b : ℝ) ^ (m + 1))⁻¹ = (b : ℝ) ^ (-((m + 1 : ℕ) : ℝ)) by
          rw [Real.rpow_neg hb_pos.le, Real.rpow_natCast], ← Real.rpow_mul hb_pos.le,
          show -((m + 1 : ℕ) : ℝ) * γ = -γ * ((m + 1 : ℕ) : ℝ) by ring,
          Real.rpow_mul hb_pos.le, rpow_neg_holderExp hb hlam_lo, Real.rpow_natCast]
      rw [hpow_eq, pow_succ] at hbase
      exact (le_div_iff₀ hlam_pos).mpr hbase
    calc |weierstrassCos lam b x - weierstrassCos lam b y|
        ≤ (2 * Real.pi / (lam * (b : ℝ) - 1)) * (lam * (b : ℝ)) ^ m * |x - y| +
            (2 / (1 - lam)) * lam ^ m := abs_weierstrassCos_sub_le_split hb hlam_lo hlam_hi m x y
      _ = (2 * Real.pi / (lam * (b : ℝ) - 1)) * ((lam * (b : ℝ)) ^ m * |x - y|) +
            (2 / (1 - lam)) * lam ^ m := by ring
      _ ≤ (2 * Real.pi / (lam * (b : ℝ) - 1)) * lam ^ m + (2 / (1 - lam)) * lam ^ m := by
          gcongr
      _ = (2 * Real.pi / (lam * (b : ℝ) - 1) + 2 / (1 - lam)) * lam ^ m := by ring
      _ ≤ (2 * Real.pi / (lam * (b : ℝ) - 1) + 2 / (1 - lam)) * (|x - y| ^ γ / lam) := by gcongr
      _ = C * |x - y| ^ γ := by dsimp [C]; ring

/-- Global Hölder continuity of `weierstrassCos lam b` with exponent
`γ = -Real.log lam / Real.log b ∈ (0, 1)` when `2 ≤ b`, `b⁻¹ < lam`, and `lam < 1`. -/
theorem holderWith_weierstrassCos {lam : ℝ} {b : ℕ} (hb : 2 ≤ b)
    (hlam_lo : (b : ℝ)⁻¹ < lam) (hlam_hi : lam < 1) :
    HolderWith
      (Real.toNNReal ((2 * Real.pi / (lam * (b : ℝ) - 1) + 2 / (1 - lam)) / lam))
      (Real.toNNReal (-Real.log lam / Real.log (b : ℝ)))
      (weierstrassCos lam b) := by
  have hlam_pos : 0 < lam := lam_pos_of_inv_lt hb hlam_lo
  have hb_pos : (0 : ℝ) < (b : ℝ) := lt_trans zero_lt_one (one_lt_cast_of_two_le hb)
  have hlb_sub : 0 < lam * (b : ℝ) - 1 := sub_pos.mpr (by
    calc 1 = (b : ℝ)⁻¹ * (b : ℝ) := (inv_mul_cancel₀ hb_pos.ne').symm
      _ < lam * (b : ℝ) := mul_lt_mul_of_pos_right hlam_lo hb_pos)
  have hC_nonneg : 0 ≤ (2 * Real.pi / (lam * (b : ℝ) - 1) + 2 / (1 - lam)) / lam := by
    have : 0 < 1 - lam := sub_pos.mpr hlam_hi
    positivity
  have hγ_nonneg : 0 ≤ -Real.log lam / Real.log (b : ℝ) :=
    (holderExp_pos hb hlam_lo hlam_hi).le
  intro x y
  calc edist (weierstrassCos lam b x) (weierstrassCos lam b y)
      = ENNReal.ofReal |weierstrassCos lam b x - weierstrassCos lam b y| := by
          rw [edist_dist, Real.dist_eq]
    _ ≤ ENNReal.ofReal (((2 * Real.pi / (lam * (b : ℝ) - 1) + 2 / (1 - lam)) / lam) *
          |x - y| ^ (-Real.log lam / Real.log (b : ℝ))) :=
          ENNReal.ofReal_le_ofReal (abs_weierstrassCos_sub_le_holder hb hlam_lo hlam_hi x y)
    _ = ((Real.toNNReal ((2 * Real.pi / (lam * (b : ℝ) - 1) + 2 / (1 - lam)) / lam) :
            ℝ≥0) : ℝ≥0∞) *
          edist x y ^ ((Real.toNNReal (-Real.log lam / Real.log (b : ℝ)) : ℝ≥0) : ℝ) := by
        rw [ENNReal.ofReal_mul hC_nonneg, ← ENNReal.ofReal_coe_nnreal,
          Real.coe_toNNReal _ hC_nonneg, Real.coe_toNNReal _ hγ_nonneg, edist_dist, Real.dist_eq,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hγ_nonneg]

private lemma one_lt_weierstrassDim {lam : ℝ} {b : ℕ} (hb : 2 ≤ b)
    (hlam_lo : (b : ℝ)⁻¹ < lam) : 1 < 2 + Real.log lam / Real.log (b : ℝ) := by
  have hlt := holderExp_lt_one hb hlam_lo
  rw [neg_div] at hlt
  linarith

private lemma ediam_prod_box_le {x₀ y₀ δ : ℝ} :
    Metric.ediam (Set.Icc x₀ (x₀ + δ) ×ˢ Set.Icc y₀ (y₀ + δ)) ≤ ENNReal.ofReal δ := by
  refine Metric.ediam_le_of_forall_dist_le fun p hp q hq ↦ ?_
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  refine max_le
    (abs_sub_le_iff.mpr ⟨by linarith [hp.1.2, hq.1.1], by linarith [hp.1.1, hq.1.2]⟩)
    (abs_sub_le_iff.mpr ⟨by linarith [hp.2.2, hq.2.1], by linarith [hp.2.1, hq.2.2]⟩)

private lemma mem_Icc_grid_of_mem_Icc_zero_one {b : ℕ} (hb : 2 ≤ b) (m : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ k : Fin (b ^ m), x ∈ Set.Icc ((k : ℝ) * ((b : ℝ) ^ m)⁻¹)
      ((k : ℝ) * ((b : ℝ) ^ m)⁻¹ + ((b : ℝ) ^ m)⁻¹) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := lt_trans zero_lt_one (one_lt_cast_of_two_le hb)
  have hbm_pos : (0 : ℝ) < (b : ℝ) ^ m := pow_pos hb_pos m
  have hbm_nat : 0 < b ^ m := pow_pos (lt_of_lt_of_le (by norm_num) hb) m
  rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
  · let k : Fin (b ^ m) := ⟨b ^ m - 1, Nat.sub_lt hbm_nat Nat.one_pos⟩
    have hk_eq : ((k : ℕ) : ℝ) = (b : ℝ) ^ m - 1 := by
      simp [k, Nat.cast_sub (Nat.succ_le_of_lt hbm_nat)]
    refine ⟨k, ?_, ?_⟩
    · rw [hk_eq, show ((b : ℝ) ^ m - 1) * ((b : ℝ) ^ m)⁻¹ = 1 - ((b : ℝ) ^ m)⁻¹ by
        field_simp [hbm_pos.ne']]
      linarith [inv_nonneg.mpr hbm_pos.le]
    · rw [hk_eq, show ((b : ℝ) ^ m - 1) * ((b : ℝ) ^ m)⁻¹ + ((b : ℝ) ^ m)⁻¹ = 1 by
        field_simp [hbm_pos.ne']; ring]
  · let n : ℕ := Nat.floor (x * (b : ℝ) ^ m)
    have hn_lt : n < b ^ m := by
      rw [Nat.floor_lt (mul_nonneg hx.1 hbm_pos.le)]
      exact (mul_lt_mul_of_pos_right hx_lt hbm_pos).trans_eq (by push_cast; ring)
    refine ⟨⟨n, hn_lt⟩, ?_, ?_⟩
    · have hle := mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg hx.1 hbm_pos.le))
        (inv_nonneg.mpr hbm_pos.le)
      rwa [mul_assoc, mul_inv_cancel₀ hbm_pos.ne', mul_one] at hle
    · have hlt := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (x * (b : ℝ) ^ m))
        (inv_pos.mpr hbm_pos)
      rw [mul_assoc, mul_inv_cancel₀ hbm_pos.ne', mul_one, add_mul, one_mul] at hlt
      exact hlt.le

private lemma mem_Icc_vert_grid {y₀ R δ : ℝ} (hδ : 0 < δ) {y : ℝ} (hy : |y - y₀| ≤ R) :
    ∃ j : Fin (Nat.ceil (2 * R / δ) + 1),
      y ∈ Set.Icc (y₀ - R + (j : ℝ) * δ) (y₀ - R + (j : ℝ) * δ + δ) := by
  let t : ℝ := (y - (y₀ - R)) / δ
  have ht_nonneg : 0 ≤ t := div_nonneg (by linarith [(abs_le.mp hy).1]) hδ.le
  have ht_le : t ≤ 2 * R / δ := div_le_div_of_nonneg_right (by linarith [(abs_le.mp hy).2]) hδ.le
  let n : ℕ := Nat.floor t
  have hn_lt : n < Nat.ceil (2 * R / δ) + 1 := Nat.lt_succ_of_le (Nat.cast_le.mp
    ((Nat.floor_le ht_nonneg).trans (ht_le.trans (Nat.le_ceil _))))
  refine ⟨⟨n, hn_lt⟩, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_right (Nat.floor_le ht_nonneg) hδ.le
    rw [show t * δ = y - (y₀ - R) by exact div_mul_cancel₀ _ hδ.ne'] at h1
    linarith
  · have h2 := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one t) hδ
    rw [show t * δ = y - (y₀ - R) by exact div_mul_cancel₀ _ hδ.ne'] at h2
    linarith

/-- Finite `(2 + log lam / log b)`-dimensional Hausdorff measure of the graph of
`weierstrassCos lam b` over `[0, 1]` when `2 ≤ b`, `b⁻¹ < lam`, and `lam < 1`. Note that
`1 < 2 + Real.log lam / Real.log b < 2`. -/
theorem hausdorffMeasure_graph_weierstrassCos_lt_top {lam : ℝ} {b : ℕ} (hb : 2 ≤ b)
    (hlam_lo : (b : ℝ)⁻¹ < lam) (hlam_hi : lam < 1) :
    μH[2 + Real.log lam / Real.log (b : ℝ)]
      {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 = weierstrassCos lam b p.1} < ⊤ := by
  have hb_gt : (1 : ℝ) < (b : ℝ) := one_lt_cast_of_two_le hb
  have hb_pos : (0 : ℝ) < (b : ℝ) := lt_trans zero_lt_one hb_gt
  have hlam_pos : 0 < lam := lam_pos_of_inv_lt hb hlam_lo
  let γ : ℝ := -Real.log lam / Real.log (b : ℝ)
  let w : ℝ := 2 + Real.log lam / Real.log (b : ℝ)
  let C : ℝ := (2 * Real.pi / (lam * (b : ℝ) - 1) + 2 / (1 - lam)) / lam
  have hlb_ge_one : 1 ≤ lam * (b : ℝ) := by
    calc
      1 = (b : ℝ)⁻¹ * (b : ℝ) := (inv_mul_cancel₀ hb_pos.ne').symm
      _ ≤ lam * (b : ℝ) := mul_le_mul_of_nonneg_right hlam_lo.le hb_pos.le
  have hlb_sub : 0 < lam * (b : ℝ) - 1 := sub_pos.mpr (by
    calc 1 = (b : ℝ)⁻¹ * (b : ℝ) := (inv_mul_cancel₀ hb_pos.ne').symm
      _ < lam * (b : ℝ) := mul_lt_mul_of_pos_right hlam_lo hb_pos)
  have hC_pos : 0 < C := by
    have : 0 < 1 - lam := sub_pos.mpr hlam_hi
    dsimp [C]; positivity
  have hw_pos : 0 < w := lt_trans zero_lt_one (one_lt_weierstrassDim hb hlam_lo)
  have hγ_pos : 0 < γ := holderExp_pos hb hlam_lo hlam_hi
  let δ : ℕ → ℝ := fun m ↦ ((b : ℝ) ^ m)⁻¹
  let M : ℕ → ℕ := fun m ↦ Nat.ceil (2 * (C * lam ^ m) / δ m) + 1
  let ι : ℕ → Type := fun m ↦ Fin (b ^ m) × Fin (M m)
  let boxes : ∀ m : ℕ, ι m → Set (ℝ × ℝ) := fun m p ↦
    let x₀ : ℝ := (p.1 : ℝ) * δ m
    let y₀ : ℝ := weierstrassCos lam b x₀
    let R : ℝ := C * lam ^ m
    Set.Icc x₀ (x₀ + δ m) ×ˢ Set.Icc (y₀ - R + (p.2 : ℝ) * δ m) (y₀ - R + (p.2 : ℝ) * δ m + δ m)
  let r : ℕ → ℝ≥0∞ := fun m ↦ ENNReal.ofReal (δ m)
  have hr_tend : Tendsto r atTop (𝓝 0) := by
    have hδ_tend : Tendsto δ atTop (𝓝 0) := by
      simpa [δ, inv_pow] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hb_gt)
    simpa [r, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hδ_tend
  have hdiam : ∀ᶠ m in atTop, ∀ i : ι m, Metric.ediam (boxes m i) ≤ r m :=
    Eventually.of_forall fun _ _ ↦ ediam_prod_box_le
  have hcov : ∀ᶠ m in atTop,
      {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 = weierstrassCos lam b p.1} ⊆
        ⋃ i : ι m, boxes m i := by
    refine Eventually.of_forall fun m p hp ↦ ?_
    rcases mem_Icc_grid_of_mem_Icc_zero_one hb m hp.1 with ⟨k, hkx⟩
    let x₀ : ℝ := (k : ℝ) * δ m
    have hx_dist : |p.1 - x₀| ≤ δ m := by
      dsimp [x₀, δ]
      exact abs_sub_le_iff.mpr
        ⟨by linarith [hkx.2], by linarith [hkx.1, inv_nonneg.mpr (pow_nonneg hb_pos.le m)]⟩
    have hpow_rpow : (δ m) ^ γ = lam ^ m := by
      rw [show δ m = (b : ℝ) ^ (-(m : ℝ)) by rw [Real.rpow_neg hb_pos.le, Real.rpow_natCast],
        ← Real.rpow_mul hb_pos.le, show -(m : ℝ) * γ = -γ * (m : ℝ) by ring,
        Real.rpow_mul hb_pos.le, rpow_neg_holderExp hb hlam_lo, Real.rpow_natCast]
    have hy_dist : |p.2 - weierstrassCos lam b x₀| ≤ C * lam ^ m := by
      rw [hp.2]
      calc
        |weierstrassCos lam b p.1 - weierstrassCos lam b x₀| ≤ C * |p.1 - x₀| ^ γ :=
          abs_weierstrassCos_sub_le_holder hb hlam_lo hlam_hi p.1 x₀
        _ ≤ C * (δ m) ^ γ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg _) hx_dist hγ_pos.le) hC_pos.le
        _ = C * lam ^ m := by rw [hpow_rpow]
    rcases mem_Icc_vert_grid (inv_pos.mpr (pow_pos hb_pos m)) hy_dist with ⟨j, hjy⟩
    exact mem_iUnion.mpr ⟨(k, j), ⟨hkx, hjy⟩⟩
  have hmeas := Measure.hausdorffMeasure_le_liminf_sum w
    {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 = weierstrassCos lam b p.1} r hr_tend boxes
    hdiam hcov
  have hsum_le : ∀ m : ℕ, ∑ i : ι m, Metric.ediam (boxes m i) ^ w ≤
      ENNReal.ofReal (2 * C + 2) := fun m ↦ by
    have hδ_pos : 0 < δ m := inv_pos.mpr (pow_pos hb_pos m)
    have hterm_le : ∀ i : ι m, Metric.ediam (boxes m i) ^ w ≤ ENNReal.ofReal ((δ m) ^ w) :=
      fun _ ↦ (ENNReal.rpow_le_rpow ediam_prod_box_le hw_pos.le).trans_eq
        (ENNReal.ofReal_rpow_of_pos hδ_pos)
    have hM_le : (M m : ℝ) ≤ (2 * C + 2) * (lam * (b : ℝ)) ^ m := by
      have hceil := Nat.ceil_lt_add_one (show 0 ≤ 2 * (C * lam ^ m) / δ m by positivity)
      have hdiv : 2 * (C * lam ^ m) / δ m = 2 * C * (lam * (b : ℝ)) ^ m := by
        dsimp [δ]; rw [div_inv_eq_mul, mul_pow]; ring
      dsimp [M]; push_cast; linarith [hceil, hdiv, one_le_pow₀ (n := m) hlb_ge_one]
    have hδw : (δ m) ^ w = (b : ℝ) ^ (-2 * (m : ℝ)) * (lam ^ m)⁻¹ := by
      have hneg_rpow : (b : ℝ) ^ (-(-γ) * (m : ℝ)) = (lam ^ m)⁻¹ := by
        rw [show -(-γ) * (m : ℝ) = -(-γ * (m : ℝ)) by ring, Real.rpow_neg hb_pos.le,
          Real.rpow_mul hb_pos.le, rpow_neg_holderExp hb hlam_lo, Real.rpow_natCast]
      rw [show δ m = (b : ℝ) ^ (-(m : ℝ)) by rw [Real.rpow_neg hb_pos.le, Real.rpow_natCast],
        ← Real.rpow_mul hb_pos.le,
        show -(m : ℝ) * w = -2 * (m : ℝ) + (-(-γ) * (m : ℝ)) by dsimp [w, γ]; ring,
        Real.rpow_add hb_pos, hneg_rpow]
    have hpow_b2 : (b : ℝ) ^ (2 * m) * (b : ℝ) ^ (-2 * (m : ℝ)) = 1 := by
      rw [← Real.rpow_natCast (b : ℝ) (2 * m), ← Real.rpow_add hb_pos,
        show ((2 * m : ℕ) : ℝ) + -2 * (m : ℝ) = 0 by push_cast; ring, Real.rpow_zero]
    have hcard_le : ((b ^ m * M m : ℕ) : ℝ) * (δ m) ^ w ≤ 2 * C + 2 := by
      calc
        ((b ^ m * M m : ℕ) : ℝ) * (δ m) ^ w
            = (b : ℝ) ^ m * (M m : ℝ) * (δ m) ^ w := by push_cast; ring
        _ ≤ (b : ℝ) ^ m * ((2 * C + 2) * (lam * (b : ℝ)) ^ m) *
              ((b : ℝ) ^ (-2 * (m : ℝ)) * (lam ^ m)⁻¹) := by rw [hδw]; gcongr
        _ = (2 * C + 2) * ((b : ℝ) ^ (2 * m) * (b : ℝ) ^ (-2 * (m : ℝ))) *
              (lam ^ m * (lam ^ m)⁻¹) := by rw [mul_pow, pow_mul (b : ℝ) 2 m]; ring
        _ = 2 * C + 2 := by
            rw [hpow_b2, mul_inv_cancel₀ (pow_ne_zero m hlam_pos.ne'), mul_one, mul_one]
    calc
      ∑ i : ι m, Metric.ediam (boxes m i) ^ w
          ≤ ∑ _i : ι m, ENNReal.ofReal ((δ m) ^ w) := Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ = ENNReal.ofReal (((b ^ m * M m : ℕ) : ℝ) * (δ m) ^ w) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
            Fintype.card_fin, Fintype.card_fin, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (2 * C + 2) := ENNReal.ofReal_le_ofReal hcard_le
  exact (hmeas.trans (liminf_le_of_frequently_le' (Frequently.of_forall hsum_le))).trans_lt
    ENNReal.ofReal_lt_top

/-- Upper bound on the Hausdorff dimension of the graph of `weierstrassCos lam b` over `[0, 1]`:
when `2 ≤ b`, `b⁻¹ < lam`, and `lam < 1`, we have
`dimH {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 = weierstrassCos lam b p.1} ≤`
`ENNReal.ofReal (2 + Real.log lam / Real.log b)` (note `2 + Real.log lam / Real.log b < 2`). -/
theorem dimH_graph_weierstrassCos_le {lam : ℝ} {b : ℕ} (hb : 2 ≤ b)
    (hlam_lo : (b : ℝ)⁻¹ < lam) (hlam_hi : lam < 1) :
    dimH {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 = weierstrassCos lam b p.1} ≤
      ENNReal.ofReal (2 + Real.log lam / Real.log (b : ℝ)) := by
  have hw_nonneg : 0 ≤ 2 + Real.log lam / Real.log (b : ℝ) :=
    (lt_trans zero_lt_one (one_lt_weierstrassDim hb hlam_lo)).le
  let d : ℝ≥0 := Real.toNNReal (2 + Real.log lam / Real.log (b : ℝ))
  have hd_eq : (d : ℝ) = 2 + Real.log lam / Real.log (b : ℝ) := Real.coe_toNNReal _ hw_nonneg
  have hne_top : μH[(d : ℝ)]
      {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 = weierstrassCos lam b p.1} ≠ ⊤ := by
    rw [hd_eq]; exact (hausdorffMeasure_graph_weierstrassCos_lt_top hb hlam_lo hlam_hi).ne
  calc
    dimH {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 = weierstrassCos lam b p.1}
        ≤ (d : ℝ≥0∞) := dimH_le_of_hausdorffMeasure_ne_top hne_top
    _ = ENNReal.ofReal (2 + Real.log lam / Real.log (b : ℝ)) := by
        rw [← ENNReal.ofReal_coe_nnreal, hd_eq]

/-! ### Weierstrass's 1872 nowhere-differentiability theorem -/

private lemma cos_odd_pow_mul_int_mul_pi_sub {b : ℕ} (hb : Odd b) (j : ℕ) (z : ℤ) (θ : ℝ) :
    Real.cos ((b : ℝ) ^ j * ((z : ℝ) * Real.pi + θ)) =
      (-1 : ℝ) ^ z * Real.cos ((b : ℝ) ^ j * θ) := by
  rcases hb.pow (n := j) with ⟨t, ht⟩
  have hpow_eq : (b : ℝ) ^ j = 2 * (t : ℝ) + 1 := by exact_mod_cast ht
  have harg : (b : ℝ) ^ j * ((z : ℝ) * Real.pi + θ) =
      ((b : ℝ) ^ j * θ + (z : ℝ) * Real.pi) + ((z * (t : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    calc
      (b : ℝ) ^ j * ((z : ℝ) * Real.pi + θ)
          = (b : ℝ) ^ j * θ + (b : ℝ) ^ j * (z : ℝ) * Real.pi := by ring
      _ = (b : ℝ) ^ j * θ + (2 * (t : ℝ) + 1) * (z : ℝ) * Real.pi := by rw [hpow_eq]
      _ = ((b : ℝ) ^ j * θ + (z : ℝ) * Real.pi) + (z : ℝ) * (t : ℝ) * (2 * Real.pi) := by ring
  rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_add_int_mul_pi]

private lemma weierstrass_tail_lower_bound {lam : ℝ} {b : ℕ} (hb : Odd b) (hlam_pos : 0 < lam)
    (hlam_lt : lam < 1) (m : ℕ) (x : ℝ) :
    let α : ℤ := round (2 * (b : ℝ) ^ m * x)
    let x' : ℝ := ((α : ℝ) - 1) / (2 * (b : ℝ) ^ m)
    lam ^ m ≤ (-1 : ℝ) ^ (α - 1) *
      ∑' k : ℕ, lam ^ (k + m) *
        (Real.cos (2 * Real.pi * (b : ℝ) ^ (k + m) * x') -
          Real.cos (2 * Real.pi * (b : ℝ) ^ (k + m) * x)) := by
  intro α x'
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb.pos
  let ξ : ℝ := 2 * (b : ℝ) ^ m * x - (α : ℝ)
  have hξ_abs : |ξ| ≤ 1 / 2 := abs_sub_round (2 * (b : ℝ) ^ m * x)
  let g : ℕ → ℝ := fun k ↦ lam ^ (k + m) * (1 + Real.cos ((b : ℝ) ^ k * (Real.pi * ξ)))
  have hterm_eq : ∀ k : ℕ,
      (-1 : ℝ) ^ (α - 1) * (lam ^ (k + m) *
        (Real.cos (2 * Real.pi * (b : ℝ) ^ (k + m) * x') -
          Real.cos (2 * Real.pi * (b : ℝ) ^ (k + m) * x))) = g k := fun k ↦ by
    have hpow_split : (b : ℝ) ^ (k + m) = (b : ℝ) ^ k * (b : ℝ) ^ m := pow_add _ _ _
    have hx'_arg : 2 * Real.pi * (b : ℝ) ^ (k + m) * x' =
        (b : ℝ) ^ k * (((α - 1 : ℤ) : ℝ) * Real.pi + 0) := by
      dsimp [x']; rw [hpow_split]; push_cast; field_simp [pow_ne_zero m hb_pos.ne']; ring
    have hx_arg : 2 * Real.pi * (b : ℝ) ^ (k + m) * x =
        (b : ℝ) ^ k * ((α : ℝ) * Real.pi + Real.pi * ξ) := by
      rw [hpow_split]; dsimp [ξ]; ring
    have hcos_x' : Real.cos (2 * Real.pi * (b : ℝ) ^ (k + m) * x') = (-1 : ℝ) ^ (α - 1) := by
      rw [hx'_arg, cos_odd_pow_mul_int_mul_pi_sub hb k (α - 1) 0,
        mul_zero, Real.cos_zero, mul_one]
    have hcos_x : Real.cos (2 * Real.pi * (b : ℝ) ^ (k + m) * x) =
        (-1 : ℝ) ^ α * Real.cos ((b : ℝ) ^ k * (Real.pi * ξ)) := by
      rw [hx_arg, cos_odd_pow_mul_int_mul_pi_sub hb k α (Real.pi * ξ)]
    have hsign_sq : (-1 : ℝ) ^ (α - 1) * (-1 : ℝ) ^ (α - 1) = 1 := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
      have heven : Even ((α - 1) + (α - 1)) := ⟨α - 1, by ring⟩
      exact heven.neg_one_zpow
    have hsign_opp : (-1 : ℝ) ^ (α - 1) * (-1 : ℝ) ^ α = -1 := by
      conv_lhs => rhs; rw [show α = (α - 1) + 1 by ring, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
        zpow_one]
      rw [← mul_assoc, hsign_sq, one_mul]
    rw [hcos_x', hcos_x]
    calc
      (-1 : ℝ) ^ (α - 1) * (lam ^ (k + m) *
          ((-1 : ℝ) ^ (α - 1) - (-1 : ℝ) ^ α * Real.cos ((b : ℝ) ^ k * (Real.pi * ξ))))
          = lam ^ (k + m) * (((-1 : ℝ) ^ (α - 1) * (-1 : ℝ) ^ (α - 1)) -
              ((-1 : ℝ) ^ (α - 1) * (-1 : ℝ) ^ α) * Real.cos ((b : ℝ) ^ k * (Real.pi * ξ))) := by
            ring
      _ = g k := by rw [hsign_sq, hsign_opp]; dsimp [g]; ring
  have hg_nonneg : ∀ k : ℕ, 0 ≤ g k := fun k ↦
    mul_nonneg (pow_nonneg hlam_pos.le _)
      (by linarith [Real.neg_one_le_cos ((b : ℝ) ^ k * (Real.pi * ξ))])
  have hg_sum : Summable g := by
    refine Summable.of_nonneg_of_le hg_nonneg (fun k ↦ ?_)
      ((summable_geometric_of_lt_one hlam_pos.le hlam_lt).mul_left (2 * lam ^ m))
    calc
      g k ≤ lam ^ (k + m) * 2 := mul_le_mul_of_nonneg_left
        (by linarith [Real.cos_le_one ((b : ℝ) ^ k * (Real.pi * ξ))]) (pow_nonneg hlam_pos.le _)
      _ = 2 * lam ^ m * lam ^ k := by rw [pow_add]; ring
  have hg0 : lam ^ m ≤ g 0 := by
    rcases abs_le.mp hξ_abs with ⟨hlo, hhi⟩
    have hcos0 : 0 ≤ Real.cos (Real.pi * ξ) :=
      Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    calc
      lam ^ m = lam ^ (0 + m) * 1 := by simp
      _ ≤ lam ^ (0 + m) * (1 + Real.cos ((b : ℝ) ^ 0 * (Real.pi * ξ))) := by
          gcongr; simpa using hcos0
  rw [← tsum_mul_left]
  simp_rw [hterm_eq]
  exact hg0.trans (hg_sum.le_tsum 0 fun k _ ↦ hg_nonneg k)

/-- Weierstrass's 1872 nowhere-differentiability theorem: if `b` is odd, `0 < lam < 1`, and
`1 + 3 * Real.pi / 2 < lam * b`, then `weierstrassCos lam b` is nowhere differentiable on `ℝ`. -/
theorem not_differentiableAt_weierstrassCos {lam : ℝ} {b : ℕ} (hb : Odd b)
    (hlam_pos : 0 < lam) (hlam_lt : lam < 1)
    (hprod : 1 + 3 * Real.pi / 2 < lam * (b : ℝ)) :
    ∀ x : ℝ, ¬ DifferentiableAt ℝ (weierstrassCos lam b) x := by
  intro x hdiff
  have hlam_abs : |lam| < 1 := by rwa [abs_of_pos hlam_pos]
  have hlb_gt : 1 < lam * (b : ℝ) := by linarith [Real.pi_pos]
  have hb_gt : (1 : ℝ) < (b : ℝ) := by nlinarith [hlam_pos, hlam_lt, Real.pi_pos]
  have hb_pos : (0 : ℝ) < (b : ℝ) := lt_trans zero_lt_one hb_gt
  have hb_ge2 : 2 ≤ b := by
    by_contra hlt
    push Not at hlt
    have : (b : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ hlt
    linarith
  have hlam_lo : (b : ℝ)⁻¹ < lam := (inv_lt_iff_one_lt_mul₀ hb_pos).mpr hlb_gt
  let α : ℕ → ℤ := fun m ↦ round (2 * (b : ℝ) ^ m * x)
  let x' : ℕ → ℝ := fun m ↦ ((α m : ℝ) - 1) / (2 * (b : ℝ) ^ m)
  have hstep_bounds : ∀ m : ℕ,
      1 / (4 * (b : ℝ) ^ m) ≤ x - x' m ∧ x - x' m ≤ 3 / (4 * (b : ℝ) ^ m) := fun m ↦ by
    let ξ : ℝ := 2 * (b : ℝ) ^ m * x - (α m : ℝ)
    have hξ := abs_le.mp (abs_sub_round (2 * (b : ℝ) ^ m * x))
    have hbm_pos : (0 : ℝ) < (b : ℝ) ^ m := pow_pos hb_pos m
    rw [show x - x' m = (1 + ξ) / (2 * (b : ℝ) ^ m) by
      dsimp [x', ξ]; field_simp [hbm_pos.ne']; ring]
    constructor <;> rw [div_le_div_iff₀ (by positivity) (by positivity)]
    · nlinarith [hξ.1, hbm_pos]
    · nlinarith [hξ.2, hbm_pos]
  have hx'_ne : ∀ m : ℕ, x' m ≠ x := fun m heq ↦ by
    have h1 := (hstep_bounds m).1
    rw [heq, sub_self] at h1
    linarith [show (0 : ℝ) < 1 / (4 * (b : ℝ) ^ m) by positivity]
  have hx'_tend : Tendsto x' atTop (𝓝 x) := by
    have hpow : Tendsto (fun m : ℕ ↦ 3 / (4 * (b : ℝ) ^ m)) atTop (𝓝 0) := by
      convert (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀ hb_gt)).const_mul (3 / 4 : ℝ) using 1
      · ext m; rw [inv_pow]; ring
      · simp
    have hdist_tend : Tendsto (fun m : ℕ ↦ |x - x' m|) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
        (fun _ ↦ abs_nonneg _) (fun m ↦ ?_)
      have hpos : 0 < x - x' m := lt_of_lt_of_le (by positivity) (hstep_bounds m).1
      dsimp only; rw [abs_of_pos hpos]; exact (hstep_bounds m).2
    have hsub : Tendsto (fun m : ℕ ↦ x - x' m) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hdist_tend)
    simpa using (tendsto_const_nhds (x := x)).sub hsub
  let c : ℝ := 4 / 3 - 2 * Real.pi / (lam * (b : ℝ) - 1)
  have hc_pos : 0 < c := by
    have hpi_lt : 2 * Real.pi / (lam * (b : ℝ) - 1) < 4 / 3 := by
      rw [div_lt_div_iff₀ (sub_pos.mpr hlb_gt) (by norm_num : (0 : ℝ) < 3)]; linarith [hprod]
    dsimp [c]; linarith
  have hquot_lb : ∀ m : ℕ,
      c * (lam * (b : ℝ)) ^ m ≤ |(weierstrassCos lam b (x' m) - weierstrassCos lam b x) /
        (x' m - x)| := fun m ↦ by
    let fx : ℕ → ℝ := fun k ↦ lam ^ k * Real.cos (2 * Real.pi * (b : ℝ) ^ k * x' m)
    let fy : ℕ → ℝ := fun k ↦ lam ^ k * Real.cos (2 * Real.pi * (b : ℝ) ^ k * x)
    have hfx : Summable fx := summable_weierstrassCos hlam_abs b (x' m)
    have hfy : Summable fy := summable_weierstrassCos hlam_abs b x
    have hW_eq : weierstrassCos lam b (x' m) - weierstrassCos lam b x =
        (∑ k ∈ Finset.range m, (fx k - fy k)) + ∑' k, (fx (k + m) - fy (k + m)) := by
      simp only [weierstrassCos_apply]
      rw [← hfx.tsum_sub hfy, Summable.sum_add_tsum_nat_add m (hfx.sub hfy)]
    let H : ℝ := ∑ k ∈ Finset.range m, (fx k - fy k)
    let T : ℝ := ∑' k, (fx (k + m) - fy (k + m))
    have hH_le : |H| ≤ (2 * Real.pi / (lam * (b : ℝ) - 1)) * (lam * (b : ℝ)) ^ m *
        |x' m - x| := by
      simpa [H, fx, fy, mul_sub] using weierstrass_head_diff_le hb_ge2 hlam_lo m (x' m) x
    have hT_ge : lam ^ m ≤ (-1 : ℝ) ^ (α m - 1) * T := by
      simpa [T, fx, fy, mul_sub, α, x'] using weierstrass_tail_lower_bound hb hlam_pos hlam_lt m x
    have hT_abs : lam ^ m ≤ |T| := by
      have hsign_abs : |(-1 : ℝ) ^ (α m - 1)| = 1 := by
        rcases Int.even_or_odd (α m - 1) with hev | hod
        · rw [hev.neg_one_zpow, abs_one]
        · rw [hod.neg_one_zpow, abs_neg, abs_one]
      calc lam ^ m ≤ (-1 : ℝ) ^ (α m - 1) * T := hT_ge
        _ ≤ |(-1 : ℝ) ^ (α m - 1) * T| := le_abs_self _
        _ = |T| := by rw [abs_mul, hsign_abs, one_mul]
    have hpos_dx : 0 < x - x' m := lt_of_lt_of_le (by positivity) (hstep_bounds m).1
    have hdx_abs : |x' m - x| = x - x' m := by rw [abs_sub_comm, abs_of_pos hpos_dx]
    have hT_div : (4 / 3 : ℝ) * (lam * (b : ℝ)) ^ m ≤ |T| / |x' m - x| := by
      rw [hdx_abs, le_div_iff₀ hpos_dx]
      calc (4 / 3 : ℝ) * (lam * (b : ℝ)) ^ m * (x - x' m)
          ≤ (4 / 3 : ℝ) * (lam * (b : ℝ)) ^ m * (3 / (4 * (b : ℝ) ^ m)) := by
            gcongr; exact (hstep_bounds m).2
        _ = lam ^ m := by rw [mul_pow]; field_simp [pow_ne_zero m hb_pos.ne']
        _ ≤ |T| := hT_abs
    have hH_div : |H| / |x' m - x| ≤
        (2 * Real.pi / (lam * (b : ℝ) - 1)) * (lam * (b : ℝ)) ^ m :=
      (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr (hx'_ne m)))).mpr hH_le
    calc c * (lam * (b : ℝ)) ^ m
        = (4 / 3 : ℝ) * (lam * (b : ℝ)) ^ m -
            (2 * Real.pi / (lam * (b : ℝ) - 1)) * (lam * (b : ℝ)) ^ m := by dsimp [c]; ring
      _ ≤ |T| / |x' m - x| - |H| / |x' m - x| := sub_le_sub hT_div hH_div
      _ = (|T| - |H|) / |x' m - x| := (sub_div _ _ _).symm
      _ ≤ |H + T| / |x' m - x| := by
          gcongr
          have htri : |T| ≤ |H + T| + |H| := by
            simpa [show (H + T) - H = T by ring] using abs_sub (H + T) H
          linarith
      _ = |(weierstrassCos lam b (x' m) - weierstrassCos lam b x) / (x' m - x)| := by
          rw [hW_eq, abs_div]
  have hderiv : Tendsto (fun m : ℕ ↦
      |(weierstrassCos lam b (x' m) - weierstrassCos lam b x) / (x' m - x)|)
      atTop (𝓝 |deriv (weierstrassCos lam b) x|) := by
    have hslope : Tendsto (fun y : ℝ ↦
        (weierstrassCos lam b y - weierstrassCos lam b x) / (y - x))
        (𝓝[≠] x) (𝓝 (deriv (weierstrassCos lam b) x)) := by
      have hs : Tendsto (fun y : ℝ ↦ slope (weierstrassCos lam b) x y) (𝓝[≠] x)
          (𝓝 (deriv (weierstrassCos lam b) x)) := hdiff.hasDerivAt.tendsto_slope
      simpa only [slope_def_field] using hs
    exact (hslope.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx'_tend
      (Eventually.of_forall hx'_ne))).abs
  have htend_top : Tendsto (fun m : ℕ ↦ c * (lam * (b : ℝ)) ^ m) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hlb_gt).const_mul_atTop hc_pos
  rcases ((htend_top.eventually_gt_atTop (|deriv (weierstrassCos lam b) x| + 1)).and
    (hderiv.eventually (gt_mem_nhds (lt_add_one _)))).exists with ⟨m, hm_gt, hm_lt⟩
  linarith [hquot_lb m]

end Real
