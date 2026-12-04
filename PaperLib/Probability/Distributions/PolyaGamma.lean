/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# The Unit-Shape Pólya–Gamma Distribution

This module formalizes the unit-shape Pólya–Gamma probability distribution family
$\mathrm{PG}(1, b)$ ($b \in \mathbb{R}$) introduced by Polson, Scott, and Windle (2013), together
with its infinite-series representation via independent rate-one exponential random variables,
Euler's infinite product for the hyperbolic cosine function, the Laplace transform of
$\mathrm{PG}(1, 0)$, the exponential tilting construction of $\mathrm{PG}(1, b)$, and the
Polson–Scott–Windle logistic Gaussian-mixture identity.

## Main declarations

* `Real.hasSum_one_div_two_mul_add_one_sq`: the Basel odd-square sum
  $\sum_{k=0}^\infty \frac{1}{(2k + 1)^2} = \frac{\pi^2}{8}$.
* `Complex.tendsto_cosh_prod`, `Real.tendsto_cosh_prod`: Euler's infinite product formula for
  complex and real $\cosh$.
* `ProbabilityTheory.polyaGammaWeight`, `ProbabilityTheory.polyaGammaSeries`,
  `ProbabilityTheory.polyaGammaZeroMeasure`: the series weights
  $w_k = \frac{2}{(2k + 1)^2 \pi^2}$, the coordinatewise series map, and the base Pólya–Gamma law
  $\mathrm{PG}(1, 0)$ on $\mathbb{R}$, with `polyaGammaWeight_pos`, `hasSum_polyaGammaWeight`,
  `isProbabilityMeasure_polyaGammaZeroMeasure`, `polyaGammaZeroMeasure_ae_pos`,
  `polyaGammaZeroMeasure_Ioi`, `integrable_id_polyaGammaZeroMeasure`,
  `integral_id_polyaGammaZeroMeasure`, `integrable_exp_neg_mul_polyaGammaZeroMeasure`, and
  `integral_exp_neg_mul_polyaGammaZeroMeasure`.
* `ProbabilityTheory.polyaGammaTilt`, `ProbabilityTheory.polyaGammaMeasure`: the exponential
  tilting density $\cosh(b / 2) \exp(-b^2 \omega / 2)$ and the tilted Pólya–Gamma law
  $\mathrm{PG}(1, b)$ on $\mathbb{R}$, with `polyaGammaMeasure_zero`, `polyaGammaMeasure_neg`,
  `isProbabilityMeasure_polyaGammaMeasure`, `polyaGammaMeasure_ae_pos`, `polyaGammaMeasure_Ioi`,
  `measurable_polyaGammaMeasure`, `integrable_polyaGammaMeasure_iff`,
  `integral_polyaGammaMeasure_eq`, `integrable_id_polyaGammaMeasure`, and
  `integral_id_polyaGammaMeasure_le`.
* `ProbabilityTheory.polyaGamma_logistic_identity`,
  `ProbabilityTheory.polyaGamma_logistic_identity_one_zero`: the Polson–Scott–Windle binomial
  logistic scale-mixture identity and its concrete specialization at $(y, \psi) = (1, 0)$.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Nat ProbabilityTheory Topology

/-! ### Basel odd-square sum and Euler's infinite product for `cosh` -/

private lemma sum_range_two_mul_split {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ j ∈ Finset.range (2 * N), f j =
      (∑ k ∈ Finset.range N, f (2 * k)) + (∑ k ∈ Finset.range N, f (2 * k + 1)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [add_assoc, add_left_comm, add_comm]

/-- The sum of the reciprocals of the odd squares equals $\pi^2 / 8$. -/
theorem Real.hasSum_one_div_two_mul_add_one_sq :
    HasSum (fun k : ℕ ↦ 1 / ((2 * (k : ℝ) + 1) ^ 2)) (Real.pi ^ 2 / 8) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by positivity)]
  have hzeta : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (1 : ℝ) / (n : ℝ) ^ 2)
      atTop (𝓝 (Real.pi ^ 2 / 6)) := hasSum_zeta_two.tendsto_sum_nat
  have h2N : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (2 * N), (1 : ℝ) / (n : ℝ) ^ 2)
      atTop (𝓝 (Real.pi ^ 2 / 6)) :=
    hzeta.comp (tendsto_id.const_mul_atTop' zero_lt_two)
  have heven : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (1 : ℝ) / ((2 * k : ℕ) : ℝ) ^ 2)
      atTop (𝓝 ((Real.pi ^ 2 / 6) / 4)) := by
    refine (hzeta.div_const 4).congr (fun N ↦ ?_)
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast
    ring
  have hdiff := h2N.sub heven
  rw [show Real.pi ^ 2 / 6 - (Real.pi ^ 2 / 6) / 4 = Real.pi ^ 2 / 8 by ring] at hdiff
  refine hdiff.congr (fun N ↦ ?_)
  rw [sum_range_two_mul_split (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) N, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  push_cast
  rfl

private lemma prod_range_two_mul_split {M : Type*} [CommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∏ j ∈ Finset.range (2 * N), f j =
      (∏ k ∈ Finset.range N, f (2 * k)) * (∏ k ∈ Finset.range N, f (2 * k + 1)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.prod_range_succ, Finset.prod_range_succ, ih,
      Finset.prod_range_succ, Finset.prod_range_succ]
    simp only [mul_assoc, mul_left_comm, mul_comm]

private lemma tendsto_cos_pi_mul_prod_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range N, (1 - 4 * w ^ 2 / (2 * (k : ℂ) + 1) ^ 2))
      atTop (𝓝 (Complex.cos (Real.pi * w))) := by
  have hw0 : w ≠ 0 := by intro h; simp [h] at hw
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsin_ne : Complex.sin (Real.pi * w) ≠ 0 := by
    rw [Complex.sin_ne_zero_iff]
    intro k hk
    have him := congr_arg Complex.im hk
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.intCast_im, Complex.intCast_re, mul_zero] at him
    exact (mul_pos Real.pi_pos hw).ne' him
  have h1 := Complex.tendsto_euler_sin_prod w
  have h2 := Complex.tendsto_euler_sin_prod (2 * w)
  have hquot : Tendsto (fun N : ℕ ↦
      ((Real.pi : ℂ) * (2 * w) *
        ∏ j ∈ Finset.range (2 * N), (1 - (2 * w) ^ 2 / ((j : ℂ) + 1) ^ 2)) /
      (2 * ((Real.pi : ℂ) * w *
        ∏ j ∈ Finset.range N, (1 - w ^ 2 / ((j : ℂ) + 1) ^ 2))))
      atTop
      (𝓝 (Complex.sin ((Real.pi : ℂ) * (2 * w)) / (2 * Complex.sin ((Real.pi : ℂ) * w)))) := by
    refine Tendsto.div (h2.comp (tendsto_id.const_mul_atTop' zero_lt_two)) (h1.const_mul 2) ?_
    exact mul_ne_zero two_ne_zero hsin_ne
  have hlim_eq : Complex.sin ((Real.pi : ℂ) * (2 * w)) / (2 * Complex.sin ((Real.pi : ℂ) * w)) =
      Complex.cos ((Real.pi : ℂ) * w) := by
    rw [show (Real.pi : ℂ) * (2 * w) = 2 * ((Real.pi : ℂ) * w) by ring, Complex.sin_two_mul]
    field_simp [hsin_ne]
  rw [hlim_eq] at hquot
  refine hquot.congr (fun N ↦ ?_)
  have hsplit := prod_range_two_mul_split
    (fun j : ℕ ↦ (1 : ℂ) - (2 * w) ^ 2 / ((j : ℂ) + 1) ^ 2) N
  rw [hsplit]
  have heven_eq : (∏ k ∈ Finset.range N, ((1 : ℂ) - (2 * w) ^ 2 / ((↑(2 * k) : ℂ) + 1) ^ 2)) =
      ∏ k ∈ Finset.range N, (1 - 4 * w ^ 2 / (2 * (k : ℂ) + 1) ^ 2) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    push_cast
    ring
  have hodd_eq : (∏ k ∈ Finset.range N, ((1 : ℂ) - (2 * w) ^ 2 / ((↑(2 * k + 1) : ℂ) + 1) ^ 2)) =
      ∏ k ∈ Finset.range N, (1 - w ^ 2 / ((k : ℂ) + 1) ^ 2) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hden : (↑(2 * k + 1) + 1 : ℂ) ^ 2 = 4 * ((k : ℂ) + 1) ^ 2 := by push_cast; ring
    rw [hden, show (2 * w) ^ 2 = 4 * w ^ 2 by ring,
      mul_div_mul_left (w ^ 2) (((k : ℂ) + 1) ^ 2) (by norm_num : (4 : ℂ) ≠ 0)]
  rw [heven_eq, hodd_eq]
  set P_even : ℂ := ∏ k ∈ Finset.range N, (1 - 4 * w ^ 2 / (2 * (k : ℂ) + 1) ^ 2)
  set P_odd : ℂ := ∏ k ∈ Finset.range N, (1 - w ^ 2 / ((k : ℂ) + 1) ^ 2)
  have hprod_ne : P_odd ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro k _ hzero
    have hk1 : ((k : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k
    have hsq : w ^ 2 = ((k : ℂ) + 1) ^ 2 := by
      have hsub := sub_eq_zero.mp hzero
      exact (div_eq_one_iff_eq (pow_ne_zero 2 hk1)).mp hsub.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hweq | hweq
    · have him := congr_arg Complex.im hweq
      simp at him
      linarith
    · have him := congr_arg Complex.im hweq
      simp at him
      linarith
  have hnum : (Real.pi : ℂ) * (2 * w) * (P_even * P_odd) =
      P_even * (2 * ((Real.pi : ℂ) * w * P_odd)) := by ring
  have hden_ne : 2 * ((Real.pi : ℂ) * w * P_odd) ≠ 0 :=
    mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero hpi0 hw0) hprod_ne)
  rw [hnum, mul_div_cancel_right₀ P_even hden_ne]

/-- Euler's infinite product formula for the complex hyperbolic cosine function:
$$\cosh z = \prod_{k=0}^\infty \left(1 + \frac{4 z^2}{(2k + 1)^2 \pi^2}\right).$$ -/
theorem Complex.tendsto_cosh_prod (z : ℂ) :
    Tendsto (fun N : ℕ ↦
        ∏ k ∈ Finset.range N, (1 + 4 * z ^ 2 / (((2 * (k : ℂ) + 1) ^ 2) * (Real.pi : ℂ) ^ 2)))
      atTop (𝓝 (Complex.cosh z)) := by
  let term (k : ℕ) (w : ℂ) : ℂ := -4 * w ^ 2 / (2 * (k : ℂ) + 1) ^ 2
  have hsum_dom (R : ℝ) : Summable (fun k : ℕ ↦ 4 * R ^ 2 * (1 / ((2 * (k : ℝ) + 1) ^ 2))) :=
    Real.hasSum_one_div_two_mul_add_one_sq.summable.mul_left (4 * R ^ 2)
  have hnorm_term (k : ℕ) (w : ℂ) :
      ‖term k w‖ = 4 * ‖w‖ ^ 2 * (1 / ((2 * (k : ℝ) + 1) ^ 2)) := by
    have hk_pos : 0 < 2 * (k : ℝ) + 1 := by positivity
    dsimp only [term]
    rw [norm_div, norm_mul, norm_neg, Complex.norm_ofNat, norm_pow, norm_pow]
    have hcast : ‖(2 * (k : ℂ) + 1)‖ = 2 * (k : ℝ) + 1 := by
      have hc : (2 * (k : ℂ) + 1) = ((2 * (k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [hc, Complex.norm_of_nonneg hk_pos.le]
    rw [hcast]
    ring
  have hcont_tprod : Continuous (fun w : ℂ ↦ ∏' k : ℕ, (1 + term k w)) := by
    rw [continuous_iff_continuousAt]
    intro w₀
    let K : Set ℂ := Metric.closedBall w₀ 1
    have hK : IsCompact K := isCompact_closedBall w₀ 1
    let R : ℝ := ‖w₀‖ + 1
    have hbound : ∀ᶠ k in atTop, ∀ w ∈ K, ‖term k w‖ ≤
        4 * R ^ 2 * (1 / ((2 * (k : ℝ) + 1) ^ 2)) := by
      refine Eventually.of_forall fun k w hw ↦ ?_
      have hwR : ‖w‖ ≤ R := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hw
        linarith [norm_sub_rev w w₀, norm_sub_norm_le w w₀]
      have hR0 : 0 ≤ R := by positivity
      have hpow : ‖w‖ ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by rw [abs_norm, abs_of_nonneg hR0]; exact hwR)
      rw [hnorm_term]
      gcongr
    have hunif : HasProdUniformlyOn (fun k w ↦ 1 + term k w)
        (fun w ↦ ∏' k : ℕ, (1 + term k w)) K :=
      Summable.hasProdUniformlyOn_nat_one_add hK (hsum_dom R) hbound
        (fun k ↦ Continuous.continuousOn (by dsimp only [term]; fun_prop))
    have hcont_prod (N : ℕ) : ContinuousOn (fun w ↦ ∏ k ∈ Finset.range N, (1 + term k w)) K :=
      Continuous.continuousOn (by dsimp only [term]; fun_prop)
    have hcontOn : ContinuousOn (fun w ↦ ∏' k : ℕ, (1 + term k w)) K :=
      hunif.tendstoUniformlyOn_finsetRange.continuousOn
        ((Eventually.of_forall hcont_prod).frequently)
    exact hcontOn.continuousAt (Metric.closedBall_mem_nhds w₀ zero_lt_one)
  have hmult (w : ℂ) : Multipliable (fun k : ℕ ↦ 1 + term k w) :=
    multipliable_one_add_of_summable ((hsum_dom ‖w‖).congr fun k ↦ (hnorm_term k w).symm)
  have hcos_im_nonneg {w : ℂ} (hw : 0 ≤ w.im) :
      (∏' k : ℕ, (1 + term k w)) = Complex.cos (Real.pi * w) := by
    let seq (n : ℕ) : ℂ := w + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I
    have hseq_im (n : ℕ) : 0 < (seq n).im := by
      dsimp only [seq]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have hseq_eq (n : ℕ) : (∏' k : ℕ, (1 + term k (seq n))) = Complex.cos (Real.pi * seq n) := by
      have ht1 := (hmult (seq n)).hasProd.tendsto_prod_nat
      have ht2 : Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range N, (1 + term k (seq n)))
          atTop (𝓝 (Complex.cos (Real.pi * seq n))) := by
        refine (tendsto_cos_pi_mul_prod_of_im_pos (hseq_im n)).congr (fun N ↦ ?_)
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        dsimp only [term]
        ring
      exact tendsto_nhds_unique ht1 ht2
    have hseq_tendsto : Tendsto seq atTop (𝓝 w) := by
      dsimp only [seq]
      rw [show 𝓝 w = 𝓝 (w + ((0 : ℝ) : ℂ) * Complex.I) by simp]
      refine tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0).comp ?_ |>.mul_const _)
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    have hlhs : Tendsto (fun n ↦ ∏' k : ℕ, (1 + term k (seq n))) atTop
        (𝓝 (∏' k : ℕ, (1 + term k w))) :=
      (hcont_tprod.tendsto w).comp hseq_tendsto
    have hrhs : Tendsto (fun n ↦ Complex.cos (Real.pi * seq n)) atTop
        (𝓝 (Complex.cos (Real.pi * w))) :=
      ((Continuous.tendsto (by fun_prop : Continuous fun u : ℂ ↦ Complex.cos (Real.pi * u)) w).comp
        hseq_tendsto)
    exact tendsto_nhds_unique hlhs (hrhs.congr (fun n ↦ (hseq_eq n).symm))
  have hcos_eq (w : ℂ) : (∏' k : ℕ, (1 + term k w)) = Complex.cos (Real.pi * w) := by
    rcases le_total 0 w.im with hw | hw
    · exact hcos_im_nonneg hw
    · have hw' : 0 ≤ (-w).im := by simp [hw]
      have hterm_neg : (fun k ↦ 1 + term k (-w)) = (fun k ↦ 1 + term k w) := by
        ext k; dsimp only [term]; ring
      rw [← hterm_neg, hcos_im_nonneg hw', mul_neg, Complex.cos_neg]
  let w : ℂ := z * Complex.I / (Real.pi : ℂ)
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hw_lim : Complex.cos (Real.pi * w) = Complex.cosh z := by
    dsimp only [w]
    rw [mul_div_cancel₀ _ hpi0, Complex.cos_mul_I]
  have htprod := (hmult w).hasProd.tendsto_prod_nat
  rw [hcos_eq w, hw_lim] at htprod
  refine htprod.congr (fun N ↦ Finset.prod_congr rfl fun k _ ↦ ?_)
  dsimp only [term, w]
  have hk_ne : (2 * (k : ℂ) + 1) ≠ 0 := by
    exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
  have hsqw : (z * Complex.I / (Real.pi : ℂ)) ^ 2 = -z ^ 2 / (Real.pi : ℂ) ^ 2 := by
    rw [div_pow, mul_pow, Complex.I_sq]
    ring
  rw [hsqw]
  field_simp [hpi0, hk_ne]

/-- Euler's infinite product formula for the real hyperbolic cosine function:
$$\cosh x = \prod_{k=0}^\infty \left(1 + \frac{4 x^2}{(2k + 1)^2 \pi^2}\right).$$ -/
theorem Real.tendsto_cosh_prod (x : ℝ) :
    Tendsto (fun N : ℕ ↦
        ∏ k ∈ Finset.range N, (1 + 4 * x ^ 2 / (((2 * (k : ℝ) + 1) ^ 2) * Real.pi ^ 2)))
      atTop (𝓝 (Real.cosh x)) := by
  have hc := (Complex.continuous_re.tendsto (Complex.cosh (x : ℂ))).comp
    (Complex.tendsto_cosh_prod (x : ℂ))
  rw [← Complex.ofReal_cosh, Complex.ofReal_re] at hc
  refine hc.congr (fun N ↦ ?_)
  rw [Function.comp_apply]
  have hcast : (∏ k ∈ Finset.range N,
      (1 + 4 * (x : ℂ) ^ 2 / (((2 * (k : ℂ) + 1) ^ 2) * (Real.pi : ℂ) ^ 2))) =
      ((∏ k ∈ Finset.range N,
        (1 + 4 * x ^ 2 / (((2 * (k : ℝ) + 1) ^ 2) * Real.pi ^ 2)) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.ofReal_re]

namespace ProbabilityTheory

/-! ### Pólya–Gamma series weights and the base law $\mathrm{PG}(1, 0)$ -/

/-- The $k$-th series weight $w_k = \frac{2}{(2k + 1)^2 \pi^2}$ in the infinite exponential
representation of $\mathrm{PG}(1, 0)$. -/
noncomputable def polyaGammaWeight (k : ℕ) : ℝ :=
  2 / ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2)

/-- Unfolding identity for `polyaGammaWeight`. -/
theorem polyaGammaWeight_def :
    polyaGammaWeight = fun k : ℕ ↦ 2 / ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) := rfl

@[grind =]
theorem polyaGammaWeight_apply (k : ℕ) :
    polyaGammaWeight k = 2 / ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) := rfl

/-- Every Pólya–Gamma weight $w_k$ is strictly positive. -/
theorem polyaGammaWeight_pos (k : ℕ) : 0 < polyaGammaWeight k := by
  rw [polyaGammaWeight_apply]
  positivity

/-- Every Pólya–Gamma weight $w_k$ is nonnegative. -/
theorem polyaGammaWeight_nonneg (k : ℕ) : 0 ≤ polyaGammaWeight k :=
  (polyaGammaWeight_pos k).le

/-- The Pólya–Gamma weights sum to $1 / 4$, matching $\mathbb{E}[\mathrm{PG}(1, 0)] = 1 / 4$. -/
theorem hasSum_polyaGammaWeight : HasSum polyaGammaWeight (1 / 4) := by
  have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  have hmul := Real.hasSum_one_div_two_mul_add_one_sq.mul_left (2 / Real.pi ^ 2)
  have hrhs : (2 / Real.pi ^ 2) * (Real.pi ^ 2 / 8) = 1 / 4 := by
    field_simp [hpi]
    ring
  have hfun : (fun k : ℕ ↦ (2 / Real.pi ^ 2) * (1 / (2 * (k : ℝ) + 1) ^ 2)) =
      polyaGammaWeight := by
    ext k
    rw [polyaGammaWeight_apply]
    have hk_ne : (2 * (k : ℝ) + 1) ^ 2 ≠ 0 := by positivity
    field_simp [hpi, hk_ne]
  simpa only [hrhs, hfun] using hmul

/-- The Pólya–Gamma weight sequence is summable. -/
theorem summable_polyaGammaWeight : Summable polyaGammaWeight :=
  hasSum_polyaGammaWeight.summable

/-- The total sum of `polyaGammaWeight` is `1 / 4`. -/
@[simp]
theorem tsum_polyaGammaWeight : (∑' k : ℕ, polyaGammaWeight k) = 1 / 4 :=
  hasSum_polyaGammaWeight.tsum_eq

/-- The coordinatewise series map $\omega \mapsto \sum_{k=0}^\infty w_k \max(0, \omega_k)$
realizing $\mathrm{PG}(1, 0)$ on the product space $\mathbb{N} \to \mathbb{R}$. -/
noncomputable def polyaGammaSeries (ω : ℕ → ℝ) : ℝ :=
  ∑' k : ℕ, polyaGammaWeight k * max 0 (ω k)

/-- Unfolding identity for `polyaGammaSeries`. -/
theorem polyaGammaSeries_def :
    polyaGammaSeries = fun ω : ℕ → ℝ ↦ ∑' k : ℕ, polyaGammaWeight k * max 0 (ω k) := rfl

@[simp, grind =]
theorem polyaGammaSeries_apply (ω : ℕ → ℝ) :
    polyaGammaSeries ω = ∑' k : ℕ, polyaGammaWeight k * max 0 (ω k) := rfl

/-- `polyaGammaSeries` is everywhere nonnegative. -/
theorem polyaGammaSeries_nonneg (ω : ℕ → ℝ) : 0 ≤ polyaGammaSeries ω :=
  tsum_nonneg fun k ↦ mul_nonneg (polyaGammaWeight_nonneg k) (le_max_left 0 (ω k))

/-- `polyaGammaSeries` is Borel measurable on `ℕ → ℝ`. -/
@[fun_prop]
theorem measurable_polyaGammaSeries : Measurable polyaGammaSeries := by
  have hterm (k : ℕ) : Measurable (fun ω : ℕ → ℝ ↦
      ENNReal.ofReal (polyaGammaWeight k * max 0 (ω k))) := by fun_prop
  have htsum : Measurable (fun ω : ℕ → ℝ ↦
      (∑' k : ℕ, ENNReal.ofReal (polyaGammaWeight k * max 0 (ω k))).toReal) :=
    (Measurable.tsum hterm).ennreal_toReal
  have heq : polyaGammaSeries = fun ω : ℕ → ℝ ↦
      (∑' k : ℕ, ENNReal.ofReal (polyaGammaWeight k * max 0 (ω k))).toReal := by
    ext ω
    rw [polyaGammaSeries_apply]
    have hnn (k : ℕ) : 0 ≤ polyaGammaWeight k * max 0 (ω k) :=
      mul_nonneg (polyaGammaWeight_nonneg k) (le_max_left 0 (ω k))
    rw [ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)]
    exact tsum_congr fun k ↦ (ENNReal.toReal_ofReal (hnn k)).symm
  rwa [heq]

/-- The base Pólya–Gamma probability measure $\mathrm{PG}(1, 0)$ on $\mathbb{R}$, defined as the
pushforward of the countable product of rate-one exponential laws along `polyaGammaSeries`. -/
noncomputable def polyaGammaZeroMeasure : Measure ℝ :=
  (Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)).map polyaGammaSeries

/-- Unfolding identity for `polyaGammaZeroMeasure`. -/
theorem polyaGammaZeroMeasure_def :
    polyaGammaZeroMeasure =
      (Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)).map polyaGammaSeries := rfl

/-- $\mathrm{PG}(1, 0)$ is a probability measure on $\mathbb{R}$. -/
instance isProbabilityMeasure_polyaGammaZeroMeasure :
    IsProbabilityMeasure polyaGammaZeroMeasure := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [polyaGammaZeroMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_polyaGammaSeries.aemeasurable).mpr
    inferInstance

private lemma lintegral_polyaGammaTerm (k : ℕ) :
    (∫⁻ ω, ENNReal.ofReal (polyaGammaWeight k * max 0 (ω k))
      ∂Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)) = ENNReal.ofReal (polyaGammaWeight k) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  set P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)
  have heval : P.map (fun ω : ℕ → ℝ ↦ ω k) = expMeasure 1 :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ expMeasure 1) k
  have hmap := lintegral_map
    (show Measurable fun x : ℝ ↦ ENNReal.ofReal (polyaGammaWeight k * max 0 x) by fun_prop)
    (measurable_pi_apply k) (μ := P)
  rw [heval] at hmap
  rw [← hmap]
  have hint_id : Integrable (fun x : ℝ ↦ polyaGammaWeight k * max 0 x) (expMeasure 1) := by
    have hid : Integrable (fun x : ℝ ↦ polyaGammaWeight k * x) (expMeasure 1) :=
      ((TauCeti.Probability.integrable_pow_expMeasure one_pos 1).congr
        (ae_of_all _ fun x ↦ pow_one x)).const_mul (polyaGammaWeight k)
    refine hid.congr ?_
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx
    rw [max_eq_right hx.le]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_id
    (ae_of_all _ fun x ↦ mul_nonneg (polyaGammaWeight_nonneg k) (le_max_left 0 x))]
  have hint_eq : (∫ x : ℝ, polyaGammaWeight k * max 0 x ∂expMeasure 1) =
      polyaGammaWeight k * ∫ x : ℝ, x ∂expMeasure 1 := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx
    rw [max_eq_right hx.le]
  rw [hint_eq, TauCeti.Probability.integral_id_expMeasure one_pos, inv_one, mul_one]

private lemma summable_of_tsum_ofReal_ne_top {f : ℕ → ℝ} (hnn : ∀ k, 0 ≤ f k)
    (hfin : (∑' k : ℕ, ENNReal.ofReal (f k)) ≠ ∞) : Summable f := by
  have hnnr : Summable (fun k : ℕ ↦ (f k).toNNReal) :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp hfin
  exact (NNReal.summable_coe.mpr hnnr).congr (fun k ↦ Real.coe_toNNReal (f k) (hnn k))

private lemma ae_summable_polyaGammaSeries :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1),
      Summable (fun k : ℕ ↦ polyaGammaWeight k * max 0 (ω k)) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  set P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)
  have hterm_meas (k : ℕ) :
      Measurable (fun ω : ℕ → ℝ ↦ ENNReal.ofReal (polyaGammaWeight k * max 0 (ω k))) := by
    fun_prop
  have hae_fin : ∀ᵐ ω ∂P,
      (∑' k : ℕ, ENNReal.ofReal (polyaGammaWeight k * max 0 (ω k))) < ∞ := by
    refine ae_lt_top (Measurable.tsum hterm_meas) ?_
    rw [lintegral_tsum fun k ↦ (hterm_meas k).aemeasurable,
      tsum_congr lintegral_polyaGammaTerm,
      ← ENNReal.ofReal_tsum_of_nonneg polyaGammaWeight_nonneg summable_polyaGammaWeight,
      tsum_polyaGammaWeight]
    exact ENNReal.ofReal_ne_top
  filter_upwards [hae_fin] with ω hω
  exact summable_of_tsum_ofReal_ne_top
    (fun k ↦ mul_nonneg (polyaGammaWeight_nonneg k) (le_max_left 0 (ω k))) hω.ne

private lemma lintegral_polyaGammaSeries_eq_quarter :
    (∫⁻ ω, ENNReal.ofReal (polyaGammaSeries ω)
      ∂Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)) = ENNReal.ofReal (1 / 4) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  set P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)
  have hterm_meas (k : ℕ) :
      Measurable (fun ω : ℕ → ℝ ↦ ENNReal.ofReal (polyaGammaWeight k * max 0 (ω k))) := by
    fun_prop
  have hcongr : (∫⁻ ω, ENNReal.ofReal (polyaGammaSeries ω) ∂P) =
      ∫⁻ ω, (∑' k : ℕ, ENNReal.ofReal (polyaGammaWeight k * max 0 (ω k))) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_summable_polyaGammaSeries] with ω hs
    rw [polyaGammaSeries_apply, ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ mul_nonneg (polyaGammaWeight_nonneg k) (le_max_left 0 (ω k))) hs]
  rw [hcongr, lintegral_tsum fun k ↦ (hterm_meas k).aemeasurable,
    tsum_congr lintegral_polyaGammaTerm,
    ← ENNReal.ofReal_tsum_of_nonneg polyaGammaWeight_nonneg summable_polyaGammaWeight,
    tsum_polyaGammaWeight]

/-- A $\mathrm{PG}(1, 0)$ random variable is almost surely strictly positive. -/
theorem polyaGammaZeroMeasure_ae_pos : ∀ᵐ x ∂polyaGammaZeroMeasure, 0 < x := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  set P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)
  have h0_pos : ∀ᵐ ω ∂P, 0 < ω 0 := by
    have heval : P.map (fun ω : ℕ → ℝ ↦ ω 0) = expMeasure 1 :=
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ expMeasure 1) 0
    have hae : (expMeasure 1) (Set.Ioi (0 : ℝ))ᶜ = 0 :=
      ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure 1)
    rw [← heval, Measure.map_apply (measurable_pi_apply 0) measurableSet_Ioi.compl] at hae
    exact ae_iff.mpr hae
  rw [polyaGammaZeroMeasure_def,
    ae_map_iff measurable_polyaGammaSeries.aemeasurable measurableSet_Ioi]
  filter_upwards [ae_summable_polyaGammaSeries, h0_pos] with ω hsum hω0
  change 0 < polyaGammaSeries ω
  rw [polyaGammaSeries_apply]
  have hterm0 : 0 < polyaGammaWeight 0 * max 0 (ω 0) :=
    mul_pos (polyaGammaWeight_pos 0) (lt_max_of_lt_right hω0)
  exact lt_of_lt_of_le hterm0
    (hsum.le_tsum 0 fun k _ ↦ mul_nonneg (polyaGammaWeight_nonneg k) (le_max_left 0 (ω k)))

/-- $\mathrm{PG}(1, 0)$ assigns full probability $1$ to $(0, \infty)$. -/
@[simp]
theorem polyaGammaZeroMeasure_Ioi : polyaGammaZeroMeasure (Set.Ioi 0) = 1 :=
  (mem_ae_iff_prob_eq_one measurableSet_Ioi).mp polyaGammaZeroMeasure_ae_pos

/-- The identity function is integrable under $\mathrm{PG}(1, 0)$. -/
theorem integrable_id_polyaGammaZeroMeasure :
    Integrable (fun x : ℝ ↦ x) polyaGammaZeroMeasure := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [polyaGammaZeroMeasure_def,
    integrable_map_measure (g := fun x : ℝ ↦ x) aestronglyMeasurable_id
      measurable_polyaGammaSeries.aemeasurable]
  refine ⟨measurable_polyaGammaSeries.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  simpa only [Function.comp_def, Real.eNorm_eq_ofReal (polyaGammaSeries_nonneg _),
    lintegral_polyaGammaSeries_eq_quarter] using ENNReal.ofReal_lt_top

/-- The expectation of $\mathrm{PG}(1, 0)$ equals $1 / 4$. -/
@[simp]
theorem integral_id_polyaGammaZeroMeasure :
    (∫ x, x ∂polyaGammaZeroMeasure) = 1 / 4 := by
  have hnn : ∀ᵐ x ∂polyaGammaZeroMeasure, 0 ≤ x :=
    polyaGammaZeroMeasure_ae_pos.mono fun _ hx ↦ hx.le
  have hofReal := ofReal_integral_eq_lintegral_ofReal integrable_id_polyaGammaZeroMeasure hnn
  have hlint : (∫⁻ x, ENNReal.ofReal x ∂polyaGammaZeroMeasure) = ENNReal.ofReal (1 / 4) := by
    rw [polyaGammaZeroMeasure_def,
      lintegral_map (f := fun x : ℝ ↦ ENNReal.ofReal x) (by fun_prop) measurable_polyaGammaSeries]
    exact lintegral_polyaGammaSeries_eq_quarter
  rw [hlint] at hofReal
  have hint_nn : 0 ≤ ∫ x, x ∂polyaGammaZeroMeasure := integral_nonneg_of_ae hnn
  have htoReal := congr_arg ENNReal.toReal hofReal
  simpa only [ENNReal.toReal_ofReal hint_nn,
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 / 4)] using htoReal

/-! ### Laplace transform of $\mathrm{PG}(1, 0)$ -/

/-- For every $t \ge 0$, the exponential integrand $\omega \mapsto \exp(-t \omega)$ is integrable
under $\mathrm{PG}(1, 0)$. -/
theorem integrable_exp_neg_mul_polyaGammaZeroMeasure {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω : ℝ ↦ Real.exp (-t * ω)) polyaGammaZeroMeasure := by
  refine (integrable_const (1 : ℝ)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [polyaGammaZeroMeasure_ae_pos] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
  nlinarith

/-- **Laplace transform of $\mathrm{PG}(1, 0)$**: for every $t \ge 0$,
$$\int_{\mathbb{R}} e^{-t \omega}\,\mathrm{d}\mathrm{PG}(1, 0)(\omega)
  = \frac{1}{\cosh(\sqrt{t / 2})}.$$ -/
theorem integral_exp_neg_mul_polyaGammaZeroMeasure {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω, Real.exp (-t * ω) ∂polyaGammaZeroMeasure) = (Real.cosh (Real.sqrt (t / 2)))⁻¹ := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  set P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)
  rw [polyaGammaZeroMeasure_def,
    integral_map measurable_polyaGammaSeries.aemeasurable
      (Measurable.aestronglyMeasurable (by fun_prop))]
  let F (N : ℕ) (ω : ℕ → ℝ) : ℝ :=
    ∏ k ∈ Finset.range N, Real.exp ((-t * polyaGammaWeight k) * max 0 (ω k))
  have hF_meas (N : ℕ) : AEStronglyMeasurable (F N) P :=
    (Measurable.aestronglyMeasurable (by dsimp only [F]; fun_prop))
  have hF_bound (N : ℕ) : ∀ᵐ ω ∂P, ‖F N ω‖ ≤ 1 := by
    refine ae_of_all _ fun ω ↦ ?_
    dsimp only [F]
    rw [← Real.exp_sum, Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    refine Finset.sum_nonpos fun k _ ↦ ?_
    have hprod_nn : 0 ≤ t * polyaGammaWeight k * max 0 (ω k) :=
      mul_nonneg (mul_nonneg ht (polyaGammaWeight_nonneg k)) (le_max_left 0 (ω k))
    linarith
  have hF_lim : ∀ᵐ ω ∂P, Tendsto (fun N ↦ F N ω) atTop
      (𝓝 (Real.exp (-t * polyaGammaSeries ω))) := by
    filter_upwards [ae_summable_polyaGammaSeries] with ω hsum
    have hsum' : HasSum (fun k : ℕ ↦ (-t * polyaGammaWeight k) * max 0 (ω k))
        (-t * polyaGammaSeries ω) := by
      rw [polyaGammaSeries_apply]
      simpa only [mul_assoc] using hsum.hasSum.mul_left (-t)
    have htend := (Real.continuous_exp.tendsto (-t * polyaGammaSeries ω)).comp
      hsum'.tendsto_sum_nat
    refine htend.congr (fun N ↦ ?_)
    dsimp only [Function.comp_apply, F]
    rw [Real.exp_sum]
  have hdct := tendsto_integral_of_dominated_convergence (fun _ : ℕ → ℝ ↦ (1 : ℝ))
    hF_meas (integrable_const 1) hF_bound hF_lim
  have hindep : iIndepFun (fun (k : ℕ) (ω : ℕ → ℝ) ↦
      Real.exp ((-t * polyaGammaWeight k) * max 0 (ω k))) P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ expMeasure 1)
      (X := fun k x ↦ Real.exp ((-t * polyaGammaWeight k) * max 0 x)) (fun k ↦ by fun_prop)
  have hfactor (k : ℕ) :
      (∫ ω, Real.exp ((-t * polyaGammaWeight k) * max 0 (ω k)) ∂P) =
        (1 + t * polyaGammaWeight k)⁻¹ := by
    have heval : P.map (fun ω : ℕ → ℝ ↦ ω k) = expMeasure 1 :=
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ expMeasure 1) k
    have hmap := integral_map (measurable_pi_apply k).aemeasurable
      (f := fun x : ℝ ↦ Real.exp ((-t * polyaGammaWeight k) * max 0 x))
      (Measurable.aestronglyMeasurable (by fun_prop)) (μ := P)
    rw [heval] at hmap
    rw [← hmap]
    have hcongr : (∫ x : ℝ, Real.exp ((-t * polyaGammaWeight k) * max 0 x) ∂expMeasure 1) =
        ∫ x : ℝ, Real.exp ((-t * polyaGammaWeight k) * x) ∂expMeasure 1 := by
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx
      rw [max_eq_right hx.le]
    have hlt1 : -t * polyaGammaWeight k < 1 := by
      have hnn : 0 ≤ t * polyaGammaWeight k := mul_nonneg ht (polyaGammaWeight_nonneg k)
      linarith
    have hmgf := TauCeti.Probability.mgf_id_expMeasure one_pos hlt1
    rw [ProbabilityTheory.mgf] at hmgf
    simp only [id_eq] at hmgf
    rw [hcongr, hmgf]
    ring
  have hF_int_eq (N : ℕ) :
      (∫ ω, F N ω ∂P) = ∏ k ∈ Finset.range N, (1 + t * polyaGammaWeight k)⁻¹ := by
    dsimp only [F]
    have hind_sub : iIndepFun (fun (i : Finset.range N) (ω : ℕ → ℝ) ↦
        Real.exp ((-t * polyaGammaWeight i.1) * max 0 (ω i.1))) P :=
      hindep.precomp Subtype.val_injective
    have hprod := hind_sub.integral_fun_prod_eq_prod_integral
      (fun i ↦ Measurable.aestronglyMeasurable (by fun_prop))
    have hattach : (fun ω : ℕ → ℝ ↦ ∏ k ∈ Finset.range N,
        Real.exp ((-t * polyaGammaWeight k) * max 0 (ω k))) =
        (fun ω : ℕ → ℝ ↦ ∏ i : Finset.range N,
          Real.exp ((-t * polyaGammaWeight i.1) * max 0 (ω i.1))) := by
      ext ω
      exact (Finset.prod_coe_sort (Finset.range N)
        (fun k ↦ Real.exp ((-t * polyaGammaWeight k) * max 0 (ω k)))).symm
    rw [hattach, hprod, ← Finset.prod_coe_sort (Finset.range N)
      (fun k ↦ (1 + t * polyaGammaWeight k)⁻¹)]
    exact Finset.prod_congr rfl fun i _ ↦ hfactor i.1
  have hprod_tendsto : Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range N, (1 + t * polyaGammaWeight k)⁻¹)
      atTop (𝓝 ((Real.cosh (Real.sqrt (t / 2)))⁻¹)) := by
    have hcosh := Real.tendsto_cosh_prod (Real.sqrt (t / 2))
    have hcosh_ne : Real.cosh (Real.sqrt (t / 2)) ≠ 0 := (Real.cosh_pos _).ne'
    have hinv := hcosh.inv₀ hcosh_ne
    refine hinv.congr (fun N ↦ ?_)
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [polyaGammaWeight_apply, Real.sq_sqrt (by positivity : 0 ≤ t / 2)]
    congr 1
    ring
  exact tendsto_nhds_unique hdct (hprod_tendsto.congr fun N ↦ (hF_int_eq N).symm)

/-! ### Exponentially tilted Pólya–Gamma family $\mathrm{PG}(1, b)$ -/

/-- The exponential tilting density $\cosh(b / 2) \exp(-b^2 \omega / 2)$ defining
$\mathrm{PG}(1, b)$ with respect to $\mathrm{PG}(1, 0)$. -/
noncomputable def polyaGammaTilt (b ω : ℝ) : ℝ :=
  Real.cosh (b / 2) * Real.exp (-(b ^ 2 * ω / 2))

/-- Unfolding identity for `polyaGammaTilt`. -/
theorem polyaGammaTilt_def :
    polyaGammaTilt = fun b ω : ℝ ↦ Real.cosh (b / 2) * Real.exp (-(b ^ 2 * ω / 2)) := rfl

@[grind =]
theorem polyaGammaTilt_apply (b ω : ℝ) :
    polyaGammaTilt b ω = Real.cosh (b / 2) * Real.exp (-(b ^ 2 * ω / 2)) := rfl

/-- `polyaGammaTilt b ω` is strictly positive for all $b, \omega \in \mathbb{R}$. -/
theorem polyaGammaTilt_pos (b ω : ℝ) : 0 < polyaGammaTilt b ω := by
  rw [polyaGammaTilt_apply]
  exact mul_pos (Real.cosh_pos _) (Real.exp_pos _)

/-- `polyaGammaTilt b ω` is nonnegative for all $b, \omega \in \mathbb{R}$. -/
theorem polyaGammaTilt_nonneg (b ω : ℝ) : 0 ≤ polyaGammaTilt b ω :=
  (polyaGammaTilt_pos b ω).le

@[simp]
theorem polyaGammaTilt_zero (ω : ℝ) : polyaGammaTilt 0 ω = 1 := by
  simp [polyaGammaTilt_apply]

@[simp]
theorem polyaGammaTilt_neg (b ω : ℝ) : polyaGammaTilt (-b) ω = polyaGammaTilt b ω := by
  rw [polyaGammaTilt_apply, polyaGammaTilt_apply, neg_div, Real.cosh_neg, neg_sq]

@[fun_prop]
theorem measurable_polyaGammaTilt (b : ℝ) : Measurable (polyaGammaTilt b) := by
  rw [polyaGammaTilt_def]
  fun_prop

/-- The unit-shape Pólya–Gamma distribution $\mathrm{PG}(1, b)$ ($b \in \mathbb{R}$) on
$\mathbb{R}$, defined by exponentially tilting $\mathrm{PG}(1, 0)$ via `polyaGammaTilt b`. -/
noncomputable def polyaGammaMeasure (b : ℝ) : Measure ℝ :=
  polyaGammaZeroMeasure.withDensity (fun ω ↦ ENNReal.ofReal (polyaGammaTilt b ω))

/-- Unfolding identity for `polyaGammaMeasure`. -/
theorem polyaGammaMeasure_def (b : ℝ) :
    polyaGammaMeasure b =
      polyaGammaZeroMeasure.withDensity (fun ω ↦ ENNReal.ofReal (polyaGammaTilt b ω)) := rfl

@[grind =]
theorem polyaGammaMeasure_apply (b : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    polyaGammaMeasure b s =
      ∫⁻ ω in s, ENNReal.ofReal (polyaGammaTilt b ω) ∂polyaGammaZeroMeasure := by
  rw [polyaGammaMeasure_def, withDensity_apply _ hs]

/-- At parameter $b = 0$, $\mathrm{PG}(1, 0)$ recovers `polyaGammaZeroMeasure`. -/
@[simp]
theorem polyaGammaMeasure_zero : polyaGammaMeasure 0 = polyaGammaZeroMeasure := by
  rw [polyaGammaMeasure_def]
  simp

/-- Reflection symmetry: $\mathrm{PG}(1, -b) = \mathrm{PG}(1, b)$ for all $b \in \mathbb{R}$. -/
@[simp]
theorem polyaGammaMeasure_neg (b : ℝ) : polyaGammaMeasure (-b) = polyaGammaMeasure b := by
  have heq : (fun ω : ℝ ↦ ENNReal.ofReal (polyaGammaTilt (-b) ω)) =
      fun ω : ℝ ↦ ENNReal.ofReal (polyaGammaTilt b ω) := by
    ext ω
    rw [polyaGammaTilt_neg]
  rw [polyaGammaMeasure_def, polyaGammaMeasure_def, heq]

/-- `polyaGammaTilt b` is integrable with respect to `polyaGammaZeroMeasure`. -/
theorem integrable_polyaGammaTilt (b : ℝ) :
    Integrable (polyaGammaTilt b) polyaGammaZeroMeasure := by
  have heq : polyaGammaTilt b =
      fun ω : ℝ ↦ Real.cosh (b / 2) * Real.exp (-(b ^ 2 / 2) * ω) := by
    ext ω
    rw [polyaGammaTilt_apply]
    ring_nf
  rw [heq]
  exact (integrable_exp_neg_mul_polyaGammaZeroMeasure (by positivity)).const_mul _

/-- The normalizing identity $\int \mathrm{polyaGammaTilt}(b, \omega)\,\mathrm{d}\mathrm{PG}(1, 0)
= 1$. -/
@[simp]
theorem integral_polyaGammaTilt (b : ℝ) :
    (∫ ω, polyaGammaTilt b ω ∂polyaGammaZeroMeasure) = 1 := by
  have heq : (fun ω : ℝ ↦ polyaGammaTilt b ω) =
      fun ω : ℝ ↦ Real.cosh (b / 2) * Real.exp (-(b ^ 2 / 2) * ω) := by
    ext ω
    rw [polyaGammaTilt_apply]
    ring_nf
  rw [heq, integral_const_mul, integral_exp_neg_mul_polyaGammaZeroMeasure (by positivity)]
  have hsqrt : Real.sqrt ((b ^ 2 / 2) / 2) = |b| / 2 := by
    rw [show (b ^ 2 / 2) / 2 = (b / 2) ^ 2 by ring, Real.sqrt_sq_eq_abs, abs_div,
      abs_of_pos (two_pos : (0 : ℝ) < 2)]
  have hcosh_abs : Real.cosh (|b| / 2) = Real.cosh (b / 2) := by
    rcases le_total 0 b with hb | hb
    · rw [abs_of_nonneg hb]
    · rw [abs_of_nonpos hb, neg_div, Real.cosh_neg]
  rw [hsqrt, hcosh_abs, mul_inv_cancel₀ (Real.cosh_pos _).ne']

/-- Every $\mathrm{PG}(1, b)$ ($b \in \mathbb{R}$) is a probability measure on $\mathbb{R}$. -/
instance isProbabilityMeasure_polyaGammaMeasure (b : ℝ) :
    IsProbabilityMeasure (polyaGammaMeasure b) := by
  constructor
  rw [polyaGammaMeasure_apply b MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_polyaGammaTilt b)
      (ae_of_all _ (polyaGammaTilt_nonneg b)),
    integral_polyaGammaTilt b, ENNReal.ofReal_one]

/-- Every $\mathrm{PG}(1, b)$ random variable is almost surely strictly positive. -/
theorem polyaGammaMeasure_ae_pos (b : ℝ) : ∀ᵐ ω ∂polyaGammaMeasure b, 0 < ω := by
  rw [polyaGammaMeasure_def, ae_withDensity_iff (by fun_prop)]
  exact polyaGammaZeroMeasure_ae_pos.mono fun ω hω _ ↦ hω

/-- $\mathrm{PG}(1, b)$ assigns full probability $1$ to $(0, \infty)$ for all $b \in \mathbb{R}$. -/
@[simp]
theorem polyaGammaMeasure_Ioi (b : ℝ) : polyaGammaMeasure b (Set.Ioi 0) = 1 :=
  (mem_ae_iff_prob_eq_one measurableSet_Ioi).mp (polyaGammaMeasure_ae_pos b)

/-- The Pólya–Gamma family $b \mapsto \mathrm{PG}(1, b)$ is Borel measurable for the Giry
$\sigma$-algebra on `Measure ℝ`. -/
@[fun_prop]
theorem measurable_polyaGammaMeasure : Measurable polyaGammaMeasure := by
  have heq : polyaGammaMeasure =
      fun b : ℝ ↦ polyaGammaZeroMeasure.withDensity
        (fun ω : ℝ ↦ ENNReal.ofReal (polyaGammaTilt b ω)) := by
    ext1 b
    exact polyaGammaMeasure_def b
  rw [heq]
  refine measurable_withDensity (μ := polyaGammaZeroMeasure) ?_
  have huncurry : Function.uncurry
      (fun b ω : ℝ ↦ ENNReal.ofReal (polyaGammaTilt b ω)) =
      fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.cosh (p.1 / 2) * Real.exp (-(p.1 ^ 2 * p.2 / 2))) := by
    ext ⟨b, ω⟩
    rw [Function.uncurry_apply_pair, polyaGammaTilt_apply]
  rw [huncurry]
  fun_prop

/-- Integrability transfer between $\mathrm{PG}(1, b)$ and $\mathrm{PG}(1, 0)$. -/
theorem integrable_polyaGammaMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : ℝ) {g : ℝ → E} :
    Integrable g (polyaGammaMeasure b) ↔
      Integrable (fun ω ↦ Real.exp (-(b ^ 2 / 2) * ω) • g ω) polyaGammaZeroMeasure := by
  rw [polyaGammaMeasure_def,
    TauCeti.Probability.integrable_withDensity_ofReal_iff
      (measurable_polyaGammaTilt b).aemeasurable (ae_of_all _ (polyaGammaTilt_nonneg b))]
  have hcosh_ne : Real.cosh (b / 2) ≠ 0 := (Real.cosh_pos _).ne'
  have hcongr : (fun ω : ℝ ↦ polyaGammaTilt b ω • g ω) =
      fun ω : ℝ ↦ Real.cosh (b / 2) • (Real.exp (-(b ^ 2 / 2) * ω) • g ω) := by
    ext ω
    rw [polyaGammaTilt_apply, mul_smul]
    have hexp : -(b ^ 2 * ω / 2) = -(b ^ 2 / 2) * ω := by ring
    rw [hexp]
  rw [hcongr]
  exact integrable_smul_iff hcosh_ne _

/-- Expectation against $\mathrm{PG}(1, b)$ in terms of the base measure $\mathrm{PG}(1, 0)$:
$$\int_{\mathbb{R}} g(\omega)\,\mathrm{d}\mathrm{PG}(1, b)(\omega)
  = \cosh(b / 2) \int_{\mathbb{R}} e^{-b^2 \omega / 2} g(\omega)
    \,\mathrm{d}\mathrm{PG}(1, 0)(\omega).$$ -/
theorem integral_polyaGammaMeasure_eq (b : ℝ) (g : ℝ → ℝ) :
    (∫ ω, g ω ∂polyaGammaMeasure b) =
      Real.cosh (b / 2) * ∫ ω, Real.exp (-(b ^ 2 / 2) * ω) * g ω ∂polyaGammaZeroMeasure := by
  rw [polyaGammaMeasure_def,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_polyaGammaTilt b).aemeasurable (ae_of_all _ (polyaGammaTilt_nonneg b)) g,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [smul_eq_mul, polyaGammaTilt_apply]
  have hexp : -(b ^ 2 * ω / 2) = -(b ^ 2 / 2) * ω := by ring
  rw [hexp, mul_assoc]

/-- The identity function is integrable under $\mathrm{PG}(1, b)$ for all $b \in \mathbb{R}$. -/
theorem integrable_id_polyaGammaMeasure (b : ℝ) :
    Integrable (fun ω : ℝ ↦ ω) (polyaGammaMeasure b) := by
  rw [integrable_polyaGammaMeasure_iff]
  refine integrable_id_polyaGammaZeroMeasure.mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [polyaGammaZeroMeasure_ae_pos] with ω hω
  rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) hω.le)]
  have hexp_le : Real.exp (-(b ^ 2 / 2) * ω) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hb2 : 0 ≤ b ^ 2 / 2 := by positivity
    nlinarith
  nlinarith

/-- Uniform first-moment bound for $\mathrm{PG}(1, b)$: for every $b \in \mathbb{R}$,
$\mathbb{E}_{\mathrm{PG}(1, b)}[\omega] \le 1 / 4$. -/
theorem integral_id_polyaGammaMeasure_le (b : ℝ) :
    (∫ ω, ω ∂polyaGammaMeasure b) ≤ 1 / 4 := by
  set c : ℝ := b ^ 2 / 2
  have hc : 0 ≤ c := by positivity
  set μ : Measure ℝ := polyaGammaZeroMeasure
  have hf_int : Integrable (fun ω : ℝ ↦ Real.exp (-c * ω)) μ :=
    integrable_exp_neg_mul_polyaGammaZeroMeasure hc
  have hfg_int : Integrable (fun ω : ℝ ↦ Real.exp (-c * ω) * ω) μ := by
    have hid := integrable_id_polyaGammaMeasure b
    rw [integrable_polyaGammaMeasure_iff] at hid
    simpa only [smul_eq_mul, c] using hid
  have hg_int : Integrable (fun ω : ℝ ↦ ω) μ := integrable_id_polyaGammaZeroMeasure
  have hpointwise (ω : ℝ) :
      (ω - 1 / 4) * (Real.exp (-c * ω) - Real.exp (-c * (1 / 4))) ≤ 0 := by
    rcases le_total ω (1 / 4) with hle | hge
    · have hexp : Real.exp (-c * (1 / 4)) ≤ Real.exp (-c * ω) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    · have hexp : Real.exp (-c * ω) ≤ Real.exp (-c * (1 / 4)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have h_expand : (fun ω : ℝ ↦ (ω - 1 / 4) * (Real.exp (-c * ω) - Real.exp (-c * (1 / 4)))) =
      fun ω : ℝ ↦ (Real.exp (-c * ω) * ω - (1 / 4) * Real.exp (-c * ω)) -
        Real.exp (-c * (1 / 4)) * (ω - 1 / 4) := by
    ext ω
    ring
  have hint_sub1 :
      Integrable (fun ω : ℝ ↦ Real.exp (-c * ω) * ω - (1 / 4) * Real.exp (-c * ω)) μ :=
    hfg_int.sub (hf_int.const_mul (1 / 4))
  have hint_sub2 : Integrable (fun ω : ℝ ↦ Real.exp (-c * (1 / 4)) * (ω - 1 / 4)) μ :=
    (hg_int.sub (integrable_const (1 / 4))).const_mul _
  have hint_nonpos :
      (∫ ω, ((Real.exp (-c * ω) * ω - (1 / 4) * Real.exp (-c * ω)) -
        Real.exp (-c * (1 / 4)) * (ω - 1 / 4)) ∂μ) ≤ 0 := by
    rw [← h_expand]
    exact integral_nonpos hpointwise
  rw [integral_sub hint_sub1 hint_sub2,
    integral_sub hfg_int (hf_int.const_mul (1 / 4)),
    integral_const_mul, integral_const_mul,
    integral_sub hg_int (integrable_const (1 / 4)),
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_id_polyaGammaZeroMeasure, sub_self, mul_zero, sub_zero] at hint_nonpos
  have hle_base : (∫ ω, Real.exp (-c * ω) * ω ∂μ) ≤ (1 / 4) * ∫ ω, Real.exp (-c * ω) ∂μ := by
    linarith
  rw [integral_polyaGammaMeasure_eq]
  have hnorm : Real.cosh (b / 2) * ∫ ω, Real.exp (-c * ω) ∂μ = 1 := by
    have h1 := integral_polyaGammaTilt b
    have heq : (fun ω : ℝ ↦ polyaGammaTilt b ω) =
        fun ω : ℝ ↦ Real.cosh (b / 2) * Real.exp (-c * ω) := by
      ext ω
      rw [polyaGammaTilt_apply]
      have hexp : -(b ^ 2 * ω / 2) = -c * ω := by dsimp only [c]; ring
      rw [hexp]
    rwa [heq, integral_const_mul] at h1
  calc Real.cosh (b / 2) * ∫ ω, Real.exp (-(b ^ 2 / 2) * ω) * ω ∂μ
    _ ≤ Real.cosh (b / 2) * ((1 / 4) * ∫ ω, Real.exp (-c * ω) ∂μ) :=
        mul_le_mul_of_nonneg_left hle_base (Real.cosh_pos _).le
    _ = (1 / 4) * (Real.cosh (b / 2) * ∫ ω, Real.exp (-c * ω) ∂μ) := by ring
    _ = 1 / 4 := by rw [hnorm, mul_one]

/-! ### Polson–Scott–Windle logistic Gaussian-mixture identity and witnesses -/

/-- **Polson–Scott–Windle logistic identity** (2013, $a = 1$): for all $y, \psi \in \mathbb{R}$,
$$\frac{e^{y \psi}}{1 + e^\psi}
  = \frac{1}{2} e^{(y - 1/2)\psi}
    \int_{\mathbb{R}} e^{-(\psi^2 / 2)\omega}\,\mathrm{d}\mathrm{PG}(1, 0)(\omega).$$ -/
theorem polyaGamma_logistic_identity (y ψ : ℝ) :
    Real.exp (y * ψ) / (1 + Real.exp ψ) =
      (1 / 2) * Real.exp ((y - 1 / 2) * ψ) *
        ∫ ω, Real.exp (-(ψ ^ 2 / 2) * ω) ∂polyaGammaZeroMeasure := by
  have hlap := integral_exp_neg_mul_polyaGammaZeroMeasure (show 0 ≤ ψ ^ 2 / 2 by positivity)
  have hsqrt : Real.sqrt ((ψ ^ 2 / 2) / 2) = |ψ| / 2 := by
    rw [show (ψ ^ 2 / 2) / 2 = (ψ / 2) ^ 2 by ring, Real.sqrt_sq_eq_abs, abs_div,
      abs_of_pos (two_pos : (0 : ℝ) < 2)]
  have hcosh_abs : Real.cosh (|ψ| / 2) = Real.cosh (ψ / 2) := by
    rcases le_total 0 ψ with hψ | hψ
    · rw [abs_of_nonneg hψ]
    · rw [abs_of_nonpos hψ, neg_div, Real.cosh_neg]
  rw [hlap, hsqrt, hcosh_abs]
  have h1_pos : 0 < 1 + Real.exp ψ := by linarith [Real.exp_pos ψ]
  have hcosh_eq : 2 * Real.cosh (ψ / 2) = Real.exp (-(ψ / 2)) * (1 + Real.exp ψ) := by
    rw [Real.cosh_eq]
    have hexp_prod : Real.exp (-(ψ / 2)) * Real.exp ψ = Real.exp (ψ / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    linarith
  have hnum_eq : Real.exp ((y - 1 / 2) * ψ) = Real.exp (-(ψ / 2)) * Real.exp (y * ψ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hcosh_ne : Real.cosh (ψ / 2) ≠ 0 := (Real.cosh_pos _).ne'
  rw [hnum_eq]
  field_simp [h1_pos.ne', hcosh_ne]
  linarith [hcosh_eq]

/-- Concrete specialization of `polyaGamma_logistic_identity` at $(y, \psi) = (1, 0)$, witnessing
that both sides evaluate to $1 / 2$. -/
theorem polyaGamma_logistic_identity_one_zero :
    Real.exp (1 * 0) / (1 + Real.exp 0) =
      (1 / 2) * Real.exp ((1 - 1 / 2) * 0) *
        ∫ ω, Real.exp (-(0 ^ 2 / 2) * ω) ∂polyaGammaZeroMeasure ∧
      Real.exp (1 * 0) / (1 + Real.exp 0) = 1 / 2 := by
  refine ⟨polyaGamma_logistic_identity 1 0, ?_⟩
  norm_num

end ProbabilityTheory
