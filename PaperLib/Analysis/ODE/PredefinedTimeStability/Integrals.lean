/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.MeanInequalities

/-!
# Hardy $\ell^p$ Bounds and Canonical Predefined-Time Integral Families

This module provides reusable analytic foundations for predefined-time stability and multi-agent
consensus protocols, independently of dynamical systems definitions:

1. **Hardy's two-sided finite $\ell^p$ norm equivalence**: combining monotonicity of finite
   $\ell^p$ norms (`Real.Lq_le_Lp_of_nonneg`) with the sharp cardinality-scaled upper bound
   derived from Hölder's inequality (`Real.inner_le_Lp_mul_Lq`).
2. **Canonical predefined-time integral and convexity families**: three normalized time-scale
   kernels $\Phi$ on $(0, \infty)$ with $\int_0^\infty \Phi = 1$ and their dual strictly
   increasing convex generators $\Omega(z) = z\,\Phi(z)^{-1}$ on $[0, \infty)$:
   - the exponential-power family ($0 < p \le 1$),
   - the hyperbolic square-root family,
   - the bi-limit power-sum family evaluated in closed form via Euler's Beta–Gamma identity.
3. **Explicit normalization and sharpness**: the closed-form $\pi$ normalization of the symmetric
   quadratic-radical bi-limit kernel and equality attainment in Hardy's upper bound for constant
   vectors.

## Main definitions

* `PaperLib.Real.expPowTimeScale`, `PaperLib.Real.expPowOmega`: exponential-power time-scale
  kernel and dual generator.
* `PaperLib.Real.expSqrtTimeScale`, `PaperLib.Real.expSqrtOmega`: hyperbolic square-root
  time-scale kernel and dual generator.
* `PaperLib.Real.bilimitGamma`, `PaperLib.Real.bilimitTimeScale`, `PaperLib.Real.bilimitOmega`:
  bi-limit power-sum Beta–Gamma normalization constant, time-scale kernel, and dual generator.

## Main results

* `PaperLib.Real.Lp_le_card_rpow_mul_Lq_of_nonneg`, `PaperLib.Real.hardy_lp_ineq`: two-sided
  finite $\ell^p$ norm equivalence.
* `PaperLib.Real.continuousOn_expPowTimeScale`, `PaperLib.Real.expPowTimeScale_pos`,
  `PaperLib.Real.integrableOn_expPowTimeScale`, `PaperLib.Real.integral_expPowTimeScale_eq_one`,
  `PaperLib.Real.expPowOmega_zero`, `PaperLib.Real.expPowOmega_div_eq_inv_expPowTimeScale`,
  `PaperLib.Real.strictMonoOn_expPowOmega`, `PaperLib.Real.convexOn_expPowOmega`:
  exponential-power family properties.
* `PaperLib.Real.continuousOn_expSqrtTimeScale`, `PaperLib.Real.expSqrtTimeScale_pos`,
  `PaperLib.Real.integrableOn_expSqrtTimeScale`, `PaperLib.Real.integral_expSqrtTimeScale_eq_one`,
  `PaperLib.Real.expSqrtOmega_zero`, `PaperLib.Real.expSqrtOmega_div_eq_inv_expSqrtTimeScale`,
  `PaperLib.Real.strictMonoOn_expSqrtOmega`, `PaperLib.Real.convexOn_expSqrtOmega`:
  hyperbolic square-root family properties.
* `PaperLib.Real.bilimitGamma_pos`, `PaperLib.Real.continuousOn_bilimitTimeScale`,
  `PaperLib.Real.bilimitTimeScale_pos`, `PaperLib.Real.integrableOn_rpow_add_rpow_neg_pow`,
  `PaperLib.Real.integral_rpow_add_rpow_neg_pow_eq`, `PaperLib.Real.integrableOn_bilimitTimeScale`,
  `PaperLib.Real.integral_bilimitTimeScale_eq_one`, `PaperLib.Real.bilimitOmega_zero`,
  `PaperLib.Real.bilimitOmega_div_eq_inv_bilimitTimeScale`,
  `PaperLib.Real.strictMonoOn_bilimitOmega`, `PaperLib.Real.convexOn_bilimitOmega`:
  bi-limit power-sum Beta–Gamma family properties.
* `PaperLib.Real.bilimitGamma_one_one_half_threeHalves_one`,
  `PaperLib.Real.hardy_lp_ineq_sharpness_const`: explicit Beta–Gamma normalization and sharpness
  of Hardy's upper bound for constant vectors.

## References

* P. S. Bullen, *Handbook of Means and Their Inequalities*, Springer Netherlands, 2003.
  DOI: `10.1007/978-94-017-0399-4`.
* M. Vidyasagar, *Nonlinear Systems Analysis*, Society for Industrial and Applied Mathematics,
  2002. DOI: `10.1137/1.9780898719185`.
* J. D. Sánchez-Torres, D. Gómez-Gutiérrez, E. López, and A. G. Loukianov,
  *A class of predefined-time stable dynamical systems*, IMA Journal of Mathematical Control and
  Information, 2017. DOI: `10.1093/imamci/dnx004`.
* E. Jimenez-Rodriguez, A. J. Munoz-Vazquez, J. D. Sanchez-Torres, M. Defoort, and
  A. G. Loukianov, *A Lyapunov-Like Characterization of Predefined-Time Stability*,
  IEEE Transactions on Automatic Control, 2020. DOI: `10.1109/tac.2020.2967555`.
* S. Wu, *Generalization and sharpness of the power means inequality and their applications*,
  Journal of Mathematical Analysis and Applications, 2005. DOI: `10.1016/j.jmaa.2005.03.050`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace PaperLib.Real

open _root_.Real

/-! ### 1. Hardy's two-sided finite $\ell^p$ inequality -/

section HardyLp

/-- Upper finite $\ell^p$ comparison with cardinality scaling: for nonnegative `f` and
`0 < r < s`,
`(∑ i, f i ^ r) ^ (1 / r) ≤ (Fintype.card ι : ℝ) ^ (1 / r - 1 / s) * (∑ i, f i ^ s) ^ (1 / s)`.
-/
theorem Lp_le_card_rpow_mul_Lq_of_nonneg {ι : Type*} [Fintype ι] {f : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) {r s : ℝ} (hr : 0 < r) (hrs : r < s) :
    (∑ i : ι, f i ^ r) ^ (1 / r) ≤
      (Fintype.card ι : ℝ) ^ (1 / r - 1 / s) * (∑ i : ι, f i ^ s) ^ (1 / s) := by
  have hs : 0 < s := hr.trans hrs
  have hsr : 0 < s - r := sub_pos.mpr hrs
  have hp : 1 < s / r := (one_lt_div hr).mpr hrs
  have hpq : (s / r).HolderConjugate (s / (s - r)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp, ?_⟩
    field_simp [hsr.ne']
    ring
  have hholder := Real.inner_le_Lp_mul_Lq Finset.univ (fun i ↦ f i ^ r) (fun _ ↦ (1 : ℝ)) hpq
  have hlhs : ∑ i : ι, f i ^ r * (1 : ℝ) = ∑ i : ι, f i ^ r := by simp
  have hsum1 : ∑ i : ι, |f i ^ r| ^ (s / r) = ∑ i : ι, f i ^ s := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [abs_of_nonneg (rpow_nonneg (hf i) r), ← rpow_mul (hf i), mul_div_cancel₀ _ hr.ne']
  have hsum2 : ∑ _i : ι, |(1 : ℝ)| ^ (s / (s - r)) = (Fintype.card ι : ℝ) := by simp
  rw [hlhs, hsum1, hsum2] at hholder
  have hpow := rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ rpow_nonneg (hf i) r) hholder
    (one_div_nonneg.mpr hr.le)
  have hsum_s_nonneg : 0 ≤ ∑ i : ι, f i ^ s := Finset.sum_nonneg fun i _ ↦ rpow_nonneg (hf i) s
  have hcard_nonneg : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  rw [mul_rpow (rpow_nonneg hsum_s_nonneg _) (rpow_nonneg hcard_nonneg _),
    ← rpow_mul hsum_s_nonneg, ← rpow_mul hcard_nonneg] at hpow
  have hexp1 : 1 / (s / r) * (1 / r) = 1 / s := by field_simp
  have hexp2 : 1 / (s / (s - r)) * (1 / r) = 1 / r - 1 / s := by field_simp
  rw [hexp1, hexp2, mul_comm] at hpow
  exact hpow

/-- **Hardy's two-sided $\ell^p$ inequality** for finite vectors: for `0 < r < s`,
`‖x‖_s ≤ ‖x‖_r ≤ (Fintype.card ι : ℝ) ^ (1 / r - 1 / s) * ‖x‖_s`. -/
theorem hardy_lp_ineq {ι : Type*} [Fintype ι] (x : ι → ℝ) {r s : ℝ} (hr : 0 < r) (hrs : r < s) :
    (∑ i : ι, |x i| ^ s) ^ (1 / s) ≤ (∑ i : ι, |x i| ^ r) ^ (1 / r) ∧
      (∑ i : ι, |x i| ^ r) ^ (1 / r) ≤
        (Fintype.card ι : ℝ) ^ (1 / r - 1 / s) * (∑ i : ι, |x i| ^ s) ^ (1 / s) :=
  ⟨Lq_le_Lp_of_nonneg Finset.univ (fun i _ ↦ abs_nonneg (x i)) hr hrs.le,
    Lp_le_card_rpow_mul_Lq_of_nonneg (fun i ↦ abs_nonneg (x i)) hr hrs⟩

end HardyLp

/-! ### 2. Canonical Family 1: Exponential-Power ($0 < p \le 1$) -/

section ExpPowFamily

/-- Exponential-power predefined-time scale kernel
$\Phi(z) = p\,\exp(-z^p)\,z^{p - 1}$ on $(0, \infty)$. -/
noncomputable def expPowTimeScale (p z : ℝ) : ℝ :=
  p * Real.exp (-z ^ p) * z ^ (p - 1)

/-- Definitional unfolding of `PaperLib.Real.expPowTimeScale`. -/
theorem expPowTimeScale_def (p z : ℝ) :
    expPowTimeScale p z = p * Real.exp (-z ^ p) * z ^ (p - 1) := by rfl

/-- Dual exponential-power generator $\Omega(z) = \frac{1}{p}\,\exp(z^p)\,z^{2 - p}$
associated to `PaperLib.Real.expPowTimeScale`. -/
noncomputable def expPowOmega (p z : ℝ) : ℝ :=
  (1 / p) * Real.exp (z ^ p) * z ^ (2 - p)

/-- Definitional unfolding of `PaperLib.Real.expPowOmega`. -/
theorem expPowOmega_def (p z : ℝ) :
    expPowOmega p z = (1 / p) * Real.exp (z ^ p) * z ^ (2 - p) := by rfl

/-- `PaperLib.Real.expPowTimeScale p` is continuous on $(0, \infty)$ for every real exponent `p`. -/
theorem continuousOn_expPowTimeScale (p : ℝ) : ContinuousOn (expPowTimeScale p) (Ioi 0) := by
  refine (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn ?_)).mul ?_
  · exact (continuousOn_id.rpow_const fun z hz ↦ Or.inl (ne_of_gt hz)).neg
  · exact continuousOn_id.rpow_const fun z hz ↦ Or.inl (ne_of_gt hz)

/-- Positivity of `PaperLib.Real.expPowTimeScale p z` for `0 < p` and `0 < z`. -/
theorem expPowTimeScale_pos {p z : ℝ} (hp0 : 0 < p) (hz : 0 < z) :
    0 < expPowTimeScale p z := by
  rw [expPowTimeScale_def]
  exact mul_pos (mul_pos hp0 (Real.exp_pos _)) (rpow_pos_of_pos hz _)

private lemma hasDerivAt_neg_exp_neg_rpow {p z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun x : ℝ ↦ -Real.exp (-x ^ p)) (expPowTimeScale p z) z := by
  have hp1 : HasDerivAt (fun x : ℝ ↦ -x ^ p) (-(p * z ^ (p - 1))) z :=
    (hasDerivAt_rpow_const (Or.inl hz.ne')).neg
  refine (hp1.exp.neg).congr_deriv ?_
  rw [expPowTimeScale_def]
  ring

private lemma tendsto_neg_exp_neg_rpow_atTop {p : ℝ} (hp0 : 0 < p) :
    Tendsto (fun x : ℝ ↦ -Real.exp (-x ^ p)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ -x ^ p) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_rpow_atTop hp0)
  simpa only [Function.comp_def, neg_zero] using (Real.tendsto_exp_atBot.comp h1).neg

private lemma continuousWithinAt_neg_exp_neg_rpow {p : ℝ} (hp0 : 0 < p) :
    ContinuousWithinAt (fun x : ℝ ↦ -Real.exp (-x ^ p)) (Ici 0) 0 := by
  have hcont : Continuous (fun x : ℝ ↦ -Real.exp (-x ^ p)) :=
    (Real.continuous_exp.comp (continuous_id.rpow_const fun _ ↦ Or.inr hp0.le).neg).neg
  exact hcont.continuousWithinAt

/-- `PaperLib.Real.expPowTimeScale p` is Lebesgue integrable on $(0, \infty)$ for `0 < p`. -/
theorem integrableOn_expPowTimeScale {p : ℝ} (hp0 : 0 < p) :
    IntegrableOn (expPowTimeScale p) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg (continuousWithinAt_neg_exp_neg_rpow hp0)
    (fun _ hz ↦ hasDerivAt_neg_exp_neg_rpow hz)
    (fun _ hz ↦ (expPowTimeScale_pos hp0 hz).le)
    (tendsto_neg_exp_neg_rpow_atTop hp0)

/-- The normalized exponential-power time-scale kernel integrates to $1$ over $(0, \infty)$ for
`0 < p`. -/
theorem integral_expPowTimeScale_eq_one {p : ℝ} (hp0 : 0 < p) :
    ∫ z in Ioi (0 : ℝ), expPowTimeScale p z = 1 := by
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg (continuousWithinAt_neg_exp_neg_rpow hp0)
    (fun _ hz ↦ hasDerivAt_neg_exp_neg_rpow hz)
    (fun _ hz ↦ (expPowTimeScale_pos hp0 hz).le)
    (tendsto_neg_exp_neg_rpow_atTop hp0)
  have h0 : -Real.exp (-(0 : ℝ) ^ p) = -1 := by
    rw [zero_rpow hp0.ne', neg_zero, Real.exp_zero]
  linarith

/-- At $z = 0$, `PaperLib.Real.expPowOmega p 0 = 0` whenever `p ≤ 1`. -/
@[simp, grind =]
theorem expPowOmega_zero {p : ℝ} (hp1 : p ≤ 1) : expPowOmega p 0 = 0 := by
  rw [expPowOmega_def, zero_rpow (by linarith : (2 - p) ≠ 0), mul_zero]

/-- On $(0, \infty)$, `z⁻¹ * expPowOmega p z` equals the reciprocal of `expPowTimeScale p z`
(non-degenerate for `p ≠ 0`, and holding at `p = 0` via `0⁻¹ = 0`). -/
theorem expPowOmega_div_eq_inv_expPowTimeScale (p : ℝ) {z : ℝ} (hz : 0 < z) :
    z⁻¹ * expPowOmega p z = (expPowTimeScale p z)⁻¹ := by
  rw [expPowOmega_def, expPowTimeScale_def, one_div]
  have hexp : (Real.exp (-z ^ p))⁻¹ = Real.exp (z ^ p) := by
    rw [Real.exp_neg, inv_inv]
  have hpow : z⁻¹ * z ^ (2 - p) = (z ^ (p - 1))⁻¹ := by
    rw [← rpow_neg_one z, ← rpow_add hz, ← rpow_neg hz.le]
    congr 1
    ring
  rw [mul_inv_rev, mul_inv_rev, hexp, ← hpow]
  ring

/-- `PaperLib.Real.expPowOmega p` is strictly increasing on $[0, \infty)$ for `0 < p ≤ 1`. -/
theorem strictMonoOn_expPowOmega {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    StrictMonoOn (expPowOmega p) (Ici 0) := by
  intro x hx y _ hxy
  have hx0 : 0 ≤ x := hx
  have h2p : 0 < 2 - p := by linarith
  have hexp : Real.exp (x ^ p) < Real.exp (y ^ p) :=
    Real.exp_lt_exp.mpr (rpow_lt_rpow hx0 hxy hp0)
  have hrp : x ^ (2 - p) < y ^ (2 - p) := rpow_lt_rpow hx0 hxy h2p
  have hprod : Real.exp (x ^ p) * x ^ (2 - p) < Real.exp (y ^ p) * y ^ (2 - p) :=
    mul_lt_mul' hexp.le hrp (rpow_nonneg hx0 _) (Real.exp_pos _)
  rw [expPowOmega_def, expPowOmega_def, mul_assoc, mul_assoc]
  exact mul_lt_mul_of_pos_left hprod (one_div_pos.mpr hp0)

private lemma hasDerivAt_expPowOmega {p z : ℝ} (hz : 0 < z) :
    HasDerivAt (expPowOmega p)
      ((1 / p) * Real.exp (z ^ p) * (p * z + (2 - p) * z ^ (1 - p))) z := by
  have hz_ne : z ≠ 0 := hz.ne'
  have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (x ^ p))
      (Real.exp (z ^ p) * (p * z ^ (p - 1))) z :=
    (hasDerivAt_rpow_const (Or.inl hz_ne)).exp
  have h2 : HasDerivAt (fun x : ℝ ↦ x ^ (2 - p)) ((2 - p) * z ^ ((2 - p) - 1)) z :=
    hasDerivAt_rpow_const (Or.inl hz_ne)
  have hmul : HasDerivAt (fun y ↦ (1 / p) * (Real.exp (y ^ p) * y ^ (2 - p)))
      ((1 / p) * (Real.exp (z ^ p) * (p * z ^ (p - 1)) * z ^ (2 - p) +
        Real.exp (z ^ p) * ((2 - p) * z ^ ((2 - p) - 1)))) z :=
    (h1.mul h2).const_mul (1 / p)
  have hfun : (fun y ↦ (1 / p) * (Real.exp (y ^ p) * y ^ (2 - p))) = expPowOmega p := by
    ext y
    rw [expPowOmega_def, mul_assoc]
  rw [hfun] at hmul
  refine hmul.congr_deriv ?_
  have hzpow : z ^ (p - 1) * z ^ (2 - p) = z := by
    rw [← rpow_add hz]
    ring_nf
    exact rpow_one z
  have hz1p : z ^ ((2 - p) - 1) = z ^ (1 - p) := by congr 1; ring
  rw [hz1p]
  calc
    (1 / p) * (Real.exp (z ^ p) * (p * z ^ (p - 1)) * z ^ (2 - p) +
        Real.exp (z ^ p) * ((2 - p) * z ^ (1 - p)))
        = (1 / p) * Real.exp (z ^ p) * (p * (z ^ (p - 1) * z ^ (2 - p)) +
            (2 - p) * z ^ (1 - p)) := by ring
    _ = (1 / p) * Real.exp (z ^ p) * (p * z + (2 - p) * z ^ (1 - p)) := by rw [hzpow]

private lemma hasDerivAt_deriv_expPowOmega {p z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun x : ℝ ↦ (1 / p) * Real.exp (x ^ p) * (p * x + (2 - p) * x ^ (1 - p)))
      ((1 / p) * Real.exp (z ^ p) * z ^ (-p) *
        (p ^ 2 * z ^ (2 * p) + (3 * p - p ^ 2) * z ^ p + (1 - p) * (2 - p))) z := by
  have hz_ne : z ≠ 0 := hz.ne'
  have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (x ^ p))
      (Real.exp (z ^ p) * (p * z ^ (p - 1))) z :=
    (hasDerivAt_rpow_const (Or.inl hz_ne)).exp
  have h2a : HasDerivAt (fun x : ℝ ↦ p * x) p z := by
    simpa using (hasDerivAt_id z).const_mul p
  have h2b : HasDerivAt (fun x : ℝ ↦ (2 - p) * x ^ (1 - p))
      ((2 - p) * ((1 - p) * z ^ (-p))) z := by
    rw [show -p = (1 - p) - 1 by ring]
    exact (hasDerivAt_rpow_const (Or.inl hz_ne)).const_mul (2 - p)
  have h2 : HasDerivAt (fun x : ℝ ↦ p * x + (2 - p) * x ^ (1 - p))
      (p + (2 - p) * ((1 - p) * z ^ (-p))) z :=
    h2a.add h2b
  have hmul : HasDerivAt
      (fun y : ℝ ↦ (1 / p) * (Real.exp (y ^ p) * (p * y + (2 - p) * y ^ (1 - p))))
      ((1 / p) * (Real.exp (z ^ p) * (p * z ^ (p - 1)) * (p * z + (2 - p) * z ^ (1 - p)) +
        Real.exp (z ^ p) * (p + (2 - p) * ((1 - p) * z ^ (-p))))) z :=
    (h1.mul h2).const_mul (1 / p)
  have hfun : (fun y : ℝ ↦ (1 / p) * (Real.exp (y ^ p) * (p * y + (2 - p) * y ^ (1 - p)))) =
      (fun x : ℝ ↦ (1 / p) * Real.exp (x ^ p) * (p * x + (2 - p) * x ^ (1 - p))) := by
    ext y
    ring
  rw [hfun] at hmul
  refine hmul.congr_deriv ?_
  have hz1 : z ^ (p - 1) * z = z ^ (-p) * z ^ (2 * p) := by
    rw [← rpow_add_one hz_ne, ← rpow_add hz]
    congr 1; ring
  have hz2 : z ^ (p - 1) * z ^ (1 - p) = z ^ (-p) * z ^ p := by
    rw [← rpow_add hz, ← rpow_add hz]
    congr 1; ring
  have h1z : z ^ (-p) * z ^ p = 1 := by
    rw [← rpow_add hz, neg_add_cancel, rpow_zero]
  calc
    (1 / p) * (Real.exp (z ^ p) * (p * z ^ (p - 1)) * (p * z + (2 - p) * z ^ (1 - p)) +
        Real.exp (z ^ p) * (p + (2 - p) * ((1 - p) * z ^ (-p))))
        = (1 / p) * Real.exp (z ^ p) *
            (p ^ 2 * (z ^ (p - 1) * z) + p * (2 - p) * (z ^ (p - 1) * z ^ (1 - p)) +
              p + (1 - p) * (2 - p) * z ^ (-p)) := by ring
    _ = (1 / p) * Real.exp (z ^ p) *
            (p ^ 2 * (z ^ (-p) * z ^ (2 * p)) + p * (2 - p) * (z ^ (-p) * z ^ p) +
              p * (z ^ (-p) * z ^ p) + (1 - p) * (2 - p) * z ^ (-p)) := by
          rw [hz1, hz2, h1z]
          ring
    _ = (1 / p) * Real.exp (z ^ p) * z ^ (-p) *
          (p ^ 2 * z ^ (2 * p) + (3 * p - p ^ 2) * z ^ p + (1 - p) * (2 - p)) := by ring

/-- `PaperLib.Real.expPowOmega p` is convex on $[0, \infty)$ whenever `0 < p ≤ 1`. -/
theorem convexOn_expPowOmega {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ConvexOn ℝ (Ici 0) (expPowOmega p) := by
  have hcont : ContinuousOn (expPowOmega p) (Ici 0) := by
    have hp_cont : Continuous (fun x : ℝ ↦ x ^ p) :=
      continuous_id.rpow_const fun _ ↦ Or.inr hp0.le
    have h2p_cont : Continuous (fun x : ℝ ↦ x ^ (2 - p)) :=
      continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)
    exact ((continuous_const.mul (Real.continuous_exp.comp hp_cont)).mul h2p_cont).continuousOn
  let f' : ℝ → ℝ := fun x ↦ (1 / p) * Real.exp (x ^ p) * (p * x + (2 - p) * x ^ (1 - p))
  let f'' : ℝ → ℝ := fun x ↦ (1 / p) * Real.exp (x ^ p) * x ^ (-p) *
    (p ^ 2 * x ^ (2 * p) + (3 * p - p ^ 2) * x ^ p + (1 - p) * (2 - p))
  refine convexOn_of_hasDerivWithinAt2_nonneg (f' := f') (f'' := f'') (convex_Ici 0) hcont
    ?_ ?_ ?_
  · intro z hz
    rw [interior_Ici] at hz
    exact (hasDerivAt_expPowOmega hz).hasDerivWithinAt
  · intro z hz
    rw [interior_Ici] at hz
    exact (hasDerivAt_deriv_expPowOmega hz).hasDerivWithinAt
  · intro z hz
    rw [interior_Ici] at hz
    have h3p : 0 ≤ 3 * p - p ^ 2 := by nlinarith
    have h12 : 0 ≤ (1 - p) * (2 - p) := by nlinarith
    have hz1 : 0 ≤ z ^ (2 * p) := rpow_nonneg hz.le _
    have hz2 : 0 ≤ z ^ p := rpow_nonneg hz.le _
    have hpoly : 0 ≤ p ^ 2 * z ^ (2 * p) + (3 * p - p ^ 2) * z ^ p + (1 - p) * (2 - p) := by
      positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg (one_div_nonneg.mpr hp0.le)
      (Real.exp_pos _).le) (rpow_nonneg hz.le _)) hpoly

end ExpPowFamily

/-! ### 3. Canonical Family 2: Hyperbolic-Sqrt -/

section ExpSqrtFamily

/-- Hyperbolic square-root predefined-time scale kernel
$\Phi(z) = \frac{2}{\pi} (\exp(2z) - 1)^{-1/2}$ on $(0, \infty)$. -/
noncomputable def expSqrtTimeScale (z : ℝ) : ℝ :=
  (2 / Real.pi) * (Real.exp (2 * z) - 1) ^ (-(1 / 2 : ℝ))

/-- Definitional unfolding of `PaperLib.Real.expSqrtTimeScale`. -/
theorem expSqrtTimeScale_def (z : ℝ) :
    expSqrtTimeScale z = (2 / Real.pi) * (Real.exp (2 * z) - 1) ^ (-(1 / 2 : ℝ)) := by rfl

/-- Dual hyperbolic square-root generator $\Omega(z) = \frac{\pi}{2} \sqrt{\exp(2z) - 1}\,z$
associated to `PaperLib.Real.expSqrtTimeScale`. -/
noncomputable def expSqrtOmega (z : ℝ) : ℝ :=
  (Real.pi / 2) * Real.sqrt (Real.exp (2 * z) - 1) * z

/-- Definitional unfolding of `PaperLib.Real.expSqrtOmega`. -/
theorem expSqrtOmega_def (z : ℝ) :
    expSqrtOmega z = (Real.pi / 2) * Real.sqrt (Real.exp (2 * z) - 1) * z := by rfl

/-- `PaperLib.Real.expSqrtTimeScale` is continuous on $(0, \infty)$. -/
theorem continuousOn_expSqrtTimeScale : ContinuousOn expSqrtTimeScale (Ioi 0) := by
  refine continuousOn_const.mul (ContinuousOn.rpow_const ?_ fun z hz ↦ Or.inl ?_)
  · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
      continuous_const).continuousOn
  · have hz0 : 0 < z := hz
    have hpos : 0 < Real.exp (2 * z) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
    exact hpos.ne'

/-- Positivity of `PaperLib.Real.expSqrtTimeScale z` for `0 < z`. -/
theorem expSqrtTimeScale_pos {z : ℝ} (hz : 0 < z) : 0 < expSqrtTimeScale z := by
  rw [expSqrtTimeScale_def]
  have hpos : 0 < Real.exp (2 * z) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  exact mul_pos (div_pos two_pos Real.pi_pos) (rpow_pos_of_pos hpos _)

private lemma hasDerivAt_sqrt_exp_two_sub_one {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun x : ℝ ↦ Real.sqrt (Real.exp (2 * x) - 1))
      (1 / (2 * Real.sqrt (Real.exp (2 * z) - 1)) * (2 * Real.exp (2 * z))) z := by
  have hu_pos : 0 < Real.exp (2 * z) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  have hu : HasDerivAt (fun x : ℝ ↦ Real.exp (2 * x) - 1) (2 * Real.exp (2 * z)) z := by
    have h2x : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 z := by
      simpa using (hasDerivAt_id z).const_mul 2
    simpa [mul_comm] using h2x.exp.sub_const 1
  exact (Real.hasDerivAt_sqrt hu_pos.ne').comp z hu

private lemma hasDerivAt_arctan_expSqrt {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun x : ℝ ↦ (2 / Real.pi) * Real.arctan (Real.sqrt (Real.exp (2 * x) - 1)))
      (expSqrtTimeScale z) z := by
  have hu_pos : 0 < Real.exp (2 * z) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  have harc : HasDerivAt (fun x : ℝ ↦ Real.arctan (Real.sqrt (Real.exp (2 * x) - 1)))
      ((1 + (Real.sqrt (Real.exp (2 * z) - 1)) ^ 2)⁻¹ *
        (1 / (2 * Real.sqrt (Real.exp (2 * z) - 1)) * (2 * Real.exp (2 * z)))) z :=
    ((hasDerivAt_arctan _).comp z (hasDerivAt_sqrt_exp_two_sub_one hz)).congr_deriv (by ring)
  refine (harc.const_mul (2 / Real.pi)).congr_deriv ?_
  have hsq : 1 + (Real.sqrt (Real.exp (2 * z) - 1)) ^ 2 = Real.exp (2 * z) := by
    rw [Real.sq_sqrt hu_pos.le]
    ring
  have hrpow : (Real.sqrt (Real.exp (2 * z) - 1))⁻¹ =
      (Real.exp (2 * z) - 1) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← rpow_neg hu_pos.le]
  rw [hsq, expSqrtTimeScale_def, ← hrpow]
  have hexp_ne : Real.exp (2 * z) ≠ 0 := (Real.exp_pos _).ne'
  field_simp

private lemma tendsto_arctan_expSqrt_atTop :
    Tendsto (fun x : ℝ ↦ (2 / Real.pi) * Real.arctan (Real.sqrt (Real.exp (2 * x) - 1)))
      atTop (𝓝 1) := by
  have h2x : Tendsto (fun x : ℝ ↦ 2 * x) atTop atTop :=
    tendsto_id.const_mul_atTop zero_lt_two
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (2 * x) - 1) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-1 : ℝ) (Real.tendsto_exp_atTop.comp h2x))
  have hsqrt : Tendsto (fun x : ℝ ↦ Real.sqrt (Real.exp (2 * x) - 1)) atTop atTop :=
    tendsto_sqrt_atTop.comp hexp
  have harc : Tendsto (fun x : ℝ ↦ Real.arctan (Real.sqrt (Real.exp (2 * x) - 1)))
      atTop (𝓝 (Real.pi / 2)) :=
    (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp hsqrt
  have hmul := harc.const_mul (2 / Real.pi)
  have hpi : (2 / Real.pi) * (Real.pi / 2) = 1 := by
    have hne : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp
  rwa [hpi] at hmul

private lemma continuousWithinAt_arctan_expSqrt :
    ContinuousWithinAt (fun x : ℝ ↦ (2 / Real.pi) * Real.arctan (Real.sqrt (Real.exp (2 * x) - 1)))
      (Ici 0) 0 := by
  have hcont : Continuous
      (fun x : ℝ ↦ (2 / Real.pi) * Real.arctan (Real.sqrt (Real.exp (2 * x) - 1))) :=
    continuous_const.mul (continuous_arctan.comp
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub continuous_const).sqrt))
  exact hcont.continuousWithinAt

/-- `PaperLib.Real.expSqrtTimeScale` is Lebesgue integrable on $(0, \infty)$. -/
theorem integrableOn_expSqrtTimeScale : IntegrableOn expSqrtTimeScale (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg continuousWithinAt_arctan_expSqrt
    (fun _ hz ↦ hasDerivAt_arctan_expSqrt hz)
    (fun _ hz ↦ (expSqrtTimeScale_pos hz).le)
    tendsto_arctan_expSqrt_atTop

/-- The normalized hyperbolic square-root time-scale kernel integrates to $1$ over $(0, \infty)$. -/
theorem integral_expSqrtTimeScale_eq_one :
    ∫ z in Ioi (0 : ℝ), expSqrtTimeScale z = 1 := by
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg continuousWithinAt_arctan_expSqrt
    (fun _ hz ↦ hasDerivAt_arctan_expSqrt hz)
    (fun _ hz ↦ (expSqrtTimeScale_pos hz).le)
    tendsto_arctan_expSqrt_atTop
  have h0 : (2 / Real.pi) * Real.arctan (Real.sqrt (Real.exp (2 * (0 : ℝ)) - 1)) = 0 := by
    simp
  linarith

/-- At $z = 0$, `PaperLib.Real.expSqrtOmega 0 = 0`. -/
@[simp, grind =]
theorem expSqrtOmega_zero : expSqrtOmega 0 = 0 := by
  simp [expSqrtOmega_def]

/-- On $(0, \infty)$, `z⁻¹ * expSqrtOmega z` equals `(expSqrtTimeScale z)⁻¹`. -/
theorem expSqrtOmega_div_eq_inv_expSqrtTimeScale {z : ℝ} (hz : 0 < z) :
    z⁻¹ * expSqrtOmega z = (expSqrtTimeScale z)⁻¹ := by
  have hu : 0 ≤ Real.exp (2 * z) - 1 := sub_nonneg.mpr (Real.one_le_exp (by linarith))
  rw [expSqrtOmega_def, expSqrtTimeScale_def, mul_inv, inv_div, ← rpow_neg hu, neg_neg,
    ← Real.sqrt_eq_rpow]
  have hz_ne : z ≠ 0 := hz.ne'
  field_simp

/-- `PaperLib.Real.expSqrtOmega` is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_expSqrtOmega : StrictMonoOn expSqrtOmega (Ici 0) := by
  intro x hx y _ hxy
  have hx0 : 0 ≤ x := hx
  have hu_x : 0 ≤ Real.exp (2 * x) - 1 := sub_nonneg.mpr (Real.one_le_exp (by linarith))
  have hu_y : Real.exp (2 * x) - 1 < Real.exp (2 * y) - 1 :=
    sub_lt_sub_right (Real.exp_lt_exp.mpr (by linarith)) 1
  have hsqrt : Real.sqrt (Real.exp (2 * x) - 1) < Real.sqrt (Real.exp (2 * y) - 1) :=
    Real.sqrt_lt_sqrt hu_x hu_y
  have hprod : Real.sqrt (Real.exp (2 * x) - 1) * x < Real.sqrt (Real.exp (2 * y) - 1) * y :=
    mul_lt_mul' hsqrt.le hxy hx0 (Real.sqrt_pos.mpr (hu_x.trans_lt hu_y))
  rw [expSqrtOmega_def, expSqrtOmega_def, mul_assoc, mul_assoc]
  exact mul_lt_mul_of_pos_left hprod (div_pos Real.pi_pos two_pos)

private lemma hasDerivAt_expSqrtOmega {z : ℝ} (hz : 0 < z) :
    HasDerivAt expSqrtOmega
      ((Real.pi / 2) * (((z + 1) * Real.exp (2 * z) - 1) /
        Real.sqrt (Real.exp (2 * z) - 1))) z := by
  have hu_pos : 0 < Real.exp (2 * z) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  have hmul : HasDerivAt (fun x : ℝ ↦ (Real.pi / 2) * (Real.sqrt (Real.exp (2 * x) - 1) * x))
      ((Real.pi / 2) *
        (1 / (2 * Real.sqrt (Real.exp (2 * z) - 1)) * (2 * Real.exp (2 * z)) * z +
          Real.sqrt (Real.exp (2 * z) - 1) * 1)) z :=
    ((hasDerivAt_sqrt_exp_two_sub_one hz).mul (hasDerivAt_id z)).const_mul (Real.pi / 2)
  have hfun : (fun x : ℝ ↦ (Real.pi / 2) * (Real.sqrt (Real.exp (2 * x) - 1) * x)) =
      expSqrtOmega := by
    ext x
    rw [expSqrtOmega_def, mul_assoc]
  rw [hfun] at hmul
  refine hmul.congr_deriv ?_
  have hsqrt_ne : Real.sqrt (Real.exp (2 * z) - 1) ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
  have hsq : Real.sqrt (Real.exp (2 * z) - 1) ^ 2 = Real.exp (2 * z) - 1 :=
    Real.sq_sqrt hu_pos.le
  field_simp
  rw [hsq]
  ring

private lemma hasDerivAt_deriv_expSqrtOmega {z : ℝ} (hz : 0 < z) :
    HasDerivAt
      (fun x : ℝ ↦ (Real.pi / 2) * (((x + 1) * Real.exp (2 * x) - 1) /
        Real.sqrt (Real.exp (2 * x) - 1)))
      ((Real.pi / 2) * (Real.exp (2 * z) * ((z + 2) * Real.exp (2 * z) - 2 * z - 2) /
        ((Real.exp (2 * z) - 1) * Real.sqrt (Real.exp (2 * z) - 1)))) z := by
  have hu_pos : 0 < Real.exp (2 * z) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  have hsqrt_pos : 0 < Real.sqrt (Real.exp (2 * z) - 1) := Real.sqrt_pos.mpr hu_pos
  have hnum : HasDerivAt (fun x : ℝ ↦ (x + 1) * Real.exp (2 * x) - 1)
      ((2 * z + 3) * Real.exp (2 * z)) z := by
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (2 * x)) (2 * Real.exp (2 * z)) z := by
      have h2x : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 z := by
        simpa using (hasDerivAt_id z).const_mul 2
      simpa [mul_comm] using h2x.exp
    have hz1 : HasDerivAt (fun x : ℝ ↦ x + 1) 1 z := (hasDerivAt_id z).add_const 1
    refine ((hz1.mul hexp).sub_const 1).congr_deriv ?_
    ring
  have hdiv := (hnum.div (hasDerivAt_sqrt_exp_two_sub_one hz) hsqrt_pos.ne').const_mul
    (Real.pi / 2)
  refine hdiv.congr_deriv ?_
  have hsq : Real.sqrt (Real.exp (2 * z) - 1) ^ 2 = Real.exp (2 * z) - 1 :=
    Real.sq_sqrt hu_pos.le
  have hsqrt_ne : Real.sqrt (Real.exp (2 * z) - 1) ≠ 0 := hsqrt_pos.ne'
  have hu_ne : Real.exp (2 * z) - 1 ≠ 0 := hu_pos.ne'
  field_simp
  rw [hsq]
  ring

/-- `PaperLib.Real.expSqrtOmega` is convex on $[0, \infty)$. -/
theorem convexOn_expSqrtOmega : ConvexOn ℝ (Ici 0) expSqrtOmega := by
  have hcont : ContinuousOn expSqrtOmega (Ici 0) := by
    have h1 : Continuous (fun x : ℝ ↦ Real.sqrt (Real.exp (2 * x) - 1)) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub continuous_const).sqrt
    exact ((continuous_const.mul h1).mul continuous_id).continuousOn
  let f' : ℝ → ℝ := fun x ↦
    (Real.pi / 2) * (((x + 1) * Real.exp (2 * x) - 1) / Real.sqrt (Real.exp (2 * x) - 1))
  let f'' : ℝ → ℝ := fun x ↦
    (Real.pi / 2) * (Real.exp (2 * x) * ((x + 2) * Real.exp (2 * x) - 2 * x - 2) /
      ((Real.exp (2 * x) - 1) * Real.sqrt (Real.exp (2 * x) - 1)))
  refine convexOn_of_hasDerivWithinAt2_nonneg (f' := f') (f'' := f'') (convex_Ici 0) hcont
    ?_ ?_ ?_
  · intro z hz
    rw [interior_Ici] at hz
    exact (hasDerivAt_expSqrtOmega hz).hasDerivWithinAt
  · intro z hz
    rw [interior_Ici] at hz
    exact (hasDerivAt_deriv_expSqrtOmega hz).hasDerivWithinAt
  · intro z hz
    rw [interior_Ici] at hz
    have hz0 : 0 < z := hz
    have hu_pos : 0 < Real.exp (2 * z) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
    have hexp_ge : 2 * z + 1 ≤ Real.exp (2 * z) := Real.add_one_le_exp (2 * z)
    have hfac : 0 ≤ (z + 2) * Real.exp (2 * z) - 2 * z - 2 := by nlinarith
    have hden : 0 < (Real.exp (2 * z) - 1) * Real.sqrt (Real.exp (2 * z) - 1) :=
      mul_pos hu_pos (Real.sqrt_pos.mpr hu_pos)
    exact mul_nonneg (div_pos Real.pi_pos two_pos).le
      (div_nonneg (mul_nonneg (Real.exp_pos _).le hfac) hden.le)

end ExpSqrtFamily

/-! ### 4. Canonical Family 3: Bi-Limit Power-Sum Beta–Gamma Integral -/

section BilimitFamily

/-- Normalization constant for the bi-limit power-sum time-scale kernel:
$\gamma = \frac{\Gamma(m_p)\,\Gamma(m_q)}{a^k\,\Gamma(k)\,(q - p)}\,(a / b)^{m_p}$
where $m_p = (1 - kp)/(q - p)$ and $m_q = (kq - 1)/(q - p)$. -/
noncomputable def bilimitGamma (a b p q k : ℝ) : ℝ :=
  (Real.Gamma ((1 - k * p) / (q - p)) * Real.Gamma ((k * q - 1) / (q - p))) /
      (a ^ k * Real.Gamma k * (q - p)) *
    (a / b) ^ ((1 - k * p) / (q - p))

/-- Definitional unfolding of `PaperLib.Real.bilimitGamma`. -/
theorem bilimitGamma_def (a b p q k : ℝ) :
    bilimitGamma a b p q k =
      (Real.Gamma ((1 - k * p) / (q - p)) * Real.Gamma ((k * q - 1) / (q - p))) /
          (a ^ k * Real.Gamma k * (q - p)) *
        (a / b) ^ ((1 - k * p) / (q - p)) := by rfl

/-- Bi-limit power-sum predefined-time scale kernel
$\Phi(z) = \gamma^{-1} (a z^p + b z^q)^{-k}$ on $(0, \infty)$. -/
noncomputable def bilimitTimeScale (a b p q k z : ℝ) : ℝ :=
  (bilimitGamma a b p q k)⁻¹ * (a * z ^ p + b * z ^ q) ^ (-k)

/-- Definitional unfolding of `PaperLib.Real.bilimitTimeScale`. -/
theorem bilimitTimeScale_def (a b p q k z : ℝ) :
    bilimitTimeScale a b p q k z =
      (bilimitGamma a b p q k)⁻¹ * (a * z ^ p + b * z ^ q) ^ (-k) := by rfl

/-- Dual bi-limit power-sum generator
$\Omega(z) = \gamma\, z\, (a z^p + b z^q)^k$ associated to `PaperLib.Real.bilimitTimeScale`. -/
noncomputable def bilimitOmega (a b p q k z : ℝ) : ℝ :=
  bilimitGamma a b p q k * z * (a * z ^ p + b * z ^ q) ^ k

/-- Definitional unfolding of `PaperLib.Real.bilimitOmega`. -/
theorem bilimitOmega_def (a b p q k z : ℝ) :
    bilimitOmega a b p q k z =
      bilimitGamma a b p q k * z * (a * z ^ p + b * z ^ q) ^ k := by rfl

/-- Positivity of `PaperLib.Real.bilimitGamma a b p q k` for `0 < a`, `0 < b`, `0 < k`,
`k * p < 1`, and `1 < k * q`. -/
theorem bilimitGamma_pos {a b p q k : ℝ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (hkp : k * p < 1) (hkq : 1 < k * q) : 0 < bilimitGamma a b p q k := by
  have hpq : 0 < q - p := by nlinarith
  have hmp : 0 < (1 - k * p) / (q - p) := div_pos (sub_pos.mpr hkp) hpq
  have hmq : 0 < (k * q - 1) / (q - p) := div_pos (sub_pos.mpr hkq) hpq
  rw [bilimitGamma_def]
  exact mul_pos
    (div_pos (mul_pos (Real.Gamma_pos_of_pos hmp) (Real.Gamma_pos_of_pos hmq))
      (mul_pos (mul_pos (rpow_pos_of_pos ha k) (Real.Gamma_pos_of_pos hk)) hpq))
    (rpow_pos_of_pos (div_pos ha hb) _)

/-- `PaperLib.Real.bilimitTimeScale a b p q k` is continuous on $(0, \infty)$ when `0 < a` and
`0 < b`. -/
theorem continuousOn_bilimitTimeScale {a b : ℝ} (p q k : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (bilimitTimeScale a b p q k) (Ioi 0) := by
  refine continuousOn_const.mul (ContinuousOn.rpow_const ?_ fun z hz ↦ Or.inl ?_)
  · exact (continuousOn_const.mul (continuousOn_id.rpow_const fun z hz ↦
      Or.inl (ne_of_gt hz))).add
      (continuousOn_const.mul (continuousOn_id.rpow_const fun z hz ↦ Or.inl (ne_of_gt hz)))
  · have hpos : 0 < a * z ^ p + b * z ^ q :=
      add_pos (mul_pos ha (rpow_pos_of_pos hz p)) (mul_pos hb (rpow_pos_of_pos hz q))
    exact hpos.ne'

/-- Positivity of `PaperLib.Real.bilimitTimeScale a b p q k z` on $(0, \infty)$. -/
theorem bilimitTimeScale_pos {a b p q k z : ℝ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (hkp : k * p < 1) (hkq : 1 < k * q) (hz : 0 < z) :
    0 < bilimitTimeScale a b p q k z := by
  rw [bilimitTimeScale_def]
  have hpos : 0 < a * z ^ p + b * z ^ q :=
    add_pos (mul_pos ha (rpow_pos_of_pos hz p)) (mul_pos hb (rpow_pos_of_pos hz q))
  exact mul_pos (inv_pos.mpr (bilimitGamma_pos ha hb hk hkp hkq)) (rpow_pos_of_pos hpos (-k))

private lemma bilimitChart_image {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    (fun u : ℝ ↦ (c * (u / (1 - u))) ^ α⁻¹) '' Ioo (0 : ℝ) 1 = Ioi 0 := by
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    exact rpow_pos_of_pos (mul_pos hc (div_pos hu.1 h1u)) α⁻¹
  · intro hz
    have hz0 : 0 < z := hz
    set t : ℝ := c⁻¹ * z ^ α
    have ht : 0 < t := mul_pos (inv_pos.mpr hc) (rpow_pos_of_pos hz0 α)
    set u : ℝ := t / (1 + t)
    have h1t : 0 < 1 + t := by linarith
    refine ⟨u, ⟨div_pos ht h1t, (div_lt_one h1t).mpr (by linarith)⟩, ?_⟩
    have h1u : 1 - u = (1 + t)⁻¹ := by
      dsimp only [u]
      field_simp
      ring
    have hu_div : u / (1 - u) = t := by
      dsimp only [u]
      rw [h1u]
      field_simp
    have hct : c * t = z ^ α := by
      dsimp only [t]
      field_simp
    change (c * (u / (1 - u))) ^ α⁻¹ = z
    rw [hu_div, hct, ← rpow_mul hz0.le, mul_inv_cancel₀ hα.ne', rpow_one]

private lemma bilimitChart_injOn {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    InjOn (fun u : ℝ ↦ (c * (u / (1 - u))) ^ α⁻¹) (Ioo (0 : ℝ) 1) := by
  intro u hu v hv huv
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have h1v : 0 < 1 - v := sub_pos.mpr hv.2
  have hcu : 0 ≤ c * (u / (1 - u)) := (mul_pos hc (div_pos hu.1 h1u)).le
  have hcv : 0 ≤ c * (v / (1 - v)) := (mul_pos hc (div_pos hv.1 h1v)).le
  have heq : c * (u / (1 - u)) = c * (v / (1 - v)) :=
    (rpow_left_injOn (inv_ne_zero hα.ne')).eq_iff hcu hcv |>.mp huv
  have hdiv : u / (1 - u) = v / (1 - v) := mul_left_cancel₀ hc.ne' heq
  rw [div_eq_div_iff h1u.ne' h1v.ne'] at hdiv
  linarith

private lemma bilimitChart_hasDerivWithinAt {c α u : ℝ} (hc : 0 < c) (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivWithinAt (fun x : ℝ ↦ (c * (x / (1 - x))) ^ α⁻¹)
      (α⁻¹ * (c * (u / (1 - u))) ^ (α⁻¹ - 1) * (c / (1 - u) ^ 2)) (Ioo 0 1) u := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have hdiv : HasDerivAt (fun x : ℝ ↦ x / (1 - x)) (1 / (1 - u) ^ 2) u := by
    have hnum : HasDerivAt (fun x : ℝ ↦ x) 1 u := hasDerivAt_id u
    have hden : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := (hasDerivAt_id u).const_sub 1
    refine (hnum.div hden h1u.ne').congr_deriv ?_
    ring
  have hmul : HasDerivAt (fun x : ℝ ↦ c * (x / (1 - x))) (c / (1 - u) ^ 2) u :=
    (hdiv.const_mul c).congr_deriv (by ring)
  have hcu : c * (u / (1 - u)) ≠ 0 := (mul_pos hc (div_pos hu.1 h1u)).ne'
  exact ((hmul.rpow_const (Or.inl hcu)).congr_deriv (by ring)).hasDerivWithinAt

private lemma bilimitChart_abs_deriv_smul {a b p q k u : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hpq : p < q) (hu : u ∈ Ioo (0 : ℝ) 1) :
    let α := q - p
    let c := a / b
    let φ := fun x : ℝ ↦ (c * (x / (1 - x))) ^ α⁻¹
    |α⁻¹ * (c * (u / (1 - u))) ^ (α⁻¹ - 1) * (c / (1 - u) ^ 2)| •
        (a * (φ u) ^ p + b * (φ u) ^ q) ^ (-k) =
      ((a ^ k * (q - p))⁻¹ * (a / b) ^ ((1 - k * p) / (q - p))) *
        (u ^ ((1 - k * p) / (q - p) - 1) * (1 - u) ^ ((k * q - 1) / (q - p) - 1)) := by
  intro α c φ
  have hα : 0 < α := sub_pos.mpr hpq
  have hc : 0 < c := div_pos ha hb
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have hu_pos : 0 < u := hu.1
  have ht_pos : 0 < c * (u / (1 - u)) := mul_pos hc (div_pos hu_pos h1u)
  have hφ_pos : 0 < φ u := rpow_pos_of_pos ht_pos _
  have hφ_diff : (φ u) ^ q = (φ u) ^ p * (c * (u / (1 - u))) := by
    have hq_eq : q = p + α := by dsimp only [α]; ring
    have hφα : (φ u) ^ α = c * (u / (1 - u)) := by
      dsimp only [φ]
      rw [← rpow_mul ht_pos.le, inv_mul_cancel₀ hα.ne', rpow_one]
    rw [hq_eq, rpow_add hφ_pos, hφα]
  have hsum : a * (φ u) ^ p + b * (φ u) ^ q = a * (φ u) ^ p * (1 - u)⁻¹ := by
    rw [hφ_diff]
    have hbc : b * c = a := by dsimp only [c]; field_simp
    calc
      a * (φ u) ^ p + b * ((φ u) ^ p * (c * (u / (1 - u))))
          = a * (φ u) ^ p + (b * c) * (φ u) ^ p * (u / (1 - u)) := by ring
      _ = a * (φ u) ^ p * (1 + u / (1 - u)) := by rw [hbc]; ring
      _ = a * (φ u) ^ p * (1 - u)⁻¹ := by congr 1; field_simp; ring
  have hpow_sum : (a * (φ u) ^ p + b * (φ u) ^ q) ^ (-k) =
      a ^ (-k) * (φ u) ^ (-(k * p)) * (1 - u) ^ k := by
    rw [hsum, mul_rpow (mul_pos ha (rpow_pos_of_pos hφ_pos p)).le (inv_pos.mpr h1u).le,
      mul_rpow ha.le (rpow_pos_of_pos hφ_pos p).le, ← rpow_mul hφ_pos.le,
      inv_rpow h1u.le, ← rpow_neg h1u.le, neg_neg]
    ring_nf
  have hderiv_pos : 0 ≤ α⁻¹ * (c * (u / (1 - u))) ^ (α⁻¹ - 1) * (c / (1 - u) ^ 2) :=
    mul_nonneg (mul_nonneg (inv_nonneg.mpr hα.le) (rpow_nonneg ht_pos.le _))
      (div_nonneg hc.le (sq_nonneg _))
  have hφ_kp : (φ u) ^ (-(k * p)) =
      c ^ (-(k * p) / α) * u ^ (-(k * p) / α) * (1 - u) ^ ((k * p) / α) := by
    dsimp only [φ]
    rw [← rpow_mul ht_pos.le, mul_rpow hc.le (div_pos hu_pos h1u).le,
      div_rpow hu_pos.le h1u.le, div_eq_mul_inv, ← rpow_neg h1u.le]
    have he1 : α⁻¹ * -(k * p) = -(k * p) / α := by ring
    rw [he1, neg_div, neg_neg]
    ring
  have hderiv_split : α⁻¹ * (c * (u / (1 - u))) ^ (α⁻¹ - 1) * (c / (1 - u) ^ 2) =
      α⁻¹ * c ^ α⁻¹ * u ^ (α⁻¹ - 1) * (1 - u) ^ (-α⁻¹ - 1) := by
    rw [mul_rpow hc.le (div_pos hu_pos h1u).le, div_rpow hu_pos.le h1u.le]
    have h1u_sq : ((1 - u) ^ (2 : ℕ))⁻¹ = (1 - u) ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, rpow_neg h1u.le, rpow_natCast]
    have hc_pow : c ^ (α⁻¹ - 1) * c = c ^ α⁻¹ := by
      rw [rpow_sub_one hc.ne', div_mul_cancel₀ _ hc.ne']
    have h1u_pow : ((1 - u) ^ (α⁻¹ - 1))⁻¹ * (1 - u) ^ (-2 : ℝ) = (1 - u) ^ (-α⁻¹ - 1) := by
      rw [← rpow_neg h1u.le, ← rpow_add h1u]
      congr 1; ring
    calc
      α⁻¹ * (c ^ (α⁻¹ - 1) * (u ^ (α⁻¹ - 1) / (1 - u) ^ (α⁻¹ - 1))) * (c / (1 - u) ^ 2)
          = α⁻¹ * (c ^ (α⁻¹ - 1) * c) * u ^ (α⁻¹ - 1) *
              (((1 - u) ^ (α⁻¹ - 1))⁻¹ * ((1 - u) ^ 2)⁻¹) := by ring
      _ = α⁻¹ * c ^ α⁻¹ * u ^ (α⁻¹ - 1) * (1 - u) ^ (-α⁻¹ - 1) := by
          rw [hc_pow, h1u_sq, h1u_pow]
  rw [smul_eq_mul, abs_of_nonneg hderiv_pos, hpow_sum, hφ_kp, hderiv_split]
  have hc_comb : c ^ α⁻¹ * c ^ (-(k * p) / α) = c ^ ((1 - k * p) / α) := by
    rw [← rpow_add hc]; congr 1; ring
  have hu_comb : u ^ (α⁻¹ - 1) * u ^ (-(k * p) / α) = u ^ ((1 - k * p) / α - 1) := by
    rw [← rpow_add hu_pos]; congr 1; ring
  have h1u_comb : (1 - u) ^ (-α⁻¹ - 1) * (1 - u) ^ (k * p / α) * (1 - u) ^ k =
      (1 - u) ^ ((k * q - 1) / α - 1) := by
    rw [← rpow_add h1u, ← rpow_add h1u]
    congr 1
    dsimp only [α]
    field_simp
    ring
  have ha_pow : a ^ (-k) = (a ^ k)⁻¹ := rpow_neg ha.le k
  calc
    α⁻¹ * c ^ α⁻¹ * u ^ (α⁻¹ - 1) * (1 - u) ^ (-α⁻¹ - 1) *
        (a ^ (-k) * (c ^ (-(k * p) / α) * u ^ (-(k * p) / α) * (1 - u) ^ (k * p / α)) *
          (1 - u) ^ k)
        = (a ^ (-k) * α⁻¹ * (c ^ α⁻¹ * c ^ (-(k * p) / α))) *
            ((u ^ (α⁻¹ - 1) * u ^ (-(k * p) / α)) *
              ((1 - u) ^ (-α⁻¹ - 1) * (1 - u) ^ (k * p / α) * (1 - u) ^ k)) := by ring
    _ = ((a ^ k * (q - p))⁻¹ * (a / b) ^ ((1 - k * p) / (q - p))) *
          (u ^ ((1 - k * p) / (q - p) - 1) * (1 - u) ^ ((k * q - 1) / (q - p) - 1)) := by
        rw [hc_comb, hu_comb, h1u_comb, ha_pow, mul_inv]

private lemma beta_real_integrableOn {mp mq : ℝ} (hmp : 0 < mp) (hmq : 0 < mq) :
    IntegrableOn (fun u : ℝ ↦ u ^ (mp - 1) * (1 - u) ^ (mq - 1)) (Ioo 0 1) := by
  have hconv : IntervalIntegrable
      (fun x : ℝ ↦ (x : ℂ) ^ ((mp : ℂ) - 1) * (1 - (x : ℂ)) ^ ((mq : ℂ) - 1)) volume 0 1 :=
    Complex.betaIntegral_convergent (by simpa) (by simpa)
  have hIoc : IntegrableOn
      (fun x : ℝ ↦ RCLike.re ((x : ℂ) ^ ((mp : ℂ) - 1) * (1 - (x : ℂ)) ^ ((mq : ℂ) - 1)))
      (Ioc 0 1) :=
    hconv.1.re
  refine (hIoc.mono_set Ioo_subset_Ioc_self).congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
  have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu.2.le
  have h1uc : (1 - (u : ℂ)) = ((1 - u : ℝ) : ℂ) := by push_cast; rfl
  have hmp_c : ((mp : ℂ) - 1) = ((mp - 1 : ℝ) : ℂ) := by push_cast; rfl
  have hmq_c : ((mq : ℂ) - 1) = ((mq - 1 : ℝ) : ℂ) := by push_cast; rfl
  dsimp only
  rw [RCLike.re_to_complex, h1uc, hmp_c, hmq_c, ← Complex.ofReal_cpow hu.1.le,
    ← Complex.ofReal_cpow h1u, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma beta_real_integral_eq {mp mq : ℝ} (hmp : 0 < mp) (hmq : 0 < mq) :
    ∫ u in Ioo (0 : ℝ) 1, u ^ (mp - 1) * (1 - u) ^ (mq - 1) =
      Real.Gamma mp * Real.Gamma mq / Real.Gamma (mp + mq) := by
  have hconv : IntervalIntegrable
      (fun x : ℝ ↦ (x : ℂ) ^ ((mp : ℂ) - 1) * (1 - (x : ℂ)) ^ ((mq : ℂ) - 1)) volume 0 1 :=
    Complex.betaIntegral_convergent (by simpa) (by simpa)
  have hIoc : IntegrableOn
      (fun x : ℝ ↦ (x : ℂ) ^ ((mp : ℂ) - 1) * (1 - (x : ℂ)) ^ ((mq : ℂ) - 1)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).mp hconv
  have hre : (Complex.betaIntegral mp mq).re =
      ∫ u in Ioo (0 : ℝ) 1, u ^ (mp - 1) * (1 - u) ^ (mq - 1) := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      ← RCLike.re_to_complex, ← integral_re hIoc, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu.2.le
    have h1uc : (1 - (u : ℂ)) = ((1 - u : ℝ) : ℂ) := by push_cast; rfl
    have hmp_c : ((mp : ℂ) - 1) = ((mp - 1 : ℝ) : ℂ) := by push_cast; rfl
    have hmq_c : ((mq : ℂ) - 1) = ((mq - 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [RCLike.re_to_complex, h1uc, hmp_c, hmq_c, ← Complex.ofReal_cpow hu.1.le,
      ← Complex.ofReal_cpow h1u, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hgamma := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (mp : ℂ)) (t := (mq : ℂ))
    (by simpa) (by simpa)
  have hsum_pos : 0 < mp + mq := add_pos hmp hmq
  have hG_ne : Complex.Gamma ((mp : ℂ) + (mq : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.ofReal_ne_zero]
    exact (Real.Gamma_pos_of_pos hsum_pos).ne'
  have hbeta_c : Complex.betaIntegral mp mq =
      ((Real.Gamma mp * Real.Gamma mq / Real.Gamma (mp + mq) : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_mul, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal,
      ← Complex.Gamma_ofReal, Complex.ofReal_add, eq_div_iff hG_ne, mul_comm, ← hgamma]
  rw [← hre, hbeta_c, Complex.ofReal_re]

/-- The bi-limit power-sum kernel `(a * z ^ p + b * z ^ q) ^ (-k)` is Lebesgue integrable on
$(0, \infty)$ when `0 < a`, `0 < b`, `0 < k`, `k * p < 1`, and `1 < k * q`. -/
theorem integrableOn_rpow_add_rpow_neg_pow {a b p q k : ℝ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (hkp : k * p < 1) (hkq : 1 < k * q) :
    IntegrableOn (fun z : ℝ ↦ (a * z ^ p + b * z ^ q) ^ (-k)) (Ioi 0) := by
  have hpq : p < q := by nlinarith
  have hα : 0 < q - p := sub_pos.mpr hpq
  have hc : 0 < a / b := div_pos ha hb
  have hmp : 0 < (1 - k * p) / (q - p) := div_pos (sub_pos.mpr hkp) hα
  have hmq : 0 < (k * q - 1) / (q - p) := div_pos (sub_pos.mpr hkq) hα
  rw [← bilimitChart_image hc hα,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun _ hu ↦ bilimitChart_hasDerivWithinAt hc hu) (bilimitChart_injOn hc hα)]
  have hint : IntegrableOn
      (fun u : ℝ ↦ ((a ^ k * (q - p))⁻¹ * (a / b) ^ ((1 - k * p) / (q - p))) *
        (u ^ ((1 - k * p) / (q - p) - 1) * (1 - u) ^ ((k * q - 1) / (q - p) - 1)))
      (Ioo 0 1) :=
    (beta_real_integrableOn hmp hmq).const_mul _
  exact hint.congr_fun (fun u hu ↦ (bilimitChart_abs_deriv_smul ha hb hpq hu).symm)
    measurableSet_Ioo

/-- **Bi-limit power-sum Beta–Gamma integral**: for `0 < a`, `0 < b`, `0 < k`, `k * p < 1`,
and `1 < k * q`,
$\int_0^\infty (a z^p + b z^q)^{-k}\,dz = \mathrm{bilimitGamma}(a, b, p, q, k)$. -/
theorem integral_rpow_add_rpow_neg_pow_eq {a b p q k : ℝ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (hkp : k * p < 1) (hkq : 1 < k * q) :
    ∫ z in Ioi (0 : ℝ), (a * z ^ p + b * z ^ q) ^ (-k) = bilimitGamma a b p q k := by
  have hpq : p < q := by nlinarith
  have hα : 0 < q - p := sub_pos.mpr hpq
  have hc : 0 < a / b := div_pos ha hb
  have hmp : 0 < (1 - k * p) / (q - p) := div_pos (sub_pos.mpr hkp) hα
  have hmq : 0 < (k * q - 1) / (q - p) := div_pos (sub_pos.mpr hkq) hα
  have hsum : (1 - k * p) / (q - p) + (k * q - 1) / (q - p) = k := by
    field_simp
    ring
  rw [← bilimitChart_image hc hα,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun _ hu ↦ bilimitChart_hasDerivWithinAt hc hu) (bilimitChart_injOn hc hα),
    setIntegral_congr_fun measurableSet_Ioo
      (fun _ hu ↦ bilimitChart_abs_deriv_smul ha hb hpq hu),
    integral_const_mul, beta_real_integral_eq hmp hmq, hsum, bilimitGamma_def]
  have hq_ne : q - p ≠ 0 := hα.ne'
  have ha_ne : a ^ k ≠ 0 := (rpow_pos_of_pos ha k).ne'
  have hGk_ne : Real.Gamma k ≠ 0 := (Real.Gamma_pos_of_pos hk).ne'
  field_simp

/-- `PaperLib.Real.bilimitTimeScale a b p q k` is Lebesgue integrable on $(0, \infty)$. -/
theorem integrableOn_bilimitTimeScale {a b p q k : ℝ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (hkp : k * p < 1) (hkq : 1 < k * q) :
    IntegrableOn (bilimitTimeScale a b p q k) (Ioi 0) :=
  (integrableOn_rpow_add_rpow_neg_pow ha hb hk hkp hkq).const_mul (bilimitGamma a b p q k)⁻¹

/-- The normalized bi-limit power-sum time-scale kernel integrates to $1$ over $(0, \infty)$. -/
theorem integral_bilimitTimeScale_eq_one {a b p q k : ℝ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (hkp : k * p < 1) (hkq : 1 < k * q) :
    ∫ z in Ioi (0 : ℝ), bilimitTimeScale a b p q k z = 1 := by
  simp_rw [bilimitTimeScale_def]
  rw [integral_const_mul, integral_rpow_add_rpow_neg_pow_eq ha hb hk hkp hkq,
    inv_mul_cancel₀ (bilimitGamma_pos ha hb hk hkp hkq).ne']

/-- At $z = 0$, `PaperLib.Real.bilimitOmega a b p q k 0 = 0`. -/
@[simp, grind =]
theorem bilimitOmega_zero (a b p q k : ℝ) : bilimitOmega a b p q k 0 = 0 := by
  simp [bilimitOmega_def]

/-- On $(0, \infty)$, `z⁻¹ * bilimitOmega a b p q k z` equals
`(bilimitTimeScale a b p q k z)⁻¹`. -/
theorem bilimitOmega_div_eq_inv_bilimitTimeScale {a b p q k z : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hz : 0 < z) :
    z⁻¹ * bilimitOmega a b p q k z = (bilimitTimeScale a b p q k z)⁻¹ := by
  have hpos : 0 ≤ a * z ^ p + b * z ^ q :=
    add_nonneg (mul_nonneg ha.le (rpow_nonneg hz.le p)) (mul_nonneg hb.le (rpow_nonneg hz.le q))
  rw [bilimitOmega_def, bilimitTimeScale_def, mul_inv, inv_inv, ← rpow_neg hpos, neg_neg]
  have hz_ne : z ≠ 0 := hz.ne'
  field_simp

/-- `PaperLib.Real.bilimitOmega a b p q k` is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_bilimitOmega {a b p q k : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : 0 < p)
    (hq : 0 < q) (hk : 0 < k) (hkp : k * p < 1) (hkq : 1 < k * q) :
    StrictMonoOn (bilimitOmega a b p q k) (Ici 0) := by
  intro x hx y _ hxy
  have hx0 : 0 ≤ x := hx
  have hγ : 0 < bilimitGamma a b p q k := bilimitGamma_pos ha hb hk hkp hkq
  have hp_lt : x ^ p < y ^ p := rpow_lt_rpow hx0 hxy hp
  have hq_lt : x ^ q < y ^ q := rpow_lt_rpow hx0 hxy hq
  have hsum_nonneg : 0 ≤ a * x ^ p + b * x ^ q :=
    add_nonneg (mul_nonneg ha.le (rpow_nonneg hx0 p)) (mul_nonneg hb.le (rpow_nonneg hx0 q))
  have hsum_lt : a * x ^ p + b * x ^ q < a * y ^ p + b * y ^ q :=
    add_lt_add (mul_lt_mul_of_pos_left hp_lt ha) (mul_lt_mul_of_pos_left hq_lt hb)
  have hpow_lt : (a * x ^ p + b * x ^ q) ^ k < (a * y ^ p + b * y ^ q) ^ k :=
    rpow_lt_rpow hsum_nonneg hsum_lt hk
  have hprod : x * (a * x ^ p + b * x ^ q) ^ k < y * (a * y ^ p + b * y ^ q) ^ k :=
    mul_lt_mul' hxy.le hpow_lt (rpow_nonneg hsum_nonneg k) (hx0.trans_lt hxy)
  rw [bilimitOmega_def, bilimitOmega_def, mul_assoc, mul_assoc]
  exact mul_lt_mul_of_pos_left hprod hγ

private lemma hasDerivAt_bilimitOmega {a b p q k z : ℝ} (ha : 0 < a) (hb : 0 < b) (hz : 0 < z) :
    HasDerivAt (bilimitOmega a b p q k)
      (bilimitGamma a b p q k * (a * z ^ p + b * z ^ q) ^ (k - 1) *
        (a * (1 + k * p) * z ^ p + b * (1 + k * q) * z ^ q)) z := by
  have hz_ne : z ≠ 0 := hz.ne'
  have hu_pos : 0 < a * z ^ p + b * z ^ q :=
    add_pos (mul_pos ha (rpow_pos_of_pos hz p)) (mul_pos hb (rpow_pos_of_pos hz q))
  have hzp : HasDerivAt (fun x : ℝ ↦ x ^ p) (p * z ^ (p - 1)) z :=
    hasDerivAt_rpow_const (Or.inl hz_ne)
  have hzq : HasDerivAt (fun x : ℝ ↦ x ^ q) (q * z ^ (q - 1)) z :=
    hasDerivAt_rpow_const (Or.inl hz_ne)
  have hu : HasDerivAt (fun x : ℝ ↦ a * x ^ p + b * x ^ q)
      (a * (p * z ^ (p - 1)) + b * (q * z ^ (q - 1))) z :=
    (hzp.const_mul a).add (hzq.const_mul b)
  have huk : HasDerivAt (fun x : ℝ ↦ (a * x ^ p + b * x ^ q) ^ k)
      ((a * (p * z ^ (p - 1)) + b * (q * z ^ (q - 1))) *
        k * (a * z ^ p + b * z ^ q) ^ (k - 1)) z :=
    hu.rpow_const (p := k) (Or.inl hu_pos.ne')
  have hmul : HasDerivAt
      (fun y : ℝ ↦ bilimitGamma a b p q k * (y * (a * y ^ p + b * y ^ q) ^ k))
      (bilimitGamma a b p q k *
        (1 * (a * z ^ p + b * z ^ q) ^ k +
          z * ((a * (p * z ^ (p - 1)) + b * (q * z ^ (q - 1))) *
            k * (a * z ^ p + b * z ^ q) ^ (k - 1)))) z :=
    ((hasDerivAt_id z).mul huk).const_mul (bilimitGamma a b p q k)
  have hfun : (fun y : ℝ ↦ bilimitGamma a b p q k * (y * (a * y ^ p + b * y ^ q) ^ k)) =
      bilimitOmega a b p q k := by
    ext y
    rw [bilimitOmega_def, mul_assoc]
  rw [hfun] at hmul
  refine hmul.congr_deriv ?_
  have hu_split : (a * z ^ p + b * z ^ q) ^ k =
      (a * z ^ p + b * z ^ q) ^ (k - 1) * (a * z ^ p + b * z ^ q) := by
    rw [rpow_sub_one hu_pos.ne', div_mul_cancel₀ _ hu_pos.ne']
  have hzp1 : z * z ^ (p - 1) = z ^ p := by
    rw [mul_comm, rpow_sub_one hz_ne, div_mul_cancel₀ _ hz_ne]
  have hzq1 : z * z ^ (q - 1) = z ^ q := by
    rw [mul_comm, rpow_sub_one hz_ne, div_mul_cancel₀ _ hz_ne]
  rw [hu_split]
  calc
    bilimitGamma a b p q k * (1 * ((a * z ^ p + b * z ^ q) ^ (k - 1) * (a * z ^ p + b * z ^ q)) +
        z * ((a * (p * z ^ (p - 1)) + b * (q * z ^ (q - 1))) *
          k * (a * z ^ p + b * z ^ q) ^ (k - 1)))
        = bilimitGamma a b p q k * (a * z ^ p + b * z ^ q) ^ (k - 1) *
            (a * z ^ p + b * z ^ q +
              a * (k * p) * (z * z ^ (p - 1)) + b * (k * q) * (z * z ^ (q - 1))) := by ring
    _ = bilimitGamma a b p q k * (a * z ^ p + b * z ^ q) ^ (k - 1) *
          (a * (1 + k * p) * z ^ p + b * (1 + k * q) * z ^ q) := by
        rw [hzp1, hzq1]; ring

private lemma hasDerivAt_deriv_bilimitOmega {a b p q k z : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hz : 0 < z) :
    HasDerivAt
      (fun x : ℝ ↦ bilimitGamma a b p q k * (a * x ^ p + b * x ^ q) ^ (k - 1) *
        (a * (1 + k * p) * x ^ p + b * (1 + k * q) * x ^ q))
      (bilimitGamma a b p q k * k * (a * z ^ p + b * z ^ q) ^ (k - 2) * z⁻¹ *
        (a ^ 2 * p * (1 + k * p) * z ^ (2 * p) + b ^ 2 * q * (1 + k * q) * z ^ (2 * q) +
          a * b * ((p - q) ^ 2 + 2 * k * p * q + p + q) * z ^ (p + q))) z := by
  have hz_ne : z ≠ 0 := hz.ne'
  have hu_pos : 0 < a * z ^ p + b * z ^ q :=
    add_pos (mul_pos ha (rpow_pos_of_pos hz p)) (mul_pos hb (rpow_pos_of_pos hz q))
  have hzp : HasDerivAt (fun x : ℝ ↦ x ^ p) (p * z ^ (p - 1)) z :=
    hasDerivAt_rpow_const (Or.inl hz_ne)
  have hzq : HasDerivAt (fun x : ℝ ↦ x ^ q) (q * z ^ (q - 1)) z :=
    hasDerivAt_rpow_const (Or.inl hz_ne)
  have hu : HasDerivAt (fun x : ℝ ↦ a * x ^ p + b * x ^ q)
      (a * (p * z ^ (p - 1)) + b * (q * z ^ (q - 1))) z :=
    (hzp.const_mul a).add (hzq.const_mul b)
  have huk1 : HasDerivAt (fun x : ℝ ↦ (a * x ^ p + b * x ^ q) ^ (k - 1))
      ((a * (p * z ^ (p - 1)) + b * (q * z ^ (q - 1))) *
        (k - 1) * (a * z ^ p + b * z ^ q) ^ ((k - 1) - 1)) z :=
    hu.rpow_const (p := k - 1) (Or.inl hu_pos.ne')
  have hw : HasDerivAt (fun x : ℝ ↦ a * (1 + k * p) * x ^ p + b * (1 + k * q) * x ^ q)
      (a * (1 + k * p) * (p * z ^ (p - 1)) + b * (1 + k * q) * (q * z ^ (q - 1))) z :=
    (hzp.const_mul _).add (hzq.const_mul _)
  have hmul : HasDerivAt
      (fun y : ℝ ↦ bilimitGamma a b p q k * ((a * y ^ p + b * y ^ q) ^ (k - 1) *
        (a * (1 + k * p) * y ^ p + b * (1 + k * q) * y ^ q)))
      (bilimitGamma a b p q k *
        ((a * (p * z ^ (p - 1)) + b * (q * z ^ (q - 1))) *
            (k - 1) * (a * z ^ p + b * z ^ q) ^ ((k - 1) - 1) *
            (a * (1 + k * p) * z ^ p + b * (1 + k * q) * z ^ q) +
          (a * z ^ p + b * z ^ q) ^ (k - 1) *
            (a * (1 + k * p) * (p * z ^ (p - 1)) + b * (1 + k * q) * (q * z ^ (q - 1))))) z :=
    (huk1.mul hw).const_mul (bilimitGamma a b p q k)
  have hfun :
      (fun y : ℝ ↦ bilimitGamma a b p q k * ((a * y ^ p + b * y ^ q) ^ (k - 1) *
        (a * (1 + k * p) * y ^ p + b * (1 + k * q) * y ^ q))) =
      (fun x : ℝ ↦ bilimitGamma a b p q k * (a * x ^ p + b * x ^ q) ^ (k - 1) *
        (a * (1 + k * p) * x ^ p + b * (1 + k * q) * x ^ q)) := by
    ext y
    ring
  rw [hfun] at hmul
  refine hmul.congr_deriv ?_
  have hu_k1 : (a * z ^ p + b * z ^ q) ^ (k - 1) =
      (a * z ^ p + b * z ^ q) ^ (k - 2) * (a * z ^ p + b * z ^ q) := by
    rw [← rpow_add_one hu_pos.ne']
    congr 1; ring
  have hu_k11 : (a * z ^ p + b * z ^ q) ^ ((k - 1) - 1) = (a * z ^ p + b * z ^ q) ^ (k - 2) := by
    congr 1; ring
  have hzp1 : z ^ (p - 1) = z⁻¹ * z ^ p := by
    rw [rpow_sub_one hz_ne, div_eq_inv_mul]
  have hzq1 : z ^ (q - 1) = z⁻¹ * z ^ q := by
    rw [rpow_sub_one hz_ne, div_eq_inv_mul]
  have hz2p : z ^ p * z ^ p = z ^ (2 * p) := by
    rw [← rpow_add hz, two_mul]
  have hz2q : z ^ q * z ^ q = z ^ (2 * q) := by
    rw [← rpow_add hz, two_mul]
  have hzpq : z ^ p * z ^ q = z ^ (p + q) := (rpow_add hz p q).symm
  rw [hu_k1, hu_k11, hzp1, hzq1]
  calc
    bilimitGamma a b p q k *
        ((a * (p * (z⁻¹ * z ^ p)) + b * (q * (z⁻¹ * z ^ q))) *
            (k - 1) * (a * z ^ p + b * z ^ q) ^ (k - 2) *
            (a * (1 + k * p) * z ^ p + b * (1 + k * q) * z ^ q) +
          (a * z ^ p + b * z ^ q) ^ (k - 2) * (a * z ^ p + b * z ^ q) *
            (a * (1 + k * p) * (p * (z⁻¹ * z ^ p)) + b * (1 + k * q) * (q * (z⁻¹ * z ^ q))))
        = bilimitGamma a b p q k * k * (a * z ^ p + b * z ^ q) ^ (k - 2) * z⁻¹ *
            (a ^ 2 * p * (1 + k * p) * (z ^ p * z ^ p) +
              b ^ 2 * q * (1 + k * q) * (z ^ q * z ^ q) +
              a * b * ((p - q) ^ 2 + 2 * k * p * q + p + q) * (z ^ p * z ^ q)) := by ring
    _ = bilimitGamma a b p q k * k * (a * z ^ p + b * z ^ q) ^ (k - 2) * z⁻¹ *
          (a ^ 2 * p * (1 + k * p) * z ^ (2 * p) + b ^ 2 * q * (1 + k * q) * z ^ (2 * q) +
            a * b * ((p - q) ^ 2 + 2 * k * p * q + p + q) * z ^ (p + q)) := by
        rw [hz2p, hz2q, hzpq]

/-- `PaperLib.Real.bilimitOmega a b p q k` is convex on $[0, \infty)$ for `0 < a, b, p, q, k` with
`k * p < 1 < k * q`. -/
theorem convexOn_bilimitOmega {a b p q k : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : 0 < p)
    (hq : 0 < q) (hk : 0 < k) (hkp : k * p < 1) (hkq : 1 < k * q) :
    ConvexOn ℝ (Ici 0) (bilimitOmega a b p q k) := by
  have hγ : 0 < bilimitGamma a b p q k := bilimitGamma_pos ha hb hk hkp hkq
  have hcont : ContinuousOn (bilimitOmega a b p q k) (Ici 0) := by
    have hzp : Continuous (fun z : ℝ ↦ z ^ p) := continuous_id.rpow_const fun _ ↦ Or.inr hp.le
    have hzq : Continuous (fun z : ℝ ↦ z ^ q) := continuous_id.rpow_const fun _ ↦ Or.inr hq.le
    have huk : Continuous (fun z : ℝ ↦ (a * z ^ p + b * z ^ q) ^ k) :=
      ((continuous_const.mul hzp).add (continuous_const.mul hzq)).rpow_const fun _ ↦ Or.inr hk.le
    exact ((continuous_const.mul continuous_id).mul huk).continuousOn
  let f' : ℝ → ℝ := fun x ↦ bilimitGamma a b p q k * (a * x ^ p + b * x ^ q) ^ (k - 1) *
    (a * (1 + k * p) * x ^ p + b * (1 + k * q) * x ^ q)
  let f'' : ℝ → ℝ := fun x ↦
    bilimitGamma a b p q k * k * (a * x ^ p + b * x ^ q) ^ (k - 2) * x⁻¹ *
      (a ^ 2 * p * (1 + k * p) * x ^ (2 * p) + b ^ 2 * q * (1 + k * q) * x ^ (2 * q) +
        a * b * ((p - q) ^ 2 + 2 * k * p * q + p + q) * x ^ (p + q))
  refine convexOn_of_hasDerivWithinAt2_nonneg (f' := f') (f'' := f'') (convex_Ici 0) hcont
    ?_ ?_ ?_
  · intro z hz
    rw [interior_Ici] at hz
    exact (hasDerivAt_bilimitOmega ha hb hz).hasDerivWithinAt
  · intro z hz
    rw [interior_Ici] at hz
    exact (hasDerivAt_deriv_bilimitOmega ha hb hz).hasDerivWithinAt
  · intro z hz
    rw [interior_Ici] at hz
    have hz0 : 0 < z := hz
    have hu_pos : 0 < a * z ^ p + b * z ^ q :=
      add_pos (mul_pos ha (rpow_pos_of_pos hz0 p)) (mul_pos hb (rpow_pos_of_pos hz0 q))
    have hpref : 0 ≤ bilimitGamma a b p q k * k * (a * z ^ p + b * z ^ q) ^ (k - 2) * z⁻¹ :=
      mul_nonneg (mul_nonneg (mul_nonneg hγ.le hk.le) (rpow_nonneg hu_pos.le _))
        (inv_nonneg.mpr hz0.le)
    have ht1 : 0 ≤ a ^ 2 * p * (1 + k * p) * z ^ (2 * p) := by positivity
    have ht2 : 0 ≤ b ^ 2 * q * (1 + k * q) * z ^ (2 * q) := by positivity
    have ht3 : 0 ≤ a * b * ((p - q) ^ 2 + 2 * k * p * q + p + q) * z ^ (p + q) := by positivity
    exact mul_nonneg hpref (add_nonneg (add_nonneg ht1 ht2) ht3)

end BilimitFamily

/-! ### 5. Active Evaluation and Sharpness Witnesses -/

section Witnesses

/-- Active Beta–Gamma evaluation witness: for `a = b = k = 1`, `p = 1/2`, `q = 3/2`,
`bilimitGamma 1 1 (1 / 2) (3 / 2) 1 = π`. -/
theorem bilimitGamma_one_one_half_threeHalves_one :
    bilimitGamma 1 1 (1 / 2) (3 / 2) 1 = Real.pi := by
  rw [bilimitGamma_def]
  norm_num [Real.Gamma_one_half_eq, Real.Gamma_one]
  exact Real.mul_self_sqrt Real.pi_pos.le

/-- Sharpness of Hardy's upper $\ell^p$ bound: constant vectors `(1, ..., 1)` attain exact
equality in the cardinality-scaled upper inequality for all `0 < r < s`. -/
theorem hardy_lp_ineq_sharpness_const {ι : Type*} [Fintype ι] {r s : ℝ} (hr : 0 < r)
    (hrs : r < s) :
    (∑ _i : ι, |(1 : ℝ)| ^ r) ^ (1 / r) =
      (Fintype.card ι : ℝ) ^ (1 / r - 1 / s) * (∑ _i : ι, |(1 : ℝ)| ^ s) ^ (1 / s) := by
  have hs : 0 < s := hr.trans hrs
  have hcard : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  simp only [abs_one, one_rpow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rcases hcard.eq_or_lt with h0 | hpos
  · rw [← h0, zero_rpow (one_div_ne_zero hr.ne'), zero_rpow (one_div_ne_zero hs.ne'), mul_zero]
  · rw [← rpow_add hpos, sub_add_cancel]

end Witnesses

end PaperLib.Real
