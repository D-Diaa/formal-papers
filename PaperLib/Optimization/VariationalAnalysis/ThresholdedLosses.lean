/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import PaperLib.Optimization.VariationalAnalysis.LegendreRegularizer
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Optimization.VariationalAnalysis.HuberCalculus
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Thresholded Logarithmic and Huber Losses for Legendre Regularizers

This module analyzes two concrete thresholded scalar losses under difference-of-convex
half-quadratic Legendre--Fenchel conjugation under standard Lean axioms:

1. **Smooth thresholded logarithmic loss**
   (`PaperLib.Optimization.VariationalAnalysis.logThresholdLoss`): a $C^1(\mathbb{R})$, even loss
   that is quadratic on $[-1, 1]$, strictly concave on $(1, \infty)$, and has globally convex
   half-quadratic residual and bounded conjugate suprema, generating a nonconvex real regularizer
   `Optimization.legendreRegReal logThresholdLoss 1` whose Moreau objective
   $y \mapsto \frac{1}{2}(x - y)^2 + R_1(y)$ is nonetheless globally convex with strict shrinkage
   bias $< 1$ on $(1, \infty)$
   (`PaperLib.Optimization.VariationalAnalysis.exists_nonconvex_legendreReg_logThresholdLoss`).
2. **Unit-threshold Huber loss (`VariationalAnalysis.huberLoss 1`)**: the classical $C^1$ Huber
   loss from `PaperLib.Optimization.VariationalAnalysis.InfimalConvolution` has convex
   half-quadratic residual yet fails strict concavity on $(1, \infty)$ and exhibits constant unit
   shrinkage bias $x - P(x) = 1$ on $(1, \infty)$, demonstrating sharpness of the strict-concavity
   hypothesis in `Optimization.sub_deriv_halfQuadResidual_lt_of_strictConcaveOn`.

## Main definitions

- `PaperLib.Optimization.VariationalAnalysis.logThresholdLoss`: smooth thresholded logarithmic
  loss matching $\frac{1}{2} x^2$ on $[-1, 1]$ and $\log(1 + x^2) + \frac{1}{2} - \log 2$
  for $|x| > 1$.

## Main results

- **Basic API and $C^1$ calculus for `logThresholdLoss`**:
  `PaperLib.Optimization.VariationalAnalysis.logThresholdLoss_def`,
  `PaperLib.Optimization.VariationalAnalysis.eq_half_sq_logThresholdLoss`,
  `PaperLib.Optimization.VariationalAnalysis.logThresholdLoss_of_one_le_abs`,
  `PaperLib.Optimization.VariationalAnalysis.logThresholdLoss_zero`,
  `PaperLib.Optimization.VariationalAnalysis.logThresholdLoss_one`,
  `PaperLib.Optimization.VariationalAnalysis.even_logThresholdLoss`,
  `PaperLib.Optimization.VariationalAnalysis.logThresholdLoss_abs`,
  `PaperLib.Optimization.VariationalAnalysis.logThresholdLoss_nonneg`,
  `PaperLib.Optimization.VariationalAnalysis.contDiff_one_logThresholdLoss`,
  `PaperLib.Optimization.VariationalAnalysis.differentiable_logThresholdLoss`,
  `PaperLib.Optimization.VariationalAnalysis.continuous_logThresholdLoss`,
  `PaperLib.Optimization.VariationalAnalysis.deriv_logThresholdLoss_of_abs_le`,
  `PaperLib.Optimization.VariationalAnalysis.deriv_logThresholdLoss_of_one_le_abs`.
- **Half-quadratic convexity, strict concavity, and nonconvex generated regularizer**:
  `PaperLib.Optimization.VariationalAnalysis.convexOn_halfQuadResidual_logThresholdLoss`,
  `PaperLib.Optimization.VariationalAnalysis.strictConcaveOn_Ioi_one_logThresholdLoss`,
  `PaperLib.Optimization.VariationalAnalysis.bddAbove_logThresholdLoss`,
  `PaperLib.Optimization.VariationalAnalysis.not_convexOn_legendreRegReal_logThresholdLoss`,
  `PaperLib.Optimization.VariationalAnalysis.convexOn_moreauObj_logThresholdLoss`,
  `PaperLib.Optimization.VariationalAnalysis.sub_deriv_halfQuadResidual_logThresholdLoss_lt_one`,
  `PaperLib.Optimization.VariationalAnalysis.exists_nonconvex_legendreReg_logThresholdLoss`.
- **Huber tail-bias sharpness**:
  `PaperLib.Optimization.VariationalAnalysis.contDiff_one_huberLoss`,
  `PaperLib.Optimization.VariationalAnalysis.convexOn_halfQuadResidual_huberLoss`,
  `PaperLib.Optimization.VariationalAnalysis.eq_half_sq_huberLoss`,
  `PaperLib.Optimization.VariationalAnalysis.not_strictConcaveOn_Ioi_one_huberLoss`,
  `PaperLib.Optimization.VariationalAnalysis.sub_deriv_halfQuadResidual_huberLoss_eq_one`.

## References

- M. Nikolova and M. K. Ng, "Analysis of half-quadratic minimization methods for signal and
  image recovery," *SIAM J. Sci. Comput.* **27** (2005), no. 3, 937--966.
- P. J. Huber, "Robust estimation of a location parameter," *Ann. Math. Statist.* **35** (1964),
  no. 1, 73--101.
- R. T. Rockafellar, *Convex Analysis* (1970), Princeton Mathematical Series 28, Princeton
  University Press, Princeton, NJ, ISBN 0-691-08069-0, §§12 and 23--25.
- [S. P. Boyd and L. Vandenberghe, *Convex Optimization*][boydVandenberghe2004] (2004), Cambridge
  University Press, ISBN 978-0-521-83378-3, §§3.1--3.3 and §6.1.

## Tags

thresholded loss, logarithmic loss, Huber loss, half-quadratic regularization,
Legendre--Fenchel regularizer
-/

public section

open Filter Set Topology
open _root_.Optimization
open _root_.VariationalAnalysis hiding contDiff_one_huberLoss

namespace PaperLib.Optimization.VariationalAnalysis

/-! ### Smooth thresholded logarithmic loss -/

section LogarithmicLoss

/-- Smooth thresholded logarithmic loss
$\varphi(x) = \frac{1}{2} x^2$ for $|x| \le 1$ and
$\varphi(x) = \log(1 + x^2) + \frac{1}{2} - \log 2$ for $|x| > 1$. -/
noncomputable def logThresholdLoss (x : ℝ) : ℝ :=
  if |x| ≤ 1 then x ^ 2 / 2 else Real.log (1 + x ^ 2) + 1 / 2 - Real.log 2

/-- Definitional unfolding of `logThresholdLoss`. -/
theorem logThresholdLoss_def (x : ℝ) :
    logThresholdLoss x =
      if |x| ≤ 1 then x ^ 2 / 2 else Real.log (1 + x ^ 2) + 1 / 2 - Real.log 2 := by
  rw [logThresholdLoss]

private lemma sq_eq_one_of_abs_eq_one {x : ℝ} (hx : |x| = 1) : x ^ 2 = 1 := by
  nlinarith [sq_abs x, abs_nonneg x]

/-- Quadratic agreement of `logThresholdLoss` on $[-1, 1]$. -/
theorem eq_half_sq_logThresholdLoss : ∀ x : ℝ, |x| ≤ 1 → logThresholdLoss x = x ^ 2 / 2 :=
  fun _ hx ↦ ite_eq_left_iff.2 fun h ↦ absurd hx h

/-- Logarithmic tail formula for `logThresholdLoss` whenever $1 \le |x|$ (including $|x| = 1$). -/
theorem logThresholdLoss_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) :
    logThresholdLoss x = Real.log (1 + x ^ 2) + 1 / 2 - Real.log 2 := by
  rcases eq_or_lt_of_le hx with h1 | h1
  · rw [eq_half_sq_logThresholdLoss x h1.symm.le, sq_eq_one_of_abs_eq_one h1.symm]
    norm_num
  · exact ite_eq_right_iff.2 fun h ↦ absurd h (not_le.2 h1)

/-- Value of `logThresholdLoss` at $0$. -/
@[simp]
theorem logThresholdLoss_zero : logThresholdLoss 0 = 0 := by
  rw [eq_half_sq_logThresholdLoss 0 (by simp)]
  norm_num

/-- Value of `logThresholdLoss` at $1$. -/
@[simp]
theorem logThresholdLoss_one : logThresholdLoss 1 = 1 / 2 := by
  rw [eq_half_sq_logThresholdLoss 1 (by simp)]
  norm_num

/-- Evenness of `logThresholdLoss`. -/
@[simp]
theorem even_logThresholdLoss (x : ℝ) : logThresholdLoss (-x) = logThresholdLoss x := by
  simp only [logThresholdLoss_def, abs_neg, neg_sq]

/-- Invariance of `logThresholdLoss` under absolute value. -/
@[simp]
theorem logThresholdLoss_abs (x : ℝ) : logThresholdLoss |x| = logThresholdLoss x := by
  simp only [logThresholdLoss_def, abs_abs, sq_abs]

/-- Global nonnegativity of `logThresholdLoss` on $\mathbb{R}$. -/
theorem logThresholdLoss_nonneg (x : ℝ) : 0 ≤ logThresholdLoss x := by
  by_cases hx : |x| ≤ 1
  · rw [eq_half_sq_logThresholdLoss x hx]
    positivity
  · have hge : 1 ≤ |x| := (lt_of_not_ge hx).le
    rw [logThresholdLoss_of_one_le_abs hge]
    have hx2 : 1 ≤ x ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
    have hlog : Real.log 2 ≤ Real.log (1 + x ^ 2) :=
      Real.log_le_log (by norm_num) (by linarith)
    linarith

private noncomputable def logThresholdLossDeriv (x : ℝ) : ℝ :=
  if |x| ≤ 1 then x else 2 * x / (1 + x ^ 2)

private lemma logThresholdLossDeriv_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) :
    logThresholdLossDeriv x = 2 * x / (1 + x ^ 2) := by
  rcases eq_or_lt_of_le hx with h1 | h1
  · rw [logThresholdLossDeriv, ite_eq_left_iff.2 fun h ↦ absurd h1.symm.le h,
      sq_eq_one_of_abs_eq_one h1.symm]
    ring
  · exact ite_eq_right_iff.2 fun h ↦ absurd h (not_le.2 h1)

private lemma hasDerivAt_log_piece (x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ Real.log (1 + z ^ 2) + 1 / 2 - Real.log 2)
      (2 * x / (1 + x ^ 2)) x := by
  have hpos : 1 + x ^ 2 ≠ 0 := by positivity
  have hinner : HasDerivAt (fun z : ℝ ↦ 1 + z ^ 2) (2 * x) x := by
    convert (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_pow 2 x) using 1
    ring
  have hlog : HasDerivAt (fun z : ℝ ↦ Real.log (1 + z ^ 2)) (2 * x / (1 + x ^ 2)) x := by
    simpa [div_eq_mul_inv, mul_comm] using hinner.log hpos
  simpa using (hlog.add_const (1 / 2 : ℝ)).sub_const (Real.log 2)

private lemma hasDerivAt_half_sq (x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2) x x := by
  convert (hasDerivAt_pow 2 x).div_const 2 using 1
  ring

private lemma hasDerivAt_logThresholdLoss_one :
    HasDerivAt logThresholdLoss 1 1 := by
  have hleft : HasDerivWithinAt logThresholdLoss 1 (Set.Iic 1) 1 := by
    have hev : logThresholdLoss =ᶠ[𝓝[≤] (1 : ℝ)] fun z ↦ z ^ 2 / 2 :=
      Filter.eventuallyEq_of_mem (Icc_mem_nhdsLE (by norm_num : (-1 : ℝ) < 1))
        fun z hz ↦ eq_half_sq_logThresholdLoss z (abs_le.2 hz)
    exact (hasDerivAt_half_sq 1).hasDerivWithinAt.congr_of_eventuallyEq hev
      (eq_half_sq_logThresholdLoss 1 (by simp))
  have hright : HasDerivWithinAt logThresholdLoss 1 (Set.Ici 1) 1 := by
    have hlog1 := (hasDerivAt_log_piece 1).hasDerivWithinAt (s := Set.Ici 1)
    rw [show (2 * (1 : ℝ) / (1 + (1 : ℝ) ^ 2)) = 1 by norm_num] at hlog1
    exact hlog1.congr (fun z (hz : 1 ≤ z) ↦
      logThresholdLoss_of_one_le_abs (hz.trans (le_abs_self z)))
      (logThresholdLoss_of_one_le_abs (by simp))
  have hunion : HasDerivWithinAt logThresholdLoss 1 Set.univ 1 := by
    simpa only [Set.Iic_union_Ici] using hleft.union hright
  exact hasDerivWithinAt_univ.1 hunion

private lemma hasDerivAt_logThresholdLoss (x : ℝ) :
    HasDerivAt logThresholdLoss (logThresholdLossDeriv x) x := by
  rcases lt_trichotomy |x| 1 with hlt | heq | hgt
  · have hmem : {z : ℝ | |z| < 1} ∈ 𝓝 x :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds hlt
    have hev : logThresholdLoss =ᶠ[𝓝 x] fun z ↦ z ^ 2 / 2 :=
      Filter.eventuallyEq_of_mem hmem fun z hz ↦ eq_half_sq_logThresholdLoss z hz.le
    rw [logThresholdLossDeriv, ite_eq_left_iff.2 (fun h ↦ absurd hlt.le h)]
    exact (hasDerivAt_half_sq x).congr_of_eventuallyEq hev
  · rcases abs_eq zero_le_one |>.1 heq with rfl | rfl
    · rw [logThresholdLossDeriv, ite_eq_left_iff.2 (by norm_num)]
      exact hasDerivAt_logThresholdLoss_one
    · rw [logThresholdLossDeriv, ite_eq_left_iff.2 (by norm_num)]
      have hcomp := hasDerivAt_logThresholdLoss_one.comp_of_eq (-1)
        (hasDerivAt_neg (-1)) (neg_neg (1 : ℝ)).symm
      have hfn : logThresholdLoss ∘ Neg.neg = logThresholdLoss := funext even_logThresholdLoss
      rw [hfn, one_mul] at hcomp
      exact hcomp
  · have hmem : {z : ℝ | 1 < |z|} ∈ 𝓝 x :=
      (isOpen_lt continuous_const continuous_abs).mem_nhds hgt
    have hev : logThresholdLoss =ᶠ[𝓝 x] fun z ↦ Real.log (1 + z ^ 2) + 1 / 2 - Real.log 2 :=
      Filter.eventuallyEq_of_mem hmem fun z hz ↦ logThresholdLoss_of_one_le_abs hz.le
    rw [logThresholdLossDeriv, ite_eq_right_iff.2 (fun h ↦ absurd h (not_le.2 hgt))]
    exact (hasDerivAt_log_piece x).congr_of_eventuallyEq hev

/-- `logThresholdLoss` is continuously differentiable on $\mathbb{R}$. -/
@[fun_prop]
theorem contDiff_one_logThresholdLoss : ContDiff ℝ 1 logThresholdLoss := by
  refine contDiff_one_iff_deriv.2 ⟨fun x ↦ (hasDerivAt_logThresholdLoss x).differentiableAt, ?_⟩
  rw [show deriv logThresholdLoss = logThresholdLossDeriv from
    funext fun x ↦ (hasDerivAt_logThresholdLoss x).deriv]
  have h1 : ContinuousOn logThresholdLossDeriv {x : ℝ | |x| ≤ 1} :=
    continuousOn_id.congr fun x (hx : |x| ≤ 1) ↦ ite_eq_left_iff.2 fun h ↦ absurd hx h
  have h2 : ContinuousOn logThresholdLossDeriv {x : ℝ | 1 ≤ |x|} := by
    have hc : ContinuousOn (fun x : ℝ ↦ 2 * x / (1 + x ^ 2)) {x : ℝ | 1 ≤ |x|} := by
      refine Continuous.continuousOn ?_
      fun_prop (disch := intro x; positivity)
    exact hc.congr fun x (hx : 1 ≤ |x|) ↦ logThresholdLossDeriv_of_one_le_abs hx
  have huniv : ({x : ℝ | |x| ≤ 1} ∪ {x : ℝ | 1 ≤ |x|}) = Set.univ := by
    ext x
    simp [le_total]
  rw [← continuousOn_univ, ← huniv]
  exact h1.union_of_isClosed h2 (isClosed_le continuous_abs continuous_const)
    (isClosed_le continuous_const continuous_abs)

/-- `logThresholdLoss` is everywhere differentiable on $\mathbb{R}$. -/
@[fun_prop]
theorem differentiable_logThresholdLoss : Differentiable ℝ logThresholdLoss :=
  contDiff_one_logThresholdLoss.differentiable one_ne_zero

/-- `logThresholdLoss` is continuous on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_logThresholdLoss : Continuous logThresholdLoss :=
  differentiable_logThresholdLoss.continuous

/-- Derivative of `logThresholdLoss` on $[-1, 1]$. -/
theorem deriv_logThresholdLoss_of_abs_le {x : ℝ} (hx : |x| ≤ 1) :
    deriv logThresholdLoss x = x := by
  rw [(hasDerivAt_logThresholdLoss x).deriv, logThresholdLossDeriv,
    ite_eq_left_iff.2 fun h ↦ absurd hx h]

/-- Derivative of `logThresholdLoss` for $1 \le |x|$ (including $|x| = 1$). -/
theorem deriv_logThresholdLoss_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) :
    deriv logThresholdLoss x = 2 * x / (1 + x ^ 2) := by
  rw [(hasDerivAt_logThresholdLoss x).deriv, logThresholdLossDeriv_of_one_le_abs hx]

private lemma monotone_outer_deriv_piece {x y : ℝ} (hxy : x ≤ y) (hprod : 1 ≤ x * y) :
    x - 2 * x / (1 + x ^ 2) ≤ y - 2 * y / (1 + y ^ 2) := by
  have hx0 : 0 < 1 + x ^ 2 := by positivity
  have hy0 : 0 < 1 + y ^ 2 := by positivity
  have hx_eq : x - 2 * x / (1 + x ^ 2) = x * (x ^ 2 - 1) / (1 + x ^ 2) := by
    field_simp
    ring
  have hy_eq : y - 2 * y / (1 + y ^ 2) = y * (y ^ 2 - 1) / (1 + y ^ 2) := by
    field_simp
    ring
  rw [hx_eq, hy_eq, div_le_div_iff₀ hx0 hy0]
  have hfactor : y * (y ^ 2 - 1) * (1 + x ^ 2) - x * (x ^ 2 - 1) * (1 + y ^ 2) =
      (y - x) * (x ^ 2 * y ^ 2 + x ^ 2 + 2 * (x * y) + y ^ 2 - 1) := by
    ring
  have hpos : 0 ≤ (y - x) * (x ^ 2 * y ^ 2 + x ^ 2 + 2 * (x * y) + y ^ 2 - 1) := by
    refine mul_nonneg (sub_nonneg.2 hxy) ?_
    nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x * y)]
  linarith

private lemma monotoneOn_Ici_zero_deriv_halfQuadResidual :
    MonotoneOn (deriv (halfQuadResidual logThresholdLoss)) (Set.Ici 0) := by
  have hdiff := differentiable_logThresholdLoss
  have hnonneg : ∀ z : ℝ, 1 ≤ z → 0 ≤ deriv (halfQuadResidual logThresholdLoss) z := by
    intro z hz
    rw [deriv_halfQuadResidual_eq hdiff z,
      deriv_logThresholdLoss_of_one_le_abs (hz.trans (le_abs_self z))]
    have hz0 : 0 < 1 + z ^ 2 := by positivity
    rw [sub_nonneg, div_le_iff₀ hz0]
    nlinarith [sq_nonneg z]
  intro x (hx0 : 0 ≤ x) y (hy0 : 0 ≤ y) hxy
  rcases le_or_gt x 1 with hx1 | hx1
  · rw [deriv_halfQuadResidual_eq hdiff x,
      deriv_logThresholdLoss_of_abs_le (abs_le.2 ⟨by linarith, hx1⟩), sub_self]
    rcases le_or_gt y 1 with hy1 | hy1
    · rw [deriv_halfQuadResidual_eq hdiff y,
        deriv_logThresholdLoss_of_abs_le (abs_le.2 ⟨by linarith, hy1⟩), sub_self]
    · exact hnonneg y hy1.le
  · have hy1 : 1 < y := hx1.trans_le hxy
    rw [deriv_halfQuadResidual_eq hdiff x, deriv_halfQuadResidual_eq hdiff y,
      deriv_logThresholdLoss_of_one_le_abs (hx1.le.trans (le_abs_self x)),
      deriv_logThresholdLoss_of_one_le_abs (hy1.le.trans (le_abs_self y))]
    exact monotone_outer_deriv_piece hxy (by nlinarith)

/-- Convexity of the half-quadratic residual
$x \mapsto \frac{1}{2} x^2 - \varphi_{\mathrm{log}}(x)$ on $\mathbb{R}$. -/
theorem convexOn_halfQuadResidual_logThresholdLoss :
    ConvexOn ℝ Set.univ (halfQuadResidual logThresholdLoss) := by
  have hdiff := differentiable_logThresholdLoss
  refine Monotone.convexOn_univ_of_deriv (differentiable_halfQuadResidual hdiff) ?_
  have h0 : deriv (halfQuadResidual logThresholdLoss) 0 = 0 :=
    deriv_halfQuadResidual_zero even_logThresholdLoss hdiff
  have hodd : ∀ z : ℝ,
      deriv (halfQuadResidual logThresholdLoss) (-z) =
        -deriv (halfQuadResidual logThresholdLoss) z :=
    deriv_halfQuadResidual_neg even_logThresholdLoss hdiff
  intro x y hxy
  rcases le_or_gt 0 x with hx0 | hx0
  · exact monotoneOn_Ici_zero_deriv_halfQuadResidual hx0 (hx0.trans hxy) hxy
  · have hx_le : deriv (halfQuadResidual logThresholdLoss) x ≤ 0 := by
      have hneg := monotoneOn_Ici_zero_deriv_halfQuadResidual le_rfl (neg_pos.2 hx0).le
        (neg_pos.2 hx0).le
      rw [h0] at hneg
      rw [← neg_neg x, hodd (-x)]
      linarith
    rcases le_or_gt 0 y with hy0 | hy0
    · have hy_ge : 0 ≤ deriv (halfQuadResidual logThresholdLoss) y := by
        simpa only [h0] using monotoneOn_Ici_zero_deriv_halfQuadResidual le_rfl hy0 hy0
      exact hx_le.trans hy_ge
    · have hyx := monotoneOn_Ici_zero_deriv_halfQuadResidual
        (neg_pos.2 hy0).le (neg_pos.2 hx0).le (neg_le_neg hxy)
      rw [← neg_neg x, ← neg_neg y, hodd (-x), hodd (-y)]
      linarith

/-- Strict concavity of `logThresholdLoss` on $(1, \infty)$. -/
theorem strictConcaveOn_Ioi_one_logThresholdLoss :
    StrictConcaveOn ℝ (Set.Ioi 1) logThresholdLoss := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi (1 : ℝ))
    continuous_logThresholdLoss.continuousOn ?_
  rw [interior_Ioi]
  intro x (hx : 1 < x) y (hy : 1 < y) hxy
  rw [deriv_logThresholdLoss_of_one_le_abs (hx.le.trans (le_abs_self x)),
    deriv_logThresholdLoss_of_one_le_abs (hy.le.trans (le_abs_self y))]
  have hx0 : 0 < 1 + x ^ 2 := by positivity
  have hy0 : 0 < 1 + y ^ 2 := by positivity
  rw [div_lt_div_iff₀ hy0 hx0]
  have hfac : 2 * x * (1 + y ^ 2) - 2 * y * (1 + x ^ 2) = 2 * (y - x) * (x * y - 1) := by
    ring
  have hpos : 0 < 2 * (y - x) * (x * y - 1) := by
    refine mul_pos (mul_pos two_pos (sub_pos.2 hxy)) ?_
    nlinarith
  linarith

/-- Global upper bound on $x \mapsto \varphi_{\mathrm{log}}(x) - \frac{1}{2}(x - y)^2$
for every $y \in \mathbb{R}$. -/
theorem bddAbove_logThresholdLoss (y : ℝ) :
    BddAbove (Set.range fun x ↦ logThresholdLoss x - (x - y) ^ 2 / 2) := by
  refine ⟨max (1 / 2) (y ^ 2 / 2 + Real.log 4 + 1 / 2 - Real.log 2),
    Set.forall_mem_range.2 fun x ↦ ?_⟩
  by_cases hx : |x| ≤ 1
  · rw [eq_half_sq_logThresholdLoss x hx]
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
    exact le_max_of_le_left (by linarith [sq_nonneg (x - y)])
  · rw [logThresholdLoss_of_one_le_abs (lt_of_not_ge hx).le]
    have hu : 0 < (1 + x ^ 2) / 4 := by positivity
    have hlog_div : Real.log ((1 + x ^ 2) / 4) = Real.log (1 + x ^ 2) - Real.log 4 :=
      Real.log_div (by positivity) (by norm_num)
    have hlog_le := Real.log_le_sub_one_of_pos hu
    rw [hlog_div] at hlog_le
    have hquad : x ^ 2 / 4 - (x - y) ^ 2 / 2 ≤ y ^ 2 / 2 := by
      have hsq : 0 ≤ (x - 2 * y) ^ 2 / 4 := by positivity
      linarith
    exact le_max_of_le_right (by linarith)

/-- Nonconvexity of the generated regularizer `Optimization.legendreRegReal logThresholdLoss 1` on
$\mathbb{R}$. -/
theorem not_convexOn_legendreRegReal_logThresholdLoss :
    ¬ ConvexOn ℝ Set.univ (legendreRegReal logThresholdLoss 1) := by
  intro hcv
  have hdiff := differentiable_logThresholdLoss
  -- Step 1: evaluate the regularizer at `0` and `6 / 5` via Moreau-Fenchel attainment.
  have h0_deriv : deriv (halfQuadResidual logThresholdLoss) 0 = 0 :=
    deriv_halfQuadResidual_zero even_logThresholdLoss hdiff
  have h2_deriv : deriv (halfQuadResidual logThresholdLoss) 2 = 6 / 5 := by
    rw [deriv_halfQuadResidual_eq hdiff 2,
      deriv_logThresholdLoss_of_one_le_abs (by norm_num : (1 : ℝ) ≤ |(2 : ℝ)|)]
    norm_num
  have hR0 : legendreRegReal logThresholdLoss 1 0 = 0 := by
    have h := legendreRegReal_deriv_eq zero_lt_one
      convexOn_halfQuadResidual_logThresholdLoss hdiff 0
    rw [h0_deriv] at h
    simpa using h
  have hR2 : legendreRegReal logThresholdLoss 1 (6 / 5) =
      Real.log 5 - Real.log 2 + 9 / 50 := by
    have h := legendreRegReal_deriv_eq zero_lt_one
      convexOn_halfQuadResidual_logThresholdLoss hdiff 2
    rw [h2_deriv, logThresholdLoss_of_one_le_abs (by norm_num : (1 : ℝ) ≤ |(2 : ℝ)|)] at h
    have hnum : (Real.log (1 + (2 : ℝ) ^ 2) + 1 / 2 - Real.log 2) / 1 -
        (2 - 6 / 5) ^ 2 / (2 * 1) = Real.log 5 - Real.log 2 + 9 / 50 := by
      norm_num
      ring
    linarith
  -- Step 2: lower-bound the midpoint `3 / 5` at `3 / 2` and refute midpoint convexity.
  have hRmid_lb : Real.log (13 / 4) - Real.log 2 + 19 / 200 ≤
      legendreRegReal logThresholdLoss 1 (3 / 5) := by
    have hterm := le_legendreReg logThresholdLoss 1 (3 / 5) (3 / 2)
    rw [← coe_legendreRegReal_eq zero_lt_one (bddAbove_logThresholdLoss (3 / 5)),
      EReal.coe_le_coe_iff,
      logThresholdLoss_of_one_le_abs (by norm_num : (1 : ℝ) ≤ |(3 / 2 : ℝ)|)] at hterm
    have halg : (Real.log (1 + (3 / 2 : ℝ) ^ 2) + 1 / 2 - Real.log 2) / 1 -
        (3 / 2 - 3 / 5) ^ 2 / (2 * 1) =
        Real.log (13 / 4) - Real.log 2 + 19 / 200 := by
      norm_num
      ring
    linarith
  have hmid := hcv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (6 / 5 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid_pt : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (6 / 5 : ℝ) = 3 / 5 := by
    simp only [smul_eq_mul]
    norm_num
  rw [hmid_pt, smul_eq_mul, smul_eq_mul, hR0, hR2] at hmid
  have hlog_cmp : Real.log 5 < 2 * Real.log (13 / 4) - Real.log 2 := by
    have hsq : 2 * Real.log (13 / 4) = Real.log ((13 / 4 : ℝ) ^ 2) := by
      rw [Real.log_pow]
      norm_num
    have hdiv : Real.log ((13 / 4 : ℝ) ^ 2) - Real.log 2 =
        Real.log ((13 / 4 : ℝ) ^ 2 / 2) :=
      (Real.log_div (by norm_num) (by norm_num)).symm
    rw [hsq, hdiv]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  linarith

/-- Global convexity of the Moreau objective
$y \mapsto \frac{1}{2}(x - y)^2 + R_{\varphi_{\mathrm{log}}, 1}^{\mathrm{real}}(y)$
on $\mathbb{R}$ for every $x \in \mathbb{R}$. -/
theorem convexOn_moreauObj_logThresholdLoss (x : ℝ) :
    ConvexOn ℝ Set.univ
      (fun y ↦ (x - y) ^ 2 / 2 + legendreRegReal logThresholdLoss 1 y) := by
  simpa only [one_mul] using
    convexOn_moreau_obj_legendreRegReal zero_lt_one bddAbove_logThresholdLoss x

/-- Strict bias reduction above the unit threshold: for every $x > 1$, the shrinkage residual
$x - g_{\varphi_{\mathrm{log}}}'(x) = \varphi_{\mathrm{log}}'(x)$ is strictly less than $1$. -/
theorem sub_deriv_halfQuadResidual_logThresholdLoss_lt_one {x : ℝ} (hx : 1 < x) :
    x - deriv (halfQuadResidual logThresholdLoss) x = deriv logThresholdLoss x ∧
      deriv logThresholdLoss x < 1 :=
  sub_deriv_halfQuadResidual_lt_of_strictConcaveOn zero_lt_one contDiff_one_logThresholdLoss
    eq_half_sq_logThresholdLoss strictConcaveOn_Ioi_one_logThresholdLoss hx

/-- Joint inhabitation theorem showing that all hypotheses of the duality and threshold bias
theorems hold simultaneously on `logThresholdLoss` at scale `lam = 1`, while
`Optimization.legendreRegReal` is nonconvex, the Moreau objective is convex, and the shrinkage
bias on `(1, ∞)` is strictly `< 1`. -/
theorem exists_nonconvex_legendreReg_logThresholdLoss :
    ∃ (φLoss : ℝ → ℝ) (lam : ℝ),
      0 < lam ∧
      ContDiff ℝ 1 φLoss ∧
      ConvexOn ℝ Set.univ (halfQuadResidual φLoss) ∧
      (∀ x, φLoss (-x) = φLoss x) ∧
      (∀ x, |x| ≤ lam → φLoss x = x ^ 2 / 2) ∧
      StrictConcaveOn ℝ (Set.Ioi lam) φLoss ∧
      (∀ y, BddAbove (Set.range fun x ↦ φLoss x - (x - y) ^ 2 / 2)) ∧
      ¬ ConvexOn ℝ Set.univ (legendreRegReal φLoss lam) ∧
      (∀ x, ConvexOn ℝ Set.univ
        (fun y ↦ (x - y) ^ 2 / 2 + lam * legendreRegReal φLoss lam y)) ∧
      (∀ x, lam < x →
        x - deriv (halfQuadResidual φLoss) x = deriv φLoss x ∧ deriv φLoss x < lam) :=
  ⟨logThresholdLoss, 1, zero_lt_one, contDiff_one_logThresholdLoss,
    convexOn_halfQuadResidual_logThresholdLoss, even_logThresholdLoss,
    eq_half_sq_logThresholdLoss, strictConcaveOn_Ioi_one_logThresholdLoss,
    bddAbove_logThresholdLoss, not_convexOn_legendreRegReal_logThresholdLoss,
    convexOn_moreau_obj_legendreRegReal zero_lt_one bddAbove_logThresholdLoss,
    fun _ hx ↦ sub_deriv_halfQuadResidual_lt_of_strictConcaveOn zero_lt_one
      contDiff_one_logThresholdLoss eq_half_sq_logThresholdLoss
      strictConcaveOn_Ioi_one_logThresholdLoss hx⟩

end LogarithmicLoss

/-! ### Huber loss tail-bias sharpness -/

section HuberSharpness

/-- The unit-threshold Huber loss `VariationalAnalysis.huberLoss 1` is continuously
differentiable on $\mathbb{R}$. -/
theorem contDiff_one_huberLoss : ContDiff ℝ 1 (huberLoss 1) :=
  _root_.VariationalAnalysis.contDiff_one_huberLoss zero_lt_one

/-- The half-quadratic residual of `VariationalAnalysis.huberLoss 1` is globally convex on
$\mathbb{R}$. -/
theorem convexOn_halfQuadResidual_huberLoss :
    ConvexOn ℝ Set.univ (halfQuadResidual (huberLoss 1)) := by
  have hdiff : Differentiable ℝ (huberLoss 1) :=
    contDiff_one_huberLoss.differentiable one_ne_zero
  refine Monotone.convexOn_univ_of_deriv (differentiable_halfQuadResidual hdiff) ?_
  intro x y hxy
  rw [deriv_halfQuadResidual_eq hdiff x, deriv_halfQuadResidual_eq hdiff y,
    deriv_huberLoss zero_lt_one x, deriv_huberLoss zero_lt_one y]
  have hlip := abs_huberDeriv_sub_le zero_lt_one y x
  rw [inv_one, one_mul, abs_of_nonneg (sub_nonneg.2 hxy)] at hlip
  linarith [(abs_le.1 hlip).2]

/-- Quadratic agreement of `VariationalAnalysis.huberLoss 1` on $[-1, 1]$. -/
theorem eq_half_sq_huberLoss : ∀ x : ℝ, |x| ≤ 1 → huberLoss 1 x = x ^ 2 / 2 :=
  fun _ hx ↦ by rw [huberLoss_of_abs_le hx, mul_one]

/-- Failure of strict concavity on $(1, \infty)$: `VariationalAnalysis.huberLoss 1` is affine on
$(1, \infty)$, hence not strictly concave there. -/
theorem not_strictConcaveOn_Ioi_one_huberLoss :
    ¬ StrictConcaveOn ℝ (Set.Ioi 1) (huberLoss 1) := by
  intro hsc
  have h := hsc.2 (by norm_num : (2 : ℝ) ∈ Set.Ioi 1) (by norm_num : (4 : ℝ) ∈ Set.Ioi 1)
    (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • (2 : ℝ) + (1 / 2 : ℝ) • (4 : ℝ) = 3 := by
    simp only [smul_eq_mul]
    norm_num
  rw [hmid, smul_eq_mul, smul_eq_mul,
    huberLoss_of_lt_abs (by norm_num : (1 : ℝ) < |(2 : ℝ)|),
    huberLoss_of_lt_abs (by norm_num : (1 : ℝ) < |(4 : ℝ)|),
    huberLoss_of_lt_abs (by norm_num : (1 : ℝ) < |(3 : ℝ)|)] at h
  norm_num at h

/-- Constant unit shrinkage bias on $(1, \infty)$: for every $x > 1$, the Huber proximity operator
satisfies $x - P(x) = 1$, showing that strict concavity on $(\lambda, \infty)$ in
`Optimization.sub_deriv_halfQuadResidual_lt_of_strictConcaveOn` is sharp. -/
theorem sub_deriv_halfQuadResidual_huberLoss_eq_one {x : ℝ} (hx : 1 < x) :
    x - deriv (halfQuadResidual (huberLoss 1)) x = 1 := by
  have hdiff : Differentiable ℝ (huberLoss 1) :=
    contDiff_one_huberLoss.differentiable one_ne_zero
  rw [deriv_halfQuadResidual_eq hdiff x, deriv_huberLoss zero_lt_one x,
    huberDeriv_of_lt_abs_of_nonneg (hx.trans_le (le_abs_self x)) (by linarith)]
  ring

end HuberSharpness

end PaperLib.Optimization.VariationalAnalysis
