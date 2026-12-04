/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Distribution.OneDimDistribution
public import PaperLib.Probability.JumpDirichletHeatKernel.StablePathProcess
public import PaperLib.Probability.LevyProcess.HuntHypothesis
public import PaperLib.Probability.LevyProcess.TemperedStable
public import TauCeti.Probability.Distributions.Stable.Tails

import TauCeti.Analysis.SpecialFunctions.Gamma.FractionalMoment
import TauCeti.Probability.Distributions.Stable.Asymptotics
import TauCeti.Probability.Distributions.Stable.Moments
import TauCeti.Probability.Distributions.Stable.SecondMoment

/-!
# Symmetric One-Dimensional $\alpha$-Stable Lévy Triplet, Characteristic Exponent, and Tail Moments

Canonical identification between three representations of the symmetric one-dimensional
$\alpha$-stable Lévy process ($0 < \alpha < 2$) with characteristic exponent $|z|^\alpha$,
established under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Applebaum normalization & two-sided Lévy density** (`ProbabilityTheory.applebaumStableConst`):
   proves that the Gamma–ratio constant
   $C_\alpha = \frac{\alpha}{2^{1-\alpha}\sqrt{\pi}}
   \frac{\Gamma((1+\alpha)/2)}{\Gamma(1-\alpha/2)}$
   equals $\Gamma(1 + \alpha)\sin(\pi\alpha / 2) / \pi =
   \alpha\,\mathrm{stableTailConstant}(\alpha)$,
   identifying `twoSidedStableLevyMeasure α (applebaumStableConst α) (applebaumStableConst α)` with
   `TauCeti.Probability.stableLevyMeasure α 0`.
2. **Symmetric 1D triplet & exponents** (`ProbabilityTheory.symmStable1DLevyMeasure`,
   `ProbabilityTheory.symmStable1DTriplet`): embeds the symmetric stable Lévy measure into
   `EuclideanSpace ℝ (Fin 1)` via `EuclideanSpace.finOneEquivReal.symm`, verifies vanishing drift
   and exact `ballLevyExponent 0 0 (symmStable1DLevyMeasure α) z = ‖z‖ ^ α` and
   `levyKhintchineExponent (symmStable1DTriplet α hα0 hα2) z = -(‖z‖ ^ α)`.
3. **Subordinated path-process law, tails, and sharp moments**: identifies the 1D marginal of
   `stablePathMeasure 1 α 0` along `stablePathEval 1 α t` with `stableMeasure α 0 (t ^ α⁻¹) 0`,
   establishes `HasCharExponent (stablePathMeasure 1 α 0) (stablePathEval 1 α) (‖·‖ ^ α)`,
   the two-sided Pareto tail asymptotic $x^\alpha \mathbb{P}(|L_t^\alpha| > x) \to
   2\,\mathrm{stableTailConstant}(\alpha)\,t = (2 C_\alpha / \alpha)\,t$, and the sharp moment
   threshold $\mathbb{E}[|L_t^\alpha|^q] < \infty \iff q < \alpha$ with infinite variance
   (`¬ Integrable (· ^ 2)`).

## Main definitions

- `ProbabilityTheory.applebaumStableConst`: Applebaum's symmetric $\alpha$-stable Lévy density
  normalizing constant.
- `ProbabilityTheory.symmStable1DLevyMeasure`: canonical symmetric $\alpha$-stable Lévy measure on
  `EuclideanSpace ℝ (Fin 1)`.
- `ProbabilityTheory.symmStable1DTriplet`: canonical 1D Lévy triplet for the symmetric
  $\alpha$-stable Lévy process.

## Main results

- `ProbabilityTheory.applebaumStableConst_eq_gamma_sin`,
  `ProbabilityTheory.applebaumStableConst_eq_mul_stableTailConstant`,
  `ProbabilityTheory.twoSidedStableLevyMeasure_applebaum_eq_stableLevyMeasure`: equivalence of
  Applebaum's normalization with the sine–Gamma and TauCeti stable Lévy densities.
- `ProbabilityTheory.isLevyMeasure_symmStable1DLevyMeasure`,
  `ProbabilityTheory.symmStable1DTriplet_drift`,
  `ProbabilityTheory.ballLevyExponent_symmStable1DLevyMeasure`,
  `ProbabilityTheory.levyKhintchineExponent_symmStable1DTriplet`: triplet parameters and exact
  characteristic exponent $\psi(z) = \|z\|^\alpha$.
- `ProbabilityTheory.stablePathMeasure_oneDim_eval_coord_zero`,
  `ProbabilityTheory.hasCharExponent_stablePathEval_oneDim`,
  `ProbabilityTheory.hasCharExponent_stablePathEval_symm1DTriplet`,
  `ProbabilityTheory.tendsto_rpow_mul_measureReal_abs_gt_stablePathEval_oneDim`,
  `ProbabilityTheory.tendsto_rpow_mul_measureReal_abs_gt_stablePathEval_oneDim_applebaum`,
  `ProbabilityTheory.integrable_abs_rpow_stablePathEval_oneDim_iff`,
  `ProbabilityTheory.not_integrable_sq_stablePathEval_oneDim`: marginal law, tail asymptotics, and
  sharp moment threshold for the subordinated Brownian path process.

## References

- D. Applebaum, *Lévy Processes and Stochastic Calculus*, 2nd ed.,
  Cambridge University Press, 2009.
- K.-i. Sato, *Lévy Processes and Infinitely Divisible Distributions*,
  Cambridge Studies in Advanced Mathematics **68**, Cambridge University Press, 1999.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Applebaum normalizing constant and TauCeti Lévy measure equivalence -/

section ApplebaumNormalization

/-- Applebaum's normalizing constant
$C_\alpha = \frac{\alpha}{2^{1-\alpha}\sqrt{\pi}} \frac{\Gamma((1+\alpha)/2)}{\Gamma(1-\alpha/2)}$
for the symmetric $\alpha$-stable Lévy jump density $c_\alpha |y|^{-(1 + \alpha)}$ yielding
characteristic exponent $|z|^\alpha$ for $\alpha \in (0, 2)$. -/
@[expose]
def applebaumStableConst (α : ℝ) : ℝ :=
  α / (2 ^ (1 - α) * √Real.pi) * (Real.Gamma ((1 + α) / 2) / Real.Gamma (1 - α / 2))

/-- Definitional unfolding lemma for `applebaumStableConst`. -/
lemma applebaumStableConst_def (α : ℝ) :
    applebaumStableConst α =
      α / (2 ^ (1 - α) * √Real.pi) * (Real.Gamma ((1 + α) / 2) / Real.Gamma (1 - α / 2)) := rfl

/-- Exact trigonometric identity equating `applebaumStableConst α` to Nolan's / TauCeti's
symmetric stable Lévy density constant $\Gamma(1 + \alpha)\sin(\pi \alpha / 2) / \pi$. -/
theorem applebaumStableConst_eq_gamma_sin {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    applebaumStableConst α = Real.Gamma (1 + α) * Real.sin (Real.pi * α / 2) / Real.pi := by
  have hid := Real.two_mul_Gamma_add_one_mul_sin_pi_div_two_div hα0
  have h2pow : (2 : ℝ) ^ (1 - α) = 2 * (2 ^ α)⁻¹ := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_one, div_eq_mul_inv]
  have hsqrt : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hΓ1 : Real.Gamma (1 - α / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h2a : (2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) α).ne'
  rw [applebaumStableConst_def, h2pow]
  have hrhs : α / (2 * (2 ^ α)⁻¹ * √Real.pi) *
      (Real.Gamma ((1 + α) / 2) / Real.Gamma (1 - α / 2)) =
      (α / 2) * (2 ^ α * Real.Gamma ((α + 1) / 2) / (√Real.pi * Real.Gamma (1 - α / 2))) := by
    rw [add_comm 1 α]
    field_simp [h2a, hsqrt, hΓ1]
  rw [hrhs, ← hid, add_comm α 1]
  field_simp [hα0.ne', Real.pi_ne_zero]

/-- Relation between Applebaum's jump-density constant and TauCeti's Pareto tail constant:
`applebaumStableConst α = α * TauCeti.Probability.stableTailConstant α`. -/
theorem applebaumStableConst_eq_mul_stableTailConstant {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    applebaumStableConst α = α * TauCeti.Probability.stableTailConstant α := by
  rw [applebaumStableConst_eq_gamma_sin hα0 hα2, TauCeti.Probability.stableTailConstant_def,
    add_comm 1 α, Real.Gamma_add_one hα0.ne']
  ring

/-- Positivity of `applebaumStableConst α` throughout `0 < α < 2`. -/
theorem applebaumStableConst_pos {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    0 < applebaumStableConst α := by
  rw [applebaumStableConst_eq_mul_stableTailConstant hα0 hα2]
  exact mul_pos hα0 (TauCeti.Probability.stableTailConstant_pos ⟨hα0, hα2⟩)

/-- Exact Cauchy normalization at `α = 1`: `applebaumStableConst 1 = π⁻¹`. -/
@[simp]
theorem applebaumStableConst_one : applebaumStableConst 1 = Real.pi⁻¹ := by
  rw [applebaumStableConst_eq_gamma_sin zero_lt_one one_lt_two]
  norm_num [Real.Gamma_two]

/-- Off zero, the two-sided stable Lévy density with symmetric Applebaum weights equals
`applebaumStableConst α / |y| ^ (α + 1)`. -/
theorem twoSidedStableLevyDensity_applebaum {α y : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hy : y ≠ 0) :
    twoSidedStableLevyDensity α (applebaumStableConst α) (applebaumStableConst α) y =
      applebaumStableConst α / |y| ^ (α + 1) := by
  have hc : 0 ≤ applebaumStableConst α := (applebaumStableConst_pos hα0 hα2).le
  rcases hy.lt_or_gt with hy_neg | hy_pos
  · rw [twoSidedStableLevyDensity_of_neg hα0 hα2 hc hy_neg]
  · rw [twoSidedStableLevyDensity_of_pos hα0 hα2 hc hy_pos, abs_of_pos hy_pos]

/-- For `0 < α < 2`, `twoSidedStableLevyMeasure α (applebaumStableConst α) (applebaumStableConst α)`
coincides identically with `TauCeti.Probability.stableLevyMeasure α 0`. -/
theorem twoSidedStableLevyMeasure_applebaum_eq_stableLevyMeasure {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) :
    twoSidedStableLevyMeasure α (applebaumStableConst α) (applebaumStableConst α) =
      TauCeti.Probability.stableLevyMeasure α 0 := by
  rw [twoSidedStableLevyMeasure_def, TauCeti.Probability.stableLevyMeasure_def]
  refine withDensity_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  by_cases hy : y = 0
  · subst hy; simp
  · rw [twoSidedStableLevyDensity_applebaum hα0 hα2 hy,
      TauCeti.Probability.stableLevyDensity_of_ne_zero ⟨hα0, hα2⟩ (by simp) hy,
      applebaumStableConst_eq_gamma_sin hα0 hα2]
    have hexp :
        (if 0 < y then (1 : ℝ) + 0 else 1 - 0) = 1 := by split_ifs <;> ring
    rw [hexp, mul_one]
    congr 1
    rw [div_eq_mul_inv, Real.rpow_neg (abs_nonneg y)]

end ApplebaumNormalization

/-! ### Symmetric 1D stable Lévy measure, canonical triplet, and characteristic exponent -/

section TripletAndExponent

/-- Canonical symmetric $\alpha$-stable Lévy measure on `EuclideanSpace ℝ (Fin 1)`, obtained by
pushing forward `TauCeti.Probability.stableLevyMeasure α 0` along
`EuclideanSpace.finOneEquivReal.symm`. -/
@[expose]
def symmStable1DLevyMeasure (α : ℝ) : Measure (EuclideanSpace ℝ (Fin 1)) :=
  (TauCeti.Probability.stableLevyMeasure α 0).map EuclideanSpace.finOneEquivReal.symm

/-- Definitional unfolding of `symmStable1DLevyMeasure`. -/
lemma symmStable1DLevyMeasure_def (α : ℝ) :
    symmStable1DLevyMeasure α =
      (TauCeti.Probability.stableLevyMeasure α 0).map EuclideanSpace.finOneEquivReal.symm := rfl

/-- Identification of `symmStable1DLevyMeasure α` with the embedded Applebaum two-sided stable
Lévy measure for `0 < α < 2`. -/
theorem symmStable1DLevyMeasure_eq_map_twoSided {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    symmStable1DLevyMeasure α =
      (twoSidedStableLevyMeasure α (applebaumStableConst α) (applebaumStableConst α)).map
        EuclideanSpace.finOneEquivReal.symm := by
  rw [symmStable1DLevyMeasure_def, twoSidedStableLevyMeasure_applebaum_eq_stableLevyMeasure hα0 hα2]

/-- Reflection invariance of `symmStable1DLevyMeasure α` under `x ↦ -x`. -/
@[simp]
theorem symmStable1DLevyMeasure_map_neg (α : ℝ) :
    (symmStable1DLevyMeasure α).map Neg.neg = symmStable1DLevyMeasure α := by
  rw [symmStable1DLevyMeasure_def,
    Measure.map_map measurable_neg EuclideanSpace.finOneEquivReal.symm.continuous.measurable]
  have hcomp : Neg.neg ∘ EuclideanSpace.finOneEquivReal.symm =
      EuclideanSpace.finOneEquivReal.symm ∘ (Neg.neg : ℝ → ℝ) := by
    ext y i
    fin_cases i
    simp
  rw [hcomp,
    ← Measure.map_map EuclideanSpace.finOneEquivReal.symm.continuous.measurable measurable_neg]
  simpa using congrArg (Measure.map EuclideanSpace.finOneEquivReal.symm)
    (TauCeti.Probability.map_neg_stableLevyMeasure α 0)

/-- For `0 < α < 2`, `symmStable1DLevyMeasure α` is a Lévy measure on
`EuclideanSpace ℝ (Fin 1)`. -/
theorem isLevyMeasure_symmStable1DLevyMeasure {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    IsLevyMeasure (symmStable1DLevyMeasure α) := by
  have htwo := isLevyMeasure_twoSidedStableLevyMeasure hα0 hα2
    (applebaumStableConst_pos hα0 hα2).le (applebaumStableConst_pos hα0 hα2).le
  rw [twoSidedStableLevyMeasure_applebaum_eq_stableLevyMeasure hα0 hα2, isLevyMeasure_iff] at htwo
  rw [isLevyMeasure_iff, symmStable1DLevyMeasure_def]
  have hsing :
      ((TauCeti.Probability.stableLevyMeasure α 0).map EuclideanSpace.finOneEquivReal.symm)
          {0} = 0 := by
    rw [Measure.map_apply EuclideanSpace.finOneEquivReal.symm.continuous.measurable
      (measurableSet_singleton 0)]
    have hpre : EuclideanSpace.finOneEquivReal.symm ⁻¹' ({0} : Set (EuclideanSpace ℝ (Fin 1))) =
        {0} := by
      ext y; simp
    rw [hpre]
    exact htwo.1
  have hint :
      ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂((TauCeti.Probability.stableLevyMeasure α 0).map
          EuclideanSpace.finOneEquivReal.symm) < ⊤ := by
    rw [lintegral_map (by fun_prop) EuclideanSpace.finOneEquivReal.symm.continuous.measurable]
    simpa only [EuclideanSpace.finOneEquivReal.symm.norm_map, Real.norm_eq_abs, sq_abs] using htwo.2
  exact ⟨hsing, hint⟩

/-- Canonical 1D Lévy triplet for the symmetric $\alpha$-stable Lévy process with jump measure
`symmStable1DLevyMeasure α` and zero Gaussian covariance and drift. -/
@[expose]
def symmStable1DTriplet (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2) : LevyTriplet 1 :=
  LevyTriplet.ofBallTriplet 0 0 Matrix.PosSemidef.zero (symmStable1DLevyMeasure α)
    (isLevyMeasure_symmStable1DLevyMeasure hα0 hα2)

/-- The Gaussian covariance of `symmStable1DTriplet α hα0 hα2` vanishes identically. -/
@[simp]
theorem symmStable1DTriplet_cov {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    (symmStable1DTriplet α hα0 hα2).cov = 0 := rfl

/-- The Lévy measure of `symmStable1DTriplet α hα0 hα2` is `symmStable1DLevyMeasure α`. -/
@[simp]
theorem symmStable1DTriplet_levyMeasure {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    (symmStable1DTriplet α hα0 hα2).levyMeasure = symmStable1DLevyMeasure α := rfl

private lemma indicator_unitBall_neg (x : EuclideanSpace ℝ (Fin 1)) :
    (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1).indicator (fun _ ↦ (1 : ℝ)) (-x) =
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1).indicator (fun _ ↦ (1 : ℝ)) x := by
  have hmem : -x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ↔
      x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    simp only [Metric.mem_ball, dist_zero_right, norm_neg]
  by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1
  · rw [Set.indicator_of_mem (hmem.mpr hx), Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem (mt hmem.mp hx), Set.indicator_of_notMem hx]

/-- By symmetry of `symmStable1DLevyMeasure α`, the smooth-truncation drift of
`symmStable1DTriplet α hα0 hα2` also vanishes identically. -/
@[simp]
theorem symmStable1DTriplet_drift {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    (symmStable1DTriplet α hα0 hα2).drift = 0 := by
  have hμ := isLevyMeasure_symmStable1DLevyMeasure hα0 hα2
  let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦
    (1 / (1 + ‖x‖ ^ 2) - (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1).indicator
      (fun _ ↦ (1 : ℝ)) x) • x
  have hint : Integrable g (symmStable1DLevyMeasure α) := hμ.integrable_smooth_sub_ball_trunc
  have hint_neg : Integrable g ((symmStable1DLevyMeasure α).map Neg.neg) := by
    rw [symmStable1DLevyMeasure_map_neg]
    exact hint
  have hmap :
      ∫ x, g x ∂((symmStable1DLevyMeasure α).map Neg.neg) =
        -∫ x, g x ∂(symmStable1DLevyMeasure α) := by
    rw [integral_map measurable_neg.aemeasurable hint_neg.1]
    have hodd : ∀ x, g (-x) = -g x := fun x ↦ by
      simp only [g, norm_neg, indicator_unitBall_neg, smul_neg]
    simp_rw [hodd, integral_neg]
  rw [symmStable1DLevyMeasure_map_neg] at hmap
  have hzero : ∫ x, g x ∂(symmStable1DLevyMeasure α) = 0 := by
    have h2 : (2 : ℝ) • ∫ x, g x ∂(symmStable1DLevyMeasure α) = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp hmap
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  change -(0 : EuclideanSpace ℝ (Fin 1)) + ∫ x, g x ∂(symmStable1DLevyMeasure α) = 0
  rw [hzero, neg_zero, zero_add]

/-- Exact unit-ball Lévy exponent of `symmStable1DLevyMeasure α` for `0 < α < 2`:
`ballLevyExponent 0 0 (symmStable1DLevyMeasure α) z = ‖z‖ ^ α`. -/
theorem ballLevyExponent_symmStable1DLevyMeasure {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (z : EuclideanSpace ℝ (Fin 1)) :
    ballLevyExponent 0 0 (symmStable1DLevyMeasure α) z = ((‖z‖ ^ α : ℝ) : ℂ) := by
  have hμ := isLevyMeasure_symmStable1DLevyMeasure hα0 hα2
  have hnorm_z : ‖z‖ = |z 0| := (EuclideanSpace.finOneEquivReal.norm_map z).symm
  have hinner : ∀ y : ℝ, ⟪z, EuclideanSpace.finOneEquivReal.symm y⟫ = z 0 * y := fun y ↦ by
    rw [EuclideanSpace.finOneEquivReal_symm_apply, EuclideanSpace.inner_single_right]
    simp [mul_comm]
  have hre : (ballLevyExponent 0 0 (symmStable1DLevyMeasure α) z).re = ‖z‖ ^ α := by
    rw [re_ballLevyExponent 0 0 hμ z]
    simp only [Matrix.zero_mulVec, dotProduct_zero, mul_zero, zero_add]
    rw [symmStable1DLevyMeasure_def,
      integral_map EuclideanSpace.finOneEquivReal.symm.continuous.measurable.aemeasurable
        (by fun_prop)]
    simp_rw [hinner]
    have htau := TauCeti.Probability.integral_exp_sub_one_sub_sin_stableLevyMeasure
      ⟨hα0, hα2⟩ (by simp : |(0 : ℝ)| ≤ 1) (z 0)
    have htau_int := TauCeti.Probability.integrable_exp_sub_one_sub_sin_stableLevyMeasure α 0 (z 0)
    have htau_re := congrArg Complex.re htau
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm htau_int] at htau_re
    have hre_pt : ∀ y : ℝ, (Complex.reCLM
        (Complex.exp ((z 0 * y : ℝ) * Complex.I) - 1 - (z 0 * Real.sin y : ℝ) * Complex.I)) =
        -(1 - Real.cos (z 0 * y)) := fun y ↦ by
      rw [Complex.reCLM_apply, Complex.sub_re, Complex.sub_re, Complex.exp_ofReal_mul_I_re,
        Complex.one_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, sub_zero]
      ring
    simp_rw [hre_pt, integral_neg] at htau_re
    rw [TauCeti.Probability.stableCharacteristicExponent_re hα0.ne'] at htau_re
    rw [hnorm_z]
    linarith
  have him : (ballLevyExponent 0 0 (symmStable1DLevyMeasure α) z).im = 0 := by
    rw [im_ballLevyExponent 0 0 hμ z]
    simp only [inner_zero_left, zero_add]
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦
      -Real.sin ⟪z, x⟫ + (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1).indicator (fun y ↦ ⟪z, y⟫) x
    have hf_int : Integrable f (symmStable1DLevyMeasure α) := by
      simpa only [f, im_ballLevyIntegrand] using hμ.integrable_im_ballLevyIntegrand z
    have hf_int_neg : Integrable f ((symmStable1DLevyMeasure α).map Neg.neg) := by
      rw [symmStable1DLevyMeasure_map_neg]
      exact hf_int
    have hmap : ∫ x, f x ∂((symmStable1DLevyMeasure α).map Neg.neg) =
        -∫ x, f x ∂(symmStable1DLevyMeasure α) := by
      rw [integral_map measurable_neg.aemeasurable hf_int_neg.1]
      have hodd : ∀ x, f (-x) = -f x := fun x ↦ by
        dsimp only [f]
        by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1
        · have hnx : -x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
            simpa only [Metric.mem_ball, dist_zero_right, norm_neg] using hx
          rw [inner_neg_right, Real.sin_neg, Set.indicator_of_mem hnx,
            Set.indicator_of_mem hx, inner_neg_right]
          ring
        · have hnx : -x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
            simpa only [Metric.mem_ball, dist_zero_right, norm_neg] using hx
          rw [inner_neg_right, Real.sin_neg, Set.indicator_of_notMem hnx,
            Set.indicator_of_notMem hx]
          ring
      simp_rw [hodd, integral_neg]
    rw [symmStable1DLevyMeasure_map_neg] at hmap
    linarith
  exact Complex.ext (by simpa using hre) (by simpa using him)

/-- Exact Lévy–Khintchine exponent of `symmStable1DTriplet α hα0 hα2`:
`levyKhintchineExponent (symmStable1DTriplet α hα0 hα2) z = -(‖z‖ ^ α)`. -/
theorem levyKhintchineExponent_symmStable1DTriplet {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (z : EuclideanSpace ℝ (Fin 1)) :
    levyKhintchineExponent (symmStable1DTriplet α hα0 hα2) z = -((‖z‖ ^ α : ℝ) : ℂ) := by
  rw [symmStable1DTriplet, levyKhintchineExponent_ofBallTriplet,
    ballLevyExponent_symmStable1DLevyMeasure hα0 hα2]

end TripletAndExponent

/-! ### Canonical subordinated path-process bridge, Pareto tails, and sharp moments -/

section SubordinatedPathBridge

private lemma measurable_stablePathEval_coord_zero (α t : ℝ) :
    Measurable fun ω ↦ (stablePathEval 1 α t ω) 0 :=
  (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.comp (measurable_stablePathEval 1 α t)

private lemma gaussianWholeSpaceKernel_finOne_eq_gaussianPDFReal {s : ℝ} (hs : 0 < s) (u : ℝ) :
    gaussianWholeSpaceKernel (2 * s) 0 (EuclideanSpace.finOneEquivReal.symm u) =
      gaussianPDFReal 0 (Real.toNNReal (2 * s)) u := by
  have h2s : 0 < 2 * s := by positivity
  have hv : (Real.toNNReal (2 * s) : ℝ) = 2 * s := Real.coe_toNNReal _ h2s.le
  rw [gaussianWholeSpaceKernel_of_pos h2s, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin,
    gaussianPDFReal_def]
  dsimp only
  simp only [Nat.cast_one]
  have hnorm : ‖(0 : EuclideanSpace ℝ (Fin 1)) - EuclideanSpace.finOneEquivReal.symm u‖ = |u| := by
    rw [zero_sub, norm_neg]
    exact (EuclideanSpace.finOneEquivReal.symm.norm_map u).trans rfl
  have hpref : (4 * Real.pi * (2 * s / 2)) ^ (-(1 : ℝ) / 2) =
      (√(2 * Real.pi * (Real.toNNReal (2 * s) : ℝ)))⁻¹ := by
    rw [hv, Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
    congr 1 <;> ring
  have hexp : -‖(0 : EuclideanSpace ℝ (Fin 1)) - EuclideanSpace.finOneEquivReal.symm u‖ ^ 2 /
      (4 * (2 * s / 2)) =
      -(u - 0) ^ 2 / (2 * (Real.toNNReal (2 * s) : ℝ)) := by
    rw [hv, hnorm, sq_abs, sub_zero]
    ring
  rw [hpref, hexp]

private lemma map_stablePathEval_coord_zero_eq_withDensity {α t : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ht : 0 < t) :
    (stablePathMeasure 1 α 0).map (fun ω ↦ (stablePathEval 1 α t ω) 0) =
      volume.withDensity fun u : ℝ ↦
        ENNReal.ofReal (isotropicStableKernel 1 α t 0 (EuclideanSpace.finOneEquivReal.symm u)) := by
  have hmeas_eval := measurable_stablePathEval_coord_zero α t
  have hd_nn : ∀ u, 0 ≤ isotropicStableKernel 1 α t 0 (EuclideanSpace.finOneEquivReal.symm u) :=
    fun u ↦ isotropicStableKernel_nonneg α t 0 _
  have hd_int : Integrable (fun u : ℝ ↦
      isotropicStableKernel 1 α t 0 (EuclideanSpace.finOneEquivReal.symm u)) volume := by
    have hk := integrable_isotropicStableKernel hα0 hα2.le ht (0 : EuclideanSpace ℝ (Fin 1))
    exact (EuclideanSpace.finOneEquivReal.symm.measurePreserving.integrable_comp_emb
      EuclideanSpace.finOneEquivReal.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mpr
        hk
  ext A hA
  change ((stablePathMeasure 1 α 0).map (fun ω ↦ (stablePathEval 1 α t ω) 0)) A =
    (volume.withDensity fun u : ℝ ↦
      ENNReal.ofReal (isotropicStableKernel 1 α t 0 (EuclideanSpace.finOneEquivReal.symm u))) A
  have hmreal :
      (((stablePathMeasure 1 α 0).map (fun ω ↦ (stablePathEval 1 α t ω) 0)).real A) =
        ∫ u in A, isotropicStableKernel 1 α t 0 (EuclideanSpace.finOneEquivReal.symm u) := by
    rw [map_measureReal_apply hmeas_eval hA]
    have hpre_eq : (fun ω ↦ (stablePathEval 1 α t ω) 0) ⁻¹' A =
        {ω | stablePathEval 1 α t ω ∈ (EuclideanSpace.finOneEquivReal ⁻¹' A)} := rfl
    rw [hpre_eq, stablePathMeasure_eval_law hα0 hα2.le ht
      (EuclideanSpace.finOneEquivReal.continuous.measurable hA) 0]
    have hsymm := EuclideanSpace.finOneEquivReal.symm.measurePreserving
    have hpre_img : EuclideanSpace.finOneEquivReal.symm ⁻¹' (EuclideanSpace.finOneEquivReal ⁻¹' A) =
        A := by
      ext u; simp
    have hint_eq := hsymm.setIntegral_preimage_emb
      EuclideanSpace.finOneEquivReal.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (isotropicStableKernel 1 α t 0) (EuclideanSpace.finOneEquivReal ⁻¹' A)
    rw [hpre_img] at hint_eq
    exact hint_eq.symm
  have hm_ne_top :
      ((stablePathMeasure 1 α 0).map (fun ω ↦ (stablePathEval 1 α t ω) 0)) A ≠ ⊤ :=
    measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hm_ne_top, ← measureReal_def, hmreal,
    withDensity_apply _ hA, ofReal_integral_eq_lintegral_ofReal hd_int.restrict (ae_of_all _ hd_nn)]

private lemma charFun_symmStableMeasure_scale {α t : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ht : 0 ≤ t) (u : ℝ) :
    charFun (TauCeti.Probability.stableMeasure α 0 (Real.toNNReal (t ^ α⁻¹)) 0) u =
      Complex.exp ((-t * |u| ^ α : ℝ) : ℂ) := by
  rw [TauCeti.Probability.charFun_stableMeasure ⟨hα0, hα2.le⟩ (by simp)]
  have hre' := TauCeti.Probability.stableCharacteristicExponent_re hα0.ne' 0
    (((Real.toNNReal (t ^ α⁻¹) : ℝ≥0) : ℝ) * u)
  have him' : (TauCeti.Probability.stableCharacteristicExponent α 0
      (((Real.toNNReal (t ^ α⁻¹) : ℝ≥0) : ℝ) * u)).im = 0 := by
    rw [TauCeti.Probability.stableCharacteristicExponent_im_eq_mul]
    simp
  have hzero_im :
      TauCeti.Probability.stableCharacteristicExponent α 0
          (((Real.toNNReal (t ^ α⁻¹) : ℝ≥0) : ℝ) * u) =
        ((- |((Real.toNNReal (t ^ α⁻¹) : ℝ≥0) : ℝ) * u| ^ α : ℝ) : ℂ) :=
    Complex.ext hre' him'
  rw [hzero_im]
  simp only [zero_mul, Complex.ofReal_zero, zero_add]
  have hscale : |((Real.toNNReal (t ^ α⁻¹) : ℝ≥0) : ℝ) * u| ^ α = t * |u| ^ α := by
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg ht _), abs_mul,
      abs_of_nonneg (Real.rpow_nonneg ht _), Real.mul_rpow (Real.rpow_nonneg ht _)
        (abs_nonneg u), ← Real.rpow_mul ht, inv_mul_cancel₀ hα0.ne', Real.rpow_one]
  rw [hscale]
  congr 2
  ring

private lemma charFun_stablePathEval_coord_zero {α t : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ht_pos : 0 < t) (z : ℝ) :
    charFun ((stablePathMeasure 1 α 0).map (fun ω ↦ (stablePathEval 1 α t ω) 0)) z =
      Complex.exp ((-t * |z| ^ α : ℝ) : ℂ) := by
  rw [map_stablePathEval_coord_zero_eq_withDensity hα0 hα2 ht_pos, charFun_apply_real]
  have hd_meas : Measurable fun u : ℝ ↦
      isotropicStableKernel 1 α t 0 (EuclideanSpace.finOneEquivReal.symm u) :=
    (measurable_isotropicStableKernel hα0 hα2.le).comp
      (measurable_const.prodMk (measurable_const.prodMk
        EuclideanSpace.finOneEquivReal.symm.continuous.measurable))
  rw [integral_withDensity_eq_integral_toReal_smul hd_meas.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hsimp : (fun u : ℝ ↦
      (ENNReal.ofReal
        (isotropicStableKernel 1 α t 0 (EuclideanSpace.finOneEquivReal.symm u))).toReal •
        Complex.exp ((z : ℂ) * (u : ℂ) * Complex.I)) =
      fun u : ℝ ↦ ∫ s in Ioi (0 : ℝ),
        ((gaussianWholeSpaceKernel (2 * s) 0 (EuclideanSpace.finOneEquivReal.symm u) *
          stableSubDensity α t s : ℝ) : ℂ) * Complex.exp ((z : ℂ) * (u : ℂ) * Complex.I) := by
    ext u
    rw [ENNReal.toReal_ofReal (isotropicStableKernel_nonneg α t 0 _),
      isotropicStableKernel_of_lt_two hα2 ht_pos, Complex.real_smul, ← integral_complex_ofReal,
      ← integral_mul_const]
  rw [hsimp]
  let F : ℝ → ℝ → ℂ := fun u s ↦
    ((gaussianWholeSpaceKernel (2 * s) 0 (EuclideanSpace.finOneEquivReal.symm u) *
      stableSubDensity α t s : ℝ) : ℂ) * Complex.exp ((z : ℂ) * (u : ℂ) * Complex.I)
  have hF_meas : Measurable (Function.uncurry F) := by
    have hk : Measurable fun p : ℝ × ℝ ↦
        gaussianWholeSpaceKernel (2 * p.2) 0 (EuclideanSpace.finOneEquivReal.symm p.1) := by
      have h1 := (measurable_isotropicStableKernel (d := 1) (α := 2) zero_lt_two le_rfl).comp
        ((measurable_snd.const_mul (2 : ℝ)).prodMk
          ((measurable_const (a := (0 : EuclideanSpace ℝ (Fin 1)))).prodMk
            (EuclideanSpace.finOneEquivReal.symm.continuous.measurable.comp measurable_fst)))
      simpa only [isotropicStableKernel_two, Function.comp_def] using h1
    exact (Complex.continuous_ofReal.measurable.comp
      (hk.mul ((measurable_stableSubDensity α t).comp measurable_snd))).mul
      (Complex.continuous_exp.measurable.comp
        (((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul
          continuous_const).measurable))
  have hF_int :
      Integrable (Function.uncurry F) (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    refine (integrable_prod_iff' hF_meas.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      have hpdf := (integrable_gaussianPDFReal 0 (Real.toNNReal (2 * s))).const_mul
        (stableSubDensity α t s)
      refine (hpdf.mono'
        ((hF_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
        (ae_of_all _ fun u ↦ ?_))
      dsimp only [F, Function.uncurry_apply_pair]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (gaussianWholeSpaceKernel_nonneg _ _ _)
          (stableSubDensity_nonneg α t s)),
        show (z : ℂ) * (u : ℂ) * Complex.I = ((z * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one,
        gaussianWholeSpaceKernel_finOne_eq_gaussianPDFReal hs u, mul_comm]
    · refine (integrableOn_stableSubDensity α t).mono' ?_ ?_
      · exact (Measurable.stronglyMeasurable (f := Function.uncurry fun u s ↦ ‖F u s‖)
          hF_meas.norm).integral_prod_left.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
        have hv : (Real.toNNReal (2 * s) : ℝ) = 2 * s := Real.coe_toNNReal _ (by positivity)
        have hv_ne : Real.toNNReal (2 * s) ≠ 0 := by
          rw [← NNReal.coe_ne_zero, hv]
          positivity
        have hnorm_int : ∫ u, ‖F u s‖ = stableSubDensity α t s := by
          have hpt : ∀ u, ‖F u s‖ =
              gaussianPDFReal 0 (Real.toNNReal (2 * s)) u *
                stableSubDensity α t s := fun u ↦ by
            dsimp only [F]
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg (gaussianWholeSpaceKernel_nonneg _ _ _)
                (stableSubDensity_nonneg α t s)),
              show (z : ℂ) * (u : ℂ) * Complex.I = ((z * u : ℝ) : ℂ) * Complex.I by
                push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one,
              gaussianWholeSpaceKernel_finOne_eq_gaussianPDFReal hs u]
          simp_rw [hpt, integral_mul_const, integral_gaussianPDFReal_eq_one 0 hv_ne, one_mul]
        change ‖∫ x, ‖F x s‖‖ ≤ stableSubDensity α t s
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hnorm_int]
  rw [show (∫ u, ∫ s in Ioi (0 : ℝ), F u s) =
      ∫ s in Ioi (0 : ℝ), ∫ u, F u s from integral_integral_swap hF_int]
  have hinner :
      ∀ s ∈ Ioi (0 : ℝ), ∫ u, F u s =
        ((Real.exp (-(z ^ 2 * s)) * stableSubDensity α t s : ℝ) : ℂ) := by
    intro s (hs : 0 < s)
    have hv : (Real.toNNReal (2 * s) : ℝ) = 2 * s := Real.coe_toNNReal _ (by positivity)
    have hv_ne : Real.toNNReal (2 * s) ≠ 0 := by
      rw [← NNReal.coe_ne_zero, hv]
      positivity
    have hpt : (fun u ↦ F u s) = fun u ↦
        (stableSubDensity α t s : ℂ) *
          ((gaussianPDFReal 0 (Real.toNNReal (2 * s)) u : ℝ) •
            Complex.exp ((z : ℂ) * (u : ℂ) * Complex.I)) := by
      ext u
      dsimp only [F]
      rw [gaussianWholeSpaceKernel_finOne_eq_gaussianPDFReal hs u, Complex.real_smul]
      push_cast; ring
    rw [hpt, integral_const_mul]
    have hcf :
        ∫ u, (gaussianPDFReal 0 (Real.toNNReal (2 * s)) u : ℝ) •
            Complex.exp ((z : ℂ) * (u : ℂ) * Complex.I) =
          charFun (gaussianReal 0 (Real.toNNReal (2 * s))) z := by
      rw [charFun_apply_real, integral_gaussianReal_eq_integral_smul hv_ne]
    rw [hcf, charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, hv]
    rw [show -(((2 * s : ℝ) : ℂ) * (z : ℂ) ^ 2 / 2) = ((-(z ^ 2 * s) : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_exp]
    push_cast; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_complex_ofReal,
    laplace_stableSubDensity hα0 hα2 ht_pos (sq_nonneg z)]
  have hexp_pow : (z ^ 2) ^ (α / 2) = |z| ^ α := by
    rw [← sq_abs z, ← Real.rpow_natCast |z| 2, ← Real.rpow_mul (abs_nonneg z)]
    congr 1; ring
  rw [hexp_pow, Complex.ofReal_exp]
  congr 2; ring

/-- Exact 1D marginal identification between the canonical subordinated path process
`stablePathMeasure 1 α 0` along `stablePathEval 1 α t` and TauCeti's symmetric stable probability
measure `stableMeasure α 0 (Real.toNNReal (t ^ α⁻¹)) 0` for all `0 < α < 2` and `t ≥ 0`. -/
theorem stablePathMeasure_oneDim_eval_coord_zero {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {t : ℝ} (ht : 0 ≤ t) :
    (stablePathMeasure 1 α 0).map (fun ω ↦ (stablePathEval 1 α t ω) 0) =
      TauCeti.Probability.stableMeasure α 0 (Real.toNNReal (t ^ α⁻¹)) 0 := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · have hae :
        (fun ω ↦ (stablePathEval 1 α 0 ω) 0) =ᵐ[stablePathMeasure 1 α 0] fun _ ↦ (0 : ℝ) := by
      filter_upwards [stablePathEval_zero_ae hα0 hα2.le 0] with ω hω
      simp [hω]
    rw [Measure.map_congr hae, Measure.map_const, measure_univ, one_smul,
      Real.zero_rpow (inv_ne_zero hα0.ne'), Real.toNNReal_zero,
      TauCeti.Probability.stableMeasure_zero_scale ⟨hα0, hα2.le⟩ (by simp)]
  · have : IsProbabilityMeasure
        (TauCeti.Probability.stableMeasure α 0 (Real.toNNReal (t ^ α⁻¹)) 0) :=
      TauCeti.Probability.isProbabilityMeasure_stableMeasure ⟨hα0, hα2.le⟩ (by simp) _ _
    refine Measure.ext_of_charFun (funext fun z ↦ ?_)
    exact (charFun_stablePathEval_coord_zero hα0 hα2 ht_pos z).trans
      (charFun_symmStableMeasure_scale hα0 hα2 ht_pos.le z).symm

/-- `stablePathMeasure 1 α 0` and `stablePathEval 1 α` realize characteristic exponent
`z ↦ ‖z‖ ^ α` on `EuclideanSpace ℝ (Fin 1)` for every `0 < α < 2`. -/
theorem hasCharExponent_stablePathEval_oneDim {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    HasCharExponent (stablePathMeasure 1 α 0) (stablePathEval 1 α)
      (fun z ↦ ((‖z‖ ^ α : ℝ) : ℂ)) := by
  rw [hasCharExponent_iff]
  refine ⟨inferInstance, fun t ht z ↦ ?_⟩
  have hmeas_eval := measurable_stablePathEval_coord_zero α t
  have hinner : ∀ ω, ⟪z, stablePathEval 1 α t ω⟫ = z 0 * (stablePathEval 1 α t ω) 0 := fun ω ↦ by
    have h1 := EuclideanSpace.single_zero_apply (stablePathEval 1 α t ω)
    conv_lhs => rw [← h1]
    rw [EuclideanSpace.inner_single_right]
    simp [mul_comm]
  have hchar :
      ∫ ω, Complex.exp (Complex.I * (⟪z, stablePathEval 1 α t ω⟫ : ℂ)) ∂(stablePathMeasure 1 α 0) =
        charFun ((stablePathMeasure 1 α 0).map fun ω ↦ (stablePathEval 1 α t ω) 0) (z 0) := by
    rw [charFun_apply_real, integral_map hmeas_eval.aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [hinner ω]
    congr 1
    push_cast
    ring
  have hnorm_z : |z 0| = ‖z‖ := EuclideanSpace.finOneEquivReal.norm_map z
  rw [hchar, stablePathMeasure_oneDim_eval_coord_zero hα0 hα2 ht,
    charFun_symmStableMeasure_scale hα0 hα2 ht (z 0), hnorm_z]
  congr 1
  push_cast
  ring

/-- Characteristic exponent agreement between the subordinated canonical process
`stablePathMeasure 1 α 0` and the canonical Lévy triplet `symmStable1DTriplet α hα0 hα2`. -/
theorem hasCharExponent_stablePathEval_symm1DTriplet {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    HasCharExponent (stablePathMeasure 1 α 0) (stablePathEval 1 α)
      (fun z ↦ -levyKhintchineExponent (symmStable1DTriplet α hα0 hα2) z) := by
  simpa only [levyKhintchineExponent_symmStable1DTriplet hα0 hα2, neg_neg] using
    hasCharExponent_stablePathEval_oneDim hα0 hα2

/-- Exact two-sided power-law tail asymptotic of the canonical symmetric $\alpha$-stable Lévy
process `stablePathEval 1 α t`: $\lim_{x \to \infty} x^\alpha \mathbb{P}(|(L_t^\alpha)_0| > x) =
2\,\mathrm{stableTailConstant}(\alpha)\,t$. -/
theorem tendsto_rpow_mul_measureReal_abs_gt_stablePathEval_oneDim {α t : ℝ} (hα0 : 0 < α)
    (hα2 : α < 2) (ht : 0 ≤ t) :
    Tendsto
      (fun x : ℝ ↦ x ^ α * (stablePathMeasure 1 α 0).real {ω | x < |(stablePathEval 1 α t ω) 0|})
      atTop (𝓝 (2 * TauCeti.Probability.stableTailConstant α * t)) := by
  have hmeas_eval := measurable_stablePathEval_coord_zero α t
  have hlaw : HasLaw (fun ω ↦ (stablePathEval 1 α t ω) 0)
      (TauCeti.Probability.stableMeasure α 0 (Real.toNNReal (t ^ α⁻¹)) 0)
      (stablePathMeasure 1 α 0) :=
    ⟨hmeas_eval.aemeasurable, stablePathMeasure_oneDim_eval_coord_zero hα0 hα2 ht⟩
  have hright := hlaw.tendsto_rpow_mul_measureReal_gt_stableMeasure ⟨hα0, hα2⟩ (by simp)
  have hleft := hlaw.tendsto_rpow_mul_measureReal_lt_neg_stableMeasure ⟨hα0, hα2⟩ (by simp)
  have hscale : ((Real.toNNReal (t ^ α⁻¹) : ℝ≥0) : ℝ) ^ α = t := by
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg ht _), ← Real.rpow_mul ht,
      inv_mul_cancel₀ hα0.ne', Real.rpow_one]
  rw [hscale, add_zero, mul_one] at hright
  rw [hscale, sub_zero, mul_one] at hleft
  have hsum := hright.add hleft
  rw [show TauCeti.Probability.stableTailConstant α * t +
      TauCeti.Probability.stableTailConstant α * t =
      2 * TauCeti.Probability.stableTailConstant α * t by ring] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x (hx : 0 < x)
  have hsplit : {ω | x < |(stablePathEval 1 α t ω) 0|} =
      {ω | x < (stablePathEval 1 α t ω) 0} ∪ {ω | (stablePathEval 1 α t ω) 0 < -x} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, lt_abs, lt_neg]
  have hdisj : Disjoint {ω | x < (stablePathEval 1 α t ω) 0}
      {ω | (stablePathEval 1 α t ω) 0 < -x} :=
    Set.disjoint_left.mpr fun ω h1 h2 ↦ by
      simp only [Set.mem_ofPred_eq] at h1 h2
      linarith
  have hm2 : MeasurableSet {ω | (stablePathEval 1 α t ω) 0 < -x} :=
    measurableSet_lt hmeas_eval measurable_const
  rw [hsplit, measureReal_union hdisj hm2, mul_add]

/-- Applebaum-constant form of the two-sided power-law tail asymptotic:
$\lim_{x \to \infty} x^\alpha \mathbb{P}(|(L_t^\alpha)_0| > x) = (2 C_\alpha / \alpha)\,t$. -/
theorem tendsto_rpow_mul_measureReal_abs_gt_stablePathEval_oneDim_applebaum {α t : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (ht : 0 ≤ t) :
    Tendsto
      (fun x : ℝ ↦ x ^ α * (stablePathMeasure 1 α 0).real {ω | x < |(stablePathEval 1 α t ω) 0|})
      atTop (𝓝 ((2 * applebaumStableConst α / α) * t)) := by
  have hconst : 2 * applebaumStableConst α / α * t =
      2 * TauCeti.Probability.stableTailConstant α * t := by
    rw [applebaumStableConst_eq_mul_stableTailConstant hα0 hα2]
    field_simp [hα0.ne']
  rw [hconst]
  exact tendsto_rpow_mul_measureReal_abs_gt_stablePathEval_oneDim hα0 hα2 ht

/-- Sharp positive-order absolute moment threshold for `stablePathEval 1 α t`:
for `0 < α < 2`, `0 < t`, and `0 < q`, $\mathbb{E}[|(L_t^\alpha)_0|^q] < \infty \iff q < \alpha$. -/
theorem integrable_abs_rpow_stablePathEval_oneDim_iff {α t q : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ht : 0 < t) (hq : 0 < q) :
    Integrable (fun ω ↦ |(stablePathEval 1 α t ω) 0| ^ q) (stablePathMeasure 1 α 0) ↔ q < α := by
  have hmeas_eval := measurable_stablePathEval_coord_zero α t
  have hmap := stablePathMeasure_oneDim_eval_coord_zero hα0 hα2 ht.le
  have hint_map :
      Integrable (fun ω ↦ |(stablePathEval 1 α t ω) 0| ^ q) (stablePathMeasure 1 α 0) ↔
        Integrable (fun x : ℝ ↦ |x| ^ q)
          (TauCeti.Probability.stableMeasure α 0 (Real.toNNReal (t ^ α⁻¹)) 0) := by
    rw [← hmap, integrable_map_measure (by fun_prop) hmeas_eval.aemeasurable]
    rfl
  have hs_ne : Real.toNNReal (t ^ α⁻¹) ≠ 0 := by
    rw [← NNReal.coe_ne_zero, Real.coe_toNNReal _ (Real.rpow_nonneg ht.le _)]
    exact (Real.rpow_pos_of_pos ht _).ne'
  rw [hint_map,
    TauCeti.Probability.integrable_abs_rpow_stableMeasure_iff ⟨hα0, hα2.le⟩ (by simp) hq]
  simp [hs_ne, hα2.ne]

/-- Every positive-time non-Gaussian symmetric $\alpha$-stable coordinate `(stablePathEval 1 α t) 0`
has infinite second moment (in contrast to finite-variance Gaussian increments). -/
theorem not_integrable_sq_stablePathEval_oneDim {α t : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ht : 0 < t) :
    ¬ Integrable (fun ω ↦ ((stablePathEval 1 α t ω) 0) ^ 2) (stablePathMeasure 1 α 0) := by
  intro hsq
  have h2 : Integrable (fun ω ↦ |(stablePathEval 1 α t ω) 0| ^ (2 : ℝ))
      (stablePathMeasure 1 α 0) := by
    simpa only [Real.rpow_two, sq_abs] using hsq
  have hlt := (integrable_abs_rpow_stablePathEval_oneDim_iff hα0 hα2 ht zero_lt_two).mp h2
  linarith

/-- Concrete non-vacuity and sharpness witness at `α = 1` (symmetric Cauchy Lévy process):
`applebaumStableConst 1 = π⁻¹`, characteristic exponent `‖z‖`, finite `1/2`-moment at `t = 1`, and
failure of square and first moments at `t = 1`. -/
theorem witness_symmStable1DTriplet_cauchy :
    applebaumStableConst 1 = Real.pi⁻¹ ∧
      IsLevyMeasure (symmStable1DLevyMeasure 1) ∧
      (∀ z : EuclideanSpace ℝ (Fin 1),
        ballLevyExponent 0 0 (symmStable1DLevyMeasure 1) z = ((‖z‖ : ℝ) : ℂ)) ∧
      Integrable (fun ω ↦ |(stablePathEval 1 1 1 ω) 0| ^ ((1 : ℝ) / 2))
        (stablePathMeasure 1 1 0) ∧
      ¬ Integrable (fun ω ↦ |(stablePathEval 1 1 1 ω) 0| ^ (1 : ℝ))
        (stablePathMeasure 1 1 0) ∧
      ¬ Integrable (fun ω ↦ ((stablePathEval 1 1 1 ω) 0) ^ 2)
        (stablePathMeasure 1 1 0) := by
  refine ⟨applebaumStableConst_one, isLevyMeasure_symmStable1DLevyMeasure zero_lt_one one_lt_two,
    fun z ↦ ?_, ?_, ?_, not_integrable_sq_stablePathEval_oneDim zero_lt_one one_lt_two one_pos⟩
  · simpa only [Real.rpow_one] using
      ballLevyExponent_symmStable1DLevyMeasure zero_lt_one one_lt_two z
  · exact (integrable_abs_rpow_stablePathEval_oneDim_iff zero_lt_one one_lt_two one_pos
      (by norm_num)).mpr (by norm_num)
  · intro h1
    have hlt :=
      (integrable_abs_rpow_stablePathEval_oneDim_iff zero_lt_one one_lt_two one_pos one_pos).mp h1
    exact lt_irrefl _ hlt

end SubordinatedPathBridge

end ProbabilityTheory
