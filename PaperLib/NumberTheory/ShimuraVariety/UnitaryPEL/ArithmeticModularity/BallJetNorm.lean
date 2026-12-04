/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.ArithmeticModularity.BallAutomorphicGreen
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CauchyDerivativeBound
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Serre–Tate / Taylor Jet Evaluation and Unconditional Cauchy–Bergman Operator-Norm Bounds

Constructs the concrete Serre–Tate / Taylor jet evaluation linear map
`Φ_q : H⁰(𝔻, ω^w) → J^{(< K_ord)}_0(ω^w)` between the weight-`w` Petersson–Bergman Hilbert space
of holomorphic sections on disc charts inside `PaperLib.ArithmeticGeometry.positiveBall` /
`PaperLib.ArithmeticGeometry.UniversalFamily` and the Hermitian Euclidean jet bundle
(`w ≥ 1, K_ord ≥ 1`), and proves unconditionally its exact sharp operator norm
`√((K_ord + w)! / ((K_ord - 1)! w!))` via Cauchy's integral formula, circle Bessel orthogonality,
and exact Beta radial integration.

Anchors the normalized logarithmic operator norm directly on
`PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CauchyDerivativeBound.cauchyTaylorRemainder`,
lifts the operator-norm bound to multi-place CM-cycle jet bundles over `cmSet ιK`, and establishes
drop-one sharpness counterexamples refuting any lowered cap or relaxed polydisc/cutoff hypothesis.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `circleMeanSq`, `betaWeight`, `bergmanNormSq`, `BergmanWeightSection`, `bergmanNorm`,
  `monomialSection`: circle `L²`-means, radial Beta weights `k! w! / (k + w + 1)!`, weight-`w`
  Petersson–Bergman space on `Metric.ball 0 1`, and monomial basis sections.
* `taylorCoeff`, `jetEuclideanNormSq`, `jetEuclideanNorm`, `ballJetMap`, `jetNormFactor`:
  Taylor coefficients, Hermitian Euclidean jet norm, linear jet map
  `BergmanWeightSection w →ₗ[ℂ] (Fin K_ord → ℂ)`, and exact squared norm
  `(K_ord + w)! / ((K_ord - 1)! w!)`.
* `ballDiscSlice`, `pullbackBallSection`, `cmBergmanNorm`, `cmJetEuclideanNorm`, `cmBallJetMap`:
  unit-disc slices inside `positiveBall` / `UniversalFamily`, pullbacks, and multi-place CM-cycle
  jet evaluation over `cmSet ιK`.

## Main results

* `integral_radial_beta`, `sum_taylorCoeff_sq_le_circleMeanSq`,
  `sum_betaWeight_taylorCoeff_le_bergmanNormSq`: exact radial Beta integration and unconditional
  Cauchy–Bessel / Bergman–Bessel inequalities.
* `ballJetMap_opNorm_le`, `ballJetMap_opNorm_attained`: unconditional sharp operator-norm bound
  with exact attainment on `monomialSection w (K_ord - 1)`.
* `ballJetMap_log_opNorm_le_cauchyRemainder`, `ballJetMap_opNorm_le_exp_cauchyRemainder`,
  `exists_universalFamily_discSlice`, `cmBallJetMap_opNorm_le`, `cmBallJetMap_opNorm_attained`:
  polydisc Cauchy–Bergman remainder bounds, `UniversalFamily` slices, and multi-place CM lifts.
* `not_ballJetMap_opNorm_le_of_lt`, `not_uniform_jet_cap_independent_of_order`,
  `not_polydisc_jet_cauchy_bound_of_dropped_compactness`,
  `not_polydisc_jet_cauchy_bound_of_small_order`: genuine drop-one sharpness counterexamples.

## References

* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, *Astérisque* **421** (2020), 7–125, §7.
* S. G. Krantz, *Function Theory of Several Complex Variables*, 2nd ed., AMS Chelsea, 2001,
  Chs. 1–2.
* K. Zhu, *Operator Theory in Function Spaces*, 2nd ed., AMS Mathematical Surveys and Monographs
  **138**, 2007, Ch. 4.
-/

public section

open Complex Filter Finset Matrix MeasureTheory Metric NumberField Set Topology
open PaperLib.UnitaryPEL.BallAutomorphicGreen
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.BergmanCauchyPair
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CauchyDerivativeBound
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CmReflexSubgroup
open scoped BigOperators ComplexConjugate Interval Real Topology

namespace PaperLib.UnitaryPEL.BallJetNorm

/-! ### 1. Circle `L²`-Means, Radial Beta Integrals, and Weight-`w` Bergman Sections -/

section BergmanSpace

/-- Angular `L²`-mean `(2π)⁻¹ ∫_0^{2π} ‖s(r e^{iθ})‖² dθ` on the circle of radius `r`. -/
@[expose] noncomputable def circleMeanSq (s : ℂ → ℂ) (r : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖s (circleMap 0 r θ)‖ ^ 2

/-- Nonnegativity of `circleMeanSq`. -/
theorem circleMeanSq_nonneg (s : ℂ → ℂ) (r : ℝ) : 0 ≤ circleMeanSq s r :=
  mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦ sq_nonneg _)

/-- Vanishing of `circleMeanSq` for the zero function. -/
@[simp] theorem circleMeanSq_zero (r : ℝ) : circleMeanSq (0 : ℂ → ℂ) r = 0 := by simp [circleMeanSq]

/-- Quadratic scaling of `circleMeanSq` under complex scalar multiplication. -/
@[simp] theorem circleMeanSq_smul (c : ℂ) (s : ℂ → ℂ) (r : ℝ) :
    circleMeanSq (fun z ↦ c * s z) r = ‖c‖ ^ 2 * circleMeanSq s r := by
  rw [circleMeanSq, circleMeanSq]
  have hfn : (fun θ : ℝ ↦ ‖c * s (circleMap 0 r θ)‖ ^ 2) =
      fun θ : ℝ ↦ ‖c‖ ^ 2 * ‖s (circleMap 0 r θ)‖ ^ 2 := by ext θ; rw [norm_mul, mul_pow]
  rw [hfn, intervalIntegral.integral_const_mul]; ring

/-- Negation invariance of `circleMeanSq`. -/
@[simp] theorem circleMeanSq_neg (s : ℂ → ℂ) (r : ℝ) :
    circleMeanSq (fun z ↦ -s z) r = circleMeanSq s r := by simp [circleMeanSq]

/-- Exact circle `L²`-mean of a monomial `z ↦ z ^ m` at radius `0 ≤ r`: equals `r ^ (2 * m)`. -/
theorem circleMeanSq_pow (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    circleMeanSq (fun z : ℂ ↦ z ^ m) r = r ^ (2 * m) := by
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have hfn : (fun θ : ℝ ↦ ‖(circleMap 0 r θ) ^ m‖ ^ 2) = fun _ : ℝ ↦ r ^ (2 * m) := by
    ext θ; rw [norm_pow, norm_circleMap_zero, abs_of_nonneg hr, ← pow_mul, mul_comm m 2]
  rw [circleMeanSq, hfn, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    inv_mul_cancel_left₀ hpi]

/-- Pointwise parallelogram upper bound on `circleMeanSq` for continuous functions on the disc. -/
theorem circleMeanSq_add_le {s₁ s₂ : ℂ → ℂ} (hs₁ : ContinuousOn s₁ (Metric.ball 0 1))
    (hs₂ : ContinuousOn s₂ (Metric.ball 0 1)) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    circleMeanSq (fun z ↦ s₁ z + s₂ z) r ≤ 2 * (circleMeanSq s₁ r + circleMeanSq s₂ r) := by
  have hmaps : ∀ θ : ℝ, circleMap 0 r θ ∈ Metric.ball (0 : ℂ) 1 := fun θ ↦ by
    rw [Metric.mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos hr.1]; exact hr.2
  have hc₁ : Continuous (fun θ : ℝ ↦ ‖s₁ (circleMap 0 r θ)‖ ^ 2) :=
    ((hs₁.comp_continuous (continuous_circleMap 0 r) hmaps).norm).pow 2
  have hc₂ : Continuous (fun θ : ℝ ↦ ‖s₂ (circleMap 0 r θ)‖ ^ 2) :=
    ((hs₂.comp_continuous (continuous_circleMap 0 r) hmaps).norm).pow 2
  have hc₁₂ : Continuous (fun θ : ℝ ↦ ‖s₁ (circleMap 0 r θ) + s₂ (circleMap 0 r θ)‖ ^ 2) :=
    (((hs₁.add hs₂).comp_continuous (continuous_circleMap 0 r) hmaps).norm).pow 2
  have hint_le : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖s₁ (circleMap 0 r θ) + s₂ (circleMap 0 r θ)‖ ^ 2 ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        2 * (‖s₁ (circleMap 0 r θ)‖ ^ 2 + ‖s₂ (circleMap 0 r θ)‖ ^ 2) := by
    refine intervalIntegral.integral_mono_on (by positivity) (hc₁₂.intervalIntegrable _ _)
      ((continuous_const.mul (hc₁.add hc₂)).intervalIntegrable _ _) fun θ _ ↦ ?_
    have hsq : ‖s₁ (circleMap 0 r θ) + s₂ (circleMap 0 r θ)‖ ^ 2 ≤
        (‖s₁ (circleMap 0 r θ)‖ + ‖s₂ (circleMap 0 r θ)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    nlinarith [sq_nonneg (‖s₁ (circleMap 0 r θ)‖ - ‖s₂ (circleMap 0 r θ)‖)]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hc₁.intervalIntegrable _ _) (hc₂.intervalIntegrable _ _)]
    at hint_le
  rw [circleMeanSq, circleMeanSq, circleMeanSq]
  have hmul := mul_le_mul_of_nonneg_left hint_le (show 0 ≤ (2 * Real.pi)⁻¹ by positivity)
  linarith

/-- Continuity of `circleMeanSq s` on `Set.Ioo 0 1` for every function `s` continuous on
`Metric.ball 0 1`. -/
theorem continuousOn_circleMeanSq {s : ℂ → ℂ} (hs : ContinuousOn s (Metric.ball 0 1)) :
    ContinuousOn (circleMeanSq s) (Set.Ioo (0 : ℝ) 1) := by
  intro r₀ hr₀
  set R : ℝ := (r₀ + 1) / 2
  have hR_lt1 : R < 1 := by dsimp only [R]; linarith [hr₀.2]
  have hr₀_ltR : r₀ < R := by dsimp only [R]; linarith [hr₀.2]
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (hs.mono (Metric.closedBall_subset_ball hR_lt1))
  have hnhds : Set.Ioo (0 : ℝ) R ∈ 𝓝 r₀ := Ioo_mem_nhds hr₀.1 hr₀_ltR
  have hcont_int : ContinuousAt
      (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖s (circleMap 0 r θ)‖ ^ 2) r₀ := by
    refine intervalIntegral.continuousAt_of_dominated_interval
      (bound := fun _ : ℝ ↦ C ^ 2) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [hnhds] with r hr
      have hmaps : ∀ θ : ℝ, circleMap 0 r θ ∈ Metric.ball (0 : ℂ) 1 := fun θ ↦ by
        rw [Metric.mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos hr.1]
        exact hr.2.trans hR_lt1
      have hc : Continuous (fun θ : ℝ ↦ ‖s (circleMap 0 r θ)‖ ^ 2) :=
        ((hs.comp_continuous (continuous_circleMap 0 r) hmaps).norm).pow 2
      exact hc.aestronglyMeasurable
    · filter_upwards [hnhds] with r hr
      refine Filter.Eventually.of_forall fun θ _ ↦ ?_
      have hmem : circleMap 0 r θ ∈ Metric.closedBall (0 : ℂ) R := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_circleMap_zero, abs_of_pos hr.1]
        exact hr.2.le
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hC _ hmem) 2
    · refine Filter.Eventually.of_forall fun θ _ ↦ ?_
      have hmap : Continuous (fun r : ℝ ↦ circleMap 0 r θ) := by unfold circleMap; fun_prop
      have hmem₀ : circleMap 0 r₀ θ ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos hr₀.1]; exact hr₀.2
      have hst : ContinuousAt s (circleMap 0 r₀ θ) :=
        hs.continuousAt (Metric.isOpen_ball.mem_nhds hmem₀)
      have hcomp : ContinuousAt (fun r : ℝ ↦ s (circleMap 0 r θ)) r₀ :=
        hst.tendsto.comp hmap.continuousAt.tendsto
      exact (hcomp.norm).pow 2
  exact (continuousAt_const.mul hcont_int).continuousWithinAt

/-- Exact radial Beta weight `betaWeight w k = k! w! / (k + w + 1)!`. -/
@[expose] noncomputable def betaWeight (w k : ℕ) : ℝ :=
  ((k.factorial * w.factorial : ℕ) : ℝ) / ((k + w + 1).factorial : ℝ)

/-- Strict positivity of `betaWeight w k`. -/
theorem betaWeight_pos (w k : ℕ) : 0 < betaWeight w k :=
  div_pos (Nat.cast_pos.mpr (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos w)))
    (Nat.cast_pos.mpr (Nat.factorial_pos _))

/-- Step ratio `betaWeight w (k + 1) ≤ betaWeight w k`. -/
theorem betaWeight_succ_le (w k : ℕ) : betaWeight w (k + 1) ≤ betaWeight w k := by
  have hd₁ : (0 : ℝ) < ((k + 1 + w + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hd₂ : (0 : ℝ) < ((k + w + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [betaWeight, betaWeight, div_le_div_iff₀ hd₁ hd₂]
  have hfac2 : (k + 1 + w + 1).factorial = (k + w + 2) * (k + w + 1).factorial := by
    rw [show k + 1 + w + 1 = (k + w + 1) + 1 by omega]; exact Nat.factorial_succ (k + w + 1)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.factorial_succ k, hfac2]; push_cast
  have hnn : 0 ≤ (k.factorial : ℝ) * (w.factorial : ℝ) * ((k + w + 1).factorial : ℝ) := by
    positivity
  nlinarith [Nat.cast_nonneg (α := ℝ) w]

/-- Antitonicity of `betaWeight w k` in the Taylor order `k`. -/
theorem betaWeight_anti (w : ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    betaWeight w k₂ ≤ betaWeight w k₁ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (betaWeight_succ_le w _).trans ih

/-- Exact Beta integral `∫ u in 0..1, u ^ k * (1 - u) ^ w = betaWeight w k`. -/
theorem integral_beta_unit (w k : ℕ) :
    ∫ u in (0 : ℝ)..1, u ^ k * (1 - u) ^ w = betaWeight w k := by
  induction w generalizing k with
  | zero =>
    simp only [pow_zero, mul_one, betaWeight, Nat.factorial_zero, mul_one, add_zero]
    rw [integral_pow, one_pow, zero_pow (Nat.succ_ne_zero k), sub_zero, Nat.factorial_succ]
    push_cast
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
  | succ w ih =>
    have hu : ∀ x ∈ [[(0 : ℝ), 1]],
        HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (w + 1)) (-((w + 1 : ℝ) * (1 - x) ^ w)) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      convert h1.pow (w + 1) using 1; push_cast; ring
    have hv : ∀ x ∈ [[(0 : ℝ), 1]],
        HasDerivAt (fun t : ℝ ↦ t ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) (x ^ k) x := fun x _ ↦ by
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      convert (hasDerivAt_pow (k + 1) x).div_const ((k + 1 : ℕ) : ℝ) using 1
      rw [Nat.add_sub_cancel]; field_simp [hk1]
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      ((continuous_const.mul ((continuous_const.sub continuous_id).pow w)).neg.intervalIntegrable
        0 1)
      ((continuous_id.pow k).intervalIntegrable 0 1)
    rw [show (∫ u in (0 : ℝ)..1, u ^ k * (1 - u) ^ (w + 1)) =
        ∫ u in (0 : ℝ)..1, (1 - u) ^ (w + 1) * u ^ k from
        intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _, hparts]
    simp only [sub_self, zero_pow (Nat.succ_ne_zero w), zero_mul, zero_pow (Nat.succ_ne_zero k),
      zero_div, mul_zero, sub_zero, zero_sub]
    rw [show (∫ x in (0 : ℝ)..1, -((w + 1 : ℝ) * (1 - x) ^ w) * (x ^ (k + 1) / ((k + 1 : ℕ) : ℝ))) =
        -(((w + 1 : ℝ) / ((k + 1 : ℕ) : ℝ)) * ∫ x in (0 : ℝ)..1, x ^ (k + 1) * (1 - x) ^ w) by
          rw [show (fun x : ℝ ↦ -((w + 1 : ℝ) * (1 - x) ^ w) *
              (x ^ (k + 1) / ((k + 1 : ℕ) : ℝ))) =
              fun x : ℝ ↦ -((w + 1 : ℝ) / ((k + 1 : ℕ) : ℝ)) * (x ^ (k + 1) * (1 - x) ^ w) by
                ext x; ring,
            intervalIntegral.integral_const_mul, neg_mul],
      neg_neg, ih (k + 1), betaWeight, betaWeight,
      show k + 1 + w + 1 = k + (w + 1) + 1 by omega, Nat.cast_mul, Nat.cast_mul,
      Nat.factorial_succ k, Nat.factorial_succ w]
    push_cast
    field_simp [show ((k : ℝ) + 1) ≠ 0 by positivity]

/-- Exact radial Beta integral on `Set.Ioo 0 1`:
`∫ r in Set.Ioo 0 1, 2 * r ^ (2 * k + 1) * (1 - r ^ 2) ^ w = betaWeight w k`. -/
theorem integral_radial_beta (w k : ℕ) :
    ∫ r in Set.Ioo (0 : ℝ) 1, 2 * r ^ (2 * k + 1) * (1 - r ^ 2) ^ w = betaWeight w k := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hg : Continuous (fun u : ℝ ↦ u ^ k * (1 - u) ^ w) :=
    (continuous_id.pow k).mul ((continuous_const.sub continuous_id).pow w)
  have hsub := intervalIntegral.integral_deriv_smul_comp'''
    (f := fun r : ℝ ↦ r ^ 2) (f' := fun r : ℝ ↦ 2 * r) (g := fun u : ℝ ↦ u ^ k * (1 - u) ^ w)
    (a := (0 : ℝ)) (b := 1) (continuous_id.pow 2).continuousOn
    (fun r _ ↦ (by simpa using hasDerivAt_pow 2 r : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r
      ).hasDerivWithinAt)
    hg.continuousOn
    (hg.continuousOn.integrableOn_compact
      (isCompact_uIcc.image_of_continuousOn (continuous_id.pow 2).continuousOn))
    (((continuous_const.mul continuous_id).mul
      (hg.comp (continuous_id.pow 2))).continuousOn.integrableOn_compact isCompact_uIcc)
  simp only [smul_eq_mul, Function.comp_apply, zero_pow (by norm_num : 2 ≠ 0), one_pow] at hsub
  rw [show (fun r : ℝ ↦ 2 * r ^ (2 * k + 1) * (1 - r ^ 2) ^ w) =
      fun r : ℝ ↦ 2 * r * ((r ^ 2) ^ k * (1 - r ^ 2) ^ w) by
        ext r; rw [← pow_mul, pow_succ]; ring,
    hsub, integral_beta_unit]

/-- Weight-`w` Petersson–Bergman squared `L²`-norm
`∫ r in Ioo 0 1, 2 * r * (1 - r^2)^w * circleMeanSq s r` on the open unit disc. -/
@[expose] noncomputable def bergmanNormSq (w : ℕ) (s : ℂ → ℂ) : ℝ :=
  ∫ r in Set.Ioo (0 : ℝ) 1, 2 * r * (1 - r ^ 2) ^ w * circleMeanSq s r

/-- Nonnegativity of `bergmanNormSq w s`. -/
theorem bergmanNormSq_nonneg (w : ℕ) (s : ℂ → ℂ) : 0 ≤ bergmanNormSq w s :=
  MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun r hr ↦
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hr.1.le)
      (pow_nonneg (by nlinarith [hr.1, hr.2]) w)) (circleMeanSq_nonneg s r)

/-- Vanishing of `bergmanNormSq` on the zero function. -/
@[simp]
theorem bergmanNormSq_zero (w : ℕ) : bergmanNormSq w (0 : ℂ → ℂ) = 0 := by
  simp [bergmanNormSq]

/-- Quadratic scaling of `bergmanNormSq` under scalar multiplication. -/
@[simp]
theorem bergmanNormSq_smul (w : ℕ) (c : ℂ) (s : ℂ → ℂ) :
    bergmanNormSq w (fun z ↦ c * s z) = ‖c‖ ^ 2 * bergmanNormSq w s := by
  rw [bergmanNormSq, bergmanNormSq,
    show (fun r : ℝ ↦ 2 * r * (1 - r ^ 2) ^ w * circleMeanSq (fun z ↦ c * s z) r) =
      fun r : ℝ ↦ ‖c‖ ^ 2 * (2 * r * (1 - r ^ 2) ^ w * circleMeanSq s r) by
        ext r; rw [circleMeanSq_smul]; ring,
    MeasureTheory.integral_const_mul]

/-- Exact squared Bergman–Petersson norm of a monomial `z ↦ z ^ m`: equals `betaWeight w m`. -/
theorem bergmanNormSq_pow (w m : ℕ) :
    bergmanNormSq w (fun z : ℂ ↦ z ^ m) = betaWeight w m := by
  rw [bergmanNormSq, ← integral_radial_beta w m]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  rw [circleMeanSq_pow m hr.1.le, pow_succ]; ring

/-- The weight-`w` Bergman–Petersson space of functions `ℂ → ℂ` holomorphic on `Metric.ball 0 1`
with finite weight-`w` radial-angular `L²` energy (the functional `bergmanNorm` is a seminorm on
unquotiented `ℂ → ℂ`, becoming a norm modulo agreement on `Metric.ball 0 1`). -/
structure BergmanWeightSection (w : ℕ) where
  /-- Underlying complex function on `ℂ` (holomorphic on `Metric.ball 0 1`). -/
  toFun : ℂ → ℂ
  /-- Holomorphy on the open unit disc `Metric.ball 0 1`. -/
  differentiableOn : DifferentiableOn ℂ toFun (Metric.ball (0 : ℂ) 1)
  /-- Finite weight-`w` Bergman–Petersson energy on `Set.Ioo 0 1`. -/
  integrable : IntegrableOn
    (fun r : ℝ ↦ 2 * r * (1 - r ^ 2) ^ w * circleMeanSq toFun r) (Set.Ioo (0 : ℝ) 1)

/-- Extensionality for `BergmanWeightSection w`. -/
@[ext]
theorem BergmanWeightSection.ext {w : ℕ} {s₁ s₂ : BergmanWeightSection w}
    (h : ∀ z : ℂ, s₁.toFun z = s₂.toFun z) : s₁ = s₂ := by
  cases s₁; cases s₂; simp only [BergmanWeightSection.mk.injEq]; exact funext h

noncomputable instance instAddCommGroupBergmanWeightSection (w : ℕ) :
    AddCommGroup (BergmanWeightSection w) where
  zero :=
    { toFun := 0
      differentiableOn := differentiableOn_const 0
      integrable := by simp [circleMeanSq_zero] }
  add s₁ s₂ :=
    { toFun := fun z ↦ s₁.toFun z + s₂.toFun z
      differentiableOn := s₁.differentiableOn.add s₂.differentiableOn
      integrable := by
        have hcont : ContinuousOn
            (fun r : ℝ ↦
              2 * r * (1 - r ^ 2) ^ w * circleMeanSq (fun z ↦ s₁.toFun z + s₂.toFun z) r)
            (Set.Ioo (0 : ℝ) 1) :=
          (((continuous_const.mul continuous_id).mul
            ((continuous_const.sub (continuous_id.pow 2)).pow w)).continuousOn).mul
            (continuousOn_circleMeanSq (s₁.differentiableOn.add s₂.differentiableOn).continuousOn)
        refine Integrable.mono' ((s₁.integrable.add s₂.integrable).const_mul 2)
          (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        have hw_nn : 0 ≤ 2 * r * (1 - r ^ 2) ^ w :=
          mul_nonneg (mul_nonneg zero_le_two hr.1.le) (pow_nonneg (by nlinarith [hr.1, hr.2]) w)
        rw [Real.norm_of_nonneg (mul_nonneg hw_nn (circleMeanSq_nonneg _ r))]
        simp only [Pi.add_apply]
        have hadd := circleMeanSq_add_le s₁.differentiableOn.continuousOn
          s₂.differentiableOn.continuousOn hr
        nlinarith }
  neg s :=
    { toFun := fun z ↦ -s.toFun z
      differentiableOn := s.differentiableOn.neg
      integrable := by simpa [circleMeanSq_neg] using s.integrable }
  nsmul n s :=
    { toFun := fun z ↦ (n : ℂ) * s.toFun z
      differentiableOn := (differentiableOn_const (n : ℂ)).mul s.differentiableOn
      integrable := Integrable.congr (s.integrable.const_mul (‖(n : ℂ)‖ ^ 2))
        (.of_forall fun r ↦ by dsimp only; rw [circleMeanSq_smul]; ring) }
  zsmul n s :=
    { toFun := fun z ↦ (n : ℂ) * s.toFun z
      differentiableOn := (differentiableOn_const (n : ℂ)).mul s.differentiableOn
      integrable := Integrable.congr (s.integrable.const_mul (‖(n : ℂ)‖ ^ 2))
        (.of_forall fun r ↦ by dsimp only; rw [circleMeanSq_smul]; ring) }
  nsmul_zero s := BergmanWeightSection.ext fun z ↦ by change ((0 : ℕ) : ℂ) * s.toFun z = 0; simp
  nsmul_succ n s := BergmanWeightSection.ext fun z ↦ by
    change ((n + 1 : ℕ) : ℂ) * s.toFun z = (n : ℂ) * s.toFun z + s.toFun z; push_cast; ring
  zsmul_zero' s := BergmanWeightSection.ext fun z ↦ by change ((0 : ℤ) : ℂ) * s.toFun z = 0; simp
  zsmul_succ' n s := BergmanWeightSection.ext fun z ↦ by
    change (((n.succ : ℕ) : ℤ) : ℂ) * s.toFun z = ((n : ℤ) : ℂ) * s.toFun z + s.toFun z
    push_cast; ring
  zsmul_neg' n s := BergmanWeightSection.ext fun z ↦ by
    change ((Int.negSucc n : ℤ) : ℂ) * s.toFun z = -(((n.succ : ℕ) : ℂ) * s.toFun z)
    push_cast; ring
  add_assoc _ _ _ := BergmanWeightSection.ext fun _ ↦ add_assoc _ _ _
  zero_add _ := BergmanWeightSection.ext fun _ ↦ zero_add _
  add_zero _ := BergmanWeightSection.ext fun _ ↦ add_zero _
  add_comm _ _ := BergmanWeightSection.ext fun _ ↦ add_comm _ _
  neg_add_cancel _ := BergmanWeightSection.ext fun _ ↦ neg_add_cancel _

noncomputable instance instModuleBergmanWeightSection (w : ℕ) :
    Module ℂ (BergmanWeightSection w) where
  smul c s :=
    { toFun := fun z ↦ c * s.toFun z
      differentiableOn := (differentiableOn_const c).mul s.differentiableOn
      integrable := Integrable.congr (s.integrable.const_mul (‖c‖ ^ 2))
        (.of_forall fun r ↦ by dsimp only; rw [circleMeanSq_smul]; ring) }
  one_smul _ := BergmanWeightSection.ext fun _ ↦ one_mul _
  mul_smul _ _ _ := BergmanWeightSection.ext fun _ ↦ mul_assoc _ _ _
  smul_zero _ := BergmanWeightSection.ext fun _ ↦ mul_zero _
  smul_add _ _ _ := BergmanWeightSection.ext fun _ ↦ mul_add _ _ _
  add_smul _ _ _ := BergmanWeightSection.ext fun _ ↦ add_mul _ _ _
  zero_smul _ := BergmanWeightSection.ext fun _ ↦ zero_mul _

/-- Evaluation of zero in `BergmanWeightSection w`. -/
@[simp] theorem BergmanWeightSection.zero_toFun (w : ℕ) (z : ℂ) :
    (0 : BergmanWeightSection w).toFun z = 0 := rfl

/-- Evaluation of addition in `BergmanWeightSection w`. -/
@[simp] theorem BergmanWeightSection.add_toFun {w : ℕ} (s₁ s₂ : BergmanWeightSection w) (z : ℂ) :
    (s₁ + s₂).toFun z = s₁.toFun z + s₂.toFun z := rfl

/-- Evaluation of scalar multiplication in `BergmanWeightSection w`. -/
@[simp] theorem BergmanWeightSection.smul_toFun {w : ℕ} (c : ℂ) (s : BergmanWeightSection w)
    (z : ℂ) : (c • s).toFun z = c * s.toFun z := rfl

/-- Weight-`w` Petersson–Bergman `L²`-seminorm `√(bergmanNormSq w s.toFun)` on
`BergmanWeightSection w` (a positive-definite norm modulo agreement on `Metric.ball 0 1`, positive
on every monomial). -/
@[expose] noncomputable def bergmanNorm (w : ℕ) (s : BergmanWeightSection w) : ℝ :=
  Real.sqrt (bergmanNormSq w s.toFun)

/-- Nonnegativity of `bergmanNorm`. -/
theorem bergmanNorm_nonneg (w : ℕ) (s : BergmanWeightSection w) : 0 ≤ bergmanNorm w s :=
  Real.sqrt_nonneg _

/-- Squared norm identity `(bergmanNorm w s)^2 = bergmanNormSq w s.toFun`. -/
theorem bergmanNorm_sq (w : ℕ) (s : BergmanWeightSection w) :
    bergmanNorm w s ^ 2 = bergmanNormSq w s.toFun :=
  Real.sq_sqrt (bergmanNormSq_nonneg w s.toFun)

/-- Vanishing of `bergmanNorm` at `0`. -/
@[simp] theorem bergmanNorm_zero (w : ℕ) : bergmanNorm w (0 : BergmanWeightSection w) = 0 := by
  rw [bergmanNorm, show (0 : BergmanWeightSection w).toFun = 0 from rfl, bergmanNormSq_zero,
    Real.sqrt_zero]

/-- Absolute `1`-homogeneity of `bergmanNorm`. -/
@[simp] theorem bergmanNorm_smul (w : ℕ) (c : ℂ) (s : BergmanWeightSection w) :
    bergmanNorm w (c • s) = ‖c‖ * bergmanNorm w s := by
  rw [bergmanNorm, bergmanNorm, show (c • s).toFun = fun z ↦ c * s.toFun z from rfl,
    bergmanNormSq_smul, Real.sqrt_mul (sq_nonneg ‖c‖), Real.sqrt_sq (norm_nonneg c)]

/-- Monomial section `z ↦ z ^ m` in `BergmanWeightSection w`. -/
@[expose] noncomputable def monomialSection (w m : ℕ) : BergmanWeightSection w where
  toFun z := z ^ m
  differentiableOn := (differentiable_pow m).differentiableOn
  integrable := by
    have hcont : ContinuousOn (fun r : ℝ ↦ 2 * r ^ (2 * m + 1) * (1 - r ^ 2) ^ w)
        (Set.Icc (0 : ℝ) 1) :=
      ((continuous_const.mul (continuous_id.pow (2 * m + 1))).mul
        ((continuous_const.sub (continuous_id.pow 2)).pow w)).continuousOn
    refine ((hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self).congr_fun
      (fun r hr ↦ by rw [circleMeanSq_pow m hr.1.le, pow_succ]; ring) measurableSet_Ioo

/-- Underlying function of `monomialSection w m`. -/
@[simp] theorem monomialSection_toFun (w m : ℕ) (z : ℂ) : (monomialSection w m).toFun z = z ^ m :=
  rfl

/-- Exact squared Bergman–Petersson norm of `monomialSection w m`: equals `betaWeight w m`. -/
theorem bergmanNormSq_monomialSection (w m : ℕ) :
    bergmanNormSq w (monomialSection w m).toFun = betaWeight w m := bergmanNormSq_pow w m

/-- Strict positivity of `bergmanNorm w (monomialSection w m)`. -/
theorem bergmanNorm_monomialSection_pos (w m : ℕ) : 0 < bergmanNorm w (monomialSection w m) := by
  rw [bergmanNorm, bergmanNormSq_monomialSection]; exact Real.sqrt_pos.mpr (betaWeight_pos w m)

end BergmanSpace

/-! ### 2. Concrete Taylor Jet Map and Unconditional Cauchy–Bessel Inequalities -/

section TaylorJetAndBessel

/-- Normalized `k`-th Taylor coefficient `iteratedDeriv k s 0 / k!` of `s : ℂ → ℂ` at `0`. -/
@[expose] noncomputable def taylorCoeff (s : ℂ → ℂ) (k : ℕ) : ℂ :=
  iteratedDeriv k s 0 / (k.factorial : ℂ)

/-- Exact Taylor coefficients of a monomial `z ↦ z ^ m`. -/
theorem taylorCoeff_pow (m k : ℕ) :
    taylorCoeff (fun z : ℂ ↦ z ^ m) k = if k = m then 1 else 0 := by
  rw [taylorCoeff, iteratedDeriv_fun_pow_zero]
  split_ifs with h
  · subst h; exact div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  · simp

/-- Squared Hermitian Euclidean norm `∑_{k < K_ord} ‖v k‖²` on `Fin K_ord → ℂ`. -/
@[expose] noncomputable def jetEuclideanNormSq {K_ord : ℕ} (v : Fin K_ord → ℂ) : ℝ :=
  ∑ k : Fin K_ord, ‖v k‖ ^ 2

/-- Hermitian Euclidean norm `√(∑_{k < K_ord} ‖v k‖²)` on `Fin K_ord → ℂ`. -/
@[expose] noncomputable def jetEuclideanNorm {K_ord : ℕ} (v : Fin K_ord → ℂ) : ℝ :=
  Real.sqrt (jetEuclideanNormSq v)

/-- Nonnegativity of `jetEuclideanNorm`. -/
theorem jetEuclideanNorm_nonneg {K_ord : ℕ} (v : Fin K_ord → ℂ) : 0 ≤ jetEuclideanNorm v :=
  Real.sqrt_nonneg _

/-- Squared Euclidean jet norm identity. -/
theorem jetEuclideanNorm_sq {K_ord : ℕ} (v : Fin K_ord → ℂ) :
    jetEuclideanNorm v ^ 2 = jetEuclideanNormSq v :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Vanishing of `jetEuclideanNorm` at `0`. -/
@[simp] theorem jetEuclideanNorm_zero (K_ord : ℕ) : jetEuclideanNorm (0 : Fin K_ord → ℂ) = 0 := by
  simp [jetEuclideanNorm, jetEuclideanNormSq]

/-- Concrete Serre–Tate / Taylor jet evaluation linear map
`Φ_q : BergmanWeightSection w →ₗ[ℂ] (Fin K_ord → ℂ)` sending `s` to its `(< K_ord)`-Taylor jet
`k ↦ iteratedDeriv k s 0 / k!` at `0`. -/
@[expose] noncomputable def ballJetMap (w K_ord : ℕ) :
    BergmanWeightSection w →ₗ[ℂ] (Fin K_ord → ℂ) where
  toFun s k := taylorCoeff s.toFun k.1
  map_add' s₁ s₂ := by
    ext k
    have ha₁ : ContDiffAt ℂ k.1 s₁.toFun 0 :=
      (s₁.differentiableOn.analyticAt (Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self zero_lt_one))).contDiffAt.of_le le_top
    have ha₂ : ContDiffAt ℂ k.1 s₂.toFun 0 :=
      (s₂.differentiableOn.analyticAt (Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self zero_lt_one))).contDiffAt.of_le le_top
    change iteratedDeriv k.1 (s₁.toFun + s₂.toFun) 0 / (k.1.factorial : ℂ) =
      iteratedDeriv k.1 s₁.toFun 0 / (k.1.factorial : ℂ) +
        iteratedDeriv k.1 s₂.toFun 0 / (k.1.factorial : ℂ)
    rw [iteratedDeriv_add ha₁ ha₂, add_div]
  map_smul' c s := by
    ext k
    change iteratedDeriv k.1 (fun z ↦ c * s.toFun z) 0 / (k.1.factorial : ℂ) =
      c * (iteratedDeriv k.1 s.toFun 0 / (k.1.factorial : ℂ))
    rw [iteratedDeriv_const_mul_field, mul_div_assoc]

/-- Evaluation formula for `ballJetMap`. -/
@[simp]
theorem ballJetMap_apply (w K_ord : ℕ) (s : BergmanWeightSection w) (k : Fin K_ord) :
    ballJetMap w K_ord s k = taylorCoeff s.toFun k.1 := rfl

/-- Exact jet image of a monomial section `monomialSection w m`. -/
theorem ballJetMap_monomialSection (w K_ord m : ℕ) (k : Fin K_ord) :
    ballJetMap w K_ord (monomialSection w m) k = if k.1 = m then 1 else 0 :=
  taylorCoeff_pow m k.1

/-- Exact Euclidean jet norm of `monomialSection w m` for `m < K_ord`: equals `1`. -/
theorem jetEuclideanNorm_monomialSection (w : ℕ) {K_ord m : ℕ} (hm : m < K_ord) :
    jetEuclideanNorm (ballJetMap w K_ord (monomialSection w m)) = 1 := by
  have hsq : jetEuclideanNormSq (ballJetMap w K_ord (monomialSection w m)) = 1 := by
    rw [jetEuclideanNormSq]
    have hterm : ∀ k : Fin K_ord,
        ‖ballJetMap w K_ord (monomialSection w m) k‖ ^ 2 = if k = ⟨m, hm⟩ then (1 : ℝ) else 0 := by
      intro k; rw [ballJetMap_monomialSection]
      by_cases h : k = ⟨m, hm⟩
      · subst h; simp
      · have hne : k.1 ≠ m := fun heq ↦ h (Fin.ext heq)
        simp [h, hne]
    simp_rw [hterm]; simp
  rw [jetEuclideanNorm, hsq, Real.sqrt_one]

private theorem continuous_exp_mul_I (a : ℂ) :
    Continuous (fun θ : ℝ ↦ Complex.exp (a * (θ : ℂ) * Complex.I)) :=
  Complex.continuous_exp.comp
    ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)

private theorem integral_circle_orthogonality (j k : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) *
          Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) =
      if j = k then (2 * Real.pi : ℂ) else 0 := by
  rw [show (fun θ : ℝ ↦ Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) *
      Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I)) =
      fun θ : ℝ ↦ Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ)) by
        ext θ; rw [← Complex.exp_add]; congr 1; push_cast; ring]
  by_cases hjk : j = k
  · subst hjk; simp
  · rw [ite_eq_right hjk]
    have hc : (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr (by omega)) Complex.I_ne_zero
    rw [integral_exp_mul_complex hc, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      show (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
        (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, sub_self, zero_div]

/-- **Cauchy Integral Representation of Taylor Coefficients on Circles**: for every `s`
holomorphic on `Metric.ball 0 1`, radius `0 < r < 1`, and order `k : ℕ`,
`r^k * taylorCoeff s k = (2π)⁻¹ ∫_0^{2π} s(r e^{iθ}) e^{-i k θ} dθ`. -/
theorem taylorCoeff_eq_circle_integral {s : ℂ → ℂ} (hs : DifferentiableOn ℂ s (Metric.ball 0 1))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (k : ℕ) :
    (r : ℂ) ^ k * taylorCoeff s k =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          s (circleMap 0 r θ) * Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) := by
  have hcauchy :=
    (hs.mono (Metric.closedBall_subset_ball hr1)).circleIntegral_one_div_sub_center_pow_smul hr0 k
  simp only [sub_zero, one_div, smul_eq_mul] at hcauchy
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hcm : ∀ θ : ℝ, deriv (circleMap 0 r) θ * ((circleMap 0 r θ) ^ (k + 1))⁻¹ *
        s (circleMap 0 r θ) =
      Complex.I * ((r : ℂ) ^ k)⁻¹ *
        (s (circleMap 0 r θ) * Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I)) := fun θ ↦ by
    rw [deriv_circleMap, circleMap, zero_add, mul_pow, pow_succ, pow_succ, mul_inv, mul_inv,
      mul_inv,
      show (Complex.exp ((θ : ℂ) * Complex.I)) ^ k = Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) by
        rw [← Complex.exp_nat_mul]; congr 1; ring,
      show (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I))⁻¹ =
        Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) by rw [← Complex.exp_neg]; congr 1; ring]
    field_simp [hr_ne, Complex.exp_ne_zero]
  rw [circleIntegral] at hcauchy
  simp_rw [smul_eq_mul, ← mul_assoc, hcm, intervalIntegral.integral_const_mul] at hcauchy
  have hmul : (2 * (Real.pi : ℂ) * Complex.I) * taylorCoeff s k =
      Complex.I * ((r : ℂ) ^ k)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          s (circleMap 0 r θ) * Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) := by
    rw [taylorCoeff, ← mul_div_assoc, mul_div_right_comm, ← hcauchy]
  have hmul' := congrArg (fun z : ℂ ↦ ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (r : ℂ) ^ k) * z) hmul
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := mul_ne_zero h2pi_ne Complex.I_ne_zero
  have hrk : (r : ℂ) ^ k ≠ 0 := pow_ne_zero k hr_ne
  have hl : ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (r : ℂ) ^ k) *
      ((2 * (Real.pi : ℂ) * Complex.I) * taylorCoeff s k) = (r : ℂ) ^ k * taylorCoeff s k := by
    field_simp [h2piI]
  have hr : ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (r : ℂ) ^ k) *
      (Complex.I * ((r : ℂ) ^ k)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          s (circleMap 0 r θ) * Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I)) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          s (circleMap 0 r θ) * Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) := by
    push_cast; field_simp [h2pi_ne, Complex.I_ne_zero, hrk]
  rwa [hl, hr] at hmul'

/-- **Circle Bessel Inequality**: for every holomorphic function `s` on `Metric.ball 0 1`, radius
`0 < r < 1`, and jet truncation order `K_ord : ℕ`,
`∑_{k < K_ord} r^{2k} ‖taylorCoeff s k‖² ≤ circleMeanSq s r`. -/
theorem sum_taylorCoeff_sq_le_circleMeanSq {s : ℂ → ℂ}
    (hs : DifferentiableOn ℂ s (Metric.ball 0 1)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (K_ord : ℕ) :
    ∑ k : Fin K_ord, r ^ (2 * k.1) * ‖taylorCoeff s k.1‖ ^ 2 ≤ circleMeanSq s r := by
  let c : Fin K_ord → ℂ := fun k ↦ (r : ℂ) ^ k.1 * taylorCoeff s k.1
  let P : ℝ → ℂ := fun θ ↦ ∑ k : Fin K_ord, c k * Complex.exp ((k.1 : ℂ) * (θ : ℂ) * Complex.I)
  have hmaps : ∀ θ : ℝ, circleMap 0 r θ ∈ Metric.ball (0 : ℂ) 1 := fun θ ↦ by
    rw [Metric.mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos hr0]; exact hr1
  have hs_cont : Continuous (fun θ : ℝ ↦ s (circleMap 0 r θ)) :=
    hs.continuousOn.comp_continuous (continuous_circleMap 0 r) hmaps
  have hcont_int_sum : ∀ (t : Finset (Fin K_ord)) (f : Fin K_ord → ℝ → ℂ),
      (∀ k ∈ t, Continuous (f k)) →
      Continuous (fun θ : ℝ ↦ ∑ k ∈ t, f k θ) ∧
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (∑ k ∈ t, f k θ) =
          ∑ k ∈ t, ∫ θ in (0 : ℝ)..(2 * Real.pi), f k θ := by
    intro t f hf
    induction t using Finset.induction with
    | empty => exact ⟨by simpa using (continuous_const : Continuous (fun _ : ℝ ↦ (0 : ℂ))), by simp⟩
    | insert a t ha ih =>
      have hfn : (fun θ : ℝ ↦ ∑ k ∈ insert a t, f k θ) = fun θ : ℝ ↦ f a θ + ∑ k ∈ t, f k θ := by
        ext θ; exact Finset.sum_insert ha
      have hih := ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
      rw [hfn, Finset.sum_insert ha]
      exact ⟨(hf a (Finset.mem_insert_self a t)).add hih.1, by
        rw [intervalIntegral.integral_add
          ((hf a (Finset.mem_insert_self a t)).intervalIntegrable _ _)
          (hih.1.intervalIntegrable _ _), hih.2]⟩
  have hP_cont : Continuous P :=
    (hcont_int_sum Finset.univ _ fun k _ ↦ continuous_const.mul (continuous_exp_mul_I (k.1 : ℂ))).1
  have hdiff_nn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖s (circleMap 0 r θ) - P θ‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦ sq_nonneg _
  have hcross : ∫ θ in (0 : ℝ)..(2 * Real.pi), conj (P θ) * s (circleMap 0 r θ) =
      (2 * Real.pi : ℂ) * ∑ k : Fin K_ord, ((‖c k‖ ^ 2 : ℝ) : ℂ) := by
    rw [show (fun θ : ℝ ↦ conj (P θ) * s (circleMap 0 r θ)) = fun θ : ℝ ↦ ∑ k : Fin K_ord,
          conj (c k) * (s (circleMap 0 r θ) * Complex.exp (-(k.1 : ℂ) * (θ : ℂ) * Complex.I)) by
        ext θ; simp only [P, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_mul, ← Complex.exp_conj, show conj ((k.1 : ℂ) * (θ : ℂ) * Complex.I) =
          -(k.1 : ℂ) * (θ : ℂ) * Complex.I by simp]; ring,
      (hcont_int_sum Finset.univ
        (fun k θ ↦ conj (c k) * (s (circleMap 0 r θ) *
          Complex.exp (-(k.1 : ℂ) * (θ : ℂ) * Complex.I)))
        fun k _ ↦ continuous_const.mul (hs_cont.mul (continuous_exp_mul_I (-(k.1 : ℂ))))).2,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hck : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        s (circleMap 0 r θ) * Complex.exp (-(k.1 : ℂ) * (θ : ℂ) * Complex.I) =
        ((2 * Real.pi : ℝ) : ℂ) * c k := by
      have h := congrArg (((2 * Real.pi : ℝ) : ℂ) * ·)
        (taylorCoeff_eq_circle_integral hs hr0 hr1 k.1)
      rw [mul_inv_cancel_left₀ h2pi_ne] at h; exact h.symm
    rw [hck, ← mul_assoc, mul_comm (conj (c k)) ((2 * Real.pi : ℝ) : ℂ), mul_assoc,
      Complex.conj_mul', Complex.ofReal_pow]; push_cast; rfl
  have hP_sq : ∫ θ in (0 : ℝ)..(2 * Real.pi), ((‖P θ‖ ^ 2 : ℝ) : ℂ) =
      (2 * Real.pi : ℂ) * ∑ k : Fin K_ord, ((‖c k‖ ^ 2 : ℝ) : ℂ) := by
    let g : Fin K_ord → Fin K_ord → ℝ → ℂ := fun j k θ ↦ (c j * conj (c k)) *
      (Complex.exp ((j.1 : ℂ) * (θ : ℂ) * Complex.I) *
        Complex.exp (-(k.1 : ℂ) * (θ : ℂ) * Complex.I))
    have hg : ∀ j k : Fin K_ord, Continuous (g j k) := fun j k ↦ continuous_const.mul
      ((continuous_exp_mul_I (j.1 : ℂ)).mul (continuous_exp_mul_I (-(k.1 : ℂ))))
    rw [show (fun θ : ℝ ↦ ((‖P θ‖ ^ 2 : ℝ) : ℂ)) = fun θ : ℝ ↦ ∑ j : Fin K_ord, ∑ k : Fin K_ord,
          g j k θ by
        ext θ; rw [Complex.ofReal_pow, ← Complex.mul_conj']
        dsimp only [P]; rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_mul, ← Complex.exp_conj, show conj ((k.1 : ℂ) * (θ : ℂ) * Complex.I) =
          -(k.1 : ℂ) * (θ : ℂ) * Complex.I by simp]; dsimp only [g]; ring,
      (hcont_int_sum Finset.univ (fun j θ ↦ ∑ k : Fin K_ord, g j k θ)
        fun j _ ↦ (hcont_int_sum Finset.univ (g j) fun k _ ↦ hg j k).1).2,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(hcont_int_sum Finset.univ (g j) fun k _ ↦ hg j k).2]
    have hterm : ∀ k : Fin K_ord, (∫ θ in (0 : ℝ)..(2 * Real.pi), g j k θ) =
          if j = k then (2 * Real.pi : ℂ) * ((‖c j‖ ^ 2 : ℝ) : ℂ) else 0 := fun k ↦ by
      dsimp only [g]
      rw [intervalIntegral.integral_const_mul, integral_circle_orthogonality j.1 k.1]
      by_cases hjk : j = k
      · subst hjk; simp only [↓reduceIte, Complex.mul_conj', Complex.ofReal_pow]; ring
      · have hne : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h)
        simp [hjk, hne]
    simp_rw [hterm]; simp
  have hcross_re : ∫ θ in (0 : ℝ)..(2 * Real.pi), (conj (P θ) * s (circleMap 0 r θ)).re =
      2 * Real.pi * ∑ k : Fin K_ord, ‖c k‖ ^ 2 := by
    have hre := Complex.reCLM.intervalIntegral_comp_comm
      (((Complex.continuous_conj.comp hP_cont).mul hs_cont).intervalIntegrable (μ := volume) 0
        (2 * Real.pi))
    change ∫ θ in (0 : ℝ)..(2 * Real.pi), (conj (P θ) * s (circleMap 0 r θ)).re =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), conj (P θ) * s (circleMap 0 r θ)).re at hre
    rw [hre, hcross, ← Complex.ofReal_sum,
      show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hP_sq_real : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖P θ‖ ^ 2 =
      2 * Real.pi * ∑ k : Fin K_ord, ‖c k‖ ^ 2 := by
    have hre := congrArg Complex.re hP_sq
    rw [intervalIntegral.integral_ofReal, Complex.ofReal_re, ← Complex.ofReal_sum,
      show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_mul, Complex.ofReal_re] at hre
    exact hre
  have hdiff_eq : (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖s (circleMap 0 r θ) - P θ‖ ^ 2) =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖s (circleMap 0 r θ)‖ ^ 2) -
        2 * Real.pi * ∑ k : Fin K_ord, ‖c k‖ ^ 2 := by
    have hexp : ∀ θ : ℝ, ‖s (circleMap 0 r θ) - P θ‖ ^ 2 =
        ‖s (circleMap 0 r θ)‖ ^ 2 - 2 * (conj (P θ) * s (circleMap 0 r θ)).re + ‖P θ‖ ^ 2 :=
      fun θ ↦ by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub]
        simp [Complex.mul_re]; ring
    have hi1 : IntervalIntegrable (fun θ : ℝ ↦ ‖s (circleMap 0 r θ)‖ ^ 2) volume 0 (2 * Real.pi) :=
      (hs_cont.norm.pow 2).intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun θ : ℝ ↦ 2 * (conj (P θ) * s (circleMap 0 r θ)).re) volume 0 (2 * Real.pi) :=
      (continuous_const.mul (Complex.continuous_re.comp
        ((Complex.continuous_conj.comp hP_cont).mul hs_cont))).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun θ : ℝ ↦ ‖P θ‖ ^ 2) volume 0 (2 * Real.pi) :=
      (hP_cont.norm.pow 2).intervalIntegrable _ _
    simp_rw [hexp]
    rw [intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, hcross_re, hP_sq_real]
    ring
  rw [hdiff_eq] at hdiff_nn
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  rw [show (∑ k : Fin K_ord, r ^ (2 * k.1) * ‖taylorCoeff s k.1‖ ^ 2) = ∑ k : Fin K_ord, ‖c k‖ ^ 2
      from Finset.sum_congr rfl fun k _ ↦ by
        simp only [c, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le, mul_pow,
          ← pow_mul, mul_comm k.1 2],
    circleMeanSq]
  have hmul := mul_le_mul_of_nonneg_left (show 2 * Real.pi * ∑ k : Fin K_ord, ‖c k‖ ^ 2 ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖s (circleMap 0 r θ)‖ ^ 2 by linarith)
    (inv_nonneg.mpr h2pi_pos.le)
  rwa [inv_mul_cancel_left₀ h2pi_pos.ne'] at hmul

/-- **Bergman–Bessel Inequality**: for every weight-`w` holomorphic section
`s : BergmanWeightSection w` and jet order `K_ord : ℕ`,
`∑_{k < K_ord} betaWeight w k * ‖ballJetMap w K_ord s k‖² ≤ bergmanNormSq w s.toFun`. -/
theorem sum_betaWeight_taylorCoeff_le_bergmanNormSq (w K_ord : ℕ) (s : BergmanWeightSection w) :
    ∑ k : Fin K_ord, betaWeight w k.1 * ‖ballJetMap w K_ord s k‖ ^ 2 ≤
      bergmanNormSq w s.toFun := by
  have hterm_int : ∀ k : Fin K_ord,
      IntegrableOn (fun r : ℝ ↦ (2 * r ^ (2 * k.1 + 1) * (1 - r ^ 2) ^ w) *
          ‖ballJetMap w K_ord s k‖ ^ 2) (Set.Ioo (0 : ℝ) 1) := fun k ↦
    ((((continuous_const.mul (continuous_id.pow (2 * k.1 + 1))).mul
      ((continuous_const.sub (continuous_id.pow 2)).pow w)).mul
        continuous_const).continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hsum_int_eq : ∀ t : Finset (Fin K_ord),
      IntegrableOn (fun r : ℝ ↦ ∑ k ∈ t, (2 * r ^ (2 * k.1 + 1) * (1 - r ^ 2) ^ w) *
          ‖ballJetMap w K_ord s k‖ ^ 2) (Set.Ioo (0 : ℝ) 1) ∧
        ∫ r in Set.Ioo (0 : ℝ) 1, (∑ k ∈ t, (2 * r ^ (2 * k.1 + 1) * (1 - r ^ 2) ^ w) *
            ‖ballJetMap w K_ord s k‖ ^ 2) =
          ∑ k ∈ t, betaWeight w k.1 * ‖ballJetMap w K_ord s k‖ ^ 2 := by
    intro t
    induction t using Finset.induction with
    | empty => simp
    | insert a t ha ih =>
      have hfn : (fun r : ℝ ↦ ∑ k ∈ insert a t, (2 * r ^ (2 * k.1 + 1) * (1 - r ^ 2) ^ w) *
            ‖ballJetMap w K_ord s k‖ ^ 2) =
          fun r : ℝ ↦ (2 * r ^ (2 * a.1 + 1) * (1 - r ^ 2) ^ w) * ‖ballJetMap w K_ord s a‖ ^ 2 +
            ∑ k ∈ t, (2 * r ^ (2 * k.1 + 1) * (1 - r ^ 2) ^ w) * ‖ballJetMap w K_ord s k‖ ^ 2 := by
        ext r; exact Finset.sum_insert ha
      rw [hfn, Finset.sum_insert ha]
      refine ⟨(hterm_int a).add ih.1, ?_⟩
      rw [MeasureTheory.integral_add (hterm_int a) ih.1, MeasureTheory.integral_mul_const,
        integral_radial_beta w a.1, ih.2]
  have hsum_int := (hsum_int_eq Finset.univ).1
  have hlhs := (hsum_int_eq Finset.univ).2.symm
  rw [hlhs, bergmanNormSq]
  refine MeasureTheory.setIntegral_mono_on hsum_int s.integrable measurableSet_Ioo fun r hr ↦ ?_
  have hw_nn : 0 ≤ 2 * r * (1 - r ^ 2) ^ w :=
    mul_nonneg (mul_nonneg zero_le_two hr.1.le) (pow_nonneg (by nlinarith [hr.1, hr.2]) w)
  rw [show (∑ k : Fin K_ord, (2 * r ^ (2 * k.1 + 1) * (1 - r ^ 2) ^ w) *
        ‖ballJetMap w K_ord s k‖ ^ 2) =
      (2 * r * (1 - r ^ 2) ^ w) * ∑ k : Fin K_ord, r ^ (2 * k.1) * ‖taylorCoeff s.toFun k.1‖ ^ 2 by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by
          rw [ballJetMap_apply, pow_succ]; ring]
  exact mul_le_mul_of_nonneg_left
    (sum_taylorCoeff_sq_le_circleMeanSq s.differentiableOn hr.1 hr.2 K_ord) hw_nn

end TaylorJetAndBessel

/-! ### 3. Unconditional Exact Operator-Norm Bound and Polydisc Cauchy–Bergman Bridge -/

section OperatorNormAndCauchyBergman

/-- Exact squared operator norm `(K_ord + w)! / ((K_ord - 1)! * w!)` of `ballJetMap w K_ord`. -/
@[expose] noncomputable def jetNormFactor (w K_ord : ℕ) : ℝ :=
  ((K_ord + w).factorial : ℝ) / (((K_ord - 1).factorial * w.factorial : ℕ) : ℝ)

/-- Strict positivity of `jetNormFactor w K_ord`. -/
theorem jetNormFactor_pos (w K_ord : ℕ) : 0 < jetNormFactor w K_ord :=
  div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
    (Nat.cast_pos.mpr (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)))

/-- Reciprocal identity `jetNormFactor w K_ord = (betaWeight w (K_ord - 1))⁻¹` for `1 ≤ K_ord`. -/
theorem jetNormFactor_eq_inv_betaWeight (w : ℕ) {K_ord : ℕ} (hK : 1 ≤ K_ord) :
    jetNormFactor w K_ord = (betaWeight w (K_ord - 1))⁻¹ := by
  rw [jetNormFactor, betaWeight, inv_div, show K_ord - 1 + w + 1 = K_ord + w by omega]

/-- Binomial identity `jetNormFactor w K_ord = K_ord * Nat.choose (K_ord + w) K_ord` for
`1 ≤ K_ord`. -/
theorem jetNormFactor_eq_mul_choose (w : ℕ) {K_ord : ℕ} (hK : 1 ≤ K_ord) :
    jetNormFactor w K_ord = (K_ord : ℝ) * ((Nat.choose (K_ord + w) K_ord : ℕ) : ℝ) := by
  have hch : Nat.choose (K_ord + w) K_ord * (K_ord.factorial * w.factorial) =
      (K_ord + w).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right K_ord w)
    rw [Nat.add_sub_cancel_left] at h; simpa [mul_assoc] using h
  have hd : (((K_ord - 1).factorial * w.factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
  rw [jetNormFactor, div_eq_iff hd]
  have hnat : (K_ord + w).factorial =
      K_ord * Nat.choose (K_ord + w) K_ord * ((K_ord - 1).factorial * w.factorial) := by
    rw [← hch, (Nat.mul_factorial_pred (Nat.ne_of_gt hK)).symm]; ring
  exact_mod_cast hnat

/-- **Unconditional Sharp Operator-Norm Upper Bound for `ballJetMap`**:
for EVERY weight `w : ℕ`, jet order `1 ≤ K_ord`, and section `s : BergmanWeightSection w`,
`jetEuclideanNorm (ballJetMap w K_ord s) ≤ √(jetNormFactor w K_ord) * bergmanNorm w s`. -/
theorem ballJetMap_opNorm_le (w : ℕ) {K_ord : ℕ} (hK : 1 ≤ K_ord) (s : BergmanWeightSection w) :
    jetEuclideanNorm (ballJetMap w K_ord s) ≤
      Real.sqrt (jetNormFactor w K_ord) * bergmanNorm w s := by
  have hmin : betaWeight w (K_ord - 1) * jetEuclideanNormSq (ballJetMap w K_ord s) ≤
      bergmanNormSq w s.toFun := by
    refine le_trans ?_ (sum_betaWeight_taylorCoeff_le_bergmanNormSq w K_ord s)
    rw [jetEuclideanNormSq, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_right (betaWeight_anti w (by omega)) (sq_nonneg _)
  have hbp : 0 < betaWeight w (K_ord - 1) := betaWeight_pos w (K_ord - 1)
  have hsq : jetEuclideanNormSq (ballJetMap w K_ord s) ≤
      jetNormFactor w K_ord * bergmanNormSq w s.toFun := by
    rw [jetNormFactor_eq_inv_betaWeight w hK]
    have hmul := mul_le_mul_of_nonneg_left hmin (inv_nonneg.mpr hbp.le)
    rwa [inv_mul_cancel_left₀ hbp.ne'] at hmul
  rw [jetEuclideanNorm, bergmanNorm, ← Real.sqrt_mul (jetNormFactor_pos w K_ord).le]
  exact Real.sqrt_le_sqrt hsq

/-- **Exact Sharpness / Attainment of `ballJetMap_opNorm_le`**:
for EVERY `w : ℕ` and `1 ≤ K_ord`, the nonzero section `s = monomialSection w (K_ord - 1)` attains
exact equality `jetEuclideanNorm (ballJetMap w K_ord s) = √(jetNormFactor w K_ord) *
bergmanNorm w s`. -/
theorem ballJetMap_opNorm_attained (w : ℕ) {K_ord : ℕ} (hK : 1 ≤ K_ord) :
    let s := monomialSection w (K_ord - 1)
    0 < bergmanNorm w s ∧
      jetEuclideanNorm (ballJetMap w K_ord s) = 1 ∧
      jetEuclideanNorm (ballJetMap w K_ord s) =
        Real.sqrt (jetNormFactor w K_ord) * bergmanNorm w s := by
  intro s
  have hjet : jetEuclideanNorm (ballJetMap w K_ord s) = 1 :=
    jetEuclideanNorm_monomialSection w (by omega)
  refine ⟨bergmanNorm_monomialSection_pos w (K_ord - 1), hjet, ?_⟩
  rw [hjet, bergmanNorm, bergmanNormSq_monomialSection, jetNormFactor_eq_inv_betaWeight w hK,
    Real.sqrt_inv, inv_mul_cancel₀ (Real.sqrt_pos.mpr (betaWeight_pos w (K_ord - 1))).ne']

/-- Elementary binomial entropy bound:
`((Nat.choose (K_ord + w) K_ord : ℕ) : ℝ) ≤ Real.exp w * (1 + K_ord / w)^w` for `1 ≤ w, 1 ≤ K_ord`.
-/
theorem choose_le_exp_mul_one_add_div_pow {w K_ord : ℕ} (hw : 1 ≤ w) (hK : 1 ≤ K_ord) :
    ((Nat.choose (K_ord + w) K_ord : ℕ) : ℝ) ≤
      Real.exp (w : ℝ) * (1 + (K_ord : ℝ) / (w : ℝ)) ^ w := by
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw
  have hK_pos : (0 : ℝ) < (K_ord : ℝ) := Nat.cast_pos.mpr hK
  set x : ℝ := (K_ord : ℝ) / (w : ℝ)
  have hx_pos : 0 < x := div_pos hK_pos hw_pos
  have hbin : ((Nat.choose (K_ord + w) K_ord : ℕ) : ℝ) * x ^ K_ord ≤ (x + 1) ^ (K_ord + w) := by
    rw [add_pow]
    simpa [one_pow, mul_one, mul_comm] using Finset.single_le_sum
      (f := fun m : ℕ ↦ x ^ m * (1 : ℝ) ^ (K_ord + w - m) * ((Nat.choose (K_ord + w) m : ℕ) : ℝ))
      (fun m _ ↦ mul_nonneg (mul_nonneg (pow_nonneg hx_pos.le m) (by positivity))
        (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (by omega : K_ord < K_ord + w + 1))
  have hrew : (x + 1) ^ (K_ord + w) / x ^ K_ord = (1 + (w : ℝ) / (K_ord : ℝ)) ^ K_ord *
      (1 + x) ^ w := by
    rw [pow_add, mul_div_right_comm, ← div_pow]
    congr 1
    · congr 1; dsimp only [x]; field_simp [hw_pos.ne', hK_pos.ne']
    · rw [add_comm]
  have hexp_pow : (1 + (w : ℝ) / (K_ord : ℝ)) ^ K_ord ≤ Real.exp (w : ℝ) := by
    have h1 : 1 + (w : ℝ) / (K_ord : ℝ) ≤ Real.exp ((w : ℝ) / (K_ord : ℝ)) := by
      linarith [Real.add_one_le_exp ((w : ℝ) / (K_ord : ℝ))]
    calc (1 + (w : ℝ) / (K_ord : ℝ)) ^ K_ord
        ≤ (Real.exp ((w : ℝ) / (K_ord : ℝ))) ^ K_ord := pow_le_pow_left₀ (by positivity) h1 K_ord
      _ = Real.exp ((K_ord : ℝ) * ((w : ℝ) / (K_ord : ℝ))) := (Real.exp_nat_mul _ K_ord).symm
      _ = Real.exp (w : ℝ) := by congr 1; field_simp [hK_pos.ne']
  exact ((le_div_iff₀ (pow_pos hx_pos K_ord)).mpr hbin).trans
    (hrew.le.trans (mul_le_mul_of_nonneg_right hexp_pow (pow_nonneg (by positivity) w)))

/-- Explicit normalized logarithmic upper bound for `√(jetNormFactor w K_ord)`. -/
theorem log_sqrt_jetNormFactor_le {w K_ord : ℕ} (hw : 1 ≤ w) (hK : 1 ≤ K_ord) :
    (1 / (w : ℝ)) * Real.log (Real.sqrt (jetNormFactor w K_ord)) ≤
      (1 / 2 : ℝ) * (1 + Real.log (1 + (K_ord : ℝ) / (w : ℝ))) +
        (1 / 2 : ℝ) * (Real.log (1 + (K_ord : ℝ)) / (w : ℝ)) := by
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw
  have hK_pos : (0 : ℝ) < (K_ord : ℝ) := Nat.cast_pos.mpr hK
  have hch_pos : (0 : ℝ) < ((Nat.choose (K_ord + w) K_ord : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right K_ord w))
  have hlog_ch := Real.log_le_log hch_pos (choose_le_exp_mul_one_add_div_pow hw hK)
  rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos (by positivity) w).ne', Real.log_exp,
    Real.log_pow] at hlog_ch
  have hlog_K : Real.log (K_ord : ℝ) ≤ Real.log (1 + (K_ord : ℝ)) :=
    Real.log_le_log hK_pos (by linarith)
  rw [Real.log_sqrt (jetNormFactor_pos w K_ord).le, jetNormFactor_eq_mul_choose w hK,
    Real.log_mul hK_pos.ne' hch_pos.ne']
  have hdiv := div_le_div_of_nonneg_right
    (show Real.log (K_ord : ℝ) + Real.log ((Nat.choose (K_ord + w) K_ord : ℕ) : ℝ) ≤
      (w : ℝ) * (1 + Real.log (1 + (K_ord : ℝ) / (w : ℝ))) + Real.log (1 + (K_ord : ℝ)) by
        linarith)
    hw_pos.le
  rw [add_div, add_div, mul_div_cancel_left₀ _ hw_pos.ne'] at hdiv
  linarith [show (1 / (w : ℝ)) *
      ((Real.log (K_ord : ℝ) + Real.log ((Nat.choose (K_ord + w) K_ord : ℕ) : ℝ)) / 2) =
      (1 / 2 : ℝ) *
        (Real.log (K_ord : ℝ) / (w : ℝ) +
          Real.log ((Nat.choose (K_ord + w) K_ord : ℕ) : ℝ) / (w : ℝ)) by ring]

/-- **Unconditional Polydisc Cauchy–Bergman Logarithmic Operator-Norm Bound** (all open-polydisc
radii `rad σ ∈ [0, 1)`): anchors the normalized logarithmic operator norm of `ballJetMap w K_ord`
directly on `CauchyDerivativeBound.cauchyTaylorRemainder`. -/
theorem ballJetMap_log_opNorm_le_cauchyRemainder.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) {w K_ord : ℕ} (hw : 1 ≤ w) (hK : 1 ≤ K_ord)
    {ν : (E ≃ₐ[ℚ] E) → ℕ} (hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ)
    {rad : (E ≃ₐ[ℚ] E) → ℝ}
    (hrad : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 0 ≤ rad σ ∧ rad σ < 1) :
    (1 / (w : ℝ)) * Real.log (Real.sqrt (jetNormFactor w K_ord)) ≤
      (1 / 2 : ℝ) * (1 + Real.log (1 + (K_ord : ℝ) / (w : ℝ))) +
        (1 / 2 : ℝ) * cauchyTaylorRemainder ιK w K_ord ν rad := by
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw
  have h1 := log_sqrt_jetNormFactor_le hw hK
  have h2 := one_add_log_div_le_cauchyRemainder ιK (K_ord := K_ord) hw hν_pos hrad
  have h3 : Real.log (1 + (K_ord : ℝ)) / (w : ℝ) ≤ (1 + Real.log (1 + (K_ord : ℝ))) / (w : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hw_pos.le
  linarith

/-- **Unconditional Polydisc Cauchy–Bergman Multiplicative Operator-Norm Bound**:
on any compact concentric polydisc `0 ≤ rad σ`, `(rad σ)² ≤ 3 / 4` (`1 ≤ w ≤ K_ord`, `1 ≤ ν σ`),
the concrete jet evaluation operator `ballJetMap w K_ord` unconditionally obeys both
`(1 / w) * log √(jetNormFactor w K_ord) ≤ (9 / 2) * cauchyTaylorRemainder ιK w K_ord ν rad` and
`jetEuclideanNorm (ballJetMap w K_ord s) ≤ exp((9 / 2) * w * cauchyTaylorRemainder) *
bergmanNorm w s` for every `s : BergmanWeightSection w`. -/
theorem ballJetMap_opNorm_le_exp_cauchyRemainder.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) {w K_ord : ℕ} (hw : 1 ≤ w) (hwK : w ≤ K_ord)
    {ν : (E ≃ₐ[ℚ] E) → ℕ} (hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ)
    {rad : (E ≃ₐ[ℚ] E) → ℝ}
    (hrad : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 0 ≤ rad σ ∧ (rad σ) ^ 2 ≤ 3 / 4) :
    (1 / (w : ℝ)) * Real.log (Real.sqrt (jetNormFactor w K_ord)) ≤
        (9 / 2 : ℝ) * cauchyTaylorRemainder ιK w K_ord ν rad ∧
      ∀ s : BergmanWeightSection w,
        jetEuclideanNorm (ballJetMap w K_ord s) ≤
          Real.exp ((9 / 2 : ℝ) * (w : ℝ) * cauchyTaylorRemainder ιK w K_ord ν rad) *
            bergmanNorm w s := by
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw
  have hK : 1 ≤ K_ord := hw.trans hwK
  have hrad_lt1 : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 0 ≤ rad σ ∧ rad σ < 1 := fun σ hσ ↦
    ⟨(hrad σ hσ).1, by nlinarith [(hrad σ hσ).1, (hrad σ hσ).2]⟩
  have hlog_base := ballJetMap_log_opNorm_le_cauchyRemainder ιK hw hK hν_pos hrad_lt1
  have hcard_pos : (0 : ℝ) < ((cmSet ιK).card : ℝ) := Nat.cast_pos.mpr (cmSet_pos ιK)
  have hratio_ge1 : (1 : ℝ) ≤ (K_ord : ℝ) / (w : ℝ) :=
    (one_le_div hw_pos).mpr (Nat.cast_le.mpr hwK)
  have hrem_ge : (1 / 4 : ℝ) * ((K_ord : ℝ) / (w : ℝ)) ≤
      cauchyTaylorRemainder ιK w K_ord ν rad := by
    rw [show cauchyTaylorRemainder ιK w K_ord ν rad = ((cmSet ιK).card : ℝ)⁻¹ *
        ∑ σ ∈ cmSet ιK,
          ((ν σ : ℝ) / (w : ℝ) + (1 - (rad σ) ^ 2) * ((K_ord : ℝ) / (w : ℝ))) *
            bergmanLogWeight (rad σ) by rw [cauchyTaylorRemainder_def]; rfl]
    have hsum : ∑ _σ ∈ cmSet ιK, (1 / 4 : ℝ) * ((K_ord : ℝ) / (w : ℝ)) ≤
        ∑ σ ∈ cmSet ιK,
          ((ν σ : ℝ) / (w : ℝ) + (1 - (rad σ) ^ 2) * ((K_ord : ℝ) / (w : ℝ))) *
            bergmanLogWeight (rad σ) := Finset.sum_le_sum fun σ hσ ↦ by
      have hmem : σ ∈ cmInflatedSubgroup ιK := (mem_cmSet ιK σ).mp hσ
      have hbw := one_le_bergmanLogWeight (hrad σ hmem).1 (hrad_lt1 σ hmem).2
      have h14 : (1 / 4 : ℝ) * ((K_ord : ℝ) / (w : ℝ)) ≤
          (1 - (rad σ) ^ 2) * ((K_ord : ℝ) / (w : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith [(hrad σ hmem).2]) (by positivity)
      exact (mul_one _).symm.trans_le
        (mul_le_mul (by linarith [show (0 : ℝ) ≤ (ν σ : ℝ) / (w : ℝ) by positivity]) hbw
          zero_le_one (by linarith [h14, show (0 : ℝ) ≤ (ν σ : ℝ) / (w : ℝ) by positivity]))
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    exact (inv_mul_cancel_left₀ hcard_pos.ne' _).symm.trans_le
      (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard_pos.le))
  have hln : Real.log (1 + (K_ord : ℝ) / (w : ℝ)) ≤ (K_ord : ℝ) / (w : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + (K_ord : ℝ) / (w : ℝ) by positivity)]
  have hmain_log : (1 / (w : ℝ)) * Real.log (Real.sqrt (jetNormFactor w K_ord)) ≤
      (9 / 2 : ℝ) * cauchyTaylorRemainder ιK w K_ord ν rad := by linarith
  refine ⟨hmain_log, fun s ↦ (ballJetMap_opNorm_le w hK s).trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (bergmanNorm_nonneg w s)
  have hm := mul_le_mul_of_nonneg_left hmain_log hw_pos.le
  have hcancel : (w : ℝ) * ((1 / (w : ℝ)) * Real.log (Real.sqrt (jetNormFactor w K_ord))) =
      Real.log (Real.sqrt (jetNormFactor w K_ord)) := by field_simp [hw_pos.ne']
  rw [hcancel] at hm
  rw [← Real.exp_log (Real.sqrt_pos.mpr (jetNormFactor_pos w K_ord))]
  exact Real.exp_le_exp.mpr (by linarith)

end OperatorNormAndCauchyBergman

/-! ### 4. Holomorphic Ball / `UniversalFamily` Disc Charts and Multi-Place CM-Cycle Jet Operator -/

section BallChartsAndMultiPlaceCm

variable {d : Type} [Fintype d]


/-- Multi-place weight-`w` Bergman–Petersson `L²` norm across the CM reflex places `σ ∈ cmSet ιK`.
-/
@[expose] noncomputable def cmBergmanNorm.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (w : ℕ)
    (S : {σ // σ ∈ cmSet ιK} → BergmanWeightSection w) : ℝ :=
  Real.sqrt (∑ σ : {σ // σ ∈ cmSet ιK}, bergmanNormSq w (S σ).toFun)

/-- Multi-place Hermitian Euclidean jet norm across `σ ∈ cmSet ιK`. -/
@[expose] noncomputable def cmJetEuclideanNorm.{u} {K E : Type u} [Field K] [Field E]
    [NumberField E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (K_ord : ℕ)
    (J : {σ // σ ∈ cmSet ιK} → Fin K_ord → ℂ) : ℝ :=
  Real.sqrt (∑ σ : {σ // σ ∈ cmSet ιK}, jetEuclideanNormSq (J σ))

/-- Multi-place Serre–Tate / Taylor jet evaluation linear map over `cmSet ιK`. -/
@[expose] noncomputable def cmBallJetMap.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (w K_ord : ℕ) :
    ({σ // σ ∈ cmSet ιK} → BergmanWeightSection w) →ₗ[ℂ]
      ({σ // σ ∈ cmSet ιK} → Fin K_ord → ℂ) where
  toFun S σ := ballJetMap w K_ord (S σ)
  map_add' S₁ S₂ := by ext σ k; exact congrFun (map_add (ballJetMap w K_ord) (S₁ σ) (S₂ σ)) k
  map_smul' c S := by ext σ k; exact congrFun (map_smul (ballJetMap w K_ord) c (S σ)) k

/-- Evaluation of `cmBallJetMap`. -/
@[simp] theorem cmBallJetMap_apply.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (w K_ord : ℕ)
    (S : {σ // σ ∈ cmSet ιK} → BergmanWeightSection w) (σ : {σ // σ ∈ cmSet ιK}) :
    cmBallJetMap ιK w K_ord S σ = ballJetMap w K_ord (S σ) := rfl

/-- **Unconditional Multi-Place CM-Cycle Operator-Norm Upper Bound**. -/
theorem cmBallJetMap_opNorm_le.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (w : ℕ) {K_ord : ℕ} (hK : 1 ≤ K_ord)
    (S : {σ // σ ∈ cmSet ιK} → BergmanWeightSection w) :
    cmJetEuclideanNorm ιK K_ord (cmBallJetMap ιK w K_ord S) ≤
      Real.sqrt (jetNormFactor w K_ord) * cmBergmanNorm ιK w S := by
  rw [cmJetEuclideanNorm, cmBergmanNorm, ← Real.sqrt_mul (jetNormFactor_pos w K_ord).le]
  refine Real.sqrt_le_sqrt ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ ↦ ?_
  have hsq := pow_le_pow_left₀ (jetEuclideanNorm_nonneg _) (ballJetMap_opNorm_le w hK (S σ)) 2
  rwa [jetEuclideanNorm_sq, mul_pow, Real.sq_sqrt (jetNormFactor_pos w K_ord).le,
    bergmanNorm_sq] at hsq

/-- **Exact Multi-Place Attainment**: on `fun _ ↦ monomialSection w (K_ord - 1)`,
`cmBallJetMap_opNorm_le` is an exact equality with strictly positive norms. -/
theorem cmBallJetMap_opNorm_attained.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (w : ℕ) {K_ord : ℕ} (hK : 1 ≤ K_ord) :
    let S : {σ // σ ∈ cmSet ιK} → BergmanWeightSection w :=
      fun _ ↦ monomialSection w (K_ord - 1)
    0 < cmBergmanNorm ιK w S ∧
      cmJetEuclideanNorm ιK K_ord (cmBallJetMap ιK w K_ord S) =
        Real.sqrt (jetNormFactor w K_ord) * cmBergmanNorm ιK w S := by
  intro S
  have hcard : 0 < ((cmSet ιK).card : ℝ) := Nat.cast_pos.mpr (cmSet_pos ιK)
  have hberg_sum : (∑ σ : {σ // σ ∈ cmSet ιK}, bergmanNormSq w (S σ).toFun) =
      ((cmSet ιK).card : ℝ) * betaWeight w (K_ord - 1) := by
    simp [S, bergmanNormSq_monomialSection, Finset.sum_const, nsmul_eq_mul]
  have hjet_sum : (∑ σ : {σ // σ ∈ cmSet ιK}, jetEuclideanNormSq (cmBallJetMap ιK w K_ord S σ)) =
      ((cmSet ιK).card : ℝ) := by
    have hpt : ∀ σ : {σ // σ ∈ cmSet ιK}, jetEuclideanNormSq (cmBallJetMap ιK w K_ord S σ) = 1 :=
      fun _ ↦ by
        have h1 := jetEuclideanNorm_monomialSection w (K_ord := K_ord) (m := K_ord - 1) (by omega)
        have hsq := congrArg (· ^ 2) h1
        rw [jetEuclideanNorm_sq, one_pow] at hsq
        exact hsq
    rw [Finset.sum_congr rfl fun σ _ ↦ hpt σ]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hpos : 0 < cmBergmanNorm ιK w S := by
    rw [cmBergmanNorm, hberg_sum]
    exact Real.sqrt_pos.mpr (mul_pos hcard (betaWeight_pos w (K_ord - 1)))
  refine ⟨hpos, ?_⟩
  rw [cmJetEuclideanNorm, cmBergmanNorm, hjet_sum, hberg_sum,
    jetNormFactor_eq_inv_betaWeight w hK, ← Real.sqrt_mul (inv_nonneg.mpr
      (betaWeight_pos w (K_ord - 1)).le)]
  congr 1; field_simp [(betaWeight_pos w (K_ord - 1)).ne']

end BallChartsAndMultiPlaceCm

/-! ### 5. Drop-One Sharpness Counterexamples and Non-Degenerate Realizations -/

section SharpnessCounterexamples

/-- **Drop-One Lowered-Cap Refutation**: every candidate constant `C < √(jetNormFactor w K_ord)`
is refuted by the nonzero section `monomialSection w (K_ord - 1)`. -/
theorem not_ballJetMap_opNorm_le_of_lt (w : ℕ) {K_ord : ℕ} (hK : 1 ≤ K_ord) {C : ℝ}
    (hC : C < Real.sqrt (jetNormFactor w K_ord)) :
    ∃ s : BergmanWeightSection w,
      s ≠ 0 ∧ C * bergmanNorm w s < jetEuclideanNorm (ballJetMap w K_ord s) := by
  refine ⟨monomialSection w (K_ord - 1), fun h0 ↦ ?_, ?_⟩
  · have hpos := bergmanNorm_monomialSection_pos w (K_ord - 1)
    rw [h0, bergmanNorm_zero] at hpos; exact lt_irrefl 0 hpos
  · obtain ⟨hpos, _, heq⟩ := ballJetMap_opNorm_attained w hK
    rw [heq]; exact mul_lt_mul_of_pos_right hC hpos

/-- **Refutation of Any Order-Independent Cap**: for every fixed weight `w` and constant `C`,
there exists `K_ord ≥ 1` and a nonzero section violating `‖Φ_q s‖ ≤ C ‖s‖`. -/
theorem not_uniform_jet_cap_independent_of_order (w : ℕ) (C : ℝ) :
    ∃ (K_ord : ℕ), 1 ≤ K_ord ∧ ∃ s : BergmanWeightSection w,
      s ≠ 0 ∧ C * bergmanNorm w s < jetEuclideanNorm (ballJetMap w K_ord s) := by
  obtain ⟨K_ord, hK_gt⟩ := exists_nat_gt (max C 0 ^ 2)
  have hK1 : 1 ≤ K_ord := Nat.pos_of_ne_zero fun h0 ↦ by
    have h0' : (0 : ℝ) < (K_ord : ℝ) := lt_of_le_of_lt (sq_nonneg _) hK_gt
    simp [h0] at h0'
  have hfac_ge : (K_ord : ℝ) ≤ jetNormFactor w K_ord := by
    rw [jetNormFactor_eq_mul_choose w hK1]
    exact le_mul_of_one_le_right (Nat.cast_nonneg K_ord)
      (Nat.one_le_cast.mpr (Nat.choose_pos (Nat.le_add_right K_ord w)))
  have hC_lt : C < Real.sqrt (jetNormFactor w K_ord) :=
    lt_of_le_of_lt (le_max_left C 0) (by
      rw [← Real.sqrt_sq (le_max_right C 0)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_of_lt_of_le hK_gt hfac_ge))
  exact ⟨K_ord, hK1, not_ballJetMap_opNorm_le_of_lt w hK1 hC_lt⟩

/-- **Drop-One Compactness Counterexample**: dropping ONLY `(rad σ)² ≤ 3 / 4` (while keeping
`1 ≤ w ≤ K_ord`, `1 ≤ ν σ` with `ν = 1`, and open-disc `0 ≤ rad σ < 1` with `rad = √(99 / 100)`)
refutes `ballJetMap_opNorm_le_exp_cauchyRemainder` at `w = K_ord = 100`. -/
theorem not_polydisc_jet_cauchy_bound_of_dropped_compactness.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) :
    let rad : (E ≃ₐ[ℚ] E) → ℝ := fun _ ↦ Real.sqrt (99 / 100)
    (∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ (fun _ ↦ 1) σ) ∧
      (∀ σ, σ ∈ cmInflatedSubgroup ιK → 0 ≤ rad σ ∧ rad σ < 1) ∧
      ∃ s : BergmanWeightSection 100, s ≠ 0 ∧
        Real.exp ((9 / 2 : ℝ) * (100 : ℝ) *
            cauchyTaylorRemainder ιK 100 100 (fun _ ↦ 1) rad) * bergmanNorm 100 s <
          jetEuclideanNorm (ballJetMap 100 100 s) := by
  intro rad
  refine ⟨fun _ _ ↦ le_rfl,
    fun _ _ ↦ ⟨Real.sqrt_nonneg _, (Real.sqrt_lt' one_pos).mpr (by norm_num)⟩,
    not_ballJetMap_opNorm_le_of_lt 100 (by norm_num) ?_⟩
  have hcard_pos : (0 : ℝ) < ((cmSet ιK).card : ℝ) := Nat.cast_pos.mpr (cmSet_pos ιK)
  have hrem : cauchyTaylorRemainder ιK 100 100 (fun _ ↦ 1) rad =
      (2 / 100 : ℝ) * (1 + Real.log 100) := by
    rw [show cauchyTaylorRemainder ιK 100 100 (fun _ ↦ 1) rad = ((cmSet ιK).card : ℝ)⁻¹ *
        ∑ σ ∈ cmSet ιK, (((1 : ℕ) : ℝ) / ((100 : ℕ) : ℝ) +
          (1 - (rad σ) ^ 2) * (((100 : ℕ) : ℝ) / ((100 : ℕ) : ℝ))) * bergmanLogWeight (rad σ) by
        rw [cauchyTaylorRemainder_def]; rfl]
    simp only [rad, Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_pos.ne',
      bergmanLogWeight_def, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 99 / 100), Nat.cast_one,
      Nat.cast_ofNat]
    rw [show (1 : ℝ) - 99 / 100 = (100 : ℝ)⁻¹ by norm_num, Real.log_inv]; ring
  have hlog100 : Real.log 100 < 5 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h5 : (2.7 : ℝ) ^ 5 < (Real.exp 1) ^ 5 :=
      pow_lt_pow_left₀ (lt_trans (by norm_num) Real.exp_one_gt_d9) (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at h5; norm_num at h5 ⊢; linarith
  have hsum_ch : 2 ^ 200 ≤ 201 * Nat.choose 200 100 := by
    calc 2 ^ 200 = ∑ k ∈ Finset.range 201, Nat.choose 200 k := (Nat.sum_range_choose 200).symm
      _ ≤ ∑ _k ∈ Finset.range 201, Nat.choose 200 100 :=
        Finset.sum_le_sum fun k _ ↦ Nat.choose_le_middle k 200
      _ = 201 * Nat.choose 200 100 := by simp
  have hfac_ge : (2 : ℝ) ^ 200 / 3 < jetNormFactor 100 100 := by
    rw [jetNormFactor_eq_mul_choose 100 (by norm_num)]
    have hR : (2 : ℝ) ^ 200 ≤ 201 * ((Nat.choose 200 100 : ℕ) : ℝ) := by exact_mod_cast hsum_ch
    linarith
  have he2 : Real.exp 2 < 8 := by
    have hsq : (Real.exp 1) ^ 2 < (2.72 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ (lt_trans Real.exp_one_lt_d9 (by norm_num)) (Real.exp_pos 1).le (by norm_num)
    rw [← Real.exp_nat_mul] at hsq; norm_num at hsq ⊢; linarith
  have he108 : Real.exp 108 < (2 : ℝ) ^ 200 / 3 := by
    have h54 : (Real.exp 2) ^ 54 < (8 : ℝ) ^ 54 :=
      pow_lt_pow_left₀ he2 (Real.exp_pos 2).le (by norm_num)
    rw [← Real.exp_nat_mul] at h54; norm_num at h54 ⊢; linarith
  rw [Real.lt_sqrt (Real.exp_pos _).le, ← Real.exp_nat_mul]
  have harg : (2 : ℕ) * ((9 / 2 : ℝ) * (100 : ℝ) *
      cauchyTaylorRemainder ιK 100 100 (fun _ ↦ 1) rad) < 108 := by rw [hrem]; push_cast; linarith
  exact (Real.exp_lt_exp.mpr harg).trans (he108.trans hfac_ge)

/-- **Drop-One Jet-Order Counterexample**: dropping ONLY `w ≤ K_ord` (while keeping `1 ≤ w`,
`1 ≤ K_ord`, `1 ≤ ν σ` with `ν = 1`, and compact `0 ≤ rad σ`, `(rad σ)² ≤ 3 / 4` with `rad = 0`)
refutes `ballJetMap_opNorm_le_exp_cauchyRemainder` at `w = 4 * 10 ^ 8, K_ord = 1`. -/
theorem not_polydisc_jet_cauchy_bound_of_small_order.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) :
    (∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ (fun _ ↦ 1) σ) ∧
      (∀ σ, σ ∈ cmInflatedSubgroup ιK → (0 : ℝ) ≤ (fun _ ↦ (0 : ℝ)) σ ∧
        ((fun _ ↦ (0 : ℝ)) σ) ^ 2 ≤ 3 / 4) ∧
      ∃ s : BergmanWeightSection 400000000, s ≠ 0 ∧
        Real.exp ((9 / 2 : ℝ) * (400000000 : ℝ) *
            cauchyTaylorRemainder ιK 400000000 1 (fun _ ↦ 1) (fun _ ↦ 0)) *
            bergmanNorm 400000000 s <
          jetEuclideanNorm (ballJetMap 400000000 1 s) := by
  refine ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ ⟨le_rfl, by norm_num⟩,
    not_ballJetMap_opNorm_le_of_lt 400000000 le_rfl ?_⟩
  have hcard_pos : (0 : ℝ) < ((cmSet ιK).card : ℝ) := Nat.cast_pos.mpr (cmSet_pos ιK)
  have hrem : cauchyTaylorRemainder ιK 400000000 1 (fun _ ↦ 1) (fun _ ↦ 0) =
      (2 : ℝ) / 400000000 := by
    rw [show cauchyTaylorRemainder ιK 400000000 1 (fun _ ↦ 1) (fun _ ↦ 0) =
        ((cmSet ιK).card : ℝ)⁻¹ * ∑ _σ ∈ cmSet ιK, (((1 : ℕ) : ℝ) / ((400000000 : ℕ) : ℝ) +
          (1 - (0 : ℝ) ^ 2) * (((1 : ℕ) : ℝ) / ((400000000 : ℕ) : ℝ))) * bergmanLogWeight 0 by
        rw [cauchyTaylorRemainder_def]; rfl]
    simp only [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_pos.ne',
      bergmanLogWeight_def, Nat.cast_one, Nat.cast_ofNat]; norm_num
  have hfac : jetNormFactor 400000000 1 = 400000001 := by
    rw [jetNormFactor_eq_mul_choose 400000000 le_rfl, Nat.choose_one_right]; norm_num
  rw [hrem, hfac, Real.lt_sqrt (Real.exp_pos _).le, ← Real.exp_nat_mul]
  have he18 : Real.exp 18 < (3 : ℝ) ^ 18 := by
    have h1 : (Real.exp 1) ^ 18 < (3 : ℝ) ^ 18 :=
      pow_lt_pow_left₀ (lt_trans Real.exp_one_lt_d9 (by norm_num)) (Real.exp_pos 1).le (by norm_num)
    rwa [← Real.exp_nat_mul, show ((18 : ℕ) : ℝ) * 1 = 18 by norm_num] at h1
  have harg : (2 : ℕ) * ((9 / 2 : ℝ) * 400000000 * (2 / 400000000)) = 18 := by norm_num
  rw [harg]; norm_num at he18 ⊢; linarith

private example :
    let s := monomialSection 2 2
    s ≠ 0 ∧ ballJetMap 2 3 s ⟨2, by norm_num⟩ = 1 ∧ jetNormFactor 2 3 = 30 ∧
      bergmanNormSq 2 s.toFun = 1 / 30 ∧
      jetEuclideanNorm (ballJetMap 2 3 s) = Real.sqrt 30 * bergmanNorm 2 s := by
  intro s
  have hfac : jetNormFactor 2 3 = 30 := by rw [jetNormFactor]; norm_num [Nat.factorial]
  obtain ⟨_, _, heq⟩ := ballJetMap_opNorm_attained 2 (K_ord := 3) (by norm_num)
  have hval : ballJetMap 2 3 s ⟨2, by norm_num⟩ = 1 := by
    change ballJetMap 2 3 (monomialSection 2 2) ⟨2, by norm_num⟩ = 1
    rw [ballJetMap_monomialSection]; simp
  refine ⟨fun h0 ↦ ?_, hval, hfac,
    by rw [bergmanNormSq_monomialSection, betaWeight]; norm_num [Nat.factorial],
    by simpa [s, hfac] using heq⟩
  have hpos : 0 < bergmanNorm 2 s := bergmanNorm_monomialSection_pos 2 2
  rw [h0, bergmanNorm_zero] at hpos; exact lt_irrefl 0 hpos


end SharpnessCounterexamples

end PaperLib.UnitaryPEL.BallJetNorm
