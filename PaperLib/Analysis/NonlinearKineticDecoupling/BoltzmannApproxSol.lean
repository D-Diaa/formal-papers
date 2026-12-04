module

public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannApproxDuhamel

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Regularized Damped Boltzmann Approximations, Conservation Laws, and Exact $H$-Identity

Global strictly positive regularized mild solutions to the truncated, four-fold symmetric damped
Boltzmann equation for arbitrary DiPerna–Lions initial data, satisfying exact mass, momentum,
kinetic energy, and Galilean second-moment conservation laws, the exact Boltzmann $H$-identity,
weighted collision integrability, and strong $L^1$ continuity in time.

## Main declarations

- `MeasureTheory.exists_damped_boltzmann_approx_seq`: existence of the full damped Boltzmann
  approximation sequence with all conservation, $H$-identity, and continuity properties.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal RealInnerProductSpace

namespace MeasureTheory

section GlobalDampedConservation

variable {d : ℕ}

private lemma galilean_weight_le_vel (s : ℝ) (y v : EuclideanSpace ℝ (Fin d)) :
    1 + ‖y - s • v‖ ^ 2 + ‖v‖ ^ 2 ≤ (2 * ‖y‖ ^ 2 + 2 * s ^ 2 + 2) * (1 + ‖v‖ ^ 2) := by
  have htri : ‖y - s • v‖ ≤ ‖y‖ + |s| * ‖v‖ := by
    calc ‖y - s • v‖ ≤ ‖y‖ + ‖s • v‖ := norm_sub_le _ _
      _ = ‖y‖ + |s| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
  have hsq : ‖y - s • v‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 + 2 * s ^ 2 * ‖v‖ ^ 2 := by
    have ha : ‖y - s • v‖ ^ 2 ≤ (‖y‖ + |s| * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hb : (|s| * ‖v‖) ^ 2 = s ^ 2 * ‖v‖ ^ 2 := by rw [mul_pow, sq_abs]
    nlinarith [sq_nonneg (‖y‖ - |s| * ‖v‖)]
  nlinarith [sq_nonneg ‖y‖, sq_nonneg s, sq_nonneg ‖v‖]

private lemma integral_galilean_mul_abs_dampedCollisionOp_le
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (n : ℕ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) (hg_nn : ∀ v, 0 ≤ g v)
    (hg_quad : Integrable (fun v ↦ (1 + ‖v‖ ^ 2) * g v) volume)
    (s : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun v ↦ (1 + ‖y - s • v‖ ^ 2 + ‖v‖ ^ 2) * |dampedCollisionOp B n g v|) volume ∧
    (∫ v, (1 + ‖y - s • v‖ ^ 2 + ‖v‖ ^ 2) * |dampedCollisionOp B n g v|) ≤
      2 * dampedRateConst d n * ∫ v, (1 + ‖y - s • v‖ ^ 2 + ‖v‖ ^ 2) * g v := by
  have hw_le : ∀ v : EuclideanSpace ℝ (Fin d),
      1 + ‖y - s • v‖ ^ 2 + ‖v‖ ^ 2 ≤ (2 * ‖y‖ ^ 2 + 2 * s ^ 2 + 2) * (1 + ‖v‖ ^ 2) :=
    galilean_weight_le_vel s y
  have hφ_m : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖y - s • v‖ ^ 2 + ‖v‖ ^ 2) :=
    (by fun_prop : Continuous _).measurable
  obtain ⟨hGp, hLp, hQp⟩ := integrable_dampedCollisionOp_mul_of_quad_bound hB n hg hg_nn hφ_m
    hg_quad (by positivity : 0 ≤ 2 * ‖y‖ ^ 2 + 2 * s ^ 2 + 2)
    (fun v ↦ by rw [abs_of_nonneg (by positivity)]; exact hw_le v)
  have hQ1_int := (integrable_dampedCollisionOp_mul_of_quad_bound hB n hg hg_nn measurable_const
    hg_quad zero_le_one (fun v ↦ by rw [abs_one]; nlinarith [sq_nonneg ‖v‖])).2.2
  have hQ2_int := (integrable_dampedCollisionOp_mul_of_quad_bound hB n hg hg_nn
    (by fun_prop : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦
      ‖y - s • v‖ ^ 2 + ‖v‖ ^ 2)).measurable hg_quad
    (by positivity : 0 ≤ 2 * ‖y‖ ^ 2 + 2 * s ^ 2 + 2)
    (fun v ↦ by rw [abs_of_nonneg (by positivity)]; linarith [hw_le v])).2.2
  have hQ_zero : (∫ v, dampedCollisionOp B n g v * (1 + ‖y - s • v‖ ^ 2 + ‖v‖ ^ 2)) = 0 := by
    have hEq : (fun v ↦ dampedCollisionOp B n g v * (1 + ‖y - s • v‖ ^ 2 + ‖v‖ ^ 2)) =
        fun v ↦ dampedCollisionOp B n g v * 1 +
          dampedCollisionOp B n g v * (‖y - s • v‖ ^ 2 + ‖v‖ ^ 2) := by ext v; ring
    rw [hEq, integral_add hQ1_int hQ2_int,
      integral_dampedCollisionOp_mul_const hB n hg hg_nn hg_quad 1,
      integral_dampedCollisionOp_mul_galilean hB n hg hg_nn hg_quad s y, add_zero]
  have hG_eq_L : (∫ v, dampedCollisionGainOp B n g v * (1 + ‖y - s • v‖ ^ 2 + ‖v‖ ^ 2)) =
      ∫ v, dampedCollisionLossOp B n g v * (1 + ‖y - s • v‖ ^ 2 + ‖v‖ ^ 2) := by
    have hsub : (∫ v, dampedCollisionGainOp B n g v * (1 + ‖y - s • v‖ ^ 2 + ‖v‖ ^ 2)) -
        (∫ v, dampedCollisionLossOp B n g v * (1 + ‖y - s • v‖ ^ 2 + ‖v‖ ^ 2)) = 0 := by
      rw [← integral_sub hGp hLp]
      simpa only [← sub_mul, ← dampedCollisionOp_apply] using hQ_zero
    linarith
  have habs_int : Integrable (fun v ↦ (1 + ‖y - s • v‖ ^ 2 + ‖v‖ ^ 2) *
      |dampedCollisionOp B n g v|) volume :=
    hQp.norm.congr (Eventually.of_forall fun v ↦ by
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, mul_comm, abs_of_nonneg (by positivity)])
  have hwg_int : Integrable (fun v ↦ (1 + ‖y - s • v‖ ^ 2 + ‖v‖ ^ 2) * g v) volume :=
    (hg_quad.const_mul (2 * ‖y‖ ^ 2 + 2 * s ^ 2 + 2)).mono'
      (hφ_m.mul hg).aestronglyMeasurable (Eventually.of_forall fun v ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hg_nn v)), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hw_le v) (hg_nn v))
  refine ⟨habs_int, ?_⟩
  have hle_sum : (∫ v, (1 + ‖y - s • v‖ ^ 2 + ‖v‖ ^ 2) * |dampedCollisionOp B n g v|) ≤
      ∫ v, (dampedCollisionGainOp B n g v * (1 + ‖y - s • v‖ ^ 2 + ‖v‖ ^ 2) +
        dampedCollisionLossOp B n g v * (1 + ‖y - s • v‖ ^ 2 + ‖v‖ ^ 2)) :=
    integral_mono habs_int (hGp.add hLp) fun v ↦ by
      have hGnn := dampedCollisionGainOp_nonneg hB.nonneg n hg_nn v
      have hLnn : 0 ≤ dampedCollisionLossOp B n g v :=
        mul_nonneg (hg_nn v) (dampedCollisionLossFreq_nonneg hB.nonneg n hg_nn v)
      have habs : |dampedCollisionOp B n g v| ≤
          dampedCollisionGainOp B n g v + dampedCollisionLossOp B n g v := by
        rw [dampedCollisionOp_apply]
        exact (abs_sub _ _).trans (by rw [abs_of_nonneg hGnn, abs_of_nonneg hLnn])
      nlinarith [sq_nonneg ‖y - s • v‖, sq_nonneg ‖v‖]
  have hL_le : (∫ v, dampedCollisionLossOp B n g v * (1 + ‖y - s • v‖ ^ 2 + ‖v‖ ^ 2)) ≤
      dampedRateConst d n * ∫ v, (1 + ‖y - s • v‖ ^ 2 + ‖v‖ ^ 2) * g v := by
    rw [← integral_const_mul]
    refine integral_mono hLp (hwg_int.const_mul _) fun v ↦ ?_
    have hfreq := dampedCollisionLossFreq_le hB n hg hg_nn v
    rw [dampedCollisionLossOp_apply]
    have hmul : g v * dampedCollisionLossFreq B n g v ≤ dampedRateConst d n * g v := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hfreq (hg_nn v)
    calc g v * dampedCollisionLossFreq B n g v * (1 + ‖y - s • v‖ ^ 2 + ‖v‖ ^ 2)
        ≤ (dampedRateConst d n * g v) * (1 + ‖y - s • v‖ ^ 2 + ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = dampedRateConst d n * ((1 + ‖y - s • v‖ ^ 2 + ‖v‖ ^ 2) * g v) := by ring
  rw [integral_add hGp hLp, hG_eq_L] at hle_sum
  linarith

private lemma measurable_dampedCollisionOp_param3
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : Measurable (Function.uncurry B)) (n : ℕ)
    {G : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      G q.1 q.2.1 q.2.2)) :
    Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      dampedCollisionOp B n (G q.1 q.2.1) q.2.2) :=
  (measurable_dampedCollisionOp_param hB n hG).2.2

private lemma measurable_dampedCollisionOp_at
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : Measurable (Function.uncurry B)) (n : ℕ)
    {G : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      G q.1 q.2.1 q.2.2)) (s : ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      dampedCollisionOp B n (G s p.1) p.2) := by
  have h1 : Measurable ((fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      dampedCollisionOp B n (G q.1 q.2.1) q.2.2) ∘ (fun p ↦ (s, p))) :=
    (measurable_dampedCollisionOp_param3 hB n hG).comp
      (measurable_const.prodMk measurable_id)
  have h2 : ((fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      dampedCollisionOp B n (G q.1 q.2.1) q.2.2) ∘ (fun p ↦ (s, p))) =
      fun p ↦ dampedCollisionOp B n (G s p.1) p.2 := by
    ext p; simp only [Function.comp_apply]
  rwa [h2] at h1

private lemma lintegral_vel_galilean_mul_abs_dampedCollisionOp_le
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (n : ℕ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_m : Measurable g) (hg_nn : ∀ v, 0 ≤ g v)
    {M : ℝ} (hg_hi : ∀ v, g v ≤ M * Real.exp (-‖v‖))
    (s : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    (∫⁻ v : EuclideanSpace ℝ (Fin d), ENNReal.ofReal ((1 + ‖y - s • v‖ ^ 2 + ‖v‖ ^ 2) *
      |dampedCollisionOp B n g v|)) ≤
    ∫⁻ v : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (2 * dampedRateConst d n *
      ((1 + ‖y - s • v‖ ^ 2 + ‖v‖ ^ 2) * g v)) := by
  have hg_quad : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖v‖ ^ 2) * g v) volume :=
    ((integrable_quad_mul_exp_neg_norm d).const_mul M).mono'
      (((by fun_prop : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦
        1 + ‖v‖ ^ 2)).measurable.mul hg_m).aestronglyMeasurable)
      (Eventually.of_forall fun v ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hg_nn v))]
        calc (1 + ‖v‖ ^ 2) * g v
            ≤ (1 + ‖v‖ ^ 2) * (M * Real.exp (-‖v‖)) :=
              mul_le_mul_of_nonneg_left (hg_hi v) (by positivity)
          _ = M * ((1 + ‖v‖ ^ 2) * Real.exp (-‖v‖)) := by ring)
  obtain ⟨habs_int, habs_le⟩ :=
    integral_galilean_mul_abs_dampedCollisionOp_le hB n hg_m hg_nn hg_quad s y
  have hwg_int : Integrable (fun v ↦ (1 + ‖y - s • v‖ ^ 2 + ‖v‖ ^ 2) * g v) volume :=
    (hg_quad.const_mul (2 * ‖y‖ ^ 2 + 2 * s ^ 2 + 2)).mono'
      (((by fun_prop : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦
        1 + ‖y - s • v‖ ^ 2 + ‖v‖ ^ 2)).measurable.mul hg_m).aestronglyMeasurable)
      (Eventually.of_forall fun v ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hg_nn v)), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (galilean_weight_le_vel s y v) (hg_nn v))
  have hlam := dampedRateConst_nonneg d n
  rw [← ofReal_integral_eq_lintegral_ofReal habs_int
        (Eventually.of_forall fun _ ↦ by positivity),
      ← ofReal_integral_eq_lintegral_ofReal (hwg_int.const_mul (2 * dampedRateConst d n))
        (Eventually.of_forall fun v ↦ mul_nonneg (by positivity)
          (mul_nonneg (by positivity) (hg_nn v))),
      integral_const_mul]
  exact ENNReal.ofReal_le_ofReal habs_le

private lemma lintegral_galilean_mul_abs_dampedCollisionOp_slice
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (n : ℕ)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_meas : Measurable (Function.uncurry u))
    (hu_nn : ∀ x v, 0 ≤ u x v)
    {M : ℝ} (hu_hi : ∀ x v, u x v ≤ M * Real.exp (-‖v‖))
    (hu_quad : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * u p.1 p.2) volume)
    (s t : ℝ) (hs0 : 0 ≤ s) (hst : s ≤ t) :
    (∫⁻ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal ((1 + ‖p.1 - s • p.2‖ ^ 2 + ‖p.2‖ ^ 2) *
        |dampedCollisionOp B n (u p.1) p.2|)) ≤
    ENNReal.ofReal (2 * dampedRateConst d n * ((2 + 2 * t ^ 2) *
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * u p.1 p.2)) := by
  have hGu : Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      u q.2.1 q.2.2) := hu_meas.comp measurable_snd
  have hQ_s : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      dampedCollisionOp B n (u p.1) p.2) :=
    measurable_dampedCollisionOp_at hB.measurable n (G := fun _ ↦ u) hGu 0
  have hw_m : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      1 + ‖p.1 - s • p.2‖ ^ 2 + ‖p.2‖ ^ 2) :=
    (by fun_prop : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      1 + ‖p.1 - s • p.2‖ ^ 2 + ‖p.2‖ ^ 2)).measurable
  have hms : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖p.1 - s • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * |dampedCollisionOp B n (u p.1) p.2|) :=
    hw_m.mul (continuous_abs.measurable.comp hQ_s)
  have hsq : s ^ 2 ≤ t ^ 2 := by nlinarith
  have hgal_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖p.1 - s • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * u p.1 p.2) volume :=
    (hu_quad.const_mul (2 + 2 * t ^ 2)).mono' (hw_m.mul hu_meas).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hu_nn p.1 p.2)), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          ((galilean_weight_le_quad s p.1 p.2).trans
            (mul_le_mul_of_nonneg_right (by linarith) (by positivity))) (hu_nn p.1 p.2))
  have hgal_le : (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (1 + ‖p.1 - s • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * u p.1 p.2) ≤
      (2 + 2 * t ^ 2) * ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * u p.1 p.2 := by
    rw [← integral_const_mul]
    refine integral_mono hgal_int (hu_quad.const_mul _) fun p ↦ ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((galilean_weight_le_quad s p.1 p.2).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))) (hu_nn p.1 p.2)
  have hlam := dampedRateConst_nonneg d n
  have hm_rhs : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      2 * dampedRateConst d n * ((1 + ‖p.1 - s • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * u p.1 p.2)) :=
    measurable_const.mul (hw_m.mul hu_meas)
  rw [Measure.volume_eq_prod, lintegral_prod _ hms.ennreal_ofReal.aemeasurable]
  have h1 : (∫⁻ y : EuclideanSpace ℝ (Fin d), ∫⁻ v : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal ((1 + ‖y - s • v‖ ^ 2 + ‖v‖ ^ 2) * |dampedCollisionOp B n (u y) v|)) ≤
      ∫⁻ y : EuclideanSpace ℝ (Fin d), ∫⁻ v : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (2 * dampedRateConst d n * ((1 + ‖y - s • v‖ ^ 2 + ‖v‖ ^ 2) * u y v)) :=
    lintegral_mono fun y ↦ lintegral_vel_galilean_mul_abs_dampedCollisionOp_le hB n
      (hu_meas.comp (measurable_const.prodMk measurable_id)) (hu_nn y) (hu_hi y) s y
  have h2 : (∫⁻ y : EuclideanSpace ℝ (Fin d), ∫⁻ v : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (2 * dampedRateConst d n * ((1 + ‖y - s • v‖ ^ 2 + ‖v‖ ^ 2) * u y v))) =
      ENNReal.ofReal (2 * dampedRateConst d n *
        ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (1 + ‖p.1 - s • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * u p.1 p.2) := by
    rw [← lintegral_prod _ hm_rhs.ennreal_ofReal.aemeasurable, ← Measure.volume_eq_prod,
      ← ofReal_integral_eq_lintegral_ofReal (hgal_int.const_mul (2 * dampedRateConst d n))
        (Eventually.of_forall fun p ↦ mul_nonneg (by positivity)
          (mul_nonneg (by positivity) (hu_nn p.1 p.2))), integral_const_mul]
  exact h1.trans (h2.trans_le
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hgal_le (by positivity))))

private lemma integrable_galilean_mul_abs_dampedCollisionOp_global
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (n : ℕ)
    {g₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg₀_meas : Measurable (Function.uncurry g₀))
    (hg₀_nn : ∀ x v, 0 ≤ g₀ x v)
    {M₀ : ℝ} (hM₀_nn : 0 ≤ M₀) (hg₀_hi : ∀ x v, g₀ x v ≤ M₀ * Real.exp (-‖v‖))
    (hg₀_quad : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * g₀ p.1 p.2) volume)
    (t : ℝ) :
    let f := dampedGlobalSol B n g₀
    (∀ s ∈ Set.Icc (0 : ℝ) t,
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖p.1 - s • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * |dampedCollisionOp B n (f s p.1) p.2|) volume ∧
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * |dampedCollisionOp B n (f s (p.1 + s • p.2)) p.2|) volume) ∧
    Integrable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        (1 + ‖q.2.1 - q.1 • q.2.2‖ ^ 2 + ‖q.2.2‖ ^ 2) *
          |dampedCollisionOp B n (f q.1 q.2.1) q.2.2|)
      ((volume.restrict (Set.Ioc 0 t)).prod volume) ∧
    Integrable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        (1 + ‖q.2.1‖ ^ 2 + ‖q.2.2‖ ^ 2) *
          |dampedCollisionOp B n (f q.1 (q.2.1 + q.1 • q.2.2)) q.2.2|)
      ((volume.restrict (Set.Ioc 0 t)).prod volume) ∧
    (∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Set.Icc (0 : ℝ) t,
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * |dampedCollisionOp B n (f s (p.1 + s • p.2)) p.2|) ≤ K) := by
  set f := dampedGlobalSol B n g₀
  set lam := dampedRateConst d n
  set T := dampedStepLen d n
  set E₀ := ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
    (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * g₀ p.1 p.2
  have hT : 0 < T := dampedStepLen_pos d n
  have hlam : 0 ≤ lam := dampedRateConst_nonneg d n
  have hE₀_nn : 0 ≤ E₀ := integral_nonneg fun p ↦ mul_nonneg (by positivity) (hg₀_nn p.1 p.2)
  obtain ⟨hf_meas, _, hf_lo, hf_bounds, _⟩ :=
    dampedGlobalSol_basic hB n hg₀_meas hg₀_nn hM₀_nn hg₀_hi hg₀_quad
  have hf_nn : ∀ s ≥ 0, ∀ x v, 0 ≤ f s x v := fun s hs x v ↦
    le_trans (mul_nonneg (Real.exp_pos _).le (hg₀_nn _ _)) (hf_lo s hs x v)
  have hQ_meas := measurable_dampedCollisionOp_param3 hB.measurable n hf_meas
  set m : ℕ := Nat.floor (t / T)
  have htm : t ≤ ((m + 1 : ℕ) : ℝ) * T :=
    ((div_lt_iff₀ hT).mp (by simpa [Nat.cast_add] using Nat.lt_floor_add_one (t / T))).le
  set K : ℝ := 2 * lam * ((2 + 2 * t ^ 2) * ((2 + 2 * T ^ 2) ^ (m + 1) * E₀))
  have hK_nn : 0 ≤ K := by positivity
  have hslice_lint : ∀ s ∈ Set.Icc (0 : ℝ) t,
      (∫⁻ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal ((1 + ‖p.1 - s • p.2‖ ^ 2 + ‖p.2‖ ^ 2) *
          |dampedCollisionOp B n (f s p.1) p.2|)) ≤ ENNReal.ofReal K := by
    intro s hs
    have hs_m : s ∈ Set.Icc (0 : ℝ) (((m + 1 : ℕ) : ℝ) * T) := ⟨hs.1, hs.2.trans htm⟩
    obtain ⟨hhi_s, hquad_s, hint_s⟩ := hf_bounds m s hs_m
    have hfs_m : Measurable (Function.uncurry (f s)) :=
      hf_meas.comp (measurable_const (a := s).prodMk measurable_id)
    have h1 := lintegral_galilean_mul_abs_dampedCollisionOp_slice hB n hfs_m (hf_nn s hs.1)
      hhi_s hquad_s s t hs.1 hs.2
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hint_s (by positivity)) (by positivity)
  have hslice_int : ∀ s ∈ Set.Icc (0 : ℝ) t,
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖p.1 - s • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * |dampedCollisionOp B n (f s p.1) p.2|) volume ∧
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * |dampedCollisionOp B n (f s (p.1 + s • p.2)) p.2|) volume ∧
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * |dampedCollisionOp B n (f s (p.1 + s • p.2)) p.2|) ≤ K := by
    intro s hs
    have hms : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖p.1 - s • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * |dampedCollisionOp B n (f s p.1) p.2|) :=
      ((by fun_prop : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        1 + ‖p.1 - s • p.2‖ ^ 2 + ‖p.2‖ ^ 2)).measurable).mul
        (continuous_abs.measurable.comp (measurable_dampedCollisionOp_at hB.measurable n hf_meas s))
    have h1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖p.1 - s • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * |dampedCollisionOp B n (f s p.1) p.2|) volume := by
      refine ⟨hms.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hcongr : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ‖(1 + ‖p.1 - s • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * |dampedCollisionOp B n (f s p.1) p.2|‖ₑ) =
          fun p ↦ ENNReal.ofReal ((1 + ‖p.1 - s • p.2‖ ^ 2 + ‖p.2‖ ^ 2) *
            |dampedCollisionOp B n (f s p.1) p.2|) := by
        ext p; exact Real.eNorm_eq_ofReal (by positivity)
      rw [hcongr]; exact lt_of_le_of_lt (hslice_lint s hs) ENNReal.ofReal_lt_top
    have h2 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * |dampedCollisionOp B n (f s (p.1 + s • p.2)) p.2|) volume :=
      ((integrable_phaseShear_iff s (fun p ↦ (1 + ‖p.1 - s • p.2‖ ^ 2 + ‖p.2‖ ^ 2) *
        |dampedCollisionOp B n (f s p.1) p.2|)).mpr h1).congr (Eventually.of_forall fun p ↦ by
        simp only [add_sub_cancel_right])
    have hle : (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * |dampedCollisionOp B n (f s (p.1 + s • p.2)) p.2|) ≤ K := by
      have hEq : (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * |dampedCollisionOp B n (f s (p.1 + s • p.2)) p.2|) =
          ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            (1 + ‖p.1 - s • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * |dampedCollisionOp B n (f s p.1) p.2| := by
        rw [← integral_phaseShear_eq s (fun p ↦ (1 + ‖p.1 - s • p.2‖ ^ 2 + ‖p.2‖ ^ 2) *
          |dampedCollisionOp B n (f s p.1) p.2|)]
        congr 1; ext p; simp only [add_sub_cancel_right]
      rw [hEq, ← ENNReal.ofReal_le_ofReal_iff hK_nn,
        ofReal_integral_eq_lintegral_ofReal h1 (Eventually.of_forall fun _ ↦ by positivity)]
      exact hslice_lint s hs
    exact ⟨h1, h2, hle⟩
  have hjoint_eul : Integrable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      (1 + ‖q.2.1 - q.1 • q.2.2‖ ^ 2 + ‖q.2.2‖ ^ 2) *
        |dampedCollisionOp B n (f q.1 q.2.1) q.2.2|)
      ((volume.restrict (Set.Ioc 0 t)).prod volume) := by
    have hm : Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        (1 + ‖q.2.1 - q.1 • q.2.2‖ ^ 2 + ‖q.2.2‖ ^ 2) *
          |dampedCollisionOp B n (f q.1 q.2.1) q.2.2|) :=
      ((by fun_prop : Continuous (fun q : ℝ × (EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)) ↦ 1 + ‖q.2.1 - q.1 • q.2.2‖ ^ 2 + ‖q.2.2‖ ^ 2)).measurable).mul
        (continuous_abs.measurable.comp hQ_meas)
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hcongr : (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        ‖(1 + ‖q.2.1 - q.1 • q.2.2‖ ^ 2 + ‖q.2.2‖ ^ 2) *
          |dampedCollisionOp B n (f q.1 q.2.1) q.2.2|‖ₑ) =
        fun q ↦ ENNReal.ofReal ((1 + ‖q.2.1 - q.1 • q.2.2‖ ^ 2 + ‖q.2.2‖ ^ 2) *
          |dampedCollisionOp B n (f q.1 q.2.1) q.2.2|) := by
      ext q; exact Real.eNorm_eq_ofReal (by positivity)
    rw [hcongr, lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
    calc (∫⁻ s in Set.Ioc (0 : ℝ) t,
            ∫⁻ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
              ENNReal.ofReal ((1 + ‖p.1 - s • p.2‖ ^ 2 + ‖p.2‖ ^ 2) *
                |dampedCollisionOp B n (f s p.1) p.2|))
        ≤ ∫⁻ _s in Set.Ioc (0 : ℝ) t, ENNReal.ofReal K :=
          lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
            hslice_lint s (Set.Ioc_subset_Icc_self hs))
      _ = ENNReal.ofReal K * volume (Set.Ioc (0 : ℝ) t) := setLIntegral_const _ _
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_Ioc_lt_top (a := (0 : ℝ)) (b := t))
  have hjoint_char : Integrable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      (1 + ‖q.2.1‖ ^ 2 + ‖q.2.2‖ ^ 2) *
        |dampedCollisionOp B n (f q.1 (q.2.1 + q.1 • q.2.2)) q.2.2|)
      ((volume.restrict (Set.Ioc 0 t)).prod volume) := by
    have hm : Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        (1 + ‖q.2.1‖ ^ 2 + ‖q.2.2‖ ^ 2) *
          |dampedCollisionOp B n (f q.1 (q.2.1 + q.1 • q.2.2)) q.2.2|) :=
      ((by fun_prop : Continuous (fun q : ℝ × (EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)) ↦ 1 + ‖q.2.1‖ ^ 2 + ‖q.2.2‖ ^ 2)).measurable).mul
        (continuous_abs.measurable.comp
          (hQ_meas.comp (by fun_prop : Continuous (fun q : ℝ × (EuclideanSpace ℝ (Fin d) ×
            EuclideanSpace ℝ (Fin d)) ↦ (q.1, (q.2.1 + q.1 • q.2.2, q.2.2)))).measurable))
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hcongr : (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        ‖(1 + ‖q.2.1‖ ^ 2 + ‖q.2.2‖ ^ 2) *
          |dampedCollisionOp B n (f q.1 (q.2.1 + q.1 • q.2.2)) q.2.2|‖ₑ) =
        fun q ↦ ENNReal.ofReal ((1 + ‖q.2.1‖ ^ 2 + ‖q.2.2‖ ^ 2) *
          |dampedCollisionOp B n (f q.1 (q.2.1 + q.1 • q.2.2)) q.2.2|) := by
      ext q; exact Real.eNorm_eq_ofReal (by positivity)
    rw [hcongr, lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
    have hslice_char : ∀ s ∈ Set.Ioc (0 : ℝ) t,
        (∫⁻ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal ((1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) *
            |dampedCollisionOp B n (f s (p.1 + s • p.2)) p.2|)) ≤
        ENNReal.ofReal K := fun s hs ↦ by
      have hmp := measurePreserving_phaseShear (d := d) s
      have hEq : (∫⁻ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal ((1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) *
              |dampedCollisionOp B n (f s (p.1 + s • p.2)) p.2|)) =
          ∫⁻ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal ((1 + ‖p.1 - s • p.2‖ ^ 2 + ‖p.2‖ ^ 2) *
              |dampedCollisionOp B n (f s p.1) p.2|) := by
        symm
        rw [← hmp.lintegral_comp_emb (phaseShearEquiv d s).measurableEmbedding]
        refine lintegral_congr fun p ↦ ?_
        simp only [phaseShearEquiv_apply, add_sub_cancel_right]
      rw [hEq]; exact hslice_lint s (Set.Ioc_subset_Icc_self hs)
    calc (∫⁻ s in Set.Ioc (0 : ℝ) t,
            ∫⁻ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
              ENNReal.ofReal ((1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) *
                |dampedCollisionOp B n (f s (p.1 + s • p.2)) p.2|))
        ≤ ∫⁻ _s in Set.Ioc (0 : ℝ) t, ENNReal.ofReal K :=
          lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono hslice_char)
      _ = ENNReal.ofReal K * volume (Set.Ioc (0 : ℝ) t) := setLIntegral_const _ _
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_Ioc_lt_top (a := (0 : ℝ)) (b := t))
  exact ⟨fun s hs ↦ ⟨(hslice_int s hs).1, (hslice_int s hs).2.1⟩, hjoint_eul, hjoint_char,
    ⟨K, hK_nn, fun s hs ↦ (hslice_int s hs).2.2⟩⟩

private lemma dampedGlobalSol_conservation
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (n : ℕ)
    {g₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg₀_meas : Measurable (Function.uncurry g₀))
    (hg₀_nn : ∀ x v, 0 ≤ g₀ x v)
    {M₀ : ℝ} (hM₀_nn : 0 ≤ M₀) (hg₀_hi : ∀ x v, g₀ x v ≤ M₀ * Real.exp (-‖v‖))
    (hg₀_quad : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * g₀ p.1 p.2) volume)
    {t : ℝ} (ht : 0 ≤ t) :
    let f := dampedGlobalSol B n g₀
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * f t p.1 p.2) volume ∧
    (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), f t p.1 p.2) =
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), f 0 p.1 p.2) ∧
    (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), f t p.1 p.2 • p.2) =
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), f 0 p.1 p.2 • p.2) ∧
    (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), ‖p.2‖ ^ 2 * f t p.1 p.2) =
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), ‖p.2‖ ^ 2 * f 0 p.1 p.2) ∧
    (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * f t p.1 p.2) =
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * f 0 p.1 p.2) := by
  set f := dampedGlobalSol B n g₀
  set T := dampedStepLen d n
  have hT : 0 < T := dampedStepLen_pos d n
  obtain ⟨hf_meas, hf0, hf_lo, hf_bounds, hf_mild⟩ :=
    dampedGlobalSol_basic hB n hg₀_meas hg₀_nn hM₀_nn hg₀_hi hg₀_quad
  have hf_nn : ∀ s ≥ 0, ∀ x v, 0 ≤ f s x v := fun s hs x v ↦
    le_trans (mul_nonneg (Real.exp_pos _).le (hg₀_nn _ _)) (hf_lo s hs x v)
  have hQ_meas := measurable_dampedCollisionOp_param3 hB.measurable n hf_meas
  obtain ⟨hQ_slice, _, hQ_char, _⟩ :=
    integrable_galilean_mul_abs_dampedCollisionOp_global hB n hg₀_meas hg₀_nn hM₀_nn hg₀_hi
      hg₀_quad t
  set m : ℕ := Nat.floor (t / T)
  have htm : t ≤ ((m + 1 : ℕ) : ℝ) * T :=
    ((div_lt_iff₀ hT).mp (by simpa [Nat.cast_add] using Nat.lt_floor_add_one (t / T))).le
  have hquad_t := (hf_bounds m t ⟨ht, htm⟩).2.1
  have hgal_t : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * f t p.1 p.2) volume :=
    (hquad_t.const_mul (2 + 2 * t ^ 2)).mono'
      (((by fun_prop : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2)).measurable.mul
          (hf_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hf_nn t ht p.1 p.2)), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (galilean_weight_le_quad t p.1 p.2) (hf_nn t ht p.1 p.2))
  -- General conservation template for any weight `ψ(x, v)` with `|ψ| ≤ A * (1 + ‖x‖² + ‖v‖²)`.
  have hconserve : ∀ (ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ),
      Measurable ψ → ∀ (A : ℝ), 0 ≤ A →
      (∀ p, |ψ p| ≤ A * (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) →
      (∀ s ∈ Set.Ioc (0 : ℝ) t, ∀ y : EuclideanSpace ℝ (Fin d),
        (∫ v, dampedCollisionOp B n (f s y) v * ψ (y - s • v, v)) = 0) →
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ψ (p.1 - t • p.2, p.2) * f t p.1 p.2) =
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), ψ p * f 0 p.1 p.2 := by
    intro ψ hψ A hA hψ_le hψ_zero
    have hH_int : Integrable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        ψ q.2 * dampedCollisionOp B n (f q.1 (q.2.1 + q.1 • q.2.2)) q.2.2)
        ((volume.restrict (Set.Ioc 0 t)).prod volume) :=
      (hQ_char.const_mul A).mono'
        (((hψ.comp measurable_snd).mul (hQ_meas.comp (by fun_prop : Continuous (fun q : ℝ ×
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          (q.1, (q.2.1 + q.1 • q.2.2, q.2.2)))).measurable)).aestronglyMeasurable)
        (Eventually.of_forall fun q ↦ by
          rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hψ_le q.2) (abs_nonneg _))
    have hswap := integral_integral_swap
      (f := fun s (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        ψ p * dampedCollisionOp B n (f s (p.1 + s • p.2)) p.2) hH_int
    have hRHS_zero : (∫ s in Set.Ioc (0 : ℝ) t,
        ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          ψ p * dampedCollisionOp B n (f s (p.1 + s • p.2)) p.2) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      have hsh : (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            ψ p * dampedCollisionOp B n (f s (p.1 + s • p.2)) p.2) =
          ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            dampedCollisionOp B n (f s p.1) p.2 * ψ (p.1 - s • p.2, p.2) := by
        symm
        rw [← integral_phaseShear_eq s (fun p ↦ dampedCollisionOp B n (f s p.1) p.2 *
          ψ (p.1 - s • p.2, p.2))]
        congr 1; ext p; simp only [add_sub_cancel_right]; ring
      rw [hsh]
      have hint_eul : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          dampedCollisionOp B n (f s p.1) p.2 * ψ (p.1 - s • p.2, p.2)) volume :=
        ((hQ_slice s (Set.Ioc_subset_Icc_self hs)).1.const_mul A).mono'
          (((hQ_meas.comp (measurable_const.prodMk measurable_id)).mul
            (hψ.comp (by fun_prop : Continuous (fun p : EuclideanSpace ℝ (Fin d) ×
              EuclideanSpace ℝ (Fin d) ↦ (p.1 - s • p.2, p.2))).measurable)).aestronglyMeasurable)
          (Eventually.of_forall fun p ↦ by
            rw [Real.norm_eq_abs, abs_mul, mul_comm |dampedCollisionOp B n (f s p.1) p.2|,
              ← mul_assoc]
            exact mul_le_mul_of_nonneg_right (hψ_le (p.1 - s • p.2, p.2)) (abs_nonneg _))
      rw [Measure.volume_eq_prod, integral_prod _ hint_eul]
      exact integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ hψ_zero s hs y)
    have hLHS_diff : (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          ∫ s in Set.Ioc (0 : ℝ) t, ψ p * dampedCollisionOp B n (f s (p.1 + s • p.2)) p.2) =
        (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          ψ (p.1 - t • p.2, p.2) * f t p.1 p.2) -
        ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), ψ p * f 0 p.1 p.2 := by
      have hpt : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (∫ s in Set.Ioc (0 : ℝ) t, ψ p * dampedCollisionOp B n (f s (p.1 + s • p.2)) p.2) =
          ψ p * f t (p.1 + t • p.2) p.2 - ψ p * f 0 p.1 p.2 := fun p ↦ by
        rw [← intervalIntegral.integral_of_le ht, intervalIntegral.integral_const_mul]
        have hm := (hf_mild p.1 p.2 0 t le_rfl ht).2
        simp only [zero_smul, add_zero] at hm
        have : (∫ s in (0 : ℝ)..t, dampedCollisionOp B n (f s (p.1 + s • p.2)) p.2) =
            f t (p.1 + t • p.2) p.2 - f 0 p.1 p.2 := by linarith
        rw [this, mul_sub]
      simp_rw [hpt]
      have h1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ψ (p.1 - t • p.2, p.2) * f t p.1 p.2) volume :=
        (hgal_t.const_mul A).mono'
          (((hψ.comp (by fun_prop : Continuous (fun p : EuclideanSpace ℝ (Fin d) ×
            EuclideanSpace ℝ (Fin d) ↦ (p.1 - t • p.2, p.2))).measurable).mul
              (hf_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
          (Eventually.of_forall fun p ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nn t ht p.1 p.2), ← mul_assoc]
            exact mul_le_mul_of_nonneg_right (hψ_le (p.1 - t • p.2, p.2)) (hf_nn t ht p.1 p.2))
      have h1_char : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ψ p * f t (p.1 + t • p.2) p.2) volume :=
        ((integrable_phaseShear_iff t (fun p ↦ ψ (p.1 - t • p.2, p.2) * f t p.1 p.2)).mpr
          h1).congr (Eventually.of_forall fun p ↦ by simp only [add_sub_cancel_right])
      have h0_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ψ p * f 0 p.1 p.2) volume :=
        (hg₀_quad.const_mul A).mono'
          ((hψ.mul (hf_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
          (Eventually.of_forall fun p ↦ by
            dsimp only [f]
            rw [hf0 p.1 p.2, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg₀_nn p.1 p.2), ← mul_assoc]
            exact mul_le_mul_of_nonneg_right (hψ_le p) (hg₀_nn p.1 p.2))
      rw [integral_sub h1_char h0_int, ← integral_phaseShear_eq t
        (fun p ↦ ψ (p.1 - t • p.2, p.2) * f t p.1 p.2)]
      congr 1; congr 1; ext p; simp only [add_sub_cancel_right]
    linarith [hswap, hRHS_zero, hLHS_diff]
  have hfy_quad : ∀ s ∈ Set.Ioc (0 : ℝ) t, ∀ y : EuclideanSpace ℝ (Fin d),
      Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖v‖ ^ 2) * f s y v) volume := by
    intro s hs y
    have hhi_s := (hf_bounds m s ⟨hs.1.le, hs.2.trans htm⟩).1
    have hfy_m : Measurable (f s y) :=
      hf_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    exact ((integrable_quad_mul_exp_neg_norm d).const_mul ((2 : ℝ) ^ (m + 1) * M₀)).mono'
      (((by fun_prop : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦
        1 + ‖v‖ ^ 2)).measurable.mul hfy_m).aestronglyMeasurable)
      (Eventually.of_forall fun v ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hf_nn s hs.1.le y v))]
        calc (1 + ‖v‖ ^ 2) * f s y v
            ≤ (1 + ‖v‖ ^ 2) * ((2 : ℝ) ^ (m + 1) * M₀ * Real.exp (-‖v‖)) :=
              mul_le_mul_of_nonneg_left (hhi_s y v) (by positivity)
          _ = (2 : ℝ) ^ (m + 1) * M₀ * ((1 + ‖v‖ ^ 2) * Real.exp (-‖v‖)) := by ring)
  have hmass : (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), f t p.1 p.2) =
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), f 0 p.1 p.2 := by
    simpa only [one_mul] using hconserve (fun _ ↦ 1) measurable_const 1 zero_le_one
      (fun p ↦ by rw [abs_one]; nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖])
      (fun s hs y ↦ integral_dampedCollisionOp_mul_const hB n
        (hf_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
        (hf_nn s hs.1.le y) (hfy_quad s hs y) 1)
  have hmom_coord : ∀ i : Fin d,
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), p.2 i * f t p.1 p.2) =
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), p.2 i * f 0 p.1 p.2 := fun i ↦
    hconserve (fun p ↦ p.2 i) ((EuclideanSpace.proj i).continuous.measurable.comp measurable_snd)
      1 zero_le_one (fun p ↦ by
        have h1 : |p.2 i| ≤ ‖p.2‖ := by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le p.2 i
        nlinarith [sq_nonneg ‖p.1‖, sq_nonneg (‖p.2‖ - 1)])
      (fun s hs y ↦ integral_dampedCollisionOp_mul_coord hB n
        (hf_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
        (hf_nn s hs.1.le y) (hfy_quad s hs y) i)
  have hmom : (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), f t p.1 p.2 • p.2) =
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), f 0 p.1 p.2 • p.2 := by
    have hmt : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        f t p.1 p.2 • p.2) volume :=
      hgal_t.mono'
        (((hf_meas.comp (measurable_const.prodMk measurable_id)).smul
          measurable_snd).aestronglyMeasurable)
        (Eventually.of_forall fun p ↦ by
          rw [norm_smul, Real.norm_of_nonneg (hf_nn t ht p.1 p.2)]
          nlinarith [hf_nn t ht p.1 p.2, sq_nonneg ‖p.1 - t • p.2‖, sq_nonneg (‖p.2‖ - 1)])
    have hm0 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        f 0 p.1 p.2 • p.2) volume :=
      hg₀_quad.mono'
        (((hf_meas.comp (measurable_const.prodMk measurable_id)).smul
          measurable_snd).aestronglyMeasurable)
        (Eventually.of_forall fun p ↦ by
          dsimp only [f]
          rw [hf0 p.1 p.2, norm_smul, Real.norm_of_nonneg (hg₀_nn p.1 p.2)]
          nlinarith [hg₀_nn p.1 p.2, sq_nonneg ‖p.1‖, sq_nonneg (‖p.2‖ - 1)])
    ext i
    rw [show (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), f t p.1 p.2 • p.2) i =
          (EuclideanSpace.proj i)
            (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), f t p.1 p.2 • p.2) from
          rfl,
        show (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), f 0 p.1 p.2 • p.2) i =
          (EuclideanSpace.proj i)
            (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), f 0 p.1 p.2 • p.2) from
          rfl,
        ← ContinuousLinearMap.integral_comp_comm _ hmt,
        ← ContinuousLinearMap.integral_comp_comm _ hm0]
    change (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), (f t p.1 p.2 • p.2) i) =
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), (f 0 p.1 p.2 • p.2) i
    simpa only [PiLp.smul_apply, smul_eq_mul, mul_comm] using hmom_coord i
  have hkin : (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ‖p.2‖ ^ 2 * f t p.1 p.2) =
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), ‖p.2‖ ^ 2 * f 0 p.1 p.2 :=
    hconserve (fun p ↦ ‖p.2‖ ^ 2) (by fun_prop : Continuous _).measurable 1 zero_le_one
      (fun p ↦ by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [sq_nonneg ‖p.1‖])
      (fun s hs y ↦ by
        have h := integral_dampedCollisionOp_mul_galilean hB n (g := f s y)
          (hf_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
          (hf_nn s hs.1.le y) (hfy_quad s hs y) 0 0
        simpa only [zero_smul, sub_zero, norm_zero, sq, mul_zero, zero_add] using h)
  have hgal_cons : (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * f t p.1 p.2) =
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * f 0 p.1 p.2 :=
    hconserve (fun p ↦ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) (by fun_prop : Continuous _).measurable 1 zero_le_one
      (fun p ↦ by rw [abs_of_nonneg (by positivity)]; linarith)
      (fun s hs y ↦ integral_dampedCollisionOp_mul_galilean hB n
        (hf_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
        (hf_nn s hs.1.le y) (hfy_quad s hs y) s y)
  exact ⟨hgal_t, hmass, hmom, hkin, hgal_cons⟩

private lemma tendsto_phaseShear_L1
    {h : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} (hh : Integrable h volume) :
    Tendsto (fun δ : ℝ ↦ ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      |h (p.1 + δ • p.2, p.2) - h p|) (𝓝 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨φ, hφ_supp, hφ_dist, hφ_cont, _⟩ :=
    hh.exists_hasCompactSupport_integral_sub_le (show 0 < ε / 3 by linarith)
  have hφ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ p, |φ p| ≤ M := by
    obtain ⟨M, hM⟩ := hφ_cont.bounded_above_of_compact_support hφ_supp
    refine ⟨max M 0, le_max_right _ _, fun p ↦ ?_⟩
    simpa only [Real.norm_eq_abs] using (hM p).trans (le_max_left _ _)
  obtain ⟨M, hM_nn, hM_le⟩ := hφ_bdd
  obtain ⟨R, hR⟩ := hφ_supp.isBounded.subset_closedBall (0 : _ × _)
  have hR_nn : 0 ≤ max R 1 := by positivity
  set R' : ℝ := max R 1
  have hvanish : ∀ δ : ℝ, |δ| ≤ 1 → ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      2 * R' < ‖p.1‖ ∨ R' < ‖p.2‖ → φ (p.1 + δ • p.2, p.2) = 0 ∧ φ p = 0 := by
    intro δ hδ p hp
    have hout : ∀ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        R' < ‖q.1‖ ∨ R' < ‖q.2‖ → φ q = 0 := fun q hq ↦ by
      by_contra hne
      have hmem : q ∈ Metric.closedBall (0 : _ × _) R := hR (subset_tsupport φ hne)
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hmem
      have h1 : ‖q.1‖ ≤ R' := (le_max_left _ _).trans (hmem.trans (le_max_left _ _))
      have h2 : ‖q.2‖ ≤ R' := (le_max_right _ _).trans (hmem.trans (le_max_left _ _))
      rcases hq with hq | hq <;> linarith
    refine ⟨hout (p.1 + δ • p.2, p.2) ?_, hout p ?_⟩
    · rcases hp with h1 | h2
      · by_cases hv : R' < ‖p.2‖
        · exact Or.inr hv
        · left
          have hv' : ‖p.2‖ ≤ R' := not_lt.mp hv
          have hsub := norm_sub_le (p.1 + δ • p.2) (δ • p.2)
          rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs] at hsub
          have hmul : |δ| * ‖p.2‖ ≤ R' := by nlinarith [norm_nonneg p.2, abs_nonneg δ]
          linarith
      · exact Or.inr h2
    · rcases hp with h1 | h2
      · exact Or.inl (by linarith)
      · exact Or.inr h2
  set S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * R') ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R'
  have hS_meas : MeasurableSet S := measurableSet_closedBall.prod measurableSet_closedBall
  have hS_fin : volume S < ∞ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_closedBall_lt_top measure_closedBall_lt_top
  have hφ_tend : Tendsto (fun δ : ℝ ↦ ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      |φ (p.1 + δ • p.2, p.2) - φ p|) (𝓝 0) (𝓝 0) := by
    have hgoal : Tendsto (fun δ : ℝ ↦ ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        |φ (p.1 + δ • p.2, p.2) - φ p|) (𝓝 0)
        (𝓝 (∫ _p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun p ↦ Set.indicator S (fun _ ↦ 2 * M) p) ?_ ?_
        ((integrableOn_const hS_fin.ne).integrable_indicator hS_meas) ?_
      · exact Eventually.of_forall fun δ ↦
          (by fun_prop : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            |φ (p.1 + δ • p.2, p.2) - φ p|)).aestronglyMeasurable
      · filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one] with δ hδ
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hδ
        refine Eventually.of_forall fun p ↦ ?_
        rw [Real.norm_eq_abs, abs_abs]
        by_cases hp : p ∈ S
        · simp only [Set.indicator_of_mem hp]
          exact (abs_sub _ _).trans (by linarith [hM_le (p.1 + δ • p.2, p.2), hM_le p])
        · simp only [Set.indicator_of_notMem hp]
          have hout : 2 * R' < ‖p.1‖ ∨ R' < ‖p.2‖ := by
            by_contra hall; push Not at hall
            exact hp ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hall.1,
              by simpa [Metric.mem_closedBall, dist_zero_right] using hall.2⟩
          obtain ⟨h1, h2⟩ := hvanish δ hδ p hout
          rw [h1, h2, sub_self, abs_zero]
      · refine Eventually.of_forall fun p ↦ ?_
        have hcont : Continuous (fun δ : ℝ ↦ |φ (p.1 + δ • p.2, p.2) - φ p|) := by fun_prop
        simpa only [zero_smul, add_zero, sub_self, abs_zero] using hcont.tendsto 0
    rwa [integral_zero] at hgoal
  filter_upwards [(Metric.tendsto_nhds.mp hφ_tend) (ε / 3) (by linarith)] with δ hδ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hδ ⊢
  have h1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      |h (p.1 + δ • p.2, p.2) - φ (p.1 + δ • p.2, p.2)|) volume :=
    ((integrable_phaseShear_iff δ (fun p ↦ |h p - φ p|)).mpr
      (hh.sub (hφ_cont.integrable_of_hasCompactSupport hφ_supp)).norm)
  have h2 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      |φ (p.1 + δ • p.2, p.2) - φ p|) volume :=
    (((integrable_phaseShear_iff δ φ).mpr
      (hφ_cont.integrable_of_hasCompactSupport hφ_supp)).sub
      (hφ_cont.integrable_of_hasCompactSupport hφ_supp)).norm
  have h3 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      |φ p - h p|) volume :=
    ((hφ_cont.integrable_of_hasCompactSupport hφ_supp).sub hh).norm
  have hsh_eq : (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        |h (p.1 + δ • p.2, p.2) - φ (p.1 + δ • p.2, p.2)|) =
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), |h p - φ p| :=
    integral_phaseShear_eq δ (fun p ↦ |h p - φ p|)
  have hsymm : (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), |φ p - h p|) =
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), |h p - φ p| := by
    congr 1; ext p; exact abs_sub_comm _ _
  have hle : (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        |h (p.1 + δ • p.2, p.2) - h p|) ≤
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        |h (p.1 + δ • p.2, p.2) - φ (p.1 + δ • p.2, p.2)|) +
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        |φ (p.1 + δ • p.2, p.2) - φ p|) +
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), |φ p - h p|) := by
    have htri : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        |h (p.1 + δ • p.2, p.2) - h p|) volume :=
      (((integrable_phaseShear_iff δ h).mpr hh).sub hh).norm
    have h12 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        |h (p.1 + δ • p.2, p.2) - φ (p.1 + δ • p.2, p.2)| +
          |φ (p.1 + δ • p.2, p.2) - φ p|) volume := h1.add h2
    calc (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            |h (p.1 + δ • p.2, p.2) - h p|)
        ≤ ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            ((|h (p.1 + δ • p.2, p.2) - φ (p.1 + δ • p.2, p.2)| +
              |φ (p.1 + δ • p.2, p.2) - φ p|) + |φ p - h p|) :=
          integral_mono htri (h12.add h3) fun p ↦ by
            have := abs_sub_le (h (p.1 + δ • p.2, p.2)) (φ (p.1 + δ • p.2, p.2)) (h p)
            have := abs_sub_le (φ (p.1 + δ • p.2, p.2)) (φ p) (h p)
            linarith
      _ = _ := by rw [integral_add h12 h3, integral_add h1 h2]
  simp only [Real.norm_eq_abs] at hφ_dist
  linarith

private lemma dampedGlobalSol_continuous_L1
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (n : ℕ)
    {g₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg₀_meas : Measurable (Function.uncurry g₀))
    (hg₀_nn : ∀ x v, 0 ≤ g₀ x v)
    {M₀ : ℝ} (hM₀_nn : 0 ≤ M₀) (hg₀_hi : ∀ x v, g₀ x v ≤ M₀ * Real.exp (-‖v‖))
    (hg₀_quad : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * g₀ p.1 p.2) volume)
    {t : ℝ} (ht : 0 ≤ t) :
    let f := dampedGlobalSol B n g₀
    Tendsto (fun s : ℝ ↦ ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      |f s p.1 p.2 - f t p.1 p.2|) (𝓝[Set.Ici 0] t) (𝓝 0) := by
  set f := dampedGlobalSol B n g₀
  set T := dampedStepLen d n
  have hT : 0 < T := dampedStepLen_pos d n
  obtain ⟨hf_meas, _, hf_lo, hf_bounds, hf_mild⟩ :=
    dampedGlobalSol_basic hB n hg₀_meas hg₀_nn hM₀_nn hg₀_hi hg₀_quad
  have hf_nn : ∀ s ≥ 0, ∀ x v, 0 ≤ f s x v := fun s hs x v ↦
    le_trans (mul_nonneg (Real.exp_pos _).le (hg₀_nn _ _)) (hf_lo s hs x v)
  have hQ_meas := measurable_dampedCollisionOp_param3 hB.measurable n hf_meas
  obtain ⟨hQ_slice, _, hQ_char, K, hK_nn, hK_le⟩ :=
    integrable_galilean_mul_abs_dampedCollisionOp_global hB n hg₀_meas hg₀_nn hM₀_nn hg₀_hi
      hg₀_quad (t + 1)
  set m : ℕ := Nat.floor ((t + 1) / T)
  have htm : t + 1 ≤ ((m + 1 : ℕ) : ℝ) * T :=
    ((div_lt_iff₀ hT).mp (by simpa [Nat.cast_add] using Nat.lt_floor_add_one ((t + 1) / T))).le
  have hf_L1 : ∀ s ∈ Set.Icc (0 : ℝ) (t + 1),
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ f s p.1 p.2)
        volume := fun s hs ↦
    (hf_bounds m s ⟨hs.1, hs.2.trans htm⟩).2.1.mono'
      (hf_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (hf_nn s hs.1 p.1 p.2)]
        nlinarith [hf_nn s hs.1 p.1 p.2, sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖])
  have hft_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      f t p.1 p.2) volume := hf_L1 t ⟨ht, by linarith⟩
  have hshear_tend : Tendsto (fun s : ℝ ↦ ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      |f t (p.1 + (t - s) • p.2) p.2 - f t p.1 p.2|) (𝓝[Set.Ici 0] t) (𝓝 0) := by
    have hsub_t : Tendsto (fun s : ℝ ↦ t - s) (𝓝[Set.Ici 0] t) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by
        simpa using ((by fun_prop : Continuous (fun s : ℝ ↦ t - s)).tendsto t))
    exact (tendsto_phaseShear_L1 hft_int).comp hsub_t
  have hlin_tend : Tendsto (fun s : ℝ ↦ |t - s| * K) (𝓝[Set.Ici 0] t) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by
      simpa using ((by fun_prop : Continuous (fun s : ℝ ↦ |t - s| * K)).tendsto t))
  have hsum_tend : Tendsto (fun s : ℝ ↦ |t - s| * K +
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        |f t (p.1 + (t - s) • p.2) p.2 - f t p.1 p.2|) (𝓝[Set.Ici 0] t) (𝓝 0) := by
    simpa only [add_zero] using hlin_tend.add hshear_tend
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) ?_
    hsum_tend
  have hmem : Set.Icc (0 : ℝ) (t + 1) ∈ 𝓝[Set.Ici 0] t :=
    mem_nhdsWithin.mpr ⟨Set.Iio (t + 1), isOpen_Iio, by simp [Set.mem_Iio],
      fun s hs ↦ ⟨hs.2, hs.1.le⟩⟩
  filter_upwards [hmem] with s hs
  have hfs_int := hf_L1 s hs
  have hft_sh : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      f t (p.1 + (t - s) • p.2) p.2) volume :=
    (integrable_phaseShear_iff (t - s) (fun p ↦ f t p.1 p.2)).mpr hft_int
  have htri : (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        |f s p.1 p.2 - f t p.1 p.2|) ≤
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        |f s p.1 p.2 - f t (p.1 + (t - s) • p.2) p.2|) +
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        |f t (p.1 + (t - s) • p.2) p.2 - f t p.1 p.2|) := by
    have ha : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        |f s p.1 p.2 - f t (p.1 + (t - s) • p.2) p.2|) volume := (hfs_int.sub hft_sh).norm
    have hb : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        |f t (p.1 + (t - s) • p.2) p.2 - f t p.1 p.2|) volume := (hft_sh.sub hft_int).norm
    have hc : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        |f s p.1 p.2 - f t p.1 p.2|) volume := (hfs_int.sub hft_int).norm
    rw [← integral_add ha hb]
    exact integral_mono hc (ha.add hb) fun p ↦ abs_sub_le _ _ _
  have hchar_eq : (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        |f s p.1 p.2 - f t (p.1 + (t - s) • p.2) p.2|) =
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        |f t (p.1 + t • p.2) p.2 - f s (p.1 + s • p.2) p.2| := by
    rw [← integral_phaseShear_eq s (fun p ↦ |f s p.1 p.2 - f t (p.1 + (t - s) • p.2) p.2|)]
    congr 1; ext p
    have hxy : p.1 + s • p.2 + (t - s) • p.2 = p.1 + t • p.2 := by rw [sub_smul]; abel
    rw [hxy, abs_sub_comm]
  have hdiff_bound : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t + 1 →
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        |f b (p.1 + b • p.2) p.2 - f a (p.1 + a • p.2) p.2|) ≤ (b - a) * K := by
    intro a b ha hab hbt1
    have hF_meas : Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        |dampedCollisionOp B n (f q.1 (q.2.1 + q.1 • q.2.2)) q.2.2|) :=
      continuous_abs.measurable.comp (hQ_meas.comp
        (by fun_prop : Continuous (fun q : ℝ × (EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d)) ↦ (q.1, (q.2.1 + q.1 • q.2.2, q.2.2)))).measurable)
    have hF_int : Integrable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        |dampedCollisionOp B n (f q.1 (q.2.1 + q.1 • q.2.2)) q.2.2|)
        ((volume.restrict (Set.Ioc a b)).prod volume) := by
      have hsub : Set.Ioc a b ⊆ Set.Ioc 0 (t + 1) := Set.Ioc_subset_Ioc ha hbt1
      have hmono := hQ_char.mono_measure (Measure.prod_mono
        (Measure.restrict_mono hsub le_rfl) le_rfl)
      exact hmono.mono' hF_meas.aestronglyMeasurable (Eventually.of_forall fun q ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        nlinarith [abs_nonneg (dampedCollisionOp B n (f q.1 (q.2.1 + q.1 • q.2.2)) q.2.2),
          sq_nonneg ‖q.2.1‖, sq_nonneg ‖q.2.2‖])
    have hfb_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        |f b (p.1 + b • p.2) p.2 - f a (p.1 + a • p.2) p.2|) volume :=
      (((integrable_phaseShear_iff b (fun p ↦ f b p.1 p.2)).mpr (hf_L1 b ⟨ha.trans hab, hbt1⟩)).sub
        ((integrable_phaseShear_iff a (fun p ↦ f a p.1 p.2)).mpr
          (hf_L1 a ⟨ha, hab.trans hbt1⟩))).norm
    have hstep1 : (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          |f b (p.1 + b • p.2) p.2 - f a (p.1 + a • p.2) p.2|) ≤
        ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          ∫ r in Set.Ioc a b, |dampedCollisionOp B n (f r (p.1 + r • p.2)) p.2| :=
      integral_mono hfb_int hF_int.integral_prod_right fun p ↦ by
        have hm := (hf_mild p.1 p.2 a b ha hab).2
        rw [show f b (p.1 + b • p.2) p.2 - f a (p.1 + a • p.2) p.2 =
            ∫ r in a..b, dampedCollisionOp B n (f r (p.1 + r • p.2)) p.2 by linarith,
          ← intervalIntegral.integral_of_le hab]
        exact intervalIntegral.abs_integral_le_integral_abs hab
    have hstep2 : (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          ∫ r in Set.Ioc a b, |dampedCollisionOp B n (f r (p.1 + r • p.2)) p.2|) =
        ∫ r in Set.Ioc a b, ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          |dampedCollisionOp B n (f r (p.1 + r • p.2)) p.2| :=
      (integral_integral_swap
        (f := fun r (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          |dampedCollisionOp B n (f r (p.1 + r • p.2)) p.2|) hF_int).symm
    have hstep3 : (∫ r in Set.Ioc a b, ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          |dampedCollisionOp B n (f r (p.1 + r • p.2)) p.2|) ≤
        ∫ _r in Set.Ioc a b, K :=
      setIntegral_mono_on hF_int.integral_prod_left
        ((continuousOn_const (c := K)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        measurableSet_Ioc fun r hr ↦ by
          have hr' : r ∈ Set.Icc (0 : ℝ) (t + 1) := ⟨ha.trans hr.1.le, hr.2.trans hbt1⟩
          have h1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              |dampedCollisionOp B n (f r (p.1 + r • p.2)) p.2|) volume :=
            (hQ_slice r hr').2.mono'
              (hF_meas.comp (measurable_const (a := r).prodMk measurable_id)).aestronglyMeasurable
              (Eventually.of_forall fun p ↦ by
                rw [Real.norm_eq_abs, abs_abs]
                nlinarith [abs_nonneg (dampedCollisionOp B n (f r (p.1 + r • p.2)) p.2),
                  sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖])
          have h2 : (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
                |dampedCollisionOp B n (f r (p.1 + r • p.2)) p.2|) ≤
              ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
                (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) *
                  |dampedCollisionOp B n (f r (p.1 + r • p.2)) p.2| :=
            integral_mono h1 (hQ_slice r hr').2 fun p ↦ by
              nlinarith [abs_nonneg (dampedCollisionOp B n (f r (p.1 + r • p.2)) p.2),
                sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]
          exact h2.trans (hK_le r hr')
    have hstep4 : (∫ _r in Set.Ioc a b, K) = (b - a) * K := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    exact hstep1.trans (hstep2.trans_le (hstep3.trans_eq hstep4))
  have hterm1 : (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        |f s p.1 p.2 - f t (p.1 + (t - s) • p.2) p.2|) ≤ |t - s| * K := by
    rw [hchar_eq]
    rcases le_total s t with hst | hts
    · rw [abs_of_nonneg (by linarith)]
      exact hdiff_bound s t hs.1 hst (by linarith)
    · rw [abs_of_nonpos (by linarith), neg_sub]
      have hsym : (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            |f t (p.1 + t • p.2) p.2 - f s (p.1 + s • p.2) p.2|) =
          ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            |f s (p.1 + s • p.2) p.2 - f t (p.1 + t • p.2) p.2| := by
        congr 1; ext p; exact abs_sub_comm _ _
      rw [hsym]; exact hdiff_bound t s ht hts hs.2
  linarith

private lemma dampedGlobalSol_h_identity
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (n : ℕ)
    {g₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg₀_meas : Measurable (Function.uncurry g₀))
    {c₀ : ℝ} (hc₀_pos : 0 < c₀)
    (hg₀_lo : ∀ x v, c₀ * Real.exp (-(‖x‖ ^ 2 + ‖v‖ ^ 2)) ≤ g₀ x v)
    {M₀ : ℝ} (hM₀_nn : 0 ≤ M₀) (hg₀_hi : ∀ x v, g₀ x v ≤ M₀ * Real.exp (-‖v‖))
    (hg₀_quad : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * g₀ p.1 p.2) volume)
    {t : ℝ} (ht : 0 ≤ t) :
    let f := dampedGlobalSol B n g₀
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      f t p.1 p.2 * Real.log (f t p.1 p.2)) volume ∧
    (∀ x : EuclideanSpace ℝ (Fin d), Integrable (dampedEntropyDissipationIntegrand B n (f t x))
      ((volume.prod volume).prod (sphereSurfaceMeasure d))) ∧
    IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      dampedEntropyDissipation B n (f q.1 q.2)) (Set.Ioc 0 t ×ˢ Set.univ) volume ∧
    phaseBoltzmannHFunctional (f t) +
      (∫ s in Set.Ioc (0 : ℝ) t, ∫ x : EuclideanSpace ℝ (Fin d),
        dampedEntropyDissipation B n (f s x)) =
      phaseBoltzmannHFunctional (f 0) := by
  set f := dampedGlobalSol B n g₀
  set lam := dampedRateConst d n
  set T := dampedStepLen d n
  have hT : 0 < T := dampedStepLen_pos d n
  have hlam : 0 ≤ lam := dampedRateConst_nonneg d n
  have hg₀_nn : ∀ x v, 0 ≤ g₀ x v := fun x v ↦
    le_trans (mul_nonneg hc₀_pos.le (Real.exp_pos _).le) (hg₀_lo x v)
  obtain ⟨hf_meas, hf0, hf_lo, hf_bounds, hf_mild⟩ :=
    dampedGlobalSol_basic hB n hg₀_meas hg₀_nn hM₀_nn hg₀_hi hg₀_quad
  have hQ_meas : Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      dampedCollisionOp B n (f q.1 q.2.1) q.2.2) :=
    measurable_dampedCollisionOp_param3 hB.measurable n hf_meas
  obtain ⟨hQ_slice, hQ_eul, hQ_char, _⟩ :=
    integrable_galilean_mul_abs_dampedCollisionOp_global hB n hg₀_meas hg₀_nn hM₀_nn hg₀_hi
      hg₀_quad t
  set m : ℕ := Nat.floor (t / T)
  have htm : t ≤ ((m + 1 : ℕ) : ℝ) * T :=
    ((div_lt_iff₀ hT).mp (by simpa [Nat.cast_add] using Nat.lt_floor_add_one (t / T))).le
  set Mt : ℝ := max ((2 : ℝ) ^ (m + 1) * M₀) 1
  have hMt_ge : 1 ≤ Mt := le_max_right _ _
  set At : ℝ := Real.log Mt + lam * t + |Real.log c₀| + 1
  have hAt_nn : 0 ≤ At := by
    have : 0 ≤ Real.log Mt := Real.log_nonneg hMt_ge
    positivity
  have hf_pos : ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ x v, 0 < f s x v := fun s hs x v ↦
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) (mul_pos hc₀_pos (Real.exp_pos _)))
      ((mul_le_mul_of_nonneg_left (hg₀_lo (x - s • v) v) (Real.exp_pos _).le).trans
        (hf_lo s hs.1 x v))
  have hlog_le : ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ x v,
      |Real.log (f s x v)| ≤ At * (1 + ‖x - s • v‖ ^ 2 + ‖v‖ ^ 2) := by
    intro s hs x v
    have hhi_s : f s x v ≤ Mt := by
      have h1 := (hf_bounds m s ⟨hs.1, hs.2.trans htm⟩).1 x v
      have hexp1 : Real.exp (-‖v‖) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [norm_nonneg v])
      calc f s x v ≤ (2 : ℝ) ^ (m + 1) * M₀ * 1 :=
            h1.trans (mul_le_mul_of_nonneg_left hexp1 (by positivity))
        _ = (2 : ℝ) ^ (m + 1) * M₀ := mul_one _
        _ ≤ Mt := le_max_left _ _
    have hlo_s : Real.exp (-lam * t) * (c₀ * Real.exp (-(‖x - s • v‖ ^ 2 + ‖v‖ ^ 2))) ≤
        f s x v := by
      have hexp : Real.exp (-lam * t) ≤ Real.exp (-lam * s) :=
        Real.exp_le_exp.mpr (by nlinarith [hs.2])
      calc Real.exp (-lam * t) * (c₀ * Real.exp (-(‖x - s • v‖ ^ 2 + ‖v‖ ^ 2)))
          ≤ Real.exp (-lam * s) * (c₀ * Real.exp (-(‖x - s • v‖ ^ 2 + ‖v‖ ^ 2))) :=
            mul_le_mul_of_nonneg_right hexp (by positivity)
        _ ≤ Real.exp (-lam * s) * g₀ (x - s • v) v :=
            mul_le_mul_of_nonneg_left (hg₀_lo _ _) (Real.exp_pos _).le
        _ ≤ f s x v := hf_lo s hs.1 x v
    have hup : Real.log (f s x v) ≤ Real.log Mt := Real.log_le_log (hf_pos s hs x v) hhi_s
    have hdn : -(lam * t + |Real.log c₀| + ‖x - s • v‖ ^ 2 + ‖v‖ ^ 2) ≤ Real.log (f s x v) := by
      have hpos_lo : 0 < Real.exp (-lam * t) * (c₀ * Real.exp (-(‖x - s • v‖ ^ 2 + ‖v‖ ^ 2))) :=
        mul_pos (Real.exp_pos _) (mul_pos hc₀_pos (Real.exp_pos _))
      have h1 := Real.log_le_log hpos_lo hlo_s
      rw [Real.log_mul (Real.exp_pos _).ne' (mul_pos hc₀_pos (Real.exp_pos _)).ne',
        Real.log_mul hc₀_pos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at h1
      linarith [neg_abs_le (Real.log c₀)]
    rw [abs_le]
    have hlogMt : 0 ≤ Real.log Mt := Real.log_nonneg hMt_ge
    have hlt_nn : 0 ≤ lam * t := mul_nonneg hlam ht
    constructor <;> dsimp only [At] <;> nlinarith [sq_nonneg ‖x - s • v‖, sq_nonneg ‖v‖,
      abs_nonneg (Real.log c₀)]
  -- Integrability of `f t * log (f t)` and `f 0 * log (f 0)`.
  have hgal_t := (dampedGlobalSol_conservation hB n hg₀_meas hg₀_nn hM₀_nn hg₀_hi hg₀_quad ht).1
  have hH_int_t : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      f t p.1 p.2 * Real.log (f t p.1 p.2)) volume :=
    (hgal_t.const_mul At).mono'
      (((hf_meas.comp (measurable_const.prodMk measurable_id)).mul
        (hf_meas.comp (measurable_const.prodMk measurable_id)).log).aestronglyMeasurable)
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hf_pos t ⟨ht, le_rfl⟩ p.1 p.2)]
        have h1 := hlog_le t ⟨ht, le_rfl⟩ p.1 p.2
        have h2 := (hf_pos t ⟨ht, le_rfl⟩ p.1 p.2).le
        calc f t p.1 p.2 * |Real.log (f t p.1 p.2)|
            ≤ f t p.1 p.2 * (At * (1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left h1 h2
          _ = At * ((1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * f t p.1 p.2) := by ring)
  have hH_int_0 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      f 0 p.1 p.2 * Real.log (f 0 p.1 p.2)) volume :=
    (hg₀_quad.const_mul At).mono'
      (((hf_meas.comp (measurable_const.prodMk measurable_id)).mul
        (hf_meas.comp (measurable_const.prodMk measurable_id)).log).aestronglyMeasurable)
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hf_pos 0 ⟨le_rfl, ht⟩ p.1 p.2)]
        have h1 := hlog_le 0 ⟨le_rfl, ht⟩ p.1 p.2
        simp only [zero_smul, sub_zero] at h1
        have h2 := (hf_pos 0 ⟨le_rfl, ht⟩ p.1 p.2).le
        calc f 0 p.1 p.2 * |Real.log (f 0 p.1 p.2)|
            ≤ f 0 p.1 p.2 * (At * (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left h1 h2
          _ = At * ((1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * g₀ p.1 p.2) := by
              dsimp only [f]; rw [hf0 p.1 p.2]; ring)
  -- Pointwise 1D AC chain rule for `β(r) = r * log r` along every characteristic.
  have hβ_smooth : ContDiffOn ℝ 1 (fun r : ℝ ↦ r * Real.log r) (Set.Ioi 0) :=
    contDiffOn_id.mul (Real.contDiffOn_log.mono fun _ hr ↦ ne_of_gt hr)
  have hβ_deriv : ∀ r : ℝ, 0 < r → deriv (fun x : ℝ ↦ x * Real.log x) r = Real.log r + 1 := by
    intro r hr
    have hd : HasDerivAt (fun x : ℝ ↦ x * Real.log x) (1 * Real.log r + r * r⁻¹) r :=
      (hasDerivAt_id r).mul (Real.hasDerivAt_log hr.ne')
    rw [hd.deriv, one_mul, mul_inv_cancel₀ hr.ne']
  have hpt_ac : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      f t (p.1 + t • p.2) p.2 * Real.log (f t (p.1 + t • p.2) p.2) -
        f 0 p.1 p.2 * Real.log (f 0 p.1 p.2) =
      ∫ s in (0 : ℝ)..t, (Real.log (f s (p.1 + s • p.2) p.2) + 1) *
        dampedCollisionOp B n (f s (p.1 + s • p.2)) p.2 := fun p ↦ by
    have h1 := integral_deriv_comp_of_eq_add_integral_pos ht
      (hf_mild p.1 p.2 0 t le_rfl ht).1
      (fun s hs ↦ by
        have hm := (hf_mild p.1 p.2 0 s le_rfl hs.1).2
        simpa only [zero_smul, add_zero] using hm)
      (fun s hs ↦ hf_pos s hs (p.1 + s • p.2) p.2) hβ_smooth
    simp only [zero_smul, add_zero] at h1
    rw [h1]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hsIcc : s ∈ Set.Icc (0 : ℝ) t := Set.uIcc_of_le ht ▸ hs
    rw [hβ_deriv _ (hf_pos s hsIcc (p.1 + s • p.2) p.2)]
  -- Joint integrability of `(log f + 1) * Q(f)` on `Ioc 0 t × (ℝ^d × ℝ^d)` (char and Eulerian).
  have hK_char_int : Integrable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      (Real.log (f q.1 (q.2.1 + q.1 • q.2.2) q.2.2) + 1) *
        dampedCollisionOp B n (f q.1 (q.2.1 + q.1 • q.2.2)) q.2.2)
      ((volume.restrict (Set.Ioc 0 t)).prod volume) := by
    have hmap : Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        (q.1, (q.2.1 + q.1 • q.2.2, q.2.2))) := (by fun_prop : Continuous _).measurable
    refine (hQ_char.const_mul (At + 1)).mono'
      ((((hf_meas.comp hmap).log.add measurable_const).mul
        (hQ_meas.comp hmap)).aestronglyMeasurable) ?_
    filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_restrict_mem measurableSet_Ioc)] with q hq
    rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
    have h1 := hlog_le q.1 (Set.Ioc_subset_Icc_self hq) (q.2.1 + q.1 • q.2.2) q.2.2
    simp only [add_sub_cancel_right] at h1
    have h2 : |Real.log (f q.1 (q.2.1 + q.1 • q.2.2) q.2.2) + 1| ≤
        (At + 1) * (1 + ‖q.2.1‖ ^ 2 + ‖q.2.2‖ ^ 2) := (abs_add_le _ _).trans (by
      rw [abs_one]; nlinarith [sq_nonneg ‖q.2.1‖, sq_nonneg ‖q.2.2‖])
    exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  have hK_eul_int : Integrable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      (Real.log (f q.1 q.2.1 q.2.2) + 1) * dampedCollisionOp B n (f q.1 q.2.1) q.2.2)
      ((volume.restrict (Set.Ioc 0 t)).prod volume) := by
    refine (hQ_eul.const_mul (At + 1)).mono'
      (((hf_meas.log.add measurable_const).mul hQ_meas).aestronglyMeasurable) ?_
    filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_restrict_mem measurableSet_Ioc)] with q hq
    rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
    have h1 := hlog_le q.1 (Set.Ioc_subset_Icc_self hq) q.2.1 q.2.2
    have h2 : |Real.log (f q.1 q.2.1 q.2.2) + 1| ≤
        (At + 1) * (1 + ‖q.2.1 - q.1 • q.2.2‖ ^ 2 + ‖q.2.2‖ ^ 2) := (abs_add_le _ _).trans (by
      rw [abs_one]; nlinarith [sq_nonneg ‖q.2.1 - q.1 • q.2.2‖, sq_nonneg ‖q.2.2‖])
    exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  -- Velocity integral equals `-dampedEntropyDissipation` at every `(s, y) ∈ Icc 0 t × univ`.
  have hvel_all : ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ y : EuclideanSpace ℝ (Fin d),
      Integrable (dampedEntropyDissipationIntegrand B n (f s y))
        ((volume.prod volume).prod (sphereSurfaceMeasure d)) ∧
      (∫ v, (Real.log (f s y v) + 1) * dampedCollisionOp B n (f s y) v) =
        -dampedEntropyDissipation B n (f s y) := by
    intro s hsIcc y
    have hfy_m : Measurable (f s y) :=
      hf_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hfy_quad : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖v‖ ^ 2) * f s y v)
        volume := by
      have hhi_s := (hf_bounds m s ⟨hsIcc.1, hsIcc.2.trans htm⟩).1
      exact ((integrable_quad_mul_exp_neg_norm d).const_mul ((2 : ℝ) ^ (m + 1) * M₀)).mono'
        (((by fun_prop : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦
          1 + ‖v‖ ^ 2)).measurable.mul hfy_m).aestronglyMeasurable)
        (Eventually.of_forall fun v ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hf_pos s hsIcc y v).le)]
          calc (1 + ‖v‖ ^ 2) * f s y v
              ≤ (1 + ‖v‖ ^ 2) * ((2 : ℝ) ^ (m + 1) * M₀ * Real.exp (-‖v‖)) :=
                mul_le_mul_of_nonneg_left (hhi_s y v) (by positivity)
            _ = (2 : ℝ) ^ (m + 1) * M₀ * ((1 + ‖v‖ ^ 2) * Real.exp (-‖v‖)) := by ring)
    have hlog_v : ∀ v, |Real.log (f s y v)| ≤
        (At * (2 * ‖y‖ ^ 2 + 2 * s ^ 2 + 2)) * (1 + ‖v‖ ^ 2) := fun v ↦ by
      calc |Real.log (f s y v)| ≤ At * (1 + ‖y - s • v‖ ^ 2 + ‖v‖ ^ 2) := hlog_le s hsIcc y v
        _ ≤ At * ((2 * ‖y‖ ^ 2 + 2 * s ^ 2 + 2) * (1 + ‖v‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (galilean_weight_le_vel s y v) hAt_nn
        _ = (At * (2 * ‖y‖ ^ 2 + 2 * s ^ 2 + 2)) * (1 + ‖v‖ ^ 2) := by ring
    have hQlog_int := (integrable_dampedCollisionOp_mul_of_quad_bound hB n hfy_m
      (fun v ↦ (hf_pos s hsIcc y v).le) hfy_m.log hfy_quad (by positivity) hlog_v).2.2
    have hQ1_int := (integrable_dampedCollisionOp_mul_of_quad_bound hB n hfy_m
      (fun v ↦ (hf_pos s hsIcc y v).le) measurable_const hfy_quad zero_le_one
      (fun v ↦ by rw [abs_one]; nlinarith [sq_nonneg ‖v‖])).2.2
    obtain ⟨hDiss_i, hD_eq⟩ := neg_integral_dampedCollisionOp_mul_log_eq hB n hfy_m
      (hf_pos s hsIcc y) hfy_quad (by positivity) hlog_v
    have h1_zero := integral_dampedCollisionOp_mul_const hB n hfy_m
      (fun v ↦ (hf_pos s hsIcc y v).le) hfy_quad 1
    have hsplit : (fun v ↦ (Real.log (f s y v) + 1) * dampedCollisionOp B n (f s y) v) =
        fun v ↦ dampedCollisionOp B n (f s y) v * Real.log (f s y v) +
          dampedCollisionOp B n (f s y) v * 1 := by ext v; ring
    refine ⟨hDiss_i, ?_⟩
    rw [hsplit, integral_add hQlog_int hQ1_int, h1_zero, add_zero]
    linarith
  have hvel_eq : ∀ s ∈ Set.Ioc (0 : ℝ) t, ∀ y : EuclideanSpace ℝ (Fin d),
      (∫ v, (Real.log (f s y v) + 1) * dampedCollisionOp B n (f s y) v) =
        -dampedEntropyDissipation B n (f s y) :=
    fun s hs y ↦ (hvel_all s (Set.Ioc_subset_Icc_self hs) y).2
  -- Integrability of `dampedEntropyDissipation B n (f s y)` on `Ioc 0 t × univ`.
  have hD_intOn : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      dampedEntropyDissipation B n (f q.1 q.2)) (Set.Ioc 0 t ×ˢ Set.univ) volume := by
    have hmp := MeasureTheory.measurePreserving_prodAssoc (volume.restrict (Set.Ioc (0 : ℝ) t))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) (volume : Measure (EuclideanSpace ℝ (Fin d)))
    have hK_assoc : Integrable (fun p : (ℝ × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
        -((Real.log (f p.1.1 p.1.2 p.2) + 1) * dampedCollisionOp B n (f p.1.1 p.1.2) p.2))
        (((volume.restrict (Set.Ioc (0 : ℝ) t)).prod volume).prod volume) := by
      have h1 : Integrable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          -((Real.log (f q.1 q.2.1 q.2.2) + 1) * dampedCollisionOp B n (f q.1 q.2.1) q.2.2))
          ((volume.restrict (Set.Ioc 0 t)).prod (volume.prod volume)) := by
        rw [← Measure.volume_eq_prod]; exact hK_eul_int.neg
      exact (hmp.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mpr h1
    have hD_prod : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        dampedEntropyDissipation B n (f q.1 q.2))
        ((volume.restrict (Set.Ioc (0 : ℝ) t)).prod volume) := by
      refine hK_assoc.integral_prod_left.congr ?_
      filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
        (ae_restrict_mem measurableSet_Ioc)] with q hq
      rw [integral_neg (f := fun v ↦ (Real.log (f q.1 q.2 v) + 1) *
        dampedCollisionOp B n (f q.1 q.2) v), hvel_eq q.1 hq q.2, neg_neg]
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
    exact hD_prod
  -- Assemble the exact H-identity via Fubini + phase shear.
  have hswap := integral_integral_swap
    (f := fun s (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      (Real.log (f s (p.1 + s • p.2) p.2) + 1) *
        dampedCollisionOp B n (f s (p.1 + s • p.2)) p.2) hK_char_int
  have hLHS : (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ∫ s in Set.Ioc (0 : ℝ) t, (Real.log (f s (p.1 + s • p.2) p.2) + 1) *
          dampedCollisionOp B n (f s (p.1 + s • p.2)) p.2) =
      phaseBoltzmannHFunctional (f t) - phaseBoltzmannHFunctional (f 0) := by
    have hEq : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ∫ s in Set.Ioc (0 : ℝ) t, (Real.log (f s (p.1 + s • p.2) p.2) + 1) *
            dampedCollisionOp B n (f s (p.1 + s • p.2)) p.2) =
        fun p ↦ f t (p.1 + t • p.2) p.2 * Real.log (f t (p.1 + t • p.2) p.2) -
          f 0 p.1 p.2 * Real.log (f 0 p.1 p.2) := by
      ext p; rw [← intervalIntegral.integral_of_le ht, ← hpt_ac p]
    rw [hEq, integral_sub ((integrable_phaseShear_iff t (fun p ↦ f t p.1 p.2 *
        Real.log (f t p.1 p.2))).mpr hH_int_t) hH_int_0,
      integral_phaseShear_eq t (fun p ↦ f t p.1 p.2 * Real.log (f t p.1 p.2)),
      phaseBoltzmannHFunctional_def, phaseBoltzmannHFunctional_def]
  have hRHS : (∫ s in Set.Ioc (0 : ℝ) t,
        ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (Real.log (f s (p.1 + s • p.2) p.2) + 1) *
            dampedCollisionOp B n (f s (p.1 + s • p.2)) p.2) =
      -(∫ s in Set.Ioc (0 : ℝ) t, ∫ y : EuclideanSpace ℝ (Fin d),
        dampedEntropyDissipation B n (f s y)) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hsh : (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (Real.log (f s (p.1 + s • p.2) p.2) + 1) *
            dampedCollisionOp B n (f s (p.1 + s • p.2)) p.2) =
        ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (Real.log (f s p.1 p.2) + 1) * dampedCollisionOp B n (f s p.1) p.2 :=
      integral_phaseShear_eq s (fun p ↦ (Real.log (f s p.1 p.2) + 1) *
        dampedCollisionOp B n (f s p.1) p.2)
    have hslice_K : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (Real.log (f s p.1 p.2) + 1) * dampedCollisionOp B n (f s p.1) p.2) volume :=
      ((hQ_slice s (Set.Ioc_subset_Icc_self hs)).1.const_mul (At + 1)).mono'
        ((((hf_meas.comp (measurable_const.prodMk measurable_id)).log.add measurable_const).mul
          (hQ_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
        (Eventually.of_forall fun p ↦ by
          rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
          have h1 := hlog_le s (Set.Ioc_subset_Icc_self hs) p.1 p.2
          have h2 : |Real.log (f s p.1 p.2) + 1| ≤
              (At + 1) * (1 + ‖p.1 - s • p.2‖ ^ 2 + ‖p.2‖ ^ 2) := (abs_add_le _ _).trans (by
            rw [abs_one]; nlinarith [sq_nonneg ‖p.1 - s • p.2‖, sq_nonneg ‖p.2‖])
          exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
    rw [hsh, Measure.volume_eq_prod, integral_prod _ hslice_K]
    simp_rw [hvel_eq s hs, integral_neg]
  exact ⟨hH_int_t, fun x ↦ (hvel_all t ⟨ht, le_rfl⟩ x).1, hD_intOn, by linarith [hswap, hLHS, hRHS]⟩

/-- Global existence of a sequence of jointly measurable, strictly positive (on $[0, \infty)$)
regularized mild solutions to the truncated, four-fold symmetric damped Boltzmann equation for any
Boltzmann collision kernel $B$ and nonnegative measurable initial datum $f_0$ with finite
`boltzmannInitialBound`. The sequence satisfies initial convergence in $L^1$, mass, momentum,
second moment, and `phaseBoltzmannHFunctional`; the mild characteristic integral identity on all
$[t_1, t_2] \subseteq [0, \infty)$; Galilean-weighted solution and space-time collision
integrability; exact conservation of mass, momentum, kinetic energy, and Galilean second moment;
entropy and dissipation integrability with the exact Boltzmann $H$-identity; and strong $L^1$
continuity on $[0, \infty)$. -/
theorem exists_damped_boltzmann_approx_seq {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B)
    {f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₀_meas : Measurable (Function.uncurry f₀))
    (hf₀_nn : ∀ x v : EuclideanSpace ℝ (Fin d), 0 ≤ f₀ x v)
    (hf₀_fin : boltzmannInitialBound f₀ < ⊤) :
    ∃ f : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ n, Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        f n q.1 q.2.1 q.2.2)) ∧
      (∀ n, ∀ t ≥ 0, ∀ x v, 0 < f n t x v) ∧
      Tendsto (fun n ↦ ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        |f n 0 p.1 p.2 - f₀ p.1 p.2|) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        f n 0 p.1 p.2) atTop
        (𝓝 (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), f₀ p.1 p.2)) ∧
      Tendsto (fun n ↦ ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        f n 0 p.1 p.2 • p.2) atTop
        (𝓝 (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), f₀ p.1 p.2 • p.2)) ∧
      Tendsto (fun n ↦ ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * f n 0 p.1 p.2) atTop
        (𝓝 (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * f₀ p.1 p.2)) ∧
      Tendsto (fun n ↦ phaseBoltzmannHFunctional (f n 0)) atTop
        (𝓝 (phaseBoltzmannHFunctional f₀)) ∧
      (∀ n x v, ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ →
        IntervalIntegrable (fun s ↦
          dampedCollisionOp B n (f n s (x + s • v)) v) volume t₁ t₂ ∧
        f n t₂ (x + t₂ • v) v = f n t₁ (x + t₁ • v) v +
          ∫ s in t₁..t₂, dampedCollisionOp B n (f n s (x + s • v)) v) ∧
      (∀ n, ∀ t ≥ 0,
        Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * f n t p.1 p.2) volume ∧
        IntegrableOn (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          (1 + ‖q.2.1 - q.1 • q.2.2‖ ^ 2 + ‖q.2.2‖ ^ 2) *
            |dampedCollisionOp B n (f n q.1 q.2.1) q.2.2|) (Set.Ioc 0 t ×ˢ Set.univ) volume ∧
        (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), f n t p.1 p.2) =
          (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), f n 0 p.1 p.2) ∧
        (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), f n t p.1 p.2 • p.2) =
          (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), f n 0 p.1 p.2 • p.2) ∧
        (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), ‖p.2‖ ^ 2 * f n t p.1 p.2) =
          (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), ‖p.2‖ ^ 2 * f n 0 p.1 p.2) ∧
        (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * f n t p.1 p.2) =
          (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * f n 0 p.1 p.2)) ∧
      (∀ n, ∀ t ≥ 0,
        Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          f n t p.1 p.2 * Real.log (f n t p.1 p.2)) volume ∧
        (∀ x : EuclideanSpace ℝ (Fin d),
          Integrable (dampedEntropyDissipationIntegrand B n (f n t x))
            ((volume.prod volume).prod (sphereSurfaceMeasure d))) ∧
        IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          dampedEntropyDissipation B n (f n q.1 q.2)) (Set.Ioc 0 t ×ˢ Set.univ) volume ∧
        phaseBoltzmannHFunctional (f n t) +
          (∫ s in Set.Ioc (0 : ℝ) t, ∫ x : EuclideanSpace ℝ (Fin d),
            dampedEntropyDissipation B n (f n s x)) =
          phaseBoltzmannHFunctional (f n 0)) ∧
      (∀ n, ∀ t ≥ 0, Tendsto (fun s : ℝ ↦
        ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          |f n s p.1 p.2 - f n t p.1 p.2|) (𝓝[Set.Ici 0] t) (𝓝 0)) := by
  obtain ⟨hg_meas, hg_lo, hg_hi, hg_quad, hg_L1, hg_mass, hg_mom, hg_mom2, hg_H⟩ :=
    boltzmannInitApprox_props hf₀_meas hf₀_nn hf₀_fin
  let f : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun n ↦ dampedGlobalSol B n (boltzmannInitApprox f₀ n)
  have hg_nn : ∀ n x v, 0 ≤ boltzmannInitApprox f₀ n x v := fun n x v ↦
    le_trans (by positivity) (hg_lo n x v)
  have hM_nn : ∀ n : ℕ, 0 ≤ ((n : ℝ) + 1) * Real.exp ((n : ℝ) + 1) + Real.exp 1 := fun n ↦ by
    positivity
  have hbasic := fun n ↦
    dampedGlobalSol_basic hB n (hg_meas n) (hg_nn n) (hM_nn n) (hg_hi n) (hg_quad n)
  have hf0_eq : ∀ n, f n 0 = boltzmannInitApprox f₀ n := fun n ↦ by
    ext x v; exact (hbasic n).2.1 x v
  refine ⟨f, fun n ↦ (hbasic n).1, fun n t ht x v ↦ ?_, ?_, ?_, ?_, ?_, ?_,
    fun n x v t₁ t₂ ht₁ ht₁₂ ↦ (hbasic n).2.2.2.2 x v t₁ t₂ ht₁ ht₁₂, fun n t ht ↦ ?_,
    fun n t ht ↦ ?_, fun n t ht ↦
      dampedGlobalSol_continuous_L1 hB n (hg_meas n) (hg_nn n) (hM_nn n) (hg_hi n) (hg_quad n) ht⟩
  · exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) (mul_pos (by positivity) (Real.exp_pos _)))
      ((mul_le_mul_of_nonneg_left (hg_lo n (x - t • v) v) (Real.exp_pos _).le).trans
        ((hbasic n).2.2.1 t ht x v))
  · simpa only [hf0_eq] using hg_L1
  · simpa only [hf0_eq] using hg_mass
  · simpa only [hf0_eq] using hg_mom
  · simpa only [hf0_eq] using hg_mom2
  · simpa only [hf0_eq] using hg_H
  · obtain ⟨hgal, hmass, hmom, hkin, hgal_c⟩ :=
      dampedGlobalSol_conservation hB n (hg_meas n) (hg_nn n) (hM_nn n) (hg_hi n) (hg_quad n) ht
    have hQ_eul := (integrable_galilean_mul_abs_dampedCollisionOp_global hB n (hg_meas n) (hg_nn n)
      (hM_nn n) (hg_hi n) (hg_quad n) t).2.1
    rw [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod] at hQ_eul
    exact ⟨hgal, hQ_eul, hmass, hmom, hkin, hgal_c⟩
  · exact dampedGlobalSol_h_identity hB n (hg_meas n) (by positivity) (hg_lo n) (hM_nn n) (hg_hi n)
      (hg_quad n) ht

end GlobalDampedConservation

end MeasureTheory
