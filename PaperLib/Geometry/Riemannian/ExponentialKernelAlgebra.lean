/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.BishopGromov
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Exponential-Kernel Algebra on Metric-Measure and Riemannian Manifolds

Metric-measure and Riemannian exponential-decay integral estimates, operator-valued Schur and Young
`L²`/`L∞` integral operator bounds, and the composition algebra of exponentially decaying Schwartz
kernels with localization along a subset `W`.

## Main declarations

- Subexponential ball-volume growth and distance-decay integrals:
  `HasSubexponentialBallGrowth`, `hasSubexponentialBallGrowth_def`,
  `hasSubexponentialBallGrowth_iff`, `subexpDecayConst`, `subexpDecayConst_def`,
  `subexpDecayConst_pos`, `integrable_exp_neg_dist`, `integral_exp_neg_dist_le`,
  `integral_exp_neg_dist_lt`, `hasSubexponentialBallGrowth_of_spaceForm_bound`,
  `hasSubexponentialBallGrowth_riemannianVolume_of_ricci_ge`,
  `integral_submanifold_exp_neg_ambient_dist_lt`,
  `hasSubexponentialBallGrowth_euclideanSpace`, `hasSubexponentialBallGrowth_pi_complex`,
  `hasSubexponentialBallGrowth_submodule`, `not_hasSubexponentialBallGrowth_real_zero_rate`,
  `not_integrable_exp_neg_dist_real_of_nonpos`.
- Schur and Young `L²` and `L∞` integral operator bounds:
  `integral_norm_integral_apply_sq_le`, `norm_integral_apply_le_of_norm_le`,
  `eLpNorm_integral_expKernel_le_two`, `eLpNorm_integral_expKernel_le_top`.
- Exponential-decay kernel composition algebra:
  `chain_dist_infDist_ge_eighth`, `kernelComp`, `kernelComp_def`, `kernelComp_apply`,
  `iteratedKernelComp`, `stronglyMeasurable_iteratedKernelComp`,
  `integrable_iteratedKernelComp_step`, `norm_iteratedKernelComp_le_of_exp_decay`,
  `norm_iteratedKernelComp_le`.
-/

@[expose] public section
noncomputable section

open Bundle CovariantDerivative Function Manifold MeasureTheory Metric Module Set
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace MeasureTheory

/-! ### 1. Layer-cake integration and subexponential ball-volume growth -/

section SubexponentialBallGrowth

variable {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]

private theorem lintegral_ofReal_exp_neg_mul_dist_le_of_ball_le [OpensMeasurableSpace M]
    (μ : Measure M) (x₀ : M) {l : ℝ} (hl : 0 < l) {V : ℝ → ℝ} (hV_nn : ∀ r > 0, 0 ≤ V r)
    (hV_int : IntegrableOn (fun r : ℝ ↦ l * Real.exp (-l * r) * V r) (Ioi 0))
    (hball : ∀ r > 0, μ (Metric.ball x₀ r) ≤ ENNReal.ofReal (V r)) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-l * dist x₀ x)) ∂μ ≤
      ENNReal.ofReal (∫ r in Ioi (0 : ℝ), l * Real.exp (-l * r) * V r) := by
  have hmeas : Measurable (fun x : M ↦ Real.exp (-l * dist x₀ x)) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.dist continuous_id))).measurable
  rw [lintegral_eq_lintegral_meas_lt μ (.of_forall fun _ ↦ (Real.exp_pos _).le) hmeas.aemeasurable]
  have hIoo : ∫⁻ t in Ioi (0 : ℝ), μ {x : M | t < Real.exp (-l * dist x₀ x)} =
      ∫⁻ t in Ioo (0 : ℝ) 1, μ {x : M | t < Real.exp (-l * dist x₀ x)} := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht0 : 0 < t
    · by_cases ht1 : t < 1
      · simp [mem_Ioi.mpr ht0, mem_Ioo.mpr ⟨ht0, ht1⟩]
      · have he : {x : M | t < Real.exp (-l * dist x₀ x)} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
          fun x (hx : t < _) ↦ hx.not_ge ((Real.exp_le_one_iff.mpr
            (by nlinarith [dist_nonneg (x := x₀) (y := x)])).trans (not_lt.mp ht1))
        rw [indicator_of_mem (mem_Ioi.mpr ht0),
          indicator_of_notMem (fun h : t ∈ Ioo (0 : ℝ) 1 ↦ ht1 h.2), he, measure_empty]
    · rw [indicator_of_notMem ht0, indicator_of_notMem (fun h : t ∈ Ioo (0 : ℝ) 1 ↦ ht0 h.1)]
  let φ : ℝ → ℝ := fun r ↦ Real.exp (-l * r)
  have hφ_im : φ '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
    ext t; simp only [mem_image, mem_Ioi, mem_Ioo, φ]
    refine ⟨fun ⟨r, hr, hrt⟩ ↦ hrt ▸ ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith)⟩, ?_⟩
    rintro ⟨ht0, ht1⟩; refine ⟨-(Real.log t) / l, div_pos (neg_pos.mpr (Real.log_neg ht0 ht1)) hl,
      by rw [show -l * (-(Real.log t) / l) = Real.log t by field_simp [hl.ne'], Real.exp_log ht0]⟩
  have hφ_der : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (-l * Real.exp (-l * r)) (Ioi 0) r := by
    intro r _; have h1 : HasDerivAt (fun s : ℝ ↦ -l * s) (-l) r := by
      simpa using (hasDerivAt_id r).const_mul (-l)
    exact ((Real.hasDerivAt_exp (-l * r)).comp r h1).hasDerivWithinAt.congr_deriv (by ring)
  have hφ_inj : InjOn φ (Ioi (0 : ℝ)) := fun _ _ _ _ h ↦
    mul_left_cancel₀ (neg_ne_zero.mpr hl.ne') (Real.exp_injective h)
  rw [hIoo, ← hφ_im, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hφ_der hφ_inj,
    ofReal_integral_eq_lintegral_ofReal hV_int (ae_restrict_of_forall_mem measurableSet_Ioi
      fun r hr ↦ mul_nonneg (mul_nonneg hl.le (Real.exp_pos _).le) (hV_nn r hr))]
  refine setLIntegral_mono' measurableSet_Ioi fun r hr ↦ ?_
  have habs : |-l * Real.exp (-l * r)| = l * Real.exp (-l * r) := by
    rw [abs_mul, abs_neg, abs_of_pos hl, abs_of_pos (Real.exp_pos _)]
  have hset : {x : M | φ r < Real.exp (-l * dist x₀ x)} = Metric.ball x₀ r := by
    ext x; simp only [Set.mem_ofPred_eq, Metric.mem_ball, φ, Real.exp_lt_exp]
    rw [dist_comm]; constructor <;> intro h <;> nlinarith
  rw [habs, hset, ENNReal.ofReal_mul (mul_nonneg hl.le (Real.exp_pos _).le)]
  exact mul_le_mul_right (hball r hr) _

private theorem integrable_and_le_of_lintegral_le [OpensMeasurableSpace M] (μ : Measure M)
    {f : M → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x) {B : ℝ} (hB : 0 ≤ B)
    (hlint : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal B) :
    Integrable f μ ∧ ∫ x, f x ∂μ ≤ B := by
  have hint : Integrable f μ := ⟨hf_cont.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_eNorm, show (fun x ↦ ‖f x‖ₑ) = fun x ↦ ENNReal.ofReal (f x) from
      funext fun x ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (hf_nn x)]]
    exact hlint.trans_lt ENNReal.ofReal_lt_top⟩
  exact ⟨hint, (ENNReal.ofReal_le_ofReal_iff hB).mp
    ((ofReal_integral_eq_lintegral_ofReal hint (.of_forall hf_nn)).trans_le hlint)⟩

private theorem lintegral_exp_neg_dist_le_of_ball_pow [OpensMeasurableSpace M] (μ : Measure M)
    (x₀ : M) {d : ℕ} {C l : ℝ} (hC : 0 ≤ C) (hl : 0 < l)
    (hball : ∀ r > 0, μ (Metric.ball x₀ r) ≤ ENNReal.ofReal (C * r ^ d)) :
    ∫⁻ x : M, ENNReal.ofReal (Real.exp (-l * dist x₀ x)) ∂μ ≤
      ENNReal.ofReal (C * (d.factorial : ℝ) / l ^ d) := by
  have hV_eq : (fun r : ℝ ↦ l * Real.exp (-l * r) * (C * r ^ d)) =
      fun r : ℝ ↦ (l * C) * (r ^ d * Real.exp (-(l * r))) := funext fun _ ↦ by rw [neg_mul]; ring
  have hpow_int : IntegrableOn (fun r : ℝ ↦ r ^ d * Real.exp (-(l * r))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (s := (d : ℝ)) (p := 1) (b := l)
      (by linarith [Nat.cast_nonneg (α := ℝ) d]) zero_lt_one hl).congr_fun
      (fun r _ ↦ by dsimp only; rw [Real.rpow_natCast, Real.rpow_one, neg_mul]) measurableSet_Ioi
  refine (lintegral_ofReal_exp_neg_mul_dist_le_of_ball_le μ x₀ hl
    (fun r hr ↦ mul_nonneg hC (pow_nonneg hr.le d)) (hV_eq ▸ hpow_int.const_mul (l * C))
    hball).trans_eq ?_
  have hd : (0 : ℝ) < (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hc : ∫ r in Ioi (0 : ℝ), r ^ d * Real.exp (-(l * r)) =
      ∫ r in Ioi (0 : ℝ), r ^ (((d : ℝ) + 1) - 1) * Real.exp (-(l * r)) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
      rw [add_sub_cancel_right, Real.rpow_natCast]
  rw [hV_eq, integral_const_mul, hc, Real.integral_rpow_mul_exp_neg_mul_Ioi hd hl,
    Real.Gamma_nat_eq_factorial, show ((d : ℝ) + 1) = ((d + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, one_div_pow, one_div_mul_eq_div, pow_succ]
  congr 1; field_simp [hl.ne']

/-- A measure `μ` on a pseudometric space `M` has subexponential ball-volume growth of dimension
`n`, local scale `r₀`, exponential growth rate `α`, and volume constant `C_vol` if small balls
(`0 ≤ r ≤ r₀`) satisfy `(μ (ball x₀ r)).toReal ≤ C_vol * r ^ n` and large balls (`r₀ ≤ r`) satisfy
`(μ (ball x₀ r)).toReal ≤ C_vol * exp (α * r)`, with all balls finite. -/
def HasSubexponentialBallGrowth (μ : Measure M) (n : ℕ) (r₀ α C_vol : ℝ) : Prop :=
  (∀ (x₀ : M) {r : ℝ}, 0 ≤ r → r ≤ r₀ →
    μ (Metric.ball x₀ r) < ⊤ ∧ (μ (Metric.ball x₀ r)).toReal ≤ C_vol * r ^ n) ∧
  (∀ (x₀ : M) {r : ℝ}, r₀ ≤ r →
    μ (Metric.ball x₀ r) < ⊤ ∧ (μ (Metric.ball x₀ r)).toReal ≤ C_vol * Real.exp (α * r))

/-- Unfolding equation for `HasSubexponentialBallGrowth`. -/
theorem hasSubexponentialBallGrowth_def {μ : Measure M} {n : ℕ} {r₀ α C_vol : ℝ} :
    HasSubexponentialBallGrowth μ n r₀ α C_vol =
      ((∀ (x₀ : M) {r : ℝ}, 0 ≤ r → r ≤ r₀ →
          μ (Metric.ball x₀ r) < ⊤ ∧ (μ (Metric.ball x₀ r)).toReal ≤ C_vol * r ^ n) ∧
        (∀ (x₀ : M) {r : ℝ}, r₀ ≤ r →
          μ (Metric.ball x₀ r) < ⊤ ∧ (μ (Metric.ball x₀ r)).toReal ≤ C_vol * Real.exp (α * r))) :=
  rfl

@[simp, grind =]
theorem hasSubexponentialBallGrowth_iff {μ : Measure M} {n : ℕ} {r₀ α C_vol : ℝ} :
    HasSubexponentialBallGrowth μ n r₀ α C_vol ↔
      (∀ (x₀ : M) {r : ℝ}, 0 ≤ r → r ≤ r₀ →
        μ (Metric.ball x₀ r) < ⊤ ∧ (μ (Metric.ball x₀ r)).toReal ≤ C_vol * r ^ n) ∧
      (∀ (x₀ : M) {r : ℝ}, r₀ ≤ r →
        μ (Metric.ball x₀ r) < ⊤ ∧ (μ (Metric.ball x₀ r)).toReal ≤ C_vol * Real.exp (α * r)) :=
  Iff.rfl

private theorem exp_neg_half_le_div_pow (d : ℕ) {δ l : ℝ} (hδ : 0 < δ) (hl : 0 < l) :
    Real.exp (-(l * δ / 2)) ≤ (2 ^ d * (d.factorial : ℝ) / δ ^ d) / l ^ d := by
  have hfac : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  have h1 := (div_le_iff₀ hfac).mp
    (Real.pow_div_factorial_le_exp (x := l * δ / 2) (by positivity) d)
  rw [div_pow, mul_pow, div_le_iff₀ (pow_pos zero_lt_two d)] at h1
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (pow_pos hl d)]
  exact ((le_div_iff₀ (pow_pos hδ d)).mpr
    (show 1 * l ^ d * δ ^ d ≤ Real.exp (l * δ / 2) * ((d.factorial : ℝ) * 2 ^ d) by linarith))
    |>.trans_eq (by ring)

private theorem lintegral_exp_neg_dist_compl_ball_le [OpensMeasurableSpace M] {μ : Measure M}
    {n : ℕ} {r₀ α C_vol δ l : ℝ} (hμ : HasSubexponentialBallGrowth μ n r₀ α C_vol)
    (hα : 0 ≤ α) (hC : 0 < C_vol) (hδ : 0 < δ) (x₀ : M) (hl : 2 * α < l) :
    ∫⁻ x in (Metric.ball x₀ δ)ᶜ, ENNReal.ofReal (Real.exp (-l * dist x₀ x)) ∂μ ≤
      ENNReal.ofReal (2 * max (C_vol * r₀ ^ n) C_vol * Real.exp (-(l * δ / 2))) := by
  have hl_pos : 0 < l := by linarith
  have hrate : α - l < 0 := by linarith
  set C_M : ℝ := max (C_vol * r₀ ^ n) C_vol
  have hCM : 0 < C_M := lt_max_of_lt_right hC
  let V : ℝ → ℝ := Set.indicator (Ioi δ) (fun r ↦ C_M * Real.exp (α * r))
  have hball : ∀ r > 0, (μ.restrict (Metric.ball x₀ δ)ᶜ) (Metric.ball x₀ r) ≤
      ENNReal.ofReal (V r) := fun r hr ↦ by
    rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet]
    by_cases hrδ : r ≤ δ
    · have hempty : Metric.ball x₀ r ∩ (Metric.ball x₀ δ)ᶜ = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hx1, hx2⟩ ↦ hx2 (Metric.ball_subset_ball hrδ hx1)
      simp [hempty, V, not_lt.mpr hrδ]
    · have hVr : V r = C_M * Real.exp (α * r) := indicator_of_mem (mem_Ioi.mpr (not_le.mp hrδ)) _
      rw [hVr]; refine (measure_mono inter_subset_left).trans ?_
      by_cases hrr₀ : r ≤ r₀
      · obtain ⟨hfin, hto⟩ := hμ.1 x₀ hr.le hrr₀
        rw [← ENNReal.ofReal_toReal hfin.ne]; refine ENNReal.ofReal_le_ofReal (hto.trans ?_)
        exact ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrr₀ n) hC.le).trans
          (le_max_left _ _)).trans (le_mul_of_one_le_right hCM.le
          (Real.one_le_exp (mul_nonneg hα hr.le)))
      · obtain ⟨hfin, hto⟩ := hμ.2 x₀ (not_le.mp hrr₀).le
        rw [← ENNReal.ofReal_toReal hfin.ne]; exact ENNReal.ofReal_le_ofReal (hto.trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))
  have hf_eq : (fun r : ℝ ↦ l * Real.exp (-l * r) * V r) =
      Set.indicator (Ioi δ) (fun r ↦ (l * C_M) * Real.exp ((α - l) * r)) := by
    ext r; by_cases hr : r ∈ Ioi δ
    · simp only [V, indicator_of_mem hr, show l * Real.exp (-l * r) * (C_M * Real.exp (α * r)) =
        (l * C_M) * (Real.exp (-l * r) * Real.exp (α * r)) by ring, ← Real.exp_add]
      congr 2; ring
    · simp [V, hr]
  have hf_int : IntegrableOn (fun r : ℝ ↦ l * Real.exp (-l * r) * V r) (Ioi 0) :=
    hf_eq ▸ (integrable_indicator_iff measurableSet_Ioi).mpr
      ((integrableOn_exp_mul_Ioi hrate δ).const_mul (l * C_M)) |>.integrableOn
  refine (lintegral_ofReal_exp_neg_mul_dist_le_of_ball_le _ x₀ hl_pos
    (fun r _ ↦ indicator_nonneg (fun _ _ ↦ by positivity) r) hf_int hball).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [hf_eq, setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi hδ.le),
    integral_const_mul, integral_exp_mul_Ioi hrate δ,
    show -Real.exp ((α - l) * δ) / (α - l) = Real.exp ((α - l) * δ) / (l - α) by
      field_simp [hrate.ne, (show l - α ≠ 0 by linarith)]; ring]
  calc (l * C_M) * (Real.exp ((α - l) * δ) / (l - α))
      ≤ (l * C_M) * (Real.exp (-(l * δ / 2)) / (l / 2)) :=
        mul_le_mul_of_nonneg_left (div_le_div₀ (Real.exp_pos _).le
          (Real.exp_le_exp.mpr (by nlinarith)) (half_pos hl_pos) (by linarith)) (by positivity)
    _ = 2 * C_M * Real.exp (-(l * δ / 2)) := by field_simp [hl_pos.ne']

private theorem restrict_ball_le_pow {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) (x₀ : X) {d : ℕ} {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C)
    (hvol : ∀ {r : ℝ}, 0 < r → r ≤ ε →
      μ (Metric.ball x₀ r) < ⊤ ∧ (μ (Metric.ball x₀ r)).toReal ≤ C * r ^ d) :
    ∀ r > 0, (μ.restrict (Metric.ball x₀ ε)) (Metric.ball x₀ r) ≤ ENNReal.ofReal (C * r ^ d) := by
  intro r hr; rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet]
  by_cases hre : r ≤ ε
  · obtain ⟨hfin, hto⟩ := hvol hr hre
    exact (measure_mono inter_subset_left).trans
      ((ENNReal.ofReal_toReal hfin.ne).symm ▸ ENNReal.ofReal_le_ofReal hto)
  · obtain ⟨hfin, hto⟩ := hvol hε le_rfl
    exact (measure_mono inter_subset_right).trans ((ENNReal.ofReal_toReal hfin.ne).symm ▸
      ENNReal.ofReal_le_ofReal (hto.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le (not_le.mp hre).le d) hC)))

/-- Explicit constant governing exponential distance integrals under
`HasSubexponentialBallGrowth`. -/
def subexpDecayConst (n : ℕ) (r₀ C_vol : ℝ) : ℝ :=
  C_vol * (n.factorial : ℝ) +
    2 * max (C_vol * r₀ ^ n) C_vol * (2 ^ n * (n.factorial : ℝ) / r₀ ^ n) + 1

/-- Unfolding equation for `subexpDecayConst`. -/
theorem subexpDecayConst_def (n : ℕ) (r₀ C_vol : ℝ) :
    subexpDecayConst n r₀ C_vol =
      C_vol * (n.factorial : ℝ) +
        2 * max (C_vol * r₀ ^ n) C_vol * (2 ^ n * (n.factorial : ℝ) / r₀ ^ n) + 1 := rfl

/-- `subexpDecayConst n r₀ C_vol` is strictly positive for `r₀ > 0` and `C_vol > 0`. -/
theorem subexpDecayConst_pos (n : ℕ) {r₀ C_vol : ℝ} (hr₀ : 0 < r₀) (hC : 0 < C_vol) :
    0 < subexpDecayConst n r₀ C_vol := by
  rw [subexpDecayConst_def]
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hCM : 0 < max (C_vol * r₀ ^ n) C_vol := lt_max_of_lt_right hC
  positivity

private theorem exp_neg_dist_core [OpensMeasurableSpace M] {μ : Measure M}
    {n : ℕ} {r₀ α C_vol : ℝ} (hμ : HasSubexponentialBallGrowth μ n r₀ α C_vol)
    (hr₀ : 0 < r₀) (hα : 0 ≤ α) (hC : 0 < C_vol) (x₀ : M) {l : ℝ} (hl : 2 * α < l) :
    Integrable (fun x : M ↦ Real.exp (-l * dist x₀ x)) μ ∧
      ∫ x : M, Real.exp (-l * dist x₀ x) ∂μ < subexpDecayConst n r₀ C_vol / l ^ n := by
  have hl_pos : 0 < l := by linarith
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hCM : 0 < max (C_vol * r₀ ^ n) C_vol := lt_max_of_lt_right hC
  have hloc := lintegral_exp_neg_dist_le_of_ball_pow (μ.restrict (Metric.ball x₀ r₀)) x₀ hC.le
    hl_pos (restrict_ball_le_pow μ x₀ hr₀ hC.le fun hr hre ↦ hμ.1 x₀ hr.le hre)
  have hext : ∫⁻ x in (Metric.ball x₀ r₀)ᶜ, ENNReal.ofReal (Real.exp (-l * dist x₀ x)) ∂μ ≤
      ENNReal.ofReal ((2 * max (C_vol * r₀ ^ n) C_vol *
        (2 ^ n * (n.factorial : ℝ) / r₀ ^ n)) / l ^ n) :=
    (lintegral_exp_neg_dist_compl_ball_le hμ hα hC hr₀ x₀ hl).trans (ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_left (exp_neg_half_le_div_pow n hr₀ hl_pos) (by positivity)).trans_eq
        (mul_div_assoc _ _ _).symm))
  set B_sum : ℝ := C_vol * (n.factorial : ℝ) +
    2 * max (C_vol * r₀ ^ n) C_vol * (2 ^ n * (n.factorial : ℝ) / r₀ ^ n)
  have htot : ∫⁻ x : M, ENNReal.ofReal (Real.exp (-l * dist x₀ x)) ∂μ ≤
      ENNReal.ofReal (B_sum / l ^ n) := by
    rw [← lintegral_add_compl _ Metric.isOpen_ball.measurableSet]
    exact (add_le_add hloc hext).trans_eq
      (by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_div])
  obtain ⟨hint, hle⟩ := integrable_and_le_of_lintegral_le μ
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.dist continuous_id)))
    (fun _ ↦ (Real.exp_pos _).le) (by dsimp only [B_sum]; positivity) htot
  refine ⟨hint, hle.trans_lt (div_lt_div_of_pos_right ?_ (pow_pos hl_pos n))⟩
  rw [subexpDecayConst_def]; dsimp only [B_sum]; linarith

/-- Under `HasSubexponentialBallGrowth μ n r₀ α C_vol` (`r₀ > 0`, `α ≥ 0`, `C_vol > 0`), the
exponential distance weight `x ↦ exp (-l * dist x₀ x)` is `μ`-integrable for `l > 2 * α`. -/
theorem integrable_exp_neg_dist [OpensMeasurableSpace M] {μ : Measure M}
    {n : ℕ} {r₀ α C_vol : ℝ} (hμ : HasSubexponentialBallGrowth μ n r₀ α C_vol)
    (hr₀ : 0 < r₀) (hα : 0 ≤ α) (hC : 0 < C_vol) (x₀ : M) {l : ℝ} (hl : 2 * α < l) :
    Integrable (fun x : M ↦ Real.exp (-l * dist x₀ x)) μ :=
  (exp_neg_dist_core hμ hr₀ hα hC x₀ hl).1

/-- Quantitative non-strict distance-decay integral bound under `HasSubexponentialBallGrowth`: for
`l > 2 * α`, `∫ x, exp (-l * dist x₀ x) ∂μ ≤ subexpDecayConst n r₀ C_vol / l ^ n`. -/
theorem integral_exp_neg_dist_le [OpensMeasurableSpace M] {μ : Measure M}
    {n : ℕ} {r₀ α C_vol : ℝ} (hμ : HasSubexponentialBallGrowth μ n r₀ α C_vol)
    (hr₀ : 0 < r₀) (hα : 0 ≤ α) (hC : 0 < C_vol) (x₀ : M) {l : ℝ} (hl : 2 * α < l) :
    ∫ x : M, Real.exp (-l * dist x₀ x) ∂μ ≤ subexpDecayConst n r₀ C_vol / l ^ n :=
  (exp_neg_dist_core hμ hr₀ hα hC x₀ hl).2.le

/-- **Exponential distance-decay integral bound**: if `HasSubexponentialBallGrowth μ n r₀ α C_vol`
(`0 < r₀`, `0 ≤ α`, `0 < C_vol`), there exists `C' > 0` depending only on `(n, r₀, α, C_vol)`
such that for every `x₀ : M` and `l > 2 * α`, `x ↦ exp (-l * dist x₀ x)` is `μ`-integrable and
`∫ x, exp (-l * dist x₀ x) ∂μ < C' / l ^ n`. -/
theorem integral_exp_neg_dist_lt [OpensMeasurableSpace M] {μ : Measure M}
    {n : ℕ} {r₀ α C_vol : ℝ} (hμ : HasSubexponentialBallGrowth μ n r₀ α C_vol)
    (hr₀ : 0 < r₀) (hα : 0 ≤ α) (hC : 0 < C_vol) :
    ∃ C' > 0, ∀ (x₀ : M) {l : ℝ}, 2 * α < l →
      Integrable (fun x : M ↦ Real.exp (-l * dist x₀ x)) μ ∧
        ∫ x : M, Real.exp (-l * dist x₀ x) ∂μ < C' / l ^ n :=
  ⟨subexpDecayConst n r₀ C_vol, subexpDecayConst_pos n hr₀ hC,
    fun x₀ _ hl ↦ exp_neg_dist_core hμ hr₀ hα hC x₀ hl⟩

end SubexponentialBallGrowth

/-! ### 2. Bishop–Gromov space-form bridge, submanifold decay, and concrete witnesses -/

section SpaceFormAndSubmanifold

/-- **Bishop–Gromov space-form volume comparison bridge**: if geodesic balls in `(M, μ)` are finite
and bounded above by the constant-curvature `-s` (`s > 0`, `n ≥ 2`) space-form ball volume
`a_sph * ∫ t in 0..r, (sinh (√s * t) / √s) ^ (n - 1)`, then `μ` satisfies
`HasSubexponentialBallGrowth` at every scale `r₀ > 0` with exponential rate `(n - 1) * √s`. -/
theorem hasSubexponentialBallGrowth_of_spaceForm_bound
    {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M] {μ : Measure M}
    {n : ℕ} (hn : 2 ≤ n) {s r₀ a_sph : ℝ} (hs : 0 < s) (hr₀ : 0 < r₀) (ha : 0 < a_sph)
    (hfin : ∀ (x₀ : M) {r : ℝ}, 0 ≤ r → μ (Metric.ball x₀ r) < ⊤)
    (hvol : ∀ (x₀ : M) {r : ℝ}, 0 ≤ r →
      (μ (Metric.ball x₀ r)).toReal ≤
        a_sph * ∫ t in (0 : ℝ)..r, (Real.sinh (Real.sqrt s * t) / Real.sqrt s) ^ (n - 1)) :
    ∃ C_vol > 0, HasSubexponentialBallGrowth μ n r₀ (((n : ℝ) - 1) * Real.sqrt s) C_vol := by
  have hn1 : 1 ≤ n := by omega
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hn)
  have hn_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn1, Nat.cast_one]
  set α : ℝ := ((n : ℝ) - 1) * Real.sqrt s
  have hα_pos : 0 < α := mul_pos hn1_pos hsq
  set C₁ : ℝ := a_sph / (n : ℝ) * Real.exp (α * r₀)
  set C₂ : ℝ := a_sph * (1 / ((n : ℝ) - 1) / (2 * Real.sqrt s) ^ (n - 1) / Real.sqrt s)
  have hC₁ : 0 < C₁ := by dsimp only [C₁]; positivity
  have hC₂ : 0 < C₂ := by dsimp only [C₂]; positivity
  have hint_lhs : ∀ r : ℝ, IntervalIntegrable
      (fun t : ℝ ↦ (Real.sinh (Real.sqrt s * t) / Real.sqrt s) ^ (n - 1)) volume 0 r := fun r ↦
    (((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).div_const _).pow
      (n - 1)).intervalIntegrable 0 r
  have hsinh_nn : ∀ {t : ℝ}, 0 ≤ t → 0 ≤ Real.sinh (Real.sqrt s * t) / Real.sqrt s :=
    fun {t} ht ↦ div_nonneg (by
      have hexp : Real.exp (-(Real.sqrt s * t)) ≤ Real.exp (Real.sqrt s * t) :=
        Real.exp_le_exp.mpr (by nlinarith [hsq.le])
      rw [Real.sinh_eq]; linarith) hsq.le
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, ⟨fun x₀ r hr0 hrr₀ ↦ ⟨hfin x₀ hr0, ?_⟩,
    fun x₀ r hrr₀ ↦ ⟨hfin x₀ (hr₀.le.trans hrr₀), ?_⟩⟩⟩
  · have hmono := intervalIntegral.integral_mono_on
      (g := fun t : ℝ ↦ t ^ (n - 1) * Real.exp (α * r₀)) hr0 (hint_lhs r)
      (((continuous_pow (n - 1)).mul_const (Real.exp (α * r₀))).intervalIntegrable 0 r)
      fun t (ht : t ∈ Icc 0 r) ↦ by
        have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-2 * (Real.sqrt s * t)))
          (Real.exp_pos (Real.sqrt s * t)).le
        have h2 : Real.exp (Real.sqrt s * t) * Real.exp (-2 * (Real.sqrt s * t)) =
            Real.exp (-(Real.sqrt s * t)) := by rw [← Real.exp_add]; congr 1; ring
        have hstep : Real.sinh (Real.sqrt s * t) / Real.sqrt s ≤ t * Real.exp (Real.sqrt s * t) :=
          (div_le_iff₀ hsq).mpr (by rw [Real.sinh_eq]; linarith)
        have hpow := pow_le_pow_left₀ (hsinh_nn ht.1) hstep (n - 1)
        rw [mul_pow, ← Real.exp_nat_mul, hn_sub] at hpow
        exact hpow.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left (ht.2.trans hrr₀)
            hα_pos.le))) (pow_nonneg ht.1 _))
    rw [intervalIntegral.integral_mul_const, integral_pow, Nat.sub_add_cancel hn1,
      zero_pow (by omega), sub_zero, hn_sub, sub_add_cancel] at hmono
    exact ((hvol x₀ hr0).trans (mul_le_mul_of_nonneg_left hmono ha.le)).trans
      ((show a_sph * (r ^ n / (n : ℝ) * Real.exp (α * r₀)) = C₁ * r ^ n by
        dsimp only [C₁]; ring).trans_le
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₂.le) (pow_nonneg hr0 n)))
  · have hr0 : 0 ≤ r := hr₀.le.trans hrr₀
    have hmono := intervalIntegral.integral_mono_on
      (g := fun t : ℝ ↦ (1 / (2 * Real.sqrt s) ^ (n - 1)) * Real.exp (α * t)) hr0 (hint_lhs r)
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul _)
        |>.intervalIntegrable 0 r) fun t (ht : t ∈ Icc 0 r) ↦ by
        have hsh : Real.sinh (Real.sqrt s * t) ≤ Real.exp (Real.sqrt s * t) / 2 := by
          rw [Real.sinh_eq]; linarith [Real.exp_pos (-(Real.sqrt s * t))]
        have hpow := pow_le_pow_left₀ (hsinh_nn ht.1) ((div_le_div_of_nonneg_right hsh hsq.le)
          |>.trans_eq (show Real.exp (Real.sqrt s * t) / 2 / Real.sqrt s =
            (1 / (2 * Real.sqrt s)) * Real.exp (Real.sqrt s * t) by ring)) (n - 1)
        rw [mul_pow, one_div_pow, ← Real.exp_nat_mul, hn_sub] at hpow
        exact hpow.trans_eq (by dsimp only [α]; rw [mul_assoc])
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) r,
        HasDerivAt (fun x : ℝ ↦ Real.exp (α * x) / α) (Real.exp (α * t)) t := fun t _ ↦
      (((Real.hasDerivAt_exp (α * t)).comp t
        (by simpa using (hasDerivAt_id t).const_mul α)).div_const α).congr_deriv
        (by field_simp [hα_pos.ne'])
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 r)]
      at hmono
    have hbd := (hmono.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity))
      (by positivity))).trans_eq (show (1 / (2 * Real.sqrt s) ^ (n - 1)) * (Real.exp (α * r) / α) =
        (1 / ((n : ℝ) - 1) / (2 * Real.sqrt s) ^ (n - 1) / Real.sqrt s) * Real.exp (α * r) by
        dsimp only [α]; field_simp [hn1_pos.ne', hsq.ne'])
    exact ((hvol x₀ hr0).trans (mul_le_mul_of_nonneg_left hbd ha.le)).trans
      ((show a_sph * ((1 / ((n : ℝ) - 1) / (2 * Real.sqrt s) ^ (n - 1) / Real.sqrt s) *
          Real.exp (α * r)) = C₂ * Real.exp (α * r) by dsimp only [C₂]; ring).trans_le
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁.le) (Real.exp_pos _).le))

/-- Complete smooth boundaryless Riemannian manifolds of dimension `n ≥ 2` with Ricci curvature
bounded below by `-(n - 1) * s` (`s > 0`) satisfy `HasSubexponentialBallGrowth` at every scale
`r₀ > 0` with exponential rate `(n - 1) * √s`. -/
theorem hasSubexponentialBallGrowth_riemannianVolume_of_ricci_ge
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hdim : 2 ≤ Module.finrank ℝ E) {s r₀ : ℝ} (hs : 0 < s) (hr₀ : 0 < r₀)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * (-s) * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w) :
    ∃ C_vol > 0, HasSubexponentialBallGrowth (TauCeti.riemannianVolume I M)
      (Module.finrank ℝ E) r₀ (((Module.finrank ℝ E : ℝ) - 1) * Real.sqrt s) C_vol := by
  have hproper : ProperSpace M := TauCeti.Manifold.properSpace_of_completeSpace I
  refine hasSubexponentialBallGrowth_of_spaceForm_bound hdim hs hr₀
    (TauCeti.Manifold.unitSphereVolume_pos (le_trans one_le_two hdim))
    (fun _ _ _ ↦ measure_ball_lt_top) fun x₀ r hr ↦ ?_
  have hbg := TauCeti.Manifold.riemannianVolume_ball_le_modelBallVolume hdim (K := -s) hRic x₀ hr
  rw [Measure.real] at hbg
  refine hbg.trans_eq ?_
  rw [TauCeti.Manifold.modelBallVolume_def,
    TauCeti.Manifold.modelBallRadius_of_nonpos (neg_nonpos.mpr hs.le) hr]
  congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [TauCeti.Manifold.modelSine_of_neg (neg_lt_zero.mpr hs), neg_neg]

/-- **Submanifold ambient-distance decay integral**: given an ambient space `(M, μ_M)` satisfying
`HasSubexponentialBallGrowth μ_M n r₀ α C_M` and a mapped metric-measure space `(H, μ_H)`
(`ι : H → M`) with local distortion control `dist (ι y₀) (ι y₁) < ε₀ → c_lip * dist y₀ y₁ ≤
dist (ι y₀) (ι y₁)`, small-ball volume bound `(μ_H (ball y₀ r)).toReal ≤ C_H * r ^ m`, and exterior
tubular measure transfer onto `(ball (ι y₀) δ)ᶜ` (`δ > 0`), there exists `C'' > 0` such that for
every `y₀ : H` and `l > 4 * α`, `y ↦ exp (-l * dist (ι y₀) (ι y))` is `μ_H`-integrable with
`∫ y, exp (-l * dist (ι y₀) (ι y)) ∂μ_H < C'' / l ^ m`. -/
theorem integral_submanifold_exp_neg_ambient_dist_lt
    {M H : Type*} [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    [PseudoMetricSpace H] [MeasurableSpace H] [OpensMeasurableSpace H]
    {μ_M : Measure M} {μ_H : Measure H} {ι : H → M} (hι : Continuous ι)
    {n m : ℕ} {r₀ α C_M ε₀ ε δ c_lip C_H C_tub : ℝ}
    (hM : HasSubexponentialBallGrowth μ_M n r₀ α C_M) (hα : 0 ≤ α) (hCM : 0 < C_M)
    (hε₀ : 0 < ε₀) (hε : 0 < ε) (hδ : 0 < δ) (hcl : 0 < c_lip) (hCH : 0 < C_H) (hCtub : 0 < C_tub)
    (hdist_lip : ∀ y₀ y₁ : H, dist (ι y₀) (ι y₁) < ε₀ → c_lip * dist y₀ y₁ ≤ dist (ι y₀) (ι y₁))
    (hvol_H : ∀ (y₀ : H) {r : ℝ}, 0 < r → r ≤ ε →
      μ_H (Metric.ball y₀ r) < ⊤ ∧ (μ_H (Metric.ball y₀ r)).toReal ≤ C_H * r ^ m)
    (htub : ∀ (y₀ : H) {l : ℝ}, 4 * α < l →
      ∫⁻ y in (Metric.ball y₀ ε)ᶜ, ENNReal.ofReal (Real.exp (-l * dist (ι y₀) (ι y))) ∂μ_H ≤
        ENNReal.ofReal C_tub * ∫⁻ x in (Metric.ball (ι y₀) δ)ᶜ,
          ENNReal.ofReal (Real.exp (-(l / 2) * dist (ι y₀) x)) ∂μ_M) :
    ∃ C'' > 0, ∀ (y₀ : H) {l : ℝ}, 4 * α < l →
      Integrable (fun y : H ↦ Real.exp (-l * dist (ι y₀) (ι y))) μ_H ∧
        ∫ y : H, Real.exp (-l * dist (ι y₀) (ι y)) ∂μ_H < C'' / l ^ m := by
  set c' : ℝ := min c_lip (ε₀ / ε)
  have hc' : 0 < c' := lt_min hcl (div_pos hε₀ hε)
  set C_M' : ℝ := max (C_M * r₀ ^ n) C_M
  have hCM' : 0 < C_M' := lt_max_of_lt_right hCM
  have hfac_m : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  set B_sum : ℝ := C_H * (m.factorial : ℝ) / c' ^ m +
    C_tub * (2 * C_M' * (4 ^ m * (m.factorial : ℝ) / δ ^ m))
  refine ⟨B_sum + 1, by dsimp only [B_sum]; positivity, fun y₀ l hl ↦ ?_⟩
  have hl_pos : 0 < l := by linarith
  have hloc_lip : ∀ y ∈ Metric.ball y₀ ε, c' * dist y₀ y ≤ dist (ι y₀) (ι y) := fun y hy ↦ by
    by_cases hd : dist (ι y₀) (ι y) < ε₀
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) dist_nonneg).trans (hdist_lip y₀ y hd)
    · have hy_lt : dist y₀ y < ε := by rw [dist_comm]; exact Metric.mem_ball.mp hy
      exact ((mul_le_mul_of_nonneg_right (min_le_right _ _) dist_nonneg).trans
        (by rw [div_mul_eq_mul_div, div_le_iff₀ hε]; nlinarith)).trans (not_lt.mp hd)
  have hloc_lint :
      ∫⁻ y in Metric.ball y₀ ε, ENNReal.ofReal (Real.exp (-l * dist (ι y₀) (ι y))) ∂μ_H ≤
        ENNReal.ofReal ((C_H * (m.factorial : ℝ) / c' ^ m) / l ^ m) := by
    refine (setLIntegral_mono' Metric.isOpen_ball.measurableSet fun y hy ↦
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (by nlinarith [hloc_lip y hy] : -l * dist (ι y₀) (ι y) ≤ -(l * c') * dist y₀ y))).trans ?_
    refine (lintegral_exp_neg_dist_le_of_ball_pow (μ_H.restrict (Metric.ball y₀ ε)) y₀ hCH.le
      (mul_pos hl_pos hc') (restrict_ball_le_pow μ_H y₀ hε hCH.le fun hr hre ↦ hvol_H y₀ hr hre))
      |>.trans_eq ?_
    congr 1; rw [mul_pow, div_div, mul_comm (c' ^ m) (l ^ m)]
  have hext_lint :
      ∫⁻ y in (Metric.ball y₀ ε)ᶜ, ENNReal.ofReal (Real.exp (-l * dist (ι y₀) (ι y))) ∂μ_H ≤
        ENNReal.ofReal ((C_tub * (2 * C_M' * (4 ^ m * (m.factorial : ℝ) / δ ^ m))) / l ^ m) := by
    refine ((htub y₀ hl).trans (mul_le_mul_right (lintegral_exp_neg_dist_compl_ball_le hM hα
      hCM hδ (ι y₀) (by linarith)) _)).trans ?_
    rw [← ENNReal.ofReal_mul hCtub.le]; refine ENNReal.ofReal_le_ofReal ?_
    have hexp_pow := exp_neg_half_le_div_pow m hδ (half_pos hl_pos)
    rw [show (2 : ℝ) ^ m * (m.factorial : ℝ) / δ ^ m / (l / 2) ^ m =
        (4 ^ m * (m.factorial : ℝ) / δ ^ m) / l ^ m by
      rw [div_pow, show (4 : ℝ) ^ m = 2 ^ m * 2 ^ m by rw [← mul_pow]; norm_num]
      field_simp [hl_pos.ne']] at hexp_pow
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_pow (by positivity))
      hCtub.le).trans_eq (by dsimp only [C_M']; ring)
  have htot_lint : ∫⁻ y : H, ENNReal.ofReal (Real.exp (-l * dist (ι y₀) (ι y))) ∂μ_H ≤
      ENNReal.ofReal (B_sum / l ^ m) := by
    rw [← lintegral_add_compl _ Metric.isOpen_ball.measurableSet]
    exact (add_le_add hloc_lint hext_lint).trans_eq
      (by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_div])
  obtain ⟨hint, hle⟩ := integrable_and_le_of_lintegral_le μ_H
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.dist hι)))
    (fun _ ↦ (Real.exp_pos _).le) (by dsimp only [B_sum]; positivity) htot_lint
  exact ⟨hint, hle.trans_lt (div_lt_div_of_pos_right (by linarith) (pow_pos hl_pos m))⟩

private theorem hasSubexponentialBallGrowth_addHaar
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {r₀ α : ℝ} (hr₀ : 0 < r₀) (hα : 0 < α) :
    ∃ C_vol > 0, HasSubexponentialBallGrowth μ (Module.finrank ℝ E) r₀ α C_vol := by
  set d := Module.finrank ℝ E
  set u := (μ (Metric.ball (0 : E) 1)).toReal
  have hu_pos : 0 < u := ENNReal.toReal_pos
    (Metric.measure_ball_pos μ (0 : E) zero_lt_one).ne' measure_ball_lt_top.ne
  have hfac : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  set C_vol : ℝ := u * (1 + (d.factorial : ℝ) / α ^ d)
  refine ⟨C_vol, by dsimp only [C_vol]; positivity, ⟨fun x₀ r hr0 _ ↦ ⟨measure_ball_lt_top, ?_⟩,
    fun x₀ r hrr₀ ↦ ⟨measure_ball_lt_top, ?_⟩⟩⟩
  · rw [Measure.addHaar_ball μ x₀ hr0, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr0 d)]
    exact (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right
      (by dsimp only [C_vol]; linarith [show 0 ≤ u * ((d.factorial : ℝ) / α ^ d) by positivity])
      (pow_nonneg hr0 d))
  · have hr0 : 0 ≤ r := hr₀.le.trans hrr₀
    rw [Measure.addHaar_ball μ x₀ hr0, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr0 d)]
    have hpow := Real.pow_div_factorial_le_exp (x := α * r) (mul_nonneg hα.le hr0) d
    have h1 : α ^ d * r ^ d ≤ Real.exp (α * r) * (d.factorial : ℝ) := by
      rw [mul_pow] at hpow; exact (div_le_iff₀ hfac).mp hpow
    have h2 : r ^ d ≤ ((d.factorial : ℝ) / α ^ d) * Real.exp (α * r) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hα d)]; linarith
    exact (mul_comm _ _).trans_le ((mul_le_mul_of_nonneg_left h2 hu_pos.le).trans
      (by dsimp only [C_vol]; linarith [show 0 ≤ u * Real.exp (α * r) by positivity]))

/-- Concrete `[Nontrivial]` instance: `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`) with Lebesgue measure
satisfies `HasSubexponentialBallGrowth` at scale `1` and rate `1`. -/
theorem hasSubexponentialBallGrowth_euclideanSpace {n : ℕ} (hn : 1 ≤ n) :
    ∃ C_vol > 0,
      HasSubexponentialBallGrowth (volume : Measure (EuclideanSpace ℝ (Fin n))) n 1 1 C_vol := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (M := EuclideanSpace ℝ (Fin n)) (by rw [hfin]; omega)
  simpa only [hfin] using
    hasSubexponentialBallGrowth_addHaar (volume : Measure (EuclideanSpace ℝ (Fin n)))
      zero_lt_one zero_lt_one

/-- Concrete `[Nontrivial]` instance: `Fin d → ℂ` (`d ≥ 1`) with Lebesgue measure satisfies
`HasSubexponentialBallGrowth` of real dimension `2 * d`. -/
theorem hasSubexponentialBallGrowth_pi_complex {d : ℕ} (hd : 1 ≤ d) :
    ∃ C_vol > 0,
      HasSubexponentialBallGrowth (volume : Measure (Fin d → ℂ)) (2 * d) 1 1 C_vol := by
  have hfin : Module.finrank ℝ (Fin d → ℂ) = 2 * d := by
    rw [Module.finrank_pi_fintype ℝ]; simp [Complex.finrank_real_complex, mul_comm]
  have : Nontrivial (Fin d → ℂ) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (M := Fin d → ℂ) (by rw [hfin]; omega)
  simpa only [hfin] using
    hasSubexponentialBallGrowth_addHaar (volume : Measure (Fin d → ℂ)) zero_lt_one zero_lt_one

/-- Concrete `[Nontrivial]` linear-subspace instance: any nontrivial real linear subspace
`S : Submodule ℝ (EuclideanSpace ℝ (Fin n))` equipped with an additive Haar measure satisfies
`HasSubexponentialBallGrowth` of dimension `finrank ℝ S`. -/
theorem hasSubexponentialBallGrowth_submodule {n : ℕ}
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin n))) [Nontrivial S]
    (μ_S : Measure S) [μ_S.IsAddHaarMeasure] :
    ∃ C_vol > 0, HasSubexponentialBallGrowth μ_S (Module.finrank ℝ S) 1 1 C_vol :=
  hasSubexponentialBallGrowth_addHaar μ_S zero_lt_one zero_lt_one

/-- Negative witness on `[Nontrivial]` carrier `ℝ`: Lebesgue measure on `ℝ` does not satisfy
`HasSubexponentialBallGrowth` with zero exponential rate `α = 0` for any `C_vol`. -/
theorem not_hasSubexponentialBallGrowth_real_zero_rate (C_vol : ℝ) :
    ¬ HasSubexponentialBallGrowth (volume : Measure ℝ) 1 1 0 C_vol := by
  intro h
  set r : ℝ := max 1 (max C_vol 0 + 1)
  have hr : 1 ≤ r := le_max_left 1 (max C_vol 0 + 1)
  obtain ⟨_, hbd⟩ := h.2 0 hr
  have hgt : max C_vol 0 + 1 ≤ r := le_max_right _ _
  have hr2 : 0 ≤ 2 * r := by linarith
  rw [Real.ball_eq_Ioo, Real.volume_Ioo, zero_mul, Real.exp_zero, mul_one,
    (show (0 : ℝ) + r - (0 - r) = 2 * r by ring), ENNReal.toReal_ofReal hr2] at hbd
  linarith [le_max_left C_vol 0, le_max_right C_vol 0]

/-- Negative sharpness witness on `[Nontrivial]` carrier `ℝ`: when `l ≤ 0`, the exponential
distance weight `x ↦ exp (-l * dist 0 x)` is not integrable with respect to Lebesgue measure. -/
theorem not_integrable_exp_neg_dist_real_of_nonpos {l : ℝ} (hl : l ≤ 0) :
    ¬ Integrable (fun x : ℝ ↦ Real.exp (-l * dist (0 : ℝ) x)) volume := by
  intro hint
  have hmono : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioi (0 : ℝ)) volume :=
    hint.integrableOn.mono' measurable_const.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ ↦ by
        rw [Real.norm_eq_abs, abs_one]
        exact Real.one_le_exp (by nlinarith [dist_nonneg (x := (0 : ℝ)) (y := x)]))
  rcases (integrable_const_iff (μ := volume.restrict (Ioi (0 : ℝ)))).mp hmono with h1 | hfin
  · exact one_ne_zero h1
  · have hlt : volume (Ioi (0 : ℝ)) < ⊤ := by
      simpa [Measure.restrict_apply_univ] using hfin.measure_univ_lt_top
    simp [Real.volume_Ioi] at hlt

end SpaceFormAndSubmanifold

/-! ### 3. Schur and Young `L²` and `L∞` integral operator bounds -/

section SchurYoungBounds

/-- **Pointwise `L∞ → L∞` integral operator bound**: if `y ↦ ‖K x y‖` is `μ_Y`-integrable with
`∫ y, ‖K x y‖ ∂μ_Y ≤ M₁` and `‖f y‖ ≤ B` a.e., then `‖∫ y, K x y (f y) ∂μ_Y‖ ≤ M₁ * B`. -/
theorem norm_integral_apply_le_of_norm_le
    {X Y 𝕜 F G : Type*} [MeasurableSpace Y] {μ_Y : Measure Y}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedSpace ℝ G]
    {K : X → Y → F →L[𝕜] G} {f : Y → F} {M₁ B : ℝ} (hB : 0 ≤ B) {x : X}
    (hK_int : Integrable (fun y ↦ ‖K x y‖) μ_Y)
    (hM₁ : ∫ y, ‖K x y‖ ∂μ_Y ≤ M₁) (hf : ∀ᵐ y ∂μ_Y, ‖f y‖ ≤ B) :
    ‖∫ y, K x y (f y) ∂μ_Y‖ ≤ M₁ * B := by
  refine ((norm_integral_le_of_norm_le (hK_int.mul_const B) ?_).trans_eq
    (integral_mul_const B _)).trans (mul_le_mul_of_nonneg_right hM₁ hB)
  filter_upwards [hf] with y hy
  exact ((K x y).le_opNorm (f y)).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))

private theorem ae_lintegral_enorm_le_of_integral_norm_le {α β E : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [SeminormedAddCommGroup E]
    {g : α → β → E} {M : ℝ} (hint : ∀ᵐ a ∂μ, Integrable (fun b ↦ ‖g a b‖) ν)
    (hle : ∀ᵐ a ∂μ, ∫ b, ‖g a b‖ ∂ν ≤ M) :
    ∀ᵐ a ∂μ, ∫⁻ b, ‖g a b‖ₑ ∂ν ≤ ENNReal.ofReal M := by
  filter_upwards [hint, hle] with a ha hMa
  rw [show (fun b ↦ ‖g a b‖ₑ) = fun b ↦ ENNReal.ofReal ‖g a b‖ from
    funext fun _ ↦ by rw [ofReal_norm],
    ← ofReal_integral_eq_lintegral_ofReal ha (.of_forall fun _ ↦ norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hMa

private theorem eLpNorm_two_sq_eq_ofReal_integral {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {g : α → E} (hg_meas : AEStronglyMeasurable g μ)
    (hg_sq : Integrable (fun a ↦ ‖g a‖ ^ 2) μ) :
    eLpNorm g 2 μ ^ (2 : ℝ) = ENNReal.ofReal (∫ a, ‖g a‖ ^ 2 ∂μ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg_meas,
    ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero,
    ENNReal.rpow_one, ofReal_integral_eq_lintegral_ofReal hg_sq (.of_forall fun _ ↦ sq_nonneg _)]
  refine lintegral_congr fun _ ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]

/-- **Bochner `L² → L²` Schur test** for operator-valued integral kernels: if the row norms satisfy
`∫ y, ‖K x y‖ ∂μ_Y ≤ M₁` a.e. and the column norms satisfy `∫ x, ‖K x y‖ ∂μ_X ≤ M₂` a.e.
(`M₁, M₂ ≥ 0`), then for every square-integrable `f : Y → F`,
`∫ x, ‖∫ y, K x y (f y) ∂μ_Y‖ ^ 2 ∂μ_X ≤ M₁ * M₂ * ∫ y, ‖f y‖ ^ 2 ∂μ_Y`. -/
theorem integral_norm_integral_apply_sq_le
    {X Y 𝕜 F G : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ_X : Measure X} {μ_Y : Measure Y} [SFinite μ_X] [SFinite μ_Y]
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedSpace ℝ G]
    {K : X → Y → F →L[𝕜] G} (hK_meas : AEStronglyMeasurable (uncurry K) (μ_X.prod μ_Y))
    {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hrow_int : ∀ᵐ x ∂μ_X, Integrable (fun y ↦ ‖K x y‖) μ_Y)
    (hrow : ∀ᵐ x ∂μ_X, ∫ y, ‖K x y‖ ∂μ_Y ≤ M₁)
    (hcol_int : ∀ᵐ y ∂μ_Y, Integrable (fun x ↦ ‖K x y‖) μ_X)
    (hcol : ∀ᵐ y ∂μ_Y, ∫ x, ‖K x y‖ ∂μ_X ≤ M₂)
    {f : Y → F} (hf_meas : AEStronglyMeasurable f μ_Y)
    (hf_sq : Integrable (fun y ↦ ‖f y‖ ^ 2) μ_Y) :
    Integrable (fun x ↦ ‖∫ y, K x y (f y) ∂μ_Y‖ ^ 2) μ_X ∧
      ∫ x, ‖∫ y, K x y (f y) ∂μ_Y‖ ^ 2 ∂μ_X ≤ M₁ * M₂ * ∫ y, ‖f y‖ ^ 2 ∂μ_Y := by
  have hA_ofReal := ae_lintegral_enorm_le_of_integral_norm_le hrow_int hrow
  have hB_ofReal := ae_lintegral_enorm_le_of_integral_norm_le (g := fun y x ↦ K x y) hcol_int hcol
  have hf_mem : MemLp f 2 μ_Y := (memLp_two_iff_integrable_sq_norm hf_meas).mpr hf_sq
  have hTf_meas := TauCeti.aestronglyMeasurable_integral_apply hK_meas hf_meas
  have hTf_sq : Integrable (fun x ↦ ‖∫ y, K x y (f y) ∂μ_Y‖ ^ 2) μ_X :=
    (memLp_two_iff_integrable_sq_norm hTf_meas).mp
      (TauCeti.memLp_integral_apply hK_meas hf_mem (by norm_num)
        (by simpa only [ENNReal.ofReal] using hA_ofReal)
        (by simpa only [ENNReal.ofReal] using hB_ofReal))
  refine ⟨hTf_sq, ?_⟩
  have hsq_le := ENNReal.rpow_le_rpow (TauCeti.eLpNorm_integral_apply_le hK_meas hf_meas
    (p := 2) (by norm_num) hA_ofReal hB_ofReal) zero_le_two
  rw [eLpNorm_two_sq_eq_ofReal_integral hTf_meas hTf_sq,
    ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
    show (1 : ℝ) - (2 : ℝ≥0∞).toReal⁻¹ = (1 / 2 : ℝ) by norm_num,
    show (2 : ℝ≥0∞).toReal⁻¹ = (1 / 2 : ℝ) by norm_num,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
    ENNReal.rpow_one, ENNReal.rpow_one, eLpNorm_two_sq_eq_ofReal_integral hf_meas hf_sq,
    ← ENNReal.ofReal_mul hM₁, ← ENNReal.ofReal_mul (mul_nonneg hM₁ hM₂)] at hsq_le
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (mul_nonneg hM₁ hM₂) (integral_nonneg fun _ ↦ sq_nonneg _))).mp hsq_le

private theorem ae_lintegral_enorm_le_of_exp_decay
    {X Y M 𝕜 F G : Type*} [MeasurableSpace X] [MeasurableSpace Y] [PseudoMetricSpace M]
    {μ_X : Measure X} {μ_Y : Measure Y}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {K : X → Y → F →L[𝕜] G} {ι_X : X → M} {ι_Y : Y → M} {C_K l A_exp : ℝ} (hCK : 0 ≤ C_K)
    (hK : ∀ x y, ‖K x y‖ ≤ C_K * Real.exp (-l * dist (ι_X x) (ι_Y y)))
    (hrow : ∀ᵐ x ∂μ_X, ∫⁻ y, ENNReal.ofReal (Real.exp (-l * dist (ι_X x) (ι_Y y))) ∂μ_Y ≤
      ENNReal.ofReal A_exp) :
    ∀ᵐ x ∂μ_X, ∫⁻ y, ‖K x y‖ₑ ∂μ_Y ≤ ENNReal.ofReal (C_K * A_exp) := by
  filter_upwards [hrow] with x hx
  refine ((lintegral_mono fun y ↦ ?_).trans
    (lintegral_const_mul' (ENNReal.ofReal C_K) _ ENNReal.ofReal_ne_top).le).trans
    ((mul_le_mul_right hx _).trans_eq (ENNReal.ofReal_mul hCK).symm)
  rw [← ofReal_norm, ← ENNReal.ofReal_mul hCK]; exact ENNReal.ofReal_le_ofReal (hK x y)

/-- `L²` seminorm Schur bound for an exponentially decaying operator-valued kernel:
`‖x ↦ ∫ y, K x y (u y) ∂μ_Y‖_{L²(μ_X)} ≤ C_K * √(A_exp * B_exp) * ‖u‖_{L²(μ_Y)}`. -/
theorem eLpNorm_integral_expKernel_le_two
    {X Y M 𝕜 F G : Type*} [MeasurableSpace X] [MeasurableSpace Y] [PseudoMetricSpace M]
    {μ_X : Measure X} {μ_Y : Measure Y} [SFinite μ_X] [SFinite μ_Y]
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedSpace ℝ G]
    {K : X → Y → F →L[𝕜] G} (hK_meas : AEStronglyMeasurable (uncurry K) (μ_X.prod μ_Y))
    {ι_X : X → M} {ι_Y : Y → M} {C_K l A_exp B_exp : ℝ}
    (hCK : 0 ≤ C_K) (hA : 0 ≤ A_exp) (hB : 0 ≤ B_exp)
    (hK : ∀ x y, ‖K x y‖ ≤ C_K * Real.exp (-l * dist (ι_X x) (ι_Y y)))
    (hrow : ∀ᵐ x ∂μ_X, ∫⁻ y, ENNReal.ofReal (Real.exp (-l * dist (ι_X x) (ι_Y y))) ∂μ_Y ≤
      ENNReal.ofReal A_exp)
    (hcol : ∀ᵐ y ∂μ_Y, ∫⁻ x, ENNReal.ofReal (Real.exp (-l * dist (ι_X x) (ι_Y y))) ∂μ_X ≤
      ENNReal.ofReal B_exp)
    {u : Y → F} (hu : AEStronglyMeasurable u μ_Y) :
    eLpNorm (fun x ↦ ∫ y, K x y (u y) ∂μ_Y) 2 μ_X ≤
      ENNReal.ofReal (C_K * Real.sqrt (A_exp * B_exp)) * eLpNorm u 2 μ_Y := by
  have hcol' := ae_lintegral_enorm_le_of_exp_decay (K := fun y x ↦ K x y) (ι_X := ι_Y)
    (ι_Y := ι_X) (l := l) hCK (fun y x ↦ by rw [dist_comm]; exact hK x y) (by
      filter_upwards [hcol] with y hy; simpa only [dist_comm] using hy)
  refine (TauCeti.eLpNorm_integral_apply_le hK_meas hu (p := 2) (by norm_num)
    (ae_lintegral_enorm_le_of_exp_decay hCK hK hrow) hcol').trans_eq ?_
  congr 1
  rw [show (1 : ℝ) - (2 : ℝ≥0∞).toReal⁻¹ = (1 / 2 : ℝ) by norm_num,
    show (2 : ℝ≥0∞).toReal⁻¹ = (1 / 2 : ℝ) by norm_num,
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hCK hA) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hCK hB) (by norm_num),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg hCK hA) _),
    ← Real.mul_rpow (mul_nonneg hCK hA) (mul_nonneg hCK hB), ← Real.sqrt_eq_rpow]
  congr 1
  rw [show (C_K * A_exp) * (C_K * B_exp) = (C_K * C_K) * (A_exp * B_exp) by ring,
    Real.sqrt_mul (mul_nonneg hCK hCK), Real.sqrt_mul_self hCK]

/-- `L∞` seminorm Young bound for an exponentially decaying operator-valued kernel:
`‖x ↦ ∫ y, K x y (u y) ∂μ_Y‖_{L∞(μ_X)} ≤ C_K * A_exp * ‖u‖_{L∞(μ_Y)}`. -/
theorem eLpNorm_integral_expKernel_le_top
    {X Y M 𝕜 F G : Type*} [MeasurableSpace X] [MeasurableSpace Y] [PseudoMetricSpace M]
    {μ_X : Measure X} {μ_Y : Measure Y} [SFinite μ_X] [SFinite μ_Y]
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedSpace ℝ G]
    {K : X → Y → F →L[𝕜] G} (hK_meas : AEStronglyMeasurable (uncurry K) (μ_X.prod μ_Y))
    {ι_X : X → M} {ι_Y : Y → M} {C_K l A_exp : ℝ} (hCK : 0 ≤ C_K)
    (hK : ∀ x y, ‖K x y‖ ≤ C_K * Real.exp (-l * dist (ι_X x) (ι_Y y)))
    (hrow : ∀ᵐ x ∂μ_X, ∫⁻ y, ENNReal.ofReal (Real.exp (-l * dist (ι_X x) (ι_Y y))) ∂μ_Y ≤
      ENNReal.ofReal A_exp)
    {u : Y → F} (hu : AEStronglyMeasurable u μ_Y) :
    eLpNorm (fun x ↦ ∫ y, K x y (u y) ∂μ_Y) ∞ μ_X ≤
      ENNReal.ofReal (C_K * A_exp) * eLpNorm u ∞ μ_Y := by
  simpa only [ENNReal.toReal_top, inv_zero, sub_zero, ENNReal.rpow_one, ENNReal.rpow_zero,
    mul_one] using TauCeti.eLpNorm_integral_apply_le hK_meas hu (p := ∞) le_top
      (ae_lintegral_enorm_le_of_exp_decay hCK hK hrow) (B := ∞) (.of_forall fun _ ↦ le_top)

end SchurYoungBounds

/-! ### 4. Exponential-decay kernel composition algebra -/

section ChainMetricInequality

variable {M : Type*} [PseudoMetricSpace M]

private theorem dist_le_sum_Ico_chain (z : ℕ → M) :
    ∀ k : ℕ, dist (z 0) (z k) ≤ ∑ i ∈ Finset.range k, dist (z i) (z (i + 1))
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ]
    linarith [dist_triangle (z 0) (z k) (z (k + 1)), dist_le_sum_Ico_chain z k]

/-- **Metric `q`-chain localization inequality**: for any `(q + 1)`-step chain
`z : Fin (q + 2) → M` (`q : ℕ`), subset `W : Set M`, and localized step `h₀ : Fin (q + 1)`,
splitting half of each step's distance for intermediate integration leaves at least `1 / 8` of the
endpoint `W`-localized distance `dist (z 0) (z_last) + infDist (z 0) W + infDist (z_last) W`. -/
theorem chain_dist_infDist_ge_eighth {q : ℕ} (W : Set M) (z : Fin (q + 2) → M)
    (h₀ : Fin (q + 1)) :
    (1 / 8 : ℝ) * (dist (z 0) (z (Fin.last (q + 1))) +
        Metric.infDist (z 0) W + Metric.infDist (z (Fin.last (q + 1))) W) +
      (1 / 2 : ℝ) * (∑ i : Fin q, dist (z i.succ.castSucc) (z i.succ.succ)) ≤
      (∑ i : Fin (q + 1), dist (z i.castSucc) (z i.succ)) +
        Metric.infDist (z h₀.castSucc) W + Metric.infDist (z h₀.succ) W := by
  let zN : ℕ → M := fun k ↦ z ⟨k % (q + 2), Nat.mod_lt _ (by omega)⟩
  have hsum_full : (∑ i : Fin (q + 1), dist (z i.castSucc) (z i.succ)) =
      ∑ i ∈ Finset.range (q + 1), dist (zN i) (zN (i + 1)) := by
    rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [zN]
    rw [show (⟨(i : ℕ) % (q + 2), Nat.mod_lt _ (by omega)⟩ : Fin (q + 2)) = i.castSucc from
      Fin.ext (Nat.mod_eq_of_lt (by omega)),
      show (⟨((i : ℕ) + 1) % (q + 2), Nat.mod_lt _ (by omega)⟩ : Fin (q + 2)) = i.succ from
        Fin.ext (Nat.mod_eq_of_lt (by omega))]
  have hz0 : zN 0 = z 0 := by dsimp only [zN]; congr 1
  have hzlast : zN (q + 1) = z (Fin.last (q + 1)) := by
    dsimp only [zN]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
  have hzh₀ : zN h₀.1 = z h₀.castSucc := by
    dsimp only [zN]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
  have hchain_end : dist (z 0) (z (Fin.last (q + 1))) ≤
      ∑ i : Fin (q + 1), dist (z i.castSucc) (z i.succ) := by
    rw [hsum_full, ← hz0, ← hzlast]; exact dist_le_sum_Ico_chain zN (q + 1)
  have hchain_h₀ : dist (z 0) (z h₀.castSucc) ≤
      ∑ i : Fin (q + 1), dist (z i.castSucc) (z i.succ) := by
    rw [hsum_full, ← hz0, ← hzh₀]
    exact (dist_le_sum_Ico_chain zN h₀.1).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ ↦ dist_nonneg)
  have htail_le : ∑ i : Fin q, dist (z i.succ.castSucc) (z i.succ.succ) ≤
      ∑ i : Fin (q + 1), dist (z i.castSucc) (z i.succ) := by
    rw [Fin.sum_univ_succ]
    linarith [dist_nonneg (x := z (0 : Fin (q + 1)).castSucc) (y := z (0 : Fin (q + 1)).succ)]
  have hinf2 : Metric.infDist (z (Fin.last (q + 1))) W ≤
      Metric.infDist (z 0) W + dist (z 0) (z (Fin.last (q + 1))) := by
    rw [dist_comm]; exact Metric.infDist_le_infDist_add_dist
  linarith [Metric.infDist_le_infDist_add_dist (x := z 0) (y := z h₀.castSucc) (s := W),
    Metric.infDist_nonneg (x := z h₀.succ) (s := W),
    Metric.infDist_nonneg (x := z h₀.castSucc) (s := W)]

end ChainMetricInequality

section KernelCompositionAlgebra

variable {M A : Type*} [MeasurableSpace M] [NormedRing A] [NormedSpace ℝ A]

/-- Binary Bochner composition of two operator- or algebra-valued integral kernels:
`kernelComp μ K₁ K₂ x₁ x₂ = ∫ z, K₁ x₁ z * K₂ z x₂ ∂μ`. -/
def kernelComp (μ : Measure M) (K₁ K₂ : M → M → A) (x₁ x₂ : M) : A :=
  ∫ z, K₁ x₁ z * K₂ z x₂ ∂μ

/-- Unfolding equation for `kernelComp`. -/
theorem kernelComp_def (μ : Measure M) (K₁ K₂ : M → M → A) (x₁ x₂ : M) :
    kernelComp μ K₁ K₂ x₁ x₂ = ∫ z, K₁ x₁ z * K₂ z x₂ ∂μ := rfl

@[simp, grind =]
theorem kernelComp_apply (μ : Measure M) (K₁ K₂ : M → M → A) (x₁ x₂ : M) :
    kernelComp μ K₁ K₂ x₁ x₂ = ∫ z, K₁ x₁ z * K₂ z x₂ ∂μ := rfl

/-- Left zero absorption for binary Bochner kernel composition. -/
@[simp]
theorem kernelComp_zero_left (μ : Measure M) (K₂ : M → M → A) :
    kernelComp μ (0 : M → M → A) K₂ = 0 := by ext; simp

/-- Right zero absorption for binary Bochner kernel composition. -/
@[simp]
theorem kernelComp_zero_right (μ : Measure M) (K₁ : M → M → A) :
    kernelComp μ K₁ (0 : M → M → A) = 0 := by ext; simp

/-- Joint strong measurability is preserved by binary Bochner kernel composition on any
`s`-finite measure space. -/
theorem stronglyMeasurable_kernelComp {μ : Measure M} [SFinite μ]
    {K₁ K₂ : M → M → A} (h₁ : StronglyMeasurable (uncurry K₁))
    (h₂ : StronglyMeasurable (uncurry K₂)) :
    StronglyMeasurable (uncurry (kernelComp μ K₁ K₂)) :=
  ((h₁.comp_measurable (measurable_fst.fst.prodMk measurable_snd)).mul
    (h₂.comp_measurable (measurable_snd.prodMk measurable_fst.snd))).integral_prod_right'

/-- Left-associated `(q + 1)`-fold Bochner composition of kernels `K 0, K 1, ..., K q`. -/
def iteratedKernelComp (μ : Measure M) :
    ∀ {q : ℕ}, (Fin (q + 1) → M → M → A) → M → M → A
  | 0, K => K 0
  | _ + 1, K => kernelComp μ (iteratedKernelComp μ (fun i ↦ K i.castSucc)) (K (Fin.last _))

@[simp, grind =]
theorem iteratedKernelComp_zero (μ : Measure M) (K : Fin 1 → M → M → A) :
    iteratedKernelComp μ K = K 0 := rfl

@[simp, grind =]
theorem iteratedKernelComp_succ (μ : Measure M) {q : ℕ} (K : Fin (q + 2) → M → M → A) :
    iteratedKernelComp μ K =
      kernelComp μ (iteratedKernelComp μ (fun i ↦ K i.castSucc)) (K (Fin.last (q + 1))) := rfl

/-- Joint strong measurability of `iteratedKernelComp` on any `s`-finite measure space. -/
theorem stronglyMeasurable_iteratedKernelComp {μ : Measure M} [SFinite μ] :
    ∀ {q : ℕ} {K : Fin (q + 1) → M → M → A},
      (∀ h, StronglyMeasurable (uncurry (K h))) →
      StronglyMeasurable (uncurry (iteratedKernelComp μ K))
  | 0, _, hK => hK 0
  | _ + 1, _, hK =>
    stronglyMeasurable_kernelComp
      (stronglyMeasurable_iteratedKernelComp fun i ↦ hK i.castSucc) (hK (Fin.last _))

end KernelCompositionAlgebra

section KernelCompositionEstimates

private theorem kernel_prod_exp_le {A : Type*} [NormedRing A] {a₁ a₂ : A}
    {B₁ B₂ E₁ E₂ D_exp T : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (ha₁ : ‖a₁‖ ≤ B₁ * Real.exp E₁)
    (ha₂ : ‖a₂‖ ≤ B₂ * Real.exp E₂) (hexp : E₁ + E₂ ≤ D_exp + T) :
    ‖a₁ * a₂‖ ≤ (B₁ * B₂ * Real.exp D_exp) * Real.exp T :=
  ((norm_mul_le a₁ a₂).trans (mul_le_mul ha₁ ha₂ (norm_nonneg _)
    (mul_nonneg hB₁ (Real.exp_pos _).le))).trans
    (((show (B₁ * Real.exp E₁) * (B₂ * Real.exp E₂) = (B₁ * B₂) * Real.exp (E₁ + E₂) by
      rw [Real.exp_add]; ring).trans_le
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (mul_nonneg hB₁ hB₂))).trans_eq
      (by rw [Real.exp_add]; ring))

variable {M A : Type*} [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
  [NormedRing A] [NormedSpace ℝ A]

private theorem integrable_exp_neg_mul_sqrt_dist {μ : Measure M} {n : ℕ} {r₀ α C_vol l : ℝ}
    (hμ : HasSubexponentialBallGrowth μ n r₀ α C_vol)
    (hr₀ : 0 < r₀) (hα : 0 ≤ α) (hCv : 0 < C_vol) (x₂ : M) (hl : 2 * α < l) :
    Integrable (fun z : M ↦ Real.exp (-l * dist z x₂)) μ :=
  (integrable_exp_neg_dist hμ hr₀ hα hCv x₂ hl).congr
    (.of_forall fun _ ↦ by dsimp only; rw [dist_comm])

private theorem kernel_step_integral_bound {μ : Measure M} {n q : ℕ} {r₀ α C_vol c p D_exp : ℝ}
    (hμ : HasSubexponentialBallGrowth μ n r₀ α C_vol)
    (hr₀ : 0 < r₀) (hα : 0 ≤ α) (hCv : 0 < C_vol) (hc : 0 < c) (hp : 0 < p)
    (hp_large : 4 * α / c < Real.sqrt p)
    {C s : Fin (q + 2) → ℝ} (hC_nn : ∀ h, 0 ≤ C h) {f : M → A} (x₂ : M)
    (hpoint : ∀ z : M, ‖f z‖ ≤
      (((subexpDecayConst n r₀ C_vol * (2 / c) ^ n) ^ q * (∏ i : Fin (q + 1), C i.castSucc) *
          p ^ (((n : ℝ) + ∑ i : Fin (q + 1), s i.castSucc) / 2)) *
        (C (Fin.last (q + 1)) * p ^ (((n : ℝ) + s (Fin.last (q + 1))) / 2)) *
        Real.exp D_exp) * Real.exp (-(c / 2) * Real.sqrt p * dist z x₂)) :
    ‖∫ z, f z ∂μ‖ ≤
      (subexpDecayConst n r₀ C_vol * (2 / c) ^ n) ^ (q + 1) * (∏ h : Fin (q + 2), C h) *
        p ^ (((n : ℝ) + ∑ h : Fin (q + 2), s h) / 2) * Real.exp D_exp := by
  set C₀ : ℝ := subexpDecayConst n r₀ C_vol * (2 / c) ^ n
  have hC₀_pos : 0 < C₀ := mul_pos (subexpDecayConst_pos n hr₀ hCv) (by positivity)
  set B₁ : ℝ := C₀ ^ q * (∏ i : Fin (q + 1), C i.castSucc) *
    p ^ (((n : ℝ) + ∑ i : Fin (q + 1), s i.castSucc) / 2)
  set B₂ : ℝ := C (Fin.last (q + 1)) * p ^ (((n : ℝ) + s (Fin.last (q + 1))) / 2)
  have hrate : 2 * α < (c / 2) * Real.sqrt p := by
    have := (div_lt_iff₀ hc).mp hp_large; linarith
  have hint_base : Integrable (fun z : M ↦ Real.exp (-(c / 2) * Real.sqrt p * dist z x₂)) μ :=
    (integrable_exp_neg_mul_sqrt_dist hμ hr₀ hα hCv x₂ hrate).congr
      (.of_forall fun _ ↦ by dsimp only; ring_nf)
  have hstep : p ^ ((n : ℝ) / 2) * ∫ z, Real.exp (-(c / 2) * Real.sqrt p * dist z x₂) ∂μ ≤ C₀ := by
    have hc_int : ∫ z, Real.exp (-(c / 2) * Real.sqrt p * dist z x₂) ∂μ =
        ∫ z, Real.exp (-((c / 2) * Real.sqrt p) * dist x₂ z) ∂μ :=
      integral_congr_ae (.of_forall fun _ ↦ by dsimp only; rw [dist_comm]; ring_nf)
    refine (hc_int ▸ mul_le_mul_of_nonneg_left (integral_exp_neg_dist_le hμ hr₀ hα hCv x₂ hrate)
      (Real.rpow_pos_of_pos hp _).le).trans_eq ?_
    have hsq : (Real.sqrt p) ^ n = p ^ ((n : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hp.le, one_div_mul_eq_div]
    dsimp only [C₀]; rw [mul_pow, hsq, div_pow, div_pow]
    field_simp [hc.ne', (Real.rpow_pos_of_pos hp ((n : ℝ) / 2)).ne']
  refine (norm_integral_le_of_norm_le (hint_base.const_mul (B₁ * B₂ * Real.exp D_exp))
    (.of_forall hpoint)).trans ?_
  rw [integral_const_mul]
  have hrpow : p ^ (((n : ℝ) + ∑ i : Fin (q + 1), s i.castSucc) / 2) *
        p ^ (((n : ℝ) + s (Fin.last (q + 1))) / 2) =
      p ^ (((n : ℝ) + ∑ h : Fin (q + 2), s h) / 2) * p ^ ((n : ℝ) / 2) := by
    rw [← Real.rpow_add hp, ← Real.rpow_add hp, Fin.sum_univ_castSucc s]; congr 1; ring
  have hrearr : (B₁ * B₂ * Real.exp D_exp) * ∫ z, Real.exp (-(c / 2) * Real.sqrt p * dist z x₂) ∂μ =
      (C₀ ^ q * (∏ h : Fin (q + 2), C h) * p ^ (((n : ℝ) + ∑ h : Fin (q + 2), s h) / 2) *
        Real.exp D_exp) *
      (p ^ ((n : ℝ) / 2) * ∫ z, Real.exp (-(c / 2) * Real.sqrt p * dist z x₂) ∂μ) := by
    dsimp only [B₁, B₂]
    rw [show C₀ ^ q * (∏ i : Fin (q + 1), C i.castSucc) *
          p ^ (((n : ℝ) + ∑ i : Fin (q + 1), s i.castSucc) / 2) *
          (C (Fin.last (q + 1)) * p ^ (((n : ℝ) + s (Fin.last (q + 1))) / 2)) =
        C₀ ^ q * ((∏ i : Fin (q + 1), C i.castSucc) * C (Fin.last (q + 1))) *
          (p ^ (((n : ℝ) + ∑ i : Fin (q + 1), s i.castSucc) / 2) *
            p ^ (((n : ℝ) + s (Fin.last (q + 1))) / 2)) by ring,
      ← Fin.prod_univ_castSucc C, hrpow]
    ring
  rw [hrearr]
  exact (mul_le_mul_of_nonneg_left hstep (mul_nonneg (mul_nonneg (mul_nonneg
    (pow_nonneg hC₀_pos.le q) (Finset.prod_nonneg fun i _ ↦ hC_nn i))
    (Real.rpow_pos_of_pos hp _).le) (Real.exp_pos _).le)).trans_eq (by rw [pow_succ]; ring)

/-- Plain exponential-decay bound for the `(q + 1)`-fold kernel composition: for `K_h(x₁, x₂)`
bounded by `C_h * p ^ ((n + s_h) / 2) * exp (-c * √p * dist x₁ x₂)`, the composition decays at
rate `c / 2` independently of `q`. -/
theorem norm_iteratedKernelComp_le_of_exp_decay {μ : Measure M} {n : ℕ} {r₀ α C_vol c p : ℝ}
    (hμ : HasSubexponentialBallGrowth μ n r₀ α C_vol)
    (hr₀ : 0 < r₀) (hα : 0 ≤ α) (hCv : 0 < C_vol) (hc : 0 < c) (hp : 0 < p)
    (hp_large : 4 * α / c < Real.sqrt p) :
    ∀ {q : ℕ} {K : Fin (q + 1) → M → M → A} {C s : Fin (q + 1) → ℝ},
      (∀ h x₁ x₂, ‖K h x₁ x₂‖ ≤ C h * p ^ (((n : ℝ) + s h) / 2) *
        Real.exp (-c * Real.sqrt p * dist x₁ x₂)) →
      ∀ x₁ x₂,
        ‖iteratedKernelComp μ K x₁ x₂‖ ≤
          (subexpDecayConst n r₀ C_vol * (2 / c) ^ n) ^ q * (∏ h, C h) *
            p ^ (((n : ℝ) + ∑ h, s h) / 2) * Real.exp (-(c / 2) * Real.sqrt p * dist x₁ x₂)
  | 0, K, C, s, hK, x₁, x₂ => by
    simp only [iteratedKernelComp_zero, pow_zero, one_mul]
    rw [Fin.prod_univ_one C, Fin.sum_univ_one s]
    have hC0 : 0 ≤ C 0 := nonneg_of_mul_nonneg_left
      ((norm_nonneg (K 0 x₁ x₂)).trans (by simpa only [mul_assoc] using hK 0 x₁ x₂))
      (mul_pos (Real.rpow_pos_of_pos hp _) (Real.exp_pos _))
    refine (hK 0 x₁ x₂).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (mul_nonneg hC0 (Real.rpow_pos_of_pos hp _).le))
    linarith [mul_nonneg hc.le (mul_nonneg (Real.sqrt_nonneg p) (dist_nonneg (x := x₁) (y := x₂)))]
  | q + 1, K, C, s, hK, x₁, x₂ => by
    rw [iteratedKernelComp_succ, kernelComp_def]
    have hC_nn : ∀ h, 0 ≤ C h := fun h ↦ nonneg_of_mul_nonneg_left
      ((norm_nonneg (K h x₁ x₂)).trans (by simpa only [mul_assoc] using hK h x₁ x₂))
      (mul_pos (Real.rpow_pos_of_pos hp _) (Real.exp_pos _))
    have hIH := norm_iteratedKernelComp_le_of_exp_decay hμ hr₀ hα hCv hc hp hp_large
      (K := fun i : Fin (q + 1) ↦ K i.castSucc) (C := fun i : Fin (q + 1) ↦ C i.castSucc)
      (s := fun i : Fin (q + 1) ↦ s i.castSucc) (fun i y₁ y₂ ↦ hK i.castSucc y₁ y₂)
    refine kernel_step_integral_bound hμ hr₀ hα hCv hc hp hp_large hC_nn x₂ fun z ↦ ?_
    refine kernel_prod_exp_le
      (mul_nonneg (mul_nonneg (pow_nonneg (mul_pos (subexpDecayConst_pos n hr₀ hCv)
        (by positivity)).le q) (Finset.prod_nonneg fun i _ ↦ hC_nn i.castSucc))
        (Real.rpow_pos_of_pos hp _).le)
      (mul_nonneg (hC_nn _) (Real.rpow_pos_of_pos hp _).le)
      (hIH x₁ z) (hK (Fin.last (q + 1)) z x₂) ?_
    linarith [mul_le_mul_of_nonneg_left (dist_triangle x₁ z x₂)
      (mul_nonneg hc.le (Real.sqrt_nonneg p))]

private theorem norm_iteratedKernelComp_le_eighth {μ : Measure M} {n : ℕ} {r₀ α C_vol c p : ℝ}
    (hμ : HasSubexponentialBallGrowth μ n r₀ α C_vol)
    (hr₀ : 0 < r₀) (hα : 0 ≤ α) (hCv : 0 < C_vol) (hc : 0 < c) (hp : 0 < p)
    (hp_large : 4 * α / c < Real.sqrt p) (W : Set M) :
    ∀ {q : ℕ} {K : Fin (q + 1) → M → M → A} {C s : Fin (q + 1) → ℝ} (h₀ : Fin (q + 1)),
      (∀ h x₁ x₂, ‖K h x₁ x₂‖ ≤ C h * p ^ (((n : ℝ) + s h) / 2) *
        Real.exp (-c * Real.sqrt p * dist x₁ x₂)) →
      (∀ x₁ x₂, ‖K h₀ x₁ x₂‖ ≤ C h₀ * p ^ (((n : ℝ) + s h₀) / 2) *
        Real.exp (-c * Real.sqrt p * (dist x₁ x₂ + Metric.infDist x₁ W + Metric.infDist x₂ W))) →
      ∀ x₁ x₂,
        ‖iteratedKernelComp μ K x₁ x₂‖ ≤
          (subexpDecayConst n r₀ C_vol * (2 / c) ^ n) ^ q * (∏ h, C h) *
            p ^ (((n : ℝ) + ∑ h, s h) / 2) *
            Real.exp (-(c / 8) * Real.sqrt p *
              (dist x₁ x₂ + Metric.infDist x₁ W + Metric.infDist x₂ W))
  | 0, K, C, s, h₀, _, hK₀, x₁, x₂ => by
    rw [Fin.eq_zero h₀] at hK₀
    simp only [iteratedKernelComp_zero, pow_zero, one_mul]
    rw [Fin.prod_univ_one C, Fin.sum_univ_one s]
    have hC0 : 0 ≤ C 0 := nonneg_of_mul_nonneg_left
      ((norm_nonneg (K 0 x₁ x₂)).trans (by simpa only [mul_assoc] using hK₀ x₁ x₂))
      (mul_pos (Real.rpow_pos_of_pos hp _) (Real.exp_pos _))
    refine (hK₀ x₁ x₂).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (mul_nonneg hC0 (Real.rpow_pos_of_pos hp _).le))
    have hd_nn : 0 ≤ dist x₁ x₂ + Metric.infDist x₁ W + Metric.infDist x₂ W :=
      add_nonneg (add_nonneg dist_nonneg Metric.infDist_nonneg) Metric.infDist_nonneg
    linarith [mul_nonneg hc.le (mul_nonneg (Real.sqrt_nonneg p) hd_nn)]
  | q + 1, K, C, s, h₀, hK, hK₀, x₁, x₂ => by
    rw [iteratedKernelComp_succ, kernelComp_def]
    have hC_nn : ∀ h, 0 ≤ C h := fun h ↦ nonneg_of_mul_nonneg_left
      ((norm_nonneg (K h x₁ x₂)).trans (by simpa only [mul_assoc] using hK h x₁ x₂))
      (mul_pos (Real.rpow_pos_of_pos hp _) (Real.exp_pos _))
    refine kernel_step_integral_bound hμ hr₀ hα hCv hc hp hp_large hC_nn x₂ fun z ↦ ?_
    have hB₁_nn : 0 ≤ (subexpDecayConst n r₀ C_vol * (2 / c) ^ n) ^ q *
        (∏ i : Fin (q + 1), C i.castSucc) *
        p ^ (((n : ℝ) + ∑ i : Fin (q + 1), s i.castSucc) / 2) := mul_nonneg (mul_nonneg
      (pow_nonneg (mul_pos (subexpDecayConst_pos n hr₀ hCv) (by positivity)).le q)
      (Finset.prod_nonneg fun i _ ↦ hC_nn i.castSucc)) (Real.rpow_pos_of_pos hp _).le
    have hB₂_nn : 0 ≤ C (Fin.last (q + 1)) * p ^ (((n : ℝ) + s (Fin.last (q + 1))) / 2) :=
      mul_nonneg (hC_nn _) (Real.rpow_pos_of_pos hp _).le
    have hc_sq : 0 ≤ c * Real.sqrt p := mul_nonneg hc.le (Real.sqrt_nonneg p)
    set D : ℝ := dist x₁ x₂ + Metric.infDist x₁ W + Metric.infDist x₂ W
    refine Fin.lastCases (motive := fun h₀ : Fin (q + 2) ↦
      (∀ y₁ y₂, ‖K h₀ y₁ y₂‖ ≤ C h₀ * p ^ (((n : ℝ) + s h₀) / 2) *
        Real.exp (-c * Real.sqrt p * (dist y₁ y₂ + Metric.infDist y₁ W + Metric.infDist y₂ W))) →
      ‖iteratedKernelComp μ (fun i ↦ K i.castSucc) x₁ z * K (Fin.last (q + 1)) z x₂‖ ≤ _)
      ?_ ?_ h₀ hK₀
    · intro hKlast
      refine kernel_prod_exp_le hB₁_nn hB₂_nn
        (norm_iteratedKernelComp_le_of_exp_decay hμ hr₀ hα hCv hc hp hp_large
          (K := fun i : Fin (q + 1) ↦ K i.castSucc) (C := fun i : Fin (q + 1) ↦ C i.castSucc)
          (s := fun i : Fin (q + 1) ↦ s i.castSucc) (fun i y₁ y₂ ↦ hK i.castSucc y₁ y₂) x₁ z)
        (hKlast z x₂) ?_
      have hineq : (1 / 8 : ℝ) * D + (1 / 2 : ℝ) * dist z x₂ ≤ (1 / 2 : ℝ) * dist x₁ z +
          (dist z x₂ + Metric.infDist z W + Metric.infDist x₂ W) := by
        dsimp only [D]
        linarith [dist_triangle x₁ z x₂, Metric.infDist_le_infDist_add_dist (x := x₁) (y := z)
          (s := W), Metric.infDist_nonneg (x := z) (s := W),
          Metric.infDist_nonneg (x := x₂) (s := W), dist_nonneg (x := x₁) (y := z),
          dist_nonneg (x := z) (y := x₂)]
      linarith [mul_le_mul_of_nonneg_left hineq hc_sq]
    · intro i₀ hK₀'
      refine kernel_prod_exp_le hB₁_nn hB₂_nn
        (norm_iteratedKernelComp_le_eighth hμ hr₀ hα hCv hc hp hp_large W
          (K := fun i : Fin (q + 1) ↦ K i.castSucc) (C := fun i : Fin (q + 1) ↦ C i.castSucc)
          (s := fun i : Fin (q + 1) ↦ s i.castSucc) i₀
          (fun i y₁ y₂ ↦ hK i.castSucc y₁ y₂) hK₀' x₁ z)
        (hK (Fin.last (q + 1)) z x₂) ?_
      have htri₂ : Metric.infDist x₂ W ≤ Metric.infDist z W + dist z x₂ := by
        rw [dist_comm]; exact Metric.infDist_le_infDist_add_dist
      have hineq : (1 / 8 : ℝ) * D + (1 / 2 : ℝ) * dist z x₂ ≤
          (1 / 8 : ℝ) * (dist x₁ z + Metric.infDist x₁ W + Metric.infDist z W) + dist z x₂ := by
        dsimp only [D]; linarith [dist_triangle x₁ z x₂, dist_nonneg (x := z) (y := x₂)]
      linarith [mul_le_mul_of_nonneg_left hineq hc_sq]

/-- Well-definedness (Bochner integrability) of every intermediate composition step of
`iteratedKernelComp μ K` on an `s`-finite measure space whenever `√p > 4 * α / c`. -/
theorem integrable_iteratedKernelComp_step {μ : Measure M} [SFinite μ]
    {n : ℕ} {r₀ α C_vol c p : ℝ}
    (hμ : HasSubexponentialBallGrowth μ n r₀ α C_vol)
    (hr₀ : 0 < r₀) (hα : 0 ≤ α) (hCv : 0 < C_vol) (hc : 0 < c) (hp : 0 < p)
    (hp_large : 4 * α / c < Real.sqrt p)
    {q : ℕ} {K : Fin (q + 2) → M → M → A} {C s : Fin (q + 2) → ℝ}
    (hmeas : ∀ h, StronglyMeasurable (uncurry (K h)))
    (hK : ∀ h x₁ x₂, ‖K h x₁ x₂‖ ≤ C h * p ^ (((n : ℝ) + s h) / 2) *
      Real.exp (-c * Real.sqrt p * dist x₁ x₂))
    (x₁ x₂ : M) :
    Integrable
      (fun z ↦ iteratedKernelComp μ (fun i ↦ K i.castSucc) x₁ z * K (Fin.last (q + 1)) z x₂)
      μ := by
  have hC_nn : ∀ h, 0 ≤ C h := fun h ↦ nonneg_of_mul_nonneg_left
    ((norm_nonneg (K h x₁ x₂)).trans (by simpa only [mul_assoc] using hK h x₁ x₂))
    (mul_pos (Real.rpow_pos_of_pos hp _) (Real.exp_pos _))
  have hsm_int : StronglyMeasurable
      (fun z ↦ iteratedKernelComp μ (fun i ↦ K i.castSucc) x₁ z * K (Fin.last (q + 1)) z x₂) :=
    ((stronglyMeasurable_iteratedKernelComp (μ := μ)
      (K := fun i : Fin (q + 1) ↦ K i.castSucc) (fun i ↦ hmeas i.castSucc)).comp_measurable
      (measurable_const.prodMk measurable_id)).mul
      ((hmeas (Fin.last (q + 1))).comp_measurable (measurable_id.prodMk measurable_const))
  have hrate : 2 * α < c * Real.sqrt p := by have := (div_lt_iff₀ hc).mp hp_large; linarith
  have hint_exp : Integrable (fun z : M ↦ Real.exp (-c * Real.sqrt p * dist z x₂)) μ :=
    (integrable_exp_neg_mul_sqrt_dist hμ hr₀ hα hCv x₂ hrate).congr
      (.of_forall fun _ ↦ by dsimp only; ring_nf)
  have hpref := norm_iteratedKernelComp_le_of_exp_decay hμ hr₀ hα hCv hc hp hp_large
    (K := fun i : Fin (q + 1) ↦ K i.castSucc) (C := fun i : Fin (q + 1) ↦ C i.castSucc)
    (s := fun i : Fin (q + 1) ↦ s i.castSucc) (fun i y₁ y₂ ↦ hK i.castSucc y₁ y₂)
  set M₁ : ℝ := (subexpDecayConst n r₀ C_vol * (2 / c) ^ n) ^ q *
    (∏ i : Fin (q + 1), C i.castSucc) * p ^ (((n : ℝ) + ∑ i : Fin (q + 1), s i.castSucc) / 2)
  set M₂ : ℝ := C (Fin.last (q + 1)) * p ^ (((n : ℝ) + s (Fin.last (q + 1))) / 2)
  have hM₁ : 0 ≤ M₁ := mul_nonneg (mul_nonneg
    (pow_nonneg (mul_pos (subexpDecayConst_pos n hr₀ hCv) (by positivity)).le q)
    (Finset.prod_nonneg fun i _ ↦ hC_nn i.castSucc)) (Real.rpow_pos_of_pos hp _).le
  refine (hint_exp.const_mul (M₁ * M₂)).mono' hsm_int.aestronglyMeasurable (.of_forall fun z ↦ ?_)
  have hexp_le : Real.exp (-(c / 2) * Real.sqrt p * dist x₁ z) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
      linarith [mul_nonneg (half_pos hc).le
        (mul_nonneg (Real.sqrt_nonneg p) (dist_nonneg (x := x₁) (y := z)))])
  exact ((norm_mul_le _ _).trans (mul_le_mul
    ((hpref x₁ z).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp_le hM₁))
    (hK (Fin.last (q + 1)) z x₂) (norm_nonneg _) hM₁)).trans_eq (by ring)

/-- **Exponential-decay Schwartz-kernel composition algebra**: if `(M, μ)` satisfies
`HasSubexponentialBallGrowth μ n r₀ α C_vol` (`0 < r₀`, `0 ≤ α`, `0 < C_vol`), then there exists
`C₀ > 0` depending only on `(n, r₀, C_vol, c)` such that for any `(q + 1)`-tuple of kernels
`K : Fin (q + 1) → M → M → A` with derivative-order weights `s : Fin (q + 1) → ℝ` (`∑ h, s h = k`)
satisfying plain `exp (-c * √p * dist x₁ x₂)` decay on all factors and `W`-localized decay on at
least one factor `h₀`, whenever `p > 0` and `√p > 4 * α / c`, `D_p = iteratedKernelComp μ K`
satisfies `‖D_p x₁ x₂‖ ≤ C₀ ^ (q + 1) * (∏ h, C h) * p ^ ((n + k) / 2) *
  exp (-(c / 8) * √p * (dist x₁ x₂ + infDist x₁ W + infDist x₂ W))`. -/
theorem norm_iteratedKernelComp_le {μ : Measure M} {n : ℕ} {r₀ α C_vol c : ℝ}
    (hμ : HasSubexponentialBallGrowth μ n r₀ α C_vol)
    (hr₀ : 0 < r₀) (hα : 0 ≤ α) (hCv : 0 < C_vol) (hc : 0 < c) :
    ∃ C₀ > 0, ∀ {p k : ℝ}, 0 < p → 4 * α / c < Real.sqrt p →
      ∀ (W : Set M) {q : ℕ} {K : Fin (q + 1) → M → M → A} {C s : Fin (q + 1) → ℝ}
        (h₀ : Fin (q + 1)),
        ∑ h, s h = k →
        (∀ h x₁ x₂, ‖K h x₁ x₂‖ ≤ C h * p ^ (((n : ℝ) + s h) / 2) *
          Real.exp (-c * Real.sqrt p * dist x₁ x₂)) →
        (∀ x₁ x₂, ‖K h₀ x₁ x₂‖ ≤ C h₀ * p ^ (((n : ℝ) + s h₀) / 2) *
          Real.exp (-c * Real.sqrt p *
            (dist x₁ x₂ + Metric.infDist x₁ W + Metric.infDist x₂ W))) →
        ∀ x₁ x₂,
          ‖iteratedKernelComp μ K x₁ x₂‖ ≤
            C₀ ^ (q + 1) * (∏ h, C h) * p ^ (((n : ℝ) + k) / 2) *
              Real.exp (-(c / 8) * Real.sqrt p *
                (dist x₁ x₂ + Metric.infDist x₁ W + Metric.infDist x₂ W)) := by
  set C₀ : ℝ := max (subexpDecayConst n r₀ C_vol * (2 / c) ^ n) 1
  have hC₀_ge_one : 1 ≤ C₀ := le_max_right _ _
  refine ⟨C₀, zero_lt_one.trans_le hC₀_ge_one,
    fun {p k} hp hp_large W {q K C s} h₀ hsk hK hK₀ x₁ x₂ ↦ ?_⟩
  have hC_nn : ∀ h, 0 ≤ C h := fun h ↦ nonneg_of_mul_nonneg_left
    ((norm_nonneg (K h x₁ x₂)).trans (by simpa only [mul_assoc] using hK h x₁ x₂))
    (mul_pos (Real.rpow_pos_of_pos hp _) (Real.exp_pos _))
  have hbase := norm_iteratedKernelComp_le_eighth hμ hr₀ hα hCv hc hp hp_large W h₀ hK hK₀ x₁ x₂
  rw [hsk] at hbase
  have hpow_le : (subexpDecayConst n r₀ C_vol * (2 / c) ^ n) ^ q ≤ C₀ ^ (q + 1) :=
    (pow_le_pow_left₀ (mul_pos (subexpDecayConst_pos n hr₀ hCv) (by positivity)).le
      (le_max_left _ _) q).trans (pow_le_pow_right₀ hC₀_ge_one (Nat.le_succ q))
  exact hbase.trans (((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hpow_le (Finset.prod_nonneg fun i _ ↦ hC_nn i))
    (Real.rpow_pos_of_pos hp _).le) |> fun h ↦
    mul_le_mul_of_nonneg_right h (Real.exp_pos _).le))

end KernelCompositionEstimates

end MeasureTheory
