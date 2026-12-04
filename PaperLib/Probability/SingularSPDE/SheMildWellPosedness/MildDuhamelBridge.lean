/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.MildKernelBridge

import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.HeatVolterra
import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.KolmogorovPatch
import PaperLib.Probability.SingularSPDE.SheWalshCalculus.Calculus

/-!
# Whole-Line SHE Deterministic Duhamel Identities and Stochastic Fubini Bridges

Provides the deterministic heat-propagator Duhamel cancellation identities and slice/box
stochastic Fubini bridges for the whole-line 1D multiplicative stochastic heat equation
$\partial_t \mathcal{Z} = \frac{\alpha}{2}\partial_{xx}\mathcal{Z} +
\lambda \mathcal{Z}\,\xi$ in `ProbabilityTheory.SheCore`:

1. **Deterministic heat-propagator pairing and Duhamel cancellation**: spatial-pairing symmetry
   $\langle P_u^\alpha z_0, \psi \rangle = \langle z_0, P_u^\alpha \psi \rangle$ for
   sub-exponential initial data, Duhamel cancellation
   $\langle P_t^\alpha z_0, \varphi \rangle - \langle z_0, \varphi \rangle -
   \frac{\alpha}{2} \int_0^t \langle P_s^\alpha z_0, \varphi'' \rangle\,\mathrm{d}s = 0$, and the
   narrow-wedge caloric cancellation
   $\langle G_\alpha(t), \varphi \rangle - \langle G_\alpha(\varepsilon), \varphi \rangle -
   \frac{\alpha}{2} \int_\varepsilon^t \langle G_\alpha(s), \varphi'' \rangle\,\mathrm{d}s = 0$.
2. **Propagated kernel integrand and slice/box stochastic Fubini bridges**: definition and API of
   `shePropagatedIntegrand`, spatial integration of `sheKernelIntegrand` into
   `shePropagatedIntegrand`, joint measurability, `slice_and_box_stochastic_fubini` identifying
   $\langle Z_s, \psi \rangle - \langle \mathrm{det}_s, \psi \rangle$ and its time integral with
   Walsh integrals of `shePropagatedIntegrand`, together with pairing continuity, interval
   integrability on `Ioc`/`Icc`, and quadratic variation pairing reduction.

## Main declarations

* Deterministic Duhamel identities:
  `lineSpatialPairing_lineHeatPropagator_subexp`, `deterministic_duhamel_subexp_zero`,
  `lineSpatialPairing_lineHeatKernel_eq_propagator`, `deterministic_duhamel_narrowWedge_zero`.
* Propagated integrand API & stochastic Fubini bridges:
  `shePropagatedIntegrand`, `shePropagatedIntegrand_def`, `shePropagatedIntegrand_of_mem`,
  `shePropagatedIntegrand_of_not_mem`, `shePropagatedIntegrand_zero_coupling`,
  `shePropagatedIntegrand_zero_fun`, `integral_sheKernelIntegrand_eq_propagated`,
  `measurable_shePropagatedIntegrand`, `slice_and_box_stochastic_fubini`,
  `continuous_lineSpatialPairing_eval`, `intervalIntegrable_lineSpatialPairing_Ioc`,
  `intervalIntegrable_lineSpatialPairing_Icc`, `quadVar_pairing_eq_Ioc`.
* Under standard Lean axioms, non-vacuity witnesses:
  `shePropagatedIntegrand_lineNarrowWedgeCaloricPath_pos`,
  `deterministic_duhamel_subexp_zero_exp_witness`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ContDiff RealInnerProductSpace ProbabilityTheory

namespace ProbabilityTheory.SheCore

/-! ### Deterministic Duhamel and Heat-Propagator Pairing Helpers -/

section DeterministicDuhamel

private lemma measurable_lineHeatKernel_bridge (α : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ lineHeatKernel α p.1 p.2) := by
  simp_rw [lineHeatKernel_def]
  by_cases hα : 0 < α
  · have hs : MeasurableSet {p : ℝ × ℝ | 0 < α ∧ 0 < p.1} := by
      simp only [hα, true_and]; exact measurableSet_lt measurable_const measurable_fst
    exact Measurable.ite hs (by fun_prop) measurable_const
  · simp [hα]

private lemma integrable_lineHeatKernel_mul_subexp_mul_compact {α u : ℝ} (hα : 0 < α)
    (hu : 0 < u) {z₀ : C(ℝ, ℝ)} (hz₀ : HasSubexpGrowth z₀)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hsupp : HasCompactSupport ψ) :
    Integrable (fun p : ℝ × ℝ ↦ (lineHeatKernel α u (p.1 - p.2) * z₀ p.2) * ψ p.1)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  obtain ⟨C₀, hC₀, a₀, ha₀, hz₀_b⟩ := (hasSubexpGrowth_iff z₀).mp hz₀
  obtain ⟨R, B, _, hB, hsuppR, hBψ⟩ := compactSupport_bound_and_radius hψ hsupp
  have hmeas : Measurable (fun p : ℝ × ℝ ↦
      (lineHeatKernel α u (p.1 - p.2) * z₀ p.2) * ψ p.1) :=
    (((measurable_lineHeatKernel_bridge α).comp
      (measurable_const.prodMk (measurable_fst.sub measurable_snd))).mul
        (z₀.continuous.measurable.comp measurable_snd)).mul (hψ.measurable.comp measurable_fst)
  refine (integrable_prod_iff hmeas.aestronglyMeasurable).mpr ⟨.of_forall fun x ↦ ?_, ?_⟩
  · refine ((integrable_lineHeatKernel_mul_exp_abs hα hu a₀ x).const_mul (C₀ * |ψ x|)).mono'
      (hmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (lineHeatKernel_nonneg _ _ _)]
    calc lineHeatKernel α u (x - y) * |z₀ y| * |ψ x|
      _ ≤ lineHeatKernel α u (x - y) * (C₀ * Real.exp (a₀ * |y|)) * |ψ x| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hz₀_b y) (lineHeatKernel_nonneg _ _ _)) (abs_nonneg _)
      _ = C₀ * |ψ x| * (lineHeatKernel α u (x - y) * Real.exp (a₀ * |y|)) := by ring
  · let M₀ : ℝ := B * C₀ * (2 * Real.exp (a₀ * R + α * a₀ ^ 2 * u / 2))
    have hM₀_nn : 0 ≤ M₀ := by positivity
    have hdom : Integrable (fun x : ℝ ↦ (Icc (-R) R).indicator (fun _ ↦ M₀) x) :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    refine hdom.mono' hmeas.aestronglyMeasurable.norm.integral_prod_right' (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    by_cases hx : |x| ≤ R
    · rw [indicator_of_mem (abs_le.mp hx)]
      have hpt : ∀ y : ℝ, ‖(lineHeatKernel α u (x - y) * z₀ y) * ψ x‖ ≤
          (|ψ x| * C₀) * (lineHeatKernel α u (x - y) * Real.exp (a₀ * |y|)) := fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (lineHeatKernel_nonneg _ _ _)]
        calc lineHeatKernel α u (x - y) * |z₀ y| * |ψ x|
          _ ≤ lineHeatKernel α u (x - y) * (C₀ * Real.exp (a₀ * |y|)) * |ψ x| :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hz₀_b y) (lineHeatKernel_nonneg _ _ _)) (abs_nonneg _)
          _ = |ψ x| * C₀ * (lineHeatKernel α u (x - y) * Real.exp (a₀ * |y|)) := by ring
      have hint_x := ((integrable_lineHeatKernel_mul_exp_abs hα hu a₀ x).const_mul (|ψ x| * C₀))
      have hint_n : Integrable (fun y : ℝ ↦ ‖(lineHeatKernel α u (x - y) * z₀ y) * ψ x‖) :=
        hint_x.mono'
          (hmeas.comp (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable
          (.of_forall fun y ↦ by rw [norm_norm]; exact hpt y)
      calc ∫ y : ℝ, ‖(lineHeatKernel α u (x - y) * z₀ y) * ψ x‖
        _ ≤ ∫ y : ℝ, (|ψ x| * C₀) * (lineHeatKernel α u (x - y) * Real.exp (a₀ * |y|)) :=
            integral_mono hint_n hint_x hpt
        _ = (|ψ x| * C₀) * ∫ y : ℝ, lineHeatKernel α u (x - y) * Real.exp (a₀ * |y|) :=
            MeasureTheory.integral_const_mul _ _
        _ ≤ (B * C₀) * (2 * Real.exp (a₀ * R + α * a₀ ^ 2 * u / 2)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right (hBψ x) hC₀) ?_
              (integral_nonneg fun _ ↦ mul_nonneg (lineHeatKernel_nonneg _ _ _)
                (Real.exp_pos _).le) (mul_nonneg hB hC₀)
            exact (integral_lineHeatKernel_mul_exp_abs_le hα hu ha₀ x).trans
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
                (add_le_add (mul_le_mul_of_nonneg_left hx ha₀) le_rfl)) zero_le_two)
        _ = M₀ := by dsimp only [M₀]
    · have h0 : ψ x = 0 := hsuppR x (not_le.mp hx)
      simp only [h0, mul_zero, norm_zero, integral_zero]
      exact indicator_nonneg (fun _ _ ↦ hM₀_nn) x

/-- **Spatial-pairing symmetry of `lineHeatPropagator`**: for $\alpha > 0$, $u > 0$, continuous
sub-exponential $z_0 \in C(\mathbb{R})$, and $\psi \in C_c(\mathbb{R})$,
$\langle P_u^\alpha z_0, \psi \rangle = \int_{\mathbb{R}} z_0(y) (P_u^\alpha \psi)(y)\,dy$. -/
theorem lineSpatialPairing_lineHeatPropagator_subexp {α u : ℝ} (hα : 0 < α) (hu : 0 < u)
    {z₀ : C(ℝ, ℝ)} (hz₀ : HasSubexpGrowth z₀) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hsupp : HasCompactSupport ψ) :
    lineSpatialPairing (lineHeatPropagator α u z₀) ψ =
      ∫ y : ℝ, z₀ y * lineHeatPropagator α u ψ y := by
  rw [lineSpatialPairing_def]
  simp_rw [lineHeatPropagator_def, ← MeasureTheory.integral_mul_const]
  rw [integral_integral_swap (integrable_lineHeatKernel_mul_subexp_mul_compact hα hu hz₀ hψ hsupp)]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  have heq : (fun x : ℝ ↦ lineHeatKernel α u (x - y) * z₀ y * ψ x) =
      fun x : ℝ ↦ z₀ y * (lineHeatKernel α u (y - x) * ψ x) := funext fun x ↦ by
    rw [← lineHeatKernel_neg α u (y - x), neg_sub]; ring
  rw [heq, MeasureTheory.integral_const_mul]

private lemma integrable_duhamel_deriv_deriv {α : ℝ} (t : ℝ) (hα : 0 < α)
    {z₀ : C(ℝ, ℝ)} (hz₀ : HasSubexpGrowth z₀) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hsupp : HasCompactSupport ψ) :
    Integrable (fun q : ℝ × ℝ ↦ z₀ q.2 * lineHeatPropagator α q.1 ψ q.2)
      (((volume : Measure ℝ).restrict (Ioc 0 t)).prod (volume : Measure ℝ)) := by
  obtain ⟨C₀, hC₀, a₀, ha₀, hz₀_b⟩ := (hasSubexpGrowth_iff z₀).mp hz₀
  obtain ⟨R, B₂, _, hB₂, hsuppR, hB₂ψ⟩ := compactSupport_bound_and_radius hψ hsupp
  let νI : Measure ℝ := (volume : Measure ℝ).restrict (Ioc 0 t)
  let g : ℝ × ℝ → ℝ := fun q ↦ z₀ q.2 * lineHeatPropagator α q.1 ψ q.2
  have hg_meas : Measurable g := by
    have hP_m : Measurable (fun q : ℝ × ℝ ↦ lineHeatPropagator α q.1 ψ q.2) := by
      simp_rw [lineHeatPropagator_def]
      have hm_ker : Measurable (Function.uncurry fun (q : ℝ × ℝ) (y : ℝ) ↦
          lineHeatKernel α q.1 (q.2 - y) * ψ y) :=
        ((measurable_lineHeatKernel_bridge α).comp
          ((measurable_fst.comp measurable_fst).prodMk
            ((measurable_snd.comp measurable_fst).sub measurable_snd))).mul
          (hψ.measurable.comp measurable_snd)
      exact hm_ker.stronglyMeasurable.integral_prod_right.measurable
    exact (z₀.continuous.measurable.comp measurable_snd).mul hP_m
  let M_b : ℝ := 2 * C₀ * B₂ * Real.exp (a₀ * R + α * a₀ ^ 2 * t / 2)
  refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
  change ∫⁻ q : ℝ × ℝ, ‖g q‖ₑ ∂(νI.prod (volume : Measure ℝ)) < ⊤
  have hker_m : ∀ s : ℝ, Measurable (fun q : ℝ × ℝ ↦
      ‖z₀ q.1 * lineHeatKernel α s (q.2 - q.1) * ψ q.2‖ₑ) := fun s ↦
    ((((z₀.continuous.measurable.comp measurable_fst).mul
      ((measurable_lineHeatKernel_bridge α).comp (measurable_const.prodMk
        (measurable_snd.sub measurable_fst)))).mul
      (hψ.measurable.comp measurable_snd)).eNorm)
  have hle_y : ∀ (s : ℝ) (y : ℝ), ‖g (s, y)‖ₑ ≤
      ∫⁻ x : ℝ, ‖z₀ y * lineHeatKernel α s (x - y) * ψ x‖ₑ := fun s y ↦ by
    dsimp only [g]
    rw [Real.eNorm_eq_ofReal_abs, lineHeatPropagator_def]
    have heq_y : (fun x : ℝ ↦ z₀ y * (lineHeatKernel α s (y - x) * ψ x)) =
        fun x : ℝ ↦ z₀ y * lineHeatKernel α s (x - y) * ψ x := funext fun x ↦ by
      rw [← lineHeatKernel_neg α s (x - y), neg_sub]; ring
    by_cases hint : Integrable (fun x : ℝ ↦ z₀ y * lineHeatKernel α s (x - y) * ψ x)
    · calc ENNReal.ofReal |z₀ y * ∫ x : ℝ, lineHeatKernel α s (y - x) * ψ x|
        _ = ENNReal.ofReal |∫ x : ℝ, z₀ y * lineHeatKernel α s (x - y) * ψ x| := by
            rw [← MeasureTheory.integral_const_mul, heq_y]
        _ ≤ ENNReal.ofReal (∫ x : ℝ, ‖z₀ y * lineHeatKernel α s (x - y) * ψ x‖) :=
            ENNReal.ofReal_le_ofReal (by
              simpa only [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (fun x : ℝ ↦
                  z₀ y * lineHeatKernel α s (x - y) * ψ x))
        _ = ∫⁻ x : ℝ, ‖z₀ y * lineHeatKernel α s (x - y) * ψ x‖ₑ :=
            ofReal_integral_norm_eq_lintegral_eNorm hint
    · rw [← MeasureTheory.integral_const_mul, heq_y, integral_undef hint, abs_zero,
        ENNReal.ofReal_zero]
      exact bot_le
  have hstep1 : ∫⁻ q : ℝ × ℝ, ‖g q‖ₑ ∂(νI.prod (volume : Measure ℝ)) ≤
      ∫⁻ _ : ℝ, (∫⁻ x : ℝ, (Icc (-R) R).indicator (fun _ ↦ ENNReal.ofReal M_b) x) ∂νI := by
    rw [lintegral_prod _ hg_meas.eNorm.aemeasurable]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    calc ∫⁻ y : ℝ, ‖g (s, y)‖ₑ
      _ ≤ ∫⁻ y : ℝ, ∫⁻ x : ℝ, ‖z₀ y * lineHeatKernel α s (x - y) * ψ x‖ₑ :=
          lintegral_mono (hle_y s)
      _ = ∫⁻ x : ℝ, ∫⁻ y : ℝ, ‖z₀ y * lineHeatKernel α s (x - y) * ψ x‖ₑ :=
          lintegral_lintegral_swap (hker_m s).aemeasurable
      _ ≤ ∫⁻ x : ℝ, (Icc (-R) R).indicator (fun _ ↦ ENNReal.ofReal M_b) x := by
          refine lintegral_mono fun x ↦ ?_
          by_cases hx : |x| ≤ R
          · rw [indicator_of_mem (abs_le.mp hx)]
            have hint_x := (integrable_lineHeatKernel_mul_exp_abs hα hs.1 a₀ x).const_mul
              (C₀ * B₂)
            have hpt : ∀ y : ℝ, ‖z₀ y * lineHeatKernel α s (x - y) * ψ x‖ₑ ≤
                ENNReal.ofReal ((C₀ * B₂) *
                  (lineHeatKernel α s (x - y) * Real.exp (a₀ * |y|))) := fun y ↦ by
              rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_mul,
                abs_of_nonneg (lineHeatKernel_nonneg _ _ _)]
              refine ENNReal.ofReal_le_ofReal ?_
              calc |z₀ y| * lineHeatKernel α s (x - y) * |ψ x|
                _ ≤ (C₀ * Real.exp (a₀ * |y|)) * lineHeatKernel α s (x - y) * B₂ :=
                    mul_le_mul (mul_le_mul_of_nonneg_right (hz₀_b y)
                      (lineHeatKernel_nonneg _ _ _)) (hB₂ψ x) (abs_nonneg _)
                      (mul_nonneg (mul_nonneg hC₀ (Real.exp_pos _).le)
                        (lineHeatKernel_nonneg _ _ _))
                _ = C₀ * B₂ * (lineHeatKernel α s (x - y) * Real.exp (a₀ * |y|)) := by ring
            refine (lintegral_mono hpt).trans ?_
            rw [← ofReal_integral_eq_lintegral_ofReal hint_x (.of_forall fun _ ↦
              mul_nonneg (mul_nonneg hC₀ hB₂) (mul_nonneg (lineHeatKernel_nonneg _ _ _)
                (Real.exp_pos _).le)), MeasureTheory.integral_const_mul]
            refine ENNReal.ofReal_le_ofReal ?_
            have hint_exp := (integral_lineHeatKernel_mul_exp_abs_le hα hs.1 ha₀ x).trans
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (add_le_add
                (mul_le_mul_of_nonneg_left hx ha₀)
                (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs.2
                  (mul_nonneg hα.le (sq_nonneg _))) zero_le_two))) zero_le_two)
            calc (C₀ * B₂) * ∫ y : ℝ, lineHeatKernel α s (x - y) * Real.exp (a₀ * |y|)
              _ ≤ (C₀ * B₂) * (2 * Real.exp (a₀ * R + α * a₀ ^ 2 * t / 2)) :=
                  mul_le_mul_of_nonneg_left hint_exp (mul_nonneg hC₀ hB₂)
              _ = M_b := by dsimp only [M_b]; ring
          · have h0 : ψ x = 0 := hsuppR x (not_le.mp hx)
            simp only [h0, mul_zero, eNorm_zero, lintegral_zero, zero_le]
  refine hstep1.trans_lt ?_
  rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc,
    lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    ENNReal.ofReal_lt_top

/-- **Deterministic Duhamel cancellation (sub-exponential regime)**: for $\alpha > 0$, $t > 0$,
continuous sub-exponential $z_0 \in C(\mathbb{R})$, and $\varphi \in C_c^\infty(\mathbb{R})$,
$\langle P_t^\alpha z_0, \varphi \rangle - \langle z_0, \varphi \rangle -
\frac{\alpha}{2} \int_0^t \langle P_s^\alpha z_0, \varphi'' \rangle\,ds = 0$. -/
theorem deterministic_duhamel_subexp_zero {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    {z₀ : C(ℝ, ℝ)} (hz₀ : HasSubexpGrowth z₀) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hsupp : HasCompactSupport φ) :
    lineSpatialPairing (lineHeatPropagator α t z₀) φ - lineSpatialPairing z₀ φ -
      (α / 2) * ∫ s in (0 : ℝ)..t, lineSpatialPairing (lineHeatPropagator α s z₀)
        (deriv (deriv φ)) = 0 := by
  have hdφ := (contDiff_infty_iff_deriv.mp hφ).2
  have hddφ := (contDiff_infty_iff_deriv.mp hdφ).2
  have hsupp_dd := hsupp.deriv.deriv
  have hPt := lineSpatialPairing_lineHeatPropagator_subexp hα ht hz₀ hφ.continuous hsupp
  have hPs : ∀ s ∈ Ioc (0 : ℝ) t,
      lineSpatialPairing (lineHeatPropagator α s z₀) (deriv (deriv φ)) =
        ∫ y : ℝ, z₀ y * lineHeatPropagator α s (deriv (deriv φ)) y := fun s hs ↦
    lineSpatialPairing_lineHeatPropagator_subexp hα hs.1 hz₀ hddφ.continuous hsupp_dd
  let νI : Measure ℝ := (volume : Measure ℝ).restrict (Ioc 0 t)
  let g : ℝ × ℝ → ℝ := fun q ↦ z₀ q.2 * lineHeatPropagator α q.1 (deriv (deriv φ)) q.2
  have hg_int : Integrable g (νI.prod (volume : Measure ℝ)) :=
    integrable_duhamel_deriv_deriv t hα hz₀ hddφ.continuous hsupp_dd
  have hswap := integral_integral_swap (f := Function.curry g) hg_int
  have hL : (∫ s in (0 : ℝ)..t, lineSpatialPairing (lineHeatPropagator α s z₀) (deriv (deriv φ))) =
      ∫ y : ℝ, z₀ y * ∫ s in (0 : ℝ)..t, lineHeatPropagator α s (deriv (deriv φ)) y := by
    rw [intervalIntegral.integral_of_le ht.le]
    have hcongr : ∫ s in Ioc (0 : ℝ) t,
          lineSpatialPairing (lineHeatPropagator α s z₀) (deriv (deriv φ)) =
        ∫ s in Ioc (0 : ℝ) t, ∫ y : ℝ, g (s, y) :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ hPs s hs
    rw [hcongr]
    change (∫ s, ∫ y, Function.curry g s y ∂(volume : Measure ℝ) ∂νI) = _
    rw [hswap]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [Function.curry_apply, g]
    rw [MeasureTheory.integral_const_mul, intervalIntegral.integral_of_le ht.le]
  have hR_int : (∫ y : ℝ, z₀ y * lineHeatPropagator α t φ y) - (∫ y : ℝ, z₀ y * φ y) =
      (α / 2) * ∫ y : ℝ, z₀ y * ∫ s in (0 : ℝ)..t, lineHeatPropagator α s (deriv (deriv φ)) y := by
    have hint1 : Integrable (fun y : ℝ ↦ z₀ y * lineHeatPropagator α t φ y) := by
      have h1 := (integrable_lineHeatKernel_mul_subexp_mul_compact hα ht hz₀
        hφ.continuous hsupp).integral_prod_right
      refine h1.congr (.of_forall fun y ↦ ?_)
      simp_rw [lineHeatPropagator_def, ← MeasureTheory.integral_const_mul]
      exact integral_congr_ae (.of_forall fun x ↦ by
        dsimp only; rw [← lineHeatKernel_neg α t (y - x), neg_sub]; ring)
    have hint2 : Integrable (fun y : ℝ ↦ z₀ y * φ y) :=
      (z₀.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hsupp.mul_left
    calc (∫ y : ℝ, z₀ y * lineHeatPropagator α t φ y) - (∫ y : ℝ, z₀ y * φ y)
      _ = ∫ y : ℝ, (z₀ y * lineHeatPropagator α t φ y - z₀ y * φ y) :=
          (integral_sub hint1 hint2).symm
      _ = ∫ y : ℝ, (α / 2) * (z₀ y * ∫ s in (0 : ℝ)..t,
            lineHeatPropagator α s (deriv (deriv φ)) y) := by
          refine integral_congr_ae (.of_forall fun y ↦ ?_)
          dsimp only
          rw [← mul_sub, lineHeatPropagator_sub_eq_integral_deriv_deriv hα ht hφ hsupp y]; ring
      _ = (α / 2) * ∫ y : ℝ, z₀ y * ∫ s in (0 : ℝ)..t,
            lineHeatPropagator α s (deriv (deriv φ)) y :=
          MeasureTheory.integral_const_mul _ _
  rw [hPt, lineSpatialPairing_def, hL,
    show (∫ x : ℝ, z₀ x * φ x) = ∫ y : ℝ, z₀ y * φ y from rfl, hR_int, sub_self]

/-- Identification of the spatial pairing $\langle G_\alpha(s, \cdot), \psi \rangle$ with the
heat-propagated test function $(P_s^\alpha \psi)(0)$. -/
lemma lineSpatialPairing_lineHeatKernel_eq_propagator (α s : ℝ) (ψ : ℝ → ℝ) :
    lineSpatialPairing (lineHeatKernel α s) ψ = lineHeatPropagator α s ψ 0 := by
  rw [lineSpatialPairing_def, lineHeatPropagator_def]
  exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [zero_sub, lineHeatKernel_neg])

/-- **Deterministic Duhamel cancellation (narrow-wedge regime)**: for $\alpha > 0$,
$0 < \varepsilon \le t$, and $\varphi \in C_c^\infty(\mathbb{R})$,
$\langle G_\alpha(t), \varphi \rangle - \langle G_\alpha(\varepsilon), \varphi \rangle -
\frac{\alpha}{2} \int_\varepsilon^t \langle G_\alpha(s), \varphi'' \rangle\,ds = 0$. -/
theorem deterministic_duhamel_narrowWedge_zero {α ε t : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (hεt : ε ≤ t) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) :
    lineSpatialPairing (lineHeatKernel α t) φ - lineSpatialPairing (lineHeatKernel α ε) φ -
      (α / 2) * ∫ s in ε..t, lineSpatialPairing (lineHeatKernel α s) (deriv (deriv φ)) = 0 := by
  rcases eq_or_lt_of_le hεt with rfl | hlt
  · simp
  · have hdφ := (contDiff_infty_iff_deriv.mp hφ).2
    have hddφ := (contDiff_infty_iff_deriv.mp hdφ).2
    have hsupp_dd := hsupp.deriv.deriv
    have ht_id := lineHeatPropagator_sub_eq_integral_deriv_deriv hα (hε.trans hlt) hφ hsupp 0
    have hε_id := lineHeatPropagator_sub_eq_integral_deriv_deriv hα hε hφ hsupp 0
    have hint1 : IntervalIntegrable
        (fun s : ℝ ↦ lineHeatPropagator α s (deriv (deriv φ)) 0) volume 0 ε := by
      simpa only [sub_zero] using
        intervalIntegrable_lineHeatPropagator_sub (r := 0) le_rfl hε.le hddφ.continuous hsupp_dd 0
    have hint2 : IntervalIntegrable
        (fun s : ℝ ↦ lineHeatPropagator α s (deriv (deriv φ)) 0) volume ε t := by
      simpa only [sub_zero] using
        intervalIntegrable_lineHeatPropagator_sub (r := 0) hε.le hlt.le hddφ.continuous hsupp_dd 0
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    rw [← hadd, mul_add] at ht_id
    simp_rw [lineSpatialPairing_lineHeatKernel_eq_propagator]
    linarith

end DeterministicDuhamel

/-! ### Propagated Integrand API and Stochastic Fubini Bridges -/

section StochasticFubiniBridges

/-- Whole-line SHE propagated Walsh integrand weighted by a test function $\psi$:
for $t \in (0, T]$ and $sz = (r, y)$ with $0 < r < t$, evaluates to
$\lambda (P_{t - r}^\alpha \psi)(y) Z(r, y)$, and $0$ otherwise. -/
noncomputable def shePropagatedIntegrand {Ω : Type*} {T : ℝ} (α lam : ℝ)
    (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) (ψ : ℝ → ℝ) (t : ℝ) (sz : ℝ × ℝ) (om : Ω) : ℝ :=
  if h : t ∈ Ioc (0 : ℝ) T ∧ 0 < sz.1 ∧ sz.1 < t then
    lam * lineHeatPropagator α (t - sz.1) ψ sz.2 *
      Z om ⟨sz.1, ⟨h.2.1, h.2.2.le.trans h.1.2⟩⟩ sz.2
  else 0

/-- Definitional formula for `shePropagatedIntegrand`. -/
lemma shePropagatedIntegrand_def {Ω : Type*} {T : ℝ} (α lam : ℝ)
    (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) (ψ : ℝ → ℝ) (t : ℝ) (sz : ℝ × ℝ) (om : Ω) :
    shePropagatedIntegrand α lam Z ψ t sz om =
      if h : t ∈ Ioc (0 : ℝ) T ∧ 0 < sz.1 ∧ sz.1 < t then
        lam * lineHeatPropagator α (t - sz.1) ψ sz.2 *
          Z om ⟨sz.1, ⟨h.2.1, h.2.2.le.trans h.1.2⟩⟩ sz.2
      else 0 := rfl

/-- Evaluation of `shePropagatedIntegrand` inside the active causal triangle
$t \in (0, T]$ and $0 < r < t$. -/
@[simp, grind =] lemma shePropagatedIntegrand_of_mem {Ω : Type*} {T : ℝ} (α lam : ℝ)
    (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) (ψ : ℝ → ℝ) {t : ℝ} {sz : ℝ × ℝ}
    (h : t ∈ Ioc (0 : ℝ) T ∧ 0 < sz.1 ∧ sz.1 < t) (om : Ω) :
    shePropagatedIntegrand α lam Z ψ t sz om =
      lam * lineHeatPropagator α (t - sz.1) ψ sz.2 *
        Z om ⟨sz.1, ⟨h.2.1, h.2.2.le.trans h.1.2⟩⟩ sz.2 :=
  dite_eq_left h

/-- Vanishing of `shePropagatedIntegrand` outside the active causal triangle. -/
lemma shePropagatedIntegrand_of_not_mem {Ω : Type*} {T : ℝ} (α lam : ℝ)
    (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) (ψ : ℝ → ℝ) {t : ℝ} {sz : ℝ × ℝ}
    (h : ¬ (t ∈ Ioc (0 : ℝ) T ∧ 0 < sz.1 ∧ sz.1 < t)) (om : Ω) :
    shePropagatedIntegrand α lam Z ψ t sz om = 0 :=
  dite_eq_right h

/-- `shePropagatedIntegrand` vanishes when the coupling parameter $\lambda = 0$. -/
@[simp, grind =] lemma shePropagatedIntegrand_zero_coupling {Ω : Type*} {T : ℝ} (α : ℝ)
    (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) (ψ : ℝ → ℝ) (t : ℝ) (sz : ℝ × ℝ) (om : Ω) :
    shePropagatedIntegrand α 0 Z ψ t sz om = 0 := by
  simp [shePropagatedIntegrand_def]

/-- `shePropagatedIntegrand` vanishes when the test weight $\psi = 0$. -/
@[simp, grind =] lemma shePropagatedIntegrand_zero_fun {Ω : Type*} {T : ℝ} (α lam : ℝ)
    (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) (t : ℝ) (sz : ℝ × ℝ) (om : Ω) :
    shePropagatedIntegrand α lam Z 0 t sz om = 0 := by
  by_cases h : t ∈ Ioc (0 : ℝ) T ∧ 0 < sz.1 ∧ sz.1 < t
  · simp [h, lineHeatPropagator_def]
  · exact shePropagatedIntegrand_of_not_mem _ _ _ _ h om

/-- Spatial integration of `sheKernelIntegrand α lam Z ψ (s, x) sz om` over $x \in \mathbb{R}$
equals `shePropagatedIntegrand α lam Z ψ s sz om`. -/
theorem integral_sheKernelIntegrand_eq_propagated {Ω : Type*} {T : ℝ} {α : ℝ} (lam : ℝ)
    (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) (ψ : ℝ → ℝ) (s : ℝ) (sz : ℝ × ℝ) (om : Ω) :
    ∫ x : ℝ, sheKernelIntegrand α lam Z ψ (s, x) sz om =
      shePropagatedIntegrand α lam Z ψ s sz om := by
  by_cases h : s ∈ Ioc (0 : ℝ) T ∧ 0 < sz.1 ∧ sz.1 < s
  · rw [shePropagatedIntegrand_of_mem _ _ _ _ h]
    have hs_mem : s ∈ Ioc (0 : ℝ) T ∧ 0 < sz.1 ∧ sz.1 ≤ s := ⟨h.1, h.2.1, h.2.2.le⟩
    have hcongr : (fun x : ℝ ↦ sheKernelIntegrand α lam Z ψ (s, x) sz om) =
        fun x : ℝ ↦ (lam * Z om ⟨sz.1, ⟨h.2.1, h.2.2.le.trans h.1.2⟩⟩ sz.2) *
          (lineHeatKernel α (s - sz.1) (sz.2 - x) * ψ x) := funext fun x ↦ by
      rw [sheKernelIntegrand_of_mem _ _ _ _ hs_mem, ← lineHeatKernel_neg α (s - sz.1) (sz.2 - x),
        neg_sub]
      ring
    rw [hcongr, MeasureTheory.integral_const_mul, ← lineHeatPropagator_def]; ring
  · rw [shePropagatedIntegrand_of_not_mem _ _ _ _ h]
    have h0 : ∀ x : ℝ, sheKernelIntegrand α lam Z ψ (s, x) sz om = 0 := fun x ↦ by
      by_cases hs : s ∈ Ioc (0 : ℝ) T ∧ 0 < sz.1 ∧ sz.1 ≤ s
      · have hsz : sz.1 = s := le_antisymm hs.2.2 (not_lt.mp fun hlt ↦ h ⟨hs.1, hs.2.1, hlt⟩)
        rw [sheKernelIntegrand_of_mem _ _ _ _ hs]
        simp [hsz]
      · exact sheKernelIntegrand_of_not_mem _ _ _ _ hs om
    simp [h0]

/-- Joint measurability of `(s, (sz, om)) ↦ shePropagatedIntegrand α lam Z ψ s sz om` for any
measurable `Z : Ω → C(Ioc 0 T, C(ℝ, ℝ))` and measurable `ψ : ℝ → ℝ`. -/
theorem measurable_shePropagatedIntegrand {Ω : Type*} [MeasurableSpace Ω] {T : ℝ}
    (α lam : ℝ) {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (hZ : Measurable Z)
    {ψ : ℝ → ℝ} (hψ : Measurable ψ) :
    Measurable (fun q : ℝ × ((ℝ × ℝ) × Ω) ↦
      shePropagatedIntegrand α lam Z ψ q.1 q.2.1 q.2.2) := by
  have hP_m : Measurable (fun q : ℝ × ℝ ↦ lineHeatPropagator α q.1 ψ q.2) := by
    simp_rw [lineHeatPropagator_def]
    have hm_ker : Measurable (Function.uncurry fun (q : ℝ × ℝ) (y : ℝ) ↦
        lineHeatKernel α q.1 (q.2 - y) * ψ y) :=
      ((measurable_lineHeatKernel_bridge α).comp
        ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).sub measurable_snd))).mul
        (hψ.comp measurable_snd)
    exact hm_ker.stronglyMeasurable.integral_prod_right.measurable
  have hP_comp : Measurable (fun q : ℝ × ((ℝ × ℝ) × Ω) ↦
      lineHeatPropagator α (q.1 - q.2.1.1) ψ q.2.1.2) :=
    hP_m.comp
      ((measurable_fst.sub (measurable_fst.comp (measurable_fst.comp measurable_snd))).prodMk
        (measurable_snd.comp (measurable_fst.comp measurable_snd)))
  have hset : MeasurableSet {q : ℝ × ((ℝ × ℝ) × Ω) |
      q.1 ∈ Ioc (0 : ℝ) T ∧ 0 < q.2.1.1 ∧ q.2.1.1 < q.1} :=
    (measurableSet_Ioc.preimage measurable_fst).inter
      ((measurableSet_lt measurable_const
          (measurable_fst.comp (measurable_fst.comp measurable_snd))).inter
        (measurableSet_lt
          (measurable_fst.comp (measurable_fst.comp measurable_snd)) measurable_fst))
  have heq : (fun q : ℝ × ((ℝ × ℝ) × Ω) ↦ shePropagatedIntegrand α lam Z ψ q.1 q.2.1 q.2.2) =
      fun q ↦ if q.1 ∈ Ioc (0 : ℝ) T ∧ 0 < q.2.1.1 ∧ q.2.1.1 < q.1 then
        lam * lineHeatPropagator α (q.1 - q.2.1.1) ψ q.2.1.2 *
          (if h : q.2.1.1 ∈ Ioc (0 : ℝ) T then Z q.2.2 ⟨q.2.1.1, h⟩ q.2.1.2 else 0)
      else 0 := by
    ext q
    by_cases h : q.1 ∈ Ioc (0 : ℝ) T ∧ 0 < q.2.1.1 ∧ q.2.1.1 < q.1
    · have hsz : q.2.1.1 ∈ Ioc (0 : ℝ) T := ⟨h.2.1, h.2.2.le.trans h.1.2⟩
      rw [shePropagatedIntegrand_of_mem _ _ _ _ h, ite_eq_left h, dite_eq_left hsz]
    · rw [shePropagatedIntegrand_of_not_mem _ _ _ _ h, ite_eq_right h]
  rw [heq]
  exact Measurable.ite hset
    ((measurable_const.mul hP_comp).mul ((measurable_uncurry_eval_Ioc hZ).comp measurable_snd))
    measurable_const

private lemma integral_norm_le_sqrt_integral_sq_bridge {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    ∫ om : Ω, ‖f om‖ ∂μ ≤ Real.sqrt (∫ om : Ω, f om ^ 2 ∂μ) := by
  have habs : MemLp (fun om ↦ ‖f om‖) 2 μ := hf.norm
  let ind : Lp ℝ 2 μ := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ univ) (1 : ℝ)
  have hinner : ∫ om, ‖f om‖ ∂μ = ⟪ind, habs.toLp (fun om ↦ ‖f om‖)⟫ := by
    rw [L2.inner_indicatorConstLp_one MeasurableSet.univ (measure_ne_top μ univ),
      Measure.restrict_univ]
    exact (integral_congr_ae habs.coeFn_toLp).symm
  have hind : ‖ind‖ = 1 := by
    rw [norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top]; simp [Measure.real_def]
  have hnorm : ‖habs.toLp (fun om ↦ ‖f om‖)‖ = Real.sqrt (∫ om, f om ^ 2 ∂μ) := by
    have hsq : ‖habs.toLp (fun om ↦ ‖f om‖)‖ ^ 2 = ∫ om, f om ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (habs.coeFn_toLp.mono fun om hom ↦ ?_)
      dsimp only at hom ⊢
      rw [hom, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  calc ∫ om, ‖f om‖ ∂μ
    _ = ⟪ind, habs.toLp (fun om ↦ ‖f om‖)⟫ := hinner
    _ ≤ ‖ind‖ * ‖habs.toLp (fun om ↦ ‖f om‖)‖ :=
        (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    _ = Real.sqrt (∫ om, f om ^ 2 ∂μ) := by rw [hind, one_mul, hnorm]

private lemma integral_sq_integral_Icc_le {β : Type*} [MeasurableSpace β] {ν₀ : Measure β}
    [SigmaFinite ν₀] {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M) {f : ℝ → β → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hf_bound : ∀ x ∈ Icc (-R) R, MemLp (f x) 2 ν₀ ∧ ∫ b, f x b ^ 2 ∂ν₀ ≤ M) :
    ∫ b, (∫ x in Icc (-R) R, f x b) ^ 2 ∂ν₀ ≤ (2 * R) ^ 2 * M := by
  let νR : Measure ℝ := (volume : Measure ℝ).restrict (Icc (-R) R)
  have hνR_vol : νR univ = ENNReal.ofReal (2 * R) := by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]
    congr 1; ring
  have hνR_fin : IsFiniteMeasure νR := ⟨by rw [hνR_vol]; exact ENNReal.ofReal_lt_top⟩
  have hton : ∫⁻ b, ∫⁻ x, ‖f x b‖ₑ ^ (2 : ℝ) ∂νR ∂ν₀ ≤ ENNReal.ofReal (2 * R * M) := by
    rw [lintegral_lintegral_swap (f := fun b x ↦ ‖f x b‖ₑ ^ (2 : ℝ))
      ((hf_meas.comp MeasurableEquiv.prodComm.measurable).eNorm.pow_const (2 : ℝ)).aemeasurable]
    have hinner : ∀ x ∈ Icc (-R) R, ∫⁻ b, ‖f x b‖ₑ ^ (2 : ℝ) ∂ν₀ ≤ ENNReal.ofReal M := by
      intro x hx
      obtain ⟨hMem, hI⟩ := hf_bound x hx
      have heq : (fun b ↦ ‖f x b‖ₑ ^ (2 : ℝ)) = fun b ↦ ENNReal.ofReal (f x b ^ 2) :=
        funext fun b ↦ by
          rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
            sq_abs]
      rw [heq, ← ofReal_integral_eq_lintegral_ofReal hMem.integrable_sq
        (.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hI
    refine (lintegral_mono_ae (ae_restrict_mem measurableSet_Icc |>.mono hinner)).trans ?_
    rw [lintegral_const, hνR_vol, ← ENNReal.ofReal_mul (by linarith), mul_comm]
  have hae_fin : ∀ᵐ b ∂ν₀, ∫⁻ x, ‖f x b‖ₑ ^ (2 : ℝ) ∂νR < ⊤ :=
    ae_lt_top ((hf_meas.eNorm.pow_const (2 : ℝ)).lintegral_prod_left')
      (hton.trans_lt ENNReal.ofReal_lt_top).ne
  have hpt_sq : ∀ᵐ b ∂ν₀, ‖∫ x, f x b ∂νR‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (2 * R) * ∫⁻ x, ‖f x b‖ₑ ^ (2 : ℝ) ∂νR := by
    filter_upwards [hae_fin] with b hb
    have hbm : Measurable (fun x ↦ f x b) := hf_meas.comp (measurable_id.prodMk measurable_const)
    have hMem : MemLp (fun x ↦ f x b) 2 νR := by
      rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) ENNReal.ofNat_ne_top
        hbm.aestronglyMeasurable]
      simpa only [ENNReal.toReal_ofNat] using hb
    let ind : Lp ℝ 2 νR := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top νR univ) (1 : ℝ)
    have habs : MemLp (fun x ↦ ‖f x b‖) 2 νR := hMem.norm
    have hinner : ∫ x, ‖f x b‖ ∂νR = ⟪ind, habs.toLp (fun x ↦ ‖f x b‖)⟫ := by
      rw [L2.inner_indicatorConstLp_one MeasurableSet.univ (measure_ne_top νR univ),
        Measure.restrict_univ]
      exact (integral_congr_ae habs.coeFn_toLp).symm
    have hind : ‖ind‖ = Real.sqrt (2 * R) := by
      rw [norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top, Measure.real_def, hνR_vol,
        ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * R), norm_one, one_mul, ENNReal.toReal_ofNat,
        Real.sqrt_eq_rpow]
    have hnorm : ‖habs.toLp (fun x ↦ ‖f x b‖)‖ = Real.sqrt (∫ x, f x b ^ 2 ∂νR) := by
      have hsq : ‖habs.toLp (fun x ↦ ‖f x b‖)‖ ^ 2 = ∫ x, f x b ^ 2 ∂νR := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae (habs.coeFn_toLp.mono fun x hx ↦ ?_)
        dsimp only
        rw [hx]
        dsimp only
        rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hcs : |∫ x, f x b ∂νR| ≤ Real.sqrt (2 * R) * Real.sqrt (∫ x, f x b ^ 2 ∂νR) := by
      calc |∫ x, f x b ∂νR|
        _ ≤ ∫ x, ‖f x b‖ ∂νR := abs_integral_le_integral_abs
        _ ≤ ‖ind‖ * ‖habs.toLp (fun x ↦ ‖f x b‖)‖ := by
            rw [hinner]; exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)
        _ = Real.sqrt (2 * R) * Real.sqrt (∫ x, f x b ^ 2 ∂νR) := by rw [hind, hnorm]
    have hsq_le : (∫ x, f x b ∂νR) ^ 2 ≤ (2 * R) * ∫ x, f x b ^ 2 ∂νR := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
      rw [sq_abs, mul_pow, Real.sq_sqrt (by linarith),
        Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at h1
      exact h1
    rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    have hlin : ENNReal.ofReal ((2 * R) * ∫ x, f x b ^ 2 ∂νR) =
        ENNReal.ofReal (2 * R) * ∫⁻ x, ‖f x b‖ₑ ^ (2 : ℝ) ∂νR := by
      rw [ENNReal.ofReal_mul (by linarith),
        ofReal_integral_eq_lintegral_ofReal hMem.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)]
      congr 2; ext x
      rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    exact (ENNReal.ofReal_le_ofReal hsq_le).trans_eq hlin
  have hlint : ∫⁻ b, ‖∫ x, f x b ∂νR‖ₑ ^ (2 : ℝ) ∂ν₀ ≤ ENNReal.ofReal ((2 * R) ^ 2 * M) := by
    refine (lintegral_mono_ae hpt_sq).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_of_nonneg_left hton bot_le).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by linarith)]; ring_nf
  have hint_m : Measurable (fun b ↦ ∫ x, f x b ∂νR) := by
    have hm : Measurable (Function.uncurry fun b x ↦ f x b) :=
      hf_meas.comp MeasurableEquiv.prodComm.measurable
    exact hm.stronglyMeasurable.integral_prod_right.measurable
  have hMemOut : MemLp (fun b ↦ ∫ x, f x b ∂νR) 2 ν₀ := by
    rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) ENNReal.ofNat_ne_top
      hint_m.aestronglyMeasurable]
    simpa only [ENNReal.toReal_ofNat] using hlint.trans_lt ENNReal.ofReal_lt_top
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg _) hM)]
  have heq_lhs : (∫ b, (∫ x in Icc (-R) R, f x b) ^ 2 ∂ν₀) = ∫ b, (∫ x, f x b ∂νR) ^ 2 ∂ν₀ := rfl
  rw [heq_lhs, ofReal_integral_eq_lintegral_ofReal hMemOut.integrable_sq
    (.of_forall fun _ ↦ sq_nonneg _)]
  have heq : (fun b ↦ ENNReal.ofReal ((∫ x, f x b ∂νR) ^ 2)) =
      fun b ↦ ‖∫ x, f x b ∂νR‖ₑ ^ (2 : ℝ) := funext fun b ↦ by
    rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [heq]; exact hlint

private lemma continuousOn_setIntegral_Icc_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set ℝ} {R M : ℝ}
    {v : ℝ × ℝ → E} (hcont : ContinuousOn v (S ×ˢ (univ : Set ℝ)))
    (hbound : ∀ p ∈ S ×ˢ (univ : Set ℝ), ‖v p‖ ≤ M) :
    ContinuousOn (fun s : ℝ ↦ ∫ x in Icc (-R) R, v (s, x)) S := by
  intro s₀ hs₀
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  let νR : Measure ℝ := (volume : Measure ℝ).restrict (Icc (-R) R)
  have hνR_vol : νR univ = ENNReal.ofReal (R - (-R)) := by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]
  have hνR_fin : IsFiniteMeasure νR := ⟨by rw [hνR_vol]; exact ENNReal.ofReal_lt_top⟩
  have hmeas_v : ∀ s ∈ S, AEStronglyMeasurable (fun x : ℝ ↦ v (s, x)) νR := fun s hs ↦
    (hcont.comp_continuous (continuous_const.prodMk continuous_id)
      fun x ↦ ⟨hs, mem_univ x⟩).aestronglyMeasurable
  have hint_dom : Integrable (fun _ : ℝ ↦ M) νR := integrable_const M
  have hdom_all : ∀ s ∈ S, ∀ᵐ x ∂νR, ‖v (s, x)‖ ≤ M := fun s hs ↦
    .of_forall fun x ↦ hbound (s, x) ⟨hs, mem_univ x⟩
  have htend_pt : ∀ x : ℝ, Tendsto (fun s : ℝ ↦ v (s, x)) (𝓝[S] s₀) (𝓝 (v (s₀, x))) := fun x ↦
    ((hcont (s₀, x) ⟨hs₀, mem_univ x⟩).tendsto).comp (tendsto_nhdsWithin_iff.mpr
      ⟨((continuous_id.prodMk continuous_const).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds),
        eventually_of_mem self_mem_nhdsWithin fun s hs ↦ ⟨hs, mem_univ x⟩⟩)
  have htend : Tendsto (fun s : ℝ ↦ ∫ x, v (s, x) ∂νR) (𝓝[S] s₀)
      (𝓝 (∫ x, v (s₀, x) ∂νR)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M)
      (eventually_of_mem self_mem_nhdsWithin hmeas_v)
      (eventually_of_mem self_mem_nhdsWithin hdom_all) hint_dom
      (.of_forall htend_pt)
  exact (Metric.tendsto_nhds.mp htend) ε hε

private lemma sheKernelIntegrand_eq_mul_one_bridge {Ω : Type*} {T : ℝ} (α lam : ℝ)
    (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) (ψ : ℝ → ℝ) (p sz : ℝ × ℝ) (om : Ω) :
    sheKernelIntegrand α lam Z ψ p sz om =
      ψ p.2 * sheKernelIntegrand α lam Z (fun _ ↦ 1) p sz om := by
  by_cases h : p.1 ∈ Ioc (0 : ℝ) T ∧ 0 < sz.1 ∧ sz.1 ≤ p.1
  · simp only [sheKernelIntegrand_of_mem _ _ _ _ h]; ring
  · simp [sheKernelIntegrand_of_not_mem _ _ _ _ h]

private lemma toLp_walsh_cont_and_bound
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) (α lam : ℝ)
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} {S : Set ℝ} {ψ : ℝ → ℝ}
    {hMem : ∀ p : ℝ × ℝ, MemLp (Function.uncurry (sheKernelIntegrand α lam Z ψ p)) 2
      (posHalfLineSpaceTimeMeasure.prod μ)}
    {M : ℝ} (hM_bound : ∀ p ∈ S ×ˢ (univ : Set ℝ),
      ∫ q, (Function.uncurry (sheKernelIntegrand α lam Z ψ p) q) ^ 2
        ∂(posHalfLineSpaceTimeMeasure.prod μ) ≤ M)
    (hCont : ContinuousOn (fun p : ℝ × ℝ ↦
      (hMem p).toLp (Function.uncurry (sheKernelIntegrand α lam Z ψ p)))
      (S ×ˢ (univ : Set ℝ)))
    (hH_slice : ∀ (s : ℝ), s ∈ S ∩ Ioc (0 : ℝ) T → ∀ x : ℝ,
      IsLinePredictableWalshIntegrand μ ℱ T (sheKernelIntegrand α lam Z ψ (s, x))) :
    ∃ v : ℝ × ℝ → Lp ℝ 2 μ,
      (∀ (p : ℝ × ℝ) (hp : p.1 ∈ S ∩ Ioc (0 : ℝ) T),
        v p = (hJ.isometry _ (hH_slice p.1 hp p.2)).1.toLp
          (J (sheKernelIntegrand α lam Z ψ p))) ∧
      ContinuousOn v ((S ∩ Ioc (0 : ℝ) T) ×ˢ (univ : Set ℝ)) ∧
      ∀ p ∈ (S ∩ Ioc (0 : ℝ) T) ×ˢ (univ : Set ℝ), ‖v p‖ ≤ Real.sqrt M := by
  classical
  let _ : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let u : ℝ × ℝ → Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ) := fun p ↦
    (hMem p).toLp (Function.uncurry (sheKernelIntegrand α lam Z ψ p))
  let v : ℝ × ℝ → Lp ℝ 2 μ := fun p ↦
    if hp : p.1 ∈ S ∩ Ioc (0 : ℝ) T then
      (hJ.isometry _ (hH_slice p.1 hp p.2)).1.toLp (J (sheKernelIntegrand α lam Z ψ p))
    else 0
  have hv_dist : ∀ p q : ℝ × ℝ, p.1 ∈ S ∩ Ioc (0 : ℝ) T → q.1 ∈ S ∩ Ioc (0 : ℝ) T →
      ‖v p - v q‖ = ‖u p - u q‖ := fun p q hp hq ↦ by
    dsimp only [v]; rw [dite_eq_left hp, dite_eq_left hq]
    have hp_pred := hH_slice p.1 hp p.2
    have hq_pred := hH_slice q.1 hq q.2
    have hsub_pred := isLinePredictableWalshIntegrand_sub hp_pred hq_pred
    have hv_sq : ‖(hJ.isometry _ hp_pred).1.toLp (J (sheKernelIntegrand α lam Z ψ p)) -
        (hJ.isometry _ hq_pred).1.toLp (J (sheKernelIntegrand α lam Z ψ q))‖ ^ 2 =
        ∫ q', (Function.uncurry (sheKernelIntegrand α lam Z ψ p -
          sheKernelIntegrand α lam Z ψ q) q') ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ) := by
      have hsub_lp : (hJ.isometry _ hp_pred).1.toLp (J (sheKernelIntegrand α lam Z ψ p)) -
          (hJ.isometry _ hq_pred).1.toLp (J (sheKernelIntegrand α lam Z ψ q)) =
          (hJ.isometry _ hsub_pred).1.toLp
            (J (sheKernelIntegrand α lam Z ψ p - sheKernelIntegrand α lam Z ψ q)) := by
        refine Lp.ext ?_
        filter_upwards [Lp.coeFn_sub
            ((hJ.isometry _ hp_pred).1.toLp (J (sheKernelIntegrand α lam Z ψ p)))
            ((hJ.isometry _ hq_pred).1.toLp (J (sheKernelIntegrand α lam Z ψ q))),
          (hJ.isometry _ hp_pred).1.coeFn_toLp, (hJ.isometry _ hq_pred).1.coeFn_toLp,
          (hJ.isometry _ hsub_pred).1.coeFn_toLp,
          IsLineWalshIntegralFor.map_sub hJ hp_pred hq_pred]
          with om h1 h2 h3 h4 h5
        rw [h1, Pi.sub_apply, h2, h3, h4, h5, Pi.sub_apply]
      rw [hsub_lp, ← real_inner_self_eq_norm_sq, L2.inner_def]
      have hnorm : ∫ om, ‖((hJ.isometry _ hsub_pred).1.toLp
          (J (sheKernelIntegrand α lam Z ψ p - sheKernelIntegrand α lam Z ψ q)) :
          Ω → ℝ) om‖ ^ 2 ∂μ =
          ∫ om, J (sheKernelIntegrand α lam Z ψ p - sheKernelIntegrand α lam Z ψ q) om ^ 2 ∂μ :=
        integral_congr_ae ((hJ.isometry _ hsub_pred).1.coeFn_toLp.mono fun om hom ↦ by
          dsimp only; rw [hom, Real.norm_eq_abs, sq_abs])
      rw [show (∫ om, inner ℝ (((hJ.isometry _ hsub_pred).1.toLp
          (J (sheKernelIntegrand α lam Z ψ p - sheKernelIntegrand α lam Z ψ q)) : Ω → ℝ) om)
          (((hJ.isometry _ hsub_pred).1.toLp
            (J (sheKernelIntegrand α lam Z ψ p - sheKernelIntegrand α lam Z ψ q)) :
            Ω → ℝ) om) ∂μ) =
          ∫ om, ‖((hJ.isometry _ hsub_pred).1.toLp
            (J (sheKernelIntegrand α lam Z ψ p - sheKernelIntegrand α lam Z ψ q)) :
            Ω → ℝ) om‖ ^ 2 ∂μ from
          integral_congr_ae (.of_forall fun _ ↦ real_inner_self_eq_norm_sq _),
        hnorm, (hJ.isometry _ hsub_pred).2.2]
      rfl
    have hu_sq : ‖u p - u q‖ ^ 2 =
        ∫ q', (Function.uncurry (sheKernelIntegrand α lam Z ψ p -
          sheKernelIntegrand α lam Z ψ q) q') ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ) := by
      have hsub_lp : u p - u q = ((hMem p).sub (hMem q)).toLp
          (Function.uncurry (sheKernelIntegrand α lam Z ψ p) -
            Function.uncurry (sheKernelIntegrand α lam Z ψ q)) := by
        refine Lp.ext ?_
        filter_upwards [Lp.coeFn_sub (u p) (u q), (hMem p).coeFn_toLp, (hMem q).coeFn_toLp,
          ((hMem p).sub (hMem q)).coeFn_toLp] with q' h1 h2 h3 h4
        rw [h1, Pi.sub_apply, h2, h3, h4, Pi.sub_apply]
      rw [hsub_lp, ← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (((hMem p).sub (hMem q)).coeFn_toLp.mono fun q' hq' ↦ ?_)
      dsimp only; rw [real_inner_self_eq_norm_sq, hq', Real.norm_eq_abs, sq_abs]; rfl
    rw [← Real.sqrt_sq (norm_nonneg _), hv_sq, ← hu_sq, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨v, fun p hp ↦ by dsimp only [v]; rw [dite_eq_left hp], ?_, fun p hp ↦ ?_⟩
  · rw [Metric.continuousOn_iff]
    intro p hp ε hε
    obtain ⟨δ, hδ, hδ_u⟩ := Metric.continuousOn_iff.mp hCont p ⟨hp.1.1, mem_univ _⟩ ε hε
    refine ⟨δ, hδ, fun q hq hdist ↦ ?_⟩
    rw [dist_eq_norm, hv_dist q p hq.1 hp.1, ← dist_eq_norm]
    exact hδ_u q ⟨hq.1.1, mem_univ _⟩ hdist
  · dsimp only [v]; rw [dite_eq_left hp.1]
    have hpred := hH_slice p.1 hp.1 p.2
    have hsq : ‖(hJ.isometry _ hpred).1.toLp (J (sheKernelIntegrand α lam Z ψ p))‖ ^ 2 =
        ∫ q', (Function.uncurry (sheKernelIntegrand α lam Z ψ p) q') ^ 2
          ∂(posHalfLineSpaceTimeMeasure.prod μ) := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have h1 : ∫ om, inner ℝ (((hJ.isometry _ hpred).1.toLp
          (J (sheKernelIntegrand α lam Z ψ p)) : Ω → ℝ) om)
          (((hJ.isometry _ hpred).1.toLp
            (J (sheKernelIntegrand α lam Z ψ p)) : Ω → ℝ) om) ∂μ =
          ∫ om, J (sheKernelIntegrand α lam Z ψ p) om ^ 2 ∂μ :=
        integral_congr_ae ((hJ.isometry _ hpred).1.coeFn_toLp.mono fun om hom ↦ by
          dsimp only; rw [real_inner_self_eq_norm_sq, hom, Real.norm_eq_abs, sq_abs])
      rw [h1, (hJ.isometry _ hpred).2.2]; rfl
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    exact Real.sqrt_le_sqrt (hM_bound p ⟨hp.1.1, mem_univ _⟩)

private lemma slice_fubini_toLp_eq
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) (α lam : ℝ)
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} {S : Set ℝ} {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) (hsupp : HasCompactSupport ψ)
    {R M : ℝ} (hsuppR : ∀ y : ℝ, R < |y| → ψ y = 0)
    {det : ℝ → ℝ → ℝ} (hdet_cont : ∀ s ∈ S ∩ Ioc (0 : ℝ) T, Continuous (det s))
    (hH_slice : ∀ (s : ℝ), s ∈ S ∩ Ioc (0 : ℝ) T → ∀ x : ℝ,
      IsLinePredictableWalshIntegrand μ ℱ T (sheKernelIntegrand α lam Z ψ (s, x)))
    (hg_slice : ∀ (s : ℝ) (hs : s ∈ S ∩ Ioc (0 : ℝ) T) (x : ℝ),
      (fun om ↦ ψ x * (Z om ⟨s, hs.2⟩ x - det s x)) =ᵐ[μ]
        J (sheKernelIntegrand α lam Z ψ (s, x)))
    (s : ℝ) (hs : s ∈ S ∩ Ioc (0 : ℝ) T)
    (v : ℝ × ℝ → Lp ℝ 2 μ)
    (hv_def : ∀ x : ℝ, v (s, x) =
      (hJ.isometry _ (hH_slice s hs x)).1.toLp (J (sheKernelIntegrand α lam Z ψ (s, x))))
    (hv_cont : Continuous (fun x : ℝ ↦ v (s, x)))
    (hv_bound : ∀ x : ℝ, ‖v (s, x)‖ ≤ Real.sqrt M)
    (hHs_int : Integrable (fun x : ℝ ↦
      Real.sqrt (∫ q, sheKernelIntegrand α lam Z ψ (s, x) q.1 q.2 ^ 2
        ∂(posHalfLineSpaceTimeMeasure.prod μ))) (volume : Measure ℝ))
    (hgs_meas : AEStronglyMeasurable (fun q : ℝ × Ω ↦ ψ q.1 * (Z q.2 ⟨s, hs.2⟩ q.1 - det s q.1))
      ((volume : Measure ℝ).prod μ))
    (hpred_int : IsLinePredictableWalshIntegrand μ ℱ T (shePropagatedIntegrand α lam Z ψ s))
    (hae_pair : (fun om ↦ lineSpatialPairing (Z om ⟨s, hs.2⟩) ψ -
      lineSpatialPairing (det s) ψ) =ᵐ[μ] J (shePropagatedIntegrand α lam Z ψ s)) :
    (hJ.isometry _ hpred_int).1.toLp (J (shePropagatedIntegrand α lam Z ψ s)) =
      ∫ x in Icc (-R) R, v (s, x) := by
  let Hs : ℝ → ℝ × ℝ → Ω → ℝ := fun x sz om ↦ sheKernelIntegrand α lam Z ψ (s, x) sz om
  let gs : ℝ → Ω → ℝ := fun x om ↦ ψ x * (Z om ⟨s, hs.2⟩ x - det s x)
  have hv_zero : ∀ x : ℝ, R < |x| → v (s, x) = 0 := fun x hx ↦ by
    rw [hv_def x]
    refine Lp.ext ?_
    have hHx0 : Hs x = 0 := by
      ext sz om; change sheKernelIntegrand α lam Z ψ (s, x) sz om = 0
      rw [sheKernelIntegrand_eq_mul_one_bridge, hsuppR x hx, zero_mul]
    have hJ_congr := IsLineWalshIntegralFor.congr_ae hJ (hH_slice s hs x)
      (.of_forall fun q ↦ show Function.uncurry (Hs x) q = Function.uncurry (0 : ℝ × ℝ → Ω → ℝ) q
        from by rw [hHx0])
    filter_upwards [(hJ.isometry (Hs x) (hH_slice s hs x)).1.coeFn_toLp,
      hJ_congr, hJ.map_zero_ae_eq, Lp.coeFn_zero ℝ 2 μ] with om h1 h2 h3 h4
    rw [h1, h2, h3, h4]
  have hv_int : Integrable (fun x : ℝ ↦ v (s, x)) (volume : Measure ℝ) := by
    have hdom : Integrable (fun x : ℝ ↦ (Icc (-R) R).indicator (fun _ ↦ Real.sqrt M) x) :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    refine hdom.mono hv_cont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    by_cases hx : |x| ≤ R
    · rw [indicator_of_mem (abs_le.mp hx), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact hv_bound x
    · rw [hv_zero x (not_le.mp hx), norm_zero, Real.norm_of_nonneg (indicator_nonneg
        (fun _ _ ↦ Real.sqrt_nonneg _) x)]
      exact indicator_nonneg (fun _ _ ↦ Real.sqrt_nonneg _) x
  have hint_Icc : (∫ x in Icc (-R) R, v (s, x)) = ∫ x : ℝ, v (s, x) := by
    rw [← integral_indicator measurableSet_Icc]
    congr 1; ext x
    by_cases hx : x ∈ Icc (-R) R
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hv_zero x (not_le.mp fun hle ↦ hx (abs_le.mp hle))]
  rw [hint_Icc]
  let U : Lp ℝ 2 μ := ∫ x : ℝ, v (s, x)
  refine Lp.ext ?_
  have hae_U : (U : Ω → ℝ) =ᵐ[μ] J (shePropagatedIntegrand α lam Z ψ s) := by
    refine (Integrable.ae_eq_of_forall_setIntegral_eq (U : Ω → ℝ)
      (fun om ↦ lineSpatialPairing (Z om ⟨s, hs.2⟩) ψ - lineSpatialPairing (det s) ψ)
      ((Lp.memLp U).integrable one_le_two) ?_ fun S' hS' _ ↦ ?_).trans hae_pair
    · exact ((hJ.isometry _ hpred_int).1.ae_eq hae_pair.symm).integrable one_le_two
    · let L : Lp ℝ 2 μ →L[ℝ] ℝ := innerSL ℝ (indicatorConstLp 2 hS' (measure_ne_top μ S') 1)
      have hL_apply : ∀ w : Lp ℝ 2 μ, L w = ∫ om in S', (w : Ω → ℝ) om ∂μ := fun w ↦ by
        change ⟪indicatorConstLp 2 hS' (measure_ne_top μ S') (1 : ℝ), w⟫ = _
        exact L2.inner_indicatorConstLp_one hS' (measure_ne_top μ S') w
      have hL_comm : L U = ∫ x : ℝ, L (v (s, x)) :=
        (ContinuousLinearMap.integral_comp_comm L hv_int).symm
      have hgs_prod : Integrable (Function.uncurry gs) ((volume : Measure ℝ).prod μ) := by
        refine (integrable_prod_iff hgs_meas).mpr ⟨.of_forall fun x ↦ ?_, ?_⟩
        · exact ((hJ.isometry (Hs x) (hH_slice s hs x)).1.ae_eq
            (hg_slice s hs x).symm).integrable one_le_two
        · refine hHs_int.mono' hgs_meas.norm.integral_prod_right' (.of_forall fun x ↦ ?_)
          have hgx : MemLp (gs x) 2 μ :=
            (hJ.isometry (Hs x) (hH_slice s hs x)).1.ae_eq (hg_slice s hs x).symm
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
          have hle1 := integral_norm_le_sqrt_integral_sq_bridge hgx
          have heq_j : ∫ om, gs x om ^ 2 ∂μ =
              ∫ q, Hs x q.1 q.2 ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ) := by
            have hcon := integral_congr_ae
              ((hg_slice s hs x).mono fun om hom ↦ show gs x om ^ 2 = J (Hs x) om ^ 2 from by
                dsimp only [gs, Hs]; rw [show ψ x * (Z om ⟨s, hs.2⟩ x - det s x) =
                  J (sheKernelIntegrand α lam Z ψ (s, x)) om from hom])
            exact hcon.trans (hJ.isometry (Hs x) (hH_slice s hs x)).2.2
          rw [heq_j] at hle1; exact hle1
      have hswap := integral_integral_swap (f := gs)
        (hgs_prod.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_le_self (s := S'))))
      rw [← hL_apply U, hL_comm]
      have hstep1 : (∫ x : ℝ, L (v (s, x))) = ∫ x : ℝ, ∫ om in S', gs x om ∂μ := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only; rw [hv_def x, hL_apply]
        exact integral_congr_ae
          (((hJ.isometry (Hs x) (hH_slice s hs x)).1.coeFn_toLp.trans
            (hg_slice s hs x).symm).restrict)
      refine hstep1.trans (hswap.trans (setIntegral_congr_ae hS' (.of_forall fun om _ ↦ ?_)))
      have hint1 : Integrable (fun x : ℝ ↦ Z om ⟨s, hs.2⟩ x * ψ x) :=
        ((Z om ⟨s, hs.2⟩).continuous.mul hψ).integrable_of_hasCompactSupport
          hsupp.mul_left
      have hint2 : Integrable (fun x : ℝ ↦ det s x * ψ x) :=
        ((hdet_cont s hs).mul hψ).integrable_of_hasCompactSupport hsupp.mul_left
      rw [lineSpatialPairing_def, lineSpatialPairing_def, ← integral_sub hint1 hint2]
      exact integral_congr_ae (.of_forall fun x ↦ by dsimp only [gs]; ring)
  exact (hJ.isometry _ hpred_int).1.coeFn_toLp.trans hae_U.symm

private lemma slice_stochastic_fubini_aux
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) (α lam : ℝ)
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (hZ : Measurable Z)
    {S : Set ℝ} {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hsupp : HasCompactSupport ψ)
    {R M : ℝ} (hsuppR : ∀ y : ℝ, R < |y| → ψ y = 0)
    {hMem : ∀ p : ℝ × ℝ,
      MemLp (Function.uncurry (sheKernelIntegrand α lam Z ψ p)) 2
        (posHalfLineSpaceTimeMeasure.prod μ)}
    (hM_bound : ∀ p ∈ S ×ˢ (univ : Set ℝ),
      ∫ q, (Function.uncurry (sheKernelIntegrand α lam Z ψ p) q) ^ 2
        ∂(posHalfLineSpaceTimeMeasure.prod μ) ≤ M)
    (hCont : ContinuousOn (fun p : ℝ × ℝ ↦
      (hMem p).toLp (Function.uncurry (sheKernelIntegrand α lam Z ψ p)))
      (S ×ˢ (univ : Set ℝ)))
    {det : ℝ → ℝ → ℝ} (hdet_cont : ∀ s ∈ S ∩ Ioc (0 : ℝ) T, Continuous (det s))
    (hH_slice : ∀ (s : ℝ), s ∈ S ∩ Ioc (0 : ℝ) T → ∀ x : ℝ,
      IsLinePredictableWalshIntegrand μ ℱ T (sheKernelIntegrand α lam Z ψ (s, x)))
    (hg_slice : ∀ (s : ℝ) (hs : s ∈ S ∩ Ioc (0 : ℝ) T) (x : ℝ),
      (fun om ↦ ψ x * (Z om ⟨s, hs.2⟩ x - det s x)) =ᵐ[μ]
        J (sheKernelIntegrand α lam Z ψ (s, x)))
    (v : ℝ × ℝ → Lp ℝ 2 μ)
    (hv_eq : ∀ (p : ℝ × ℝ) (hp : p.1 ∈ S ∩ Ioc (0 : ℝ) T),
      v p = (hJ.isometry _ (hH_slice p.1 hp p.2)).1.toLp (J (sheKernelIntegrand α lam Z ψ p)))
    (hv_cont : ContinuousOn v ((S ∩ Ioc (0 : ℝ) T) ×ˢ (univ : Set ℝ)))
    (hv_bound : ∀ p ∈ (S ∩ Ioc (0 : ℝ) T) ×ˢ (univ : Set ℝ), ‖v p‖ ≤ Real.sqrt M)
    (s : ℝ) (hs : s ∈ S ∩ Ioc (0 : ℝ) T) :
    ∃ hpred : IsLinePredictableWalshIntegrand μ ℱ T (shePropagatedIntegrand α lam Z ψ s),
      (fun om ↦ lineSpatialPairing (Z om ⟨s, hs.2⟩) ψ - lineSpatialPairing (det s) ψ) =ᵐ[μ]
        J (shePropagatedIntegrand α lam Z ψ s) ∧
      (hJ.isometry _ hpred).1.toLp (J (shePropagatedIntegrand α lam Z ψ s)) =
        ∫ x in Icc (-R) R, v (s, x) := by
  let _ : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let u : ℝ × ℝ → Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ) := fun p ↦
    (hMem p).toLp (Function.uncurry (sheKernelIntegrand α lam Z ψ p))
  let Hs : ℝ → ℝ × ℝ → Ω → ℝ := fun x sz om ↦ sheKernelIntegrand α lam Z ψ (s, x) sz om
  let gs : ℝ → Ω → ℝ := fun x om ↦ ψ x * (Z om ⟨s, hs.2⟩ x - det s x)
  have hHs_meas : AEStronglyMeasurable (fun q : ℝ × ((ℝ × ℝ) × Ω) ↦ Hs q.1 q.2.1 q.2.2)
      ((volume : Measure ℝ).prod (posHalfLineSpaceTimeMeasure.prod μ)) :=
    ((measurable_sheKernelIntegrand α lam hZ hψ.measurable).comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aestronglyMeasurable
  have hHs_int : Integrable (fun x : ℝ ↦
      Real.sqrt (∫ q, Hs x q.1 q.2 ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ)))
      (volume : Measure ℝ) := by
    have hcont_x : Continuous (fun x : ℝ ↦
        Real.sqrt (∫ q, Hs x q.1 q.2 ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ))) := by
      have hcont_lp : Continuous (fun x : ℝ ↦ u (s, x)) :=
        hCont.comp_continuous (continuous_const.prodMk continuous_id) fun x ↦ ⟨hs.1, mem_univ x⟩
      have heq_norm : (fun x : ℝ ↦
          Real.sqrt (∫ q, Hs x q.1 q.2 ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ))) =
          fun x ↦ ‖u (s, x)‖ := funext fun x ↦ by
        have hsq : ‖u (s, x)‖ ^ 2 = ∫ q, Hs x q.1 q.2 ^ 2
            ∂(posHalfLineSpaceTimeMeasure.prod μ) := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          exact integral_congr_ae ((hMem (s, x)).coeFn_toLp.mono fun q hq ↦ by
            dsimp only; rw [real_inner_self_eq_norm_sq, hq, Real.norm_eq_abs, sq_abs]; rfl)
        rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
      rw [heq_norm]; exact hcont_lp.norm
    have hdom : Integrable (fun x : ℝ ↦ (Icc (-R) R).indicator (fun _ ↦ Real.sqrt M) x) :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    refine hdom.mono' hcont_x.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    by_cases hx : |x| ≤ R
    · rw [indicator_of_mem (abs_le.mp hx)]
      exact Real.sqrt_le_sqrt (hM_bound (s, x) ⟨hs.1, mem_univ x⟩)
    · have h0 : ∀ q : (ℝ × ℝ) × Ω, Hs x q.1 q.2 = 0 := fun ⟨sz, om⟩ ↦ by
        change sheKernelIntegrand α lam Z ψ (s, x) sz om = 0
        rw [sheKernelIntegrand_eq_mul_one_bridge, hsuppR x (not_le.mp hx), zero_mul]
      simp only [h0, zero_pow two_ne_zero, integral_zero, Real.sqrt_zero]
      exact indicator_nonneg (fun _ _ ↦ Real.sqrt_nonneg _) x
  have hJH_asm : AEStronglyMeasurable
      (fun x : ℝ ↦ (hJ.isometry (Hs x) (hH_slice s hs x)).1.toLp (J (Hs x)))
      (volume : Measure ℝ) := by
    have hslice : Continuous (fun x : ℝ ↦ v (s, x)) :=
      hv_cont.comp_continuous (continuous_const.prodMk continuous_id) fun x ↦ ⟨hs, mem_univ x⟩
    have heq_v : (fun x : ℝ ↦ (hJ.isometry (Hs x) (hH_slice s hs x)).1.toLp (J (Hs x))) =
        fun x ↦ v (s, x) := funext fun x ↦ (hv_eq (s, x) hs).symm
    rw [heq_v]; exact hslice.aestronglyMeasurable
  have hgs_meas : AEStronglyMeasurable (fun q : ℝ × Ω ↦ gs q.1 q.2)
      ((volume : Measure ℝ).prod μ) := by
    have hm_Z : Measurable (fun q : ℝ × Ω ↦ Z q.2 ⟨s, hs.2⟩ q.1) := by
      have hm1 : Measurable (fun om : Ω ↦ Z om ⟨s, hs.2⟩) :=
        (continuous_eval.comp (continuous_id.prodMk continuous_const)).measurable.comp hZ
      exact continuous_eval.measurable.comp ((hm1.comp measurable_snd).prodMk measurable_fst)
    exact ((hψ.measurable.comp measurable_fst).mul
      (hm_Z.sub ((hdet_cont s hs).measurable.comp measurable_fst))).aestronglyMeasurable
  obtain ⟨hpred_int, hae_int⟩ := stochastic_fubini_of_ae_eq_of_aestronglyMeasurable hJ
    (hH_slice s hs) hHs_meas hHs_int hJH_asm hgs_meas (ae_of_all _ (hg_slice s hs))
  have heq_prop : (fun z om ↦ ∫ x : ℝ, Hs x z om) = shePropagatedIntegrand α lam Z ψ s := by
    ext z om; exact integral_sheKernelIntegrand_eq_propagated lam Z ψ s z om
  rw [heq_prop] at hpred_int hae_int
  have hae_pair : (fun om ↦ lineSpatialPairing (Z om ⟨s, hs.2⟩) ψ -
      lineSpatialPairing (det s) ψ) =ᵐ[μ] J (shePropagatedIntegrand α lam Z ψ s) := by
    refine .trans (.of_forall fun om ↦ ?_) hae_int
    have hint1 : Integrable (fun x : ℝ ↦ Z om ⟨s, hs.2⟩ x * ψ x) :=
      ((Z om ⟨s, hs.2⟩).continuous.mul hψ).integrable_of_hasCompactSupport
        hsupp.mul_left
    have hint2 : Integrable (fun x : ℝ ↦ det s x * ψ x) :=
      ((hdet_cont s hs).mul hψ).integrable_of_hasCompactSupport hsupp.mul_left
    dsimp only
    rw [lineSpatialPairing_def, lineSpatialPairing_def, ← integral_sub hint1 hint2]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only [gs]; ring)
  have htoLp_eq := slice_fubini_toLp_eq hJ α lam hψ hsupp hsuppR hdet_cont hH_slice hg_slice s hs v
    (fun x ↦ hv_eq (s, x) hs)
    (hv_cont.comp_continuous (continuous_const.prodMk continuous_id) fun x ↦ ⟨hs, mem_univ x⟩)
    (fun x ↦ hv_bound (s, x) ⟨hs, mem_univ x⟩) hHs_int hgs_meas hpred_int hae_pair
  exact ⟨hpred_int, hae_pair, htoLp_eq⟩

private lemma box_stochastic_fubini_aux
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) (α lam : ℝ)
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (hZ : Measurable Z)
    {S : Set ℝ} {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M) (hsuppR : ∀ y : ℝ, R < |y| → ψ y = 0)
    {hMem : ∀ p : ℝ × ℝ,
      MemLp (Function.uncurry (sheKernelIntegrand α lam Z ψ p)) 2
        (posHalfLineSpaceTimeMeasure.prod μ)}
    (hM_bound : ∀ p ∈ S ×ˢ (univ : Set ℝ),
      ∫ q, (Function.uncurry (sheKernelIntegrand α lam Z ψ p) q) ^ 2
        ∂(posHalfLineSpaceTimeMeasure.prod μ) ≤ M)
    {det : ℝ → ℝ → ℝ}
    (v : ℝ × ℝ → Lp ℝ 2 μ)
    (hv_cont : ContinuousOn v ((S ∩ Ioc (0 : ℝ) T) ×ˢ (univ : Set ℝ)))
    (hv_bound : ∀ p ∈ (S ∩ Ioc (0 : ℝ) T) ×ˢ (univ : Set ℝ), ‖v p‖ ≤ Real.sqrt M)
    (hslice_all : ∀ (s : ℝ) (hs : s ∈ S ∩ Ioc (0 : ℝ) T),
      ∃ hpred : IsLinePredictableWalshIntegrand μ ℱ T (shePropagatedIntegrand α lam Z ψ s),
      (fun om ↦ lineSpatialPairing (Z om ⟨s, hs.2⟩) ψ - lineSpatialPairing (det s) ψ) =ᵐ[μ]
        J (shePropagatedIntegrand α lam Z ψ s) ∧
      (hJ.isometry _ hpred).1.toLp (J (shePropagatedIntegrand α lam Z ψ s)) =
        ∫ x in Icc (-R) R, v (s, x))
    {a t : ℝ} (hat : a < t) (hsub : Ioo a t ⊆ S ∩ Ioc (0 : ℝ) T)
    (hdet_meas : Measurable (Function.uncurry det))
    (hZ_int : ∀ om : Ω, IntervalIntegrable (fun s : ℝ ↦
      lineSpatialPairing (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0) ψ) volume a t)
    (hdet_int : IntervalIntegrable (fun s : ℝ ↦ lineSpatialPairing (det s) ψ) volume a t) :
    IsLinePredictableWalshIntegrand μ ℱ T (fun z om ↦
      ∫ s in Ioo a t, shePropagatedIntegrand α lam Z ψ s z om) ∧
    (fun om ↦
      (∫ s in a..t, lineSpatialPairing (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0) ψ) -
        ∫ s in a..t, lineSpatialPairing (det s) ψ) =ᵐ[μ]
      J (fun z om ↦ ∫ s in Ioo a t, shePropagatedIntegrand α lam Z ψ s z om) := by
  classical
  let _ : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let νI : Measure ℝ := (volume : Measure ℝ).restrict (Ioo a t)
  have hνI_fin : IsFiniteMeasure νI := ⟨by simp [νI, Real.volume_Ioo]⟩
  let Hbox : ℝ → ℝ × ℝ → Ω → ℝ := fun s z om ↦
    if s ∈ Ioo a t then shePropagatedIntegrand α lam Z ψ s z om else 0
  let gbox : ℝ → Ω → ℝ := fun s om ↦
    if hs : s ∈ Ioo a t then
      lineSpatialPairing (Z om ⟨s, (hsub hs).2⟩) ψ - lineSpatialPairing (det s) ψ
    else 0
  have hHbox : ∀ s : ℝ, IsLinePredictableWalshIntegrand μ ℱ T (Hbox s) := fun s ↦ by
    by_cases hs : s ∈ Ioo a t
    · simp only [Hbox, ite_eq_left hs]; exact (hslice_all s (hsub hs)).1
    · simp only [Hbox, ite_eq_right hs]; exact isLinePredictableWalshIntegrand_zero μ ℱ T
  have hHbox_meas : AEStronglyMeasurable (fun q : ℝ × ((ℝ × ℝ) × Ω) ↦ Hbox q.1 q.2.1 q.2.2)
      (νI.prod (posHalfLineSpaceTimeMeasure.prod μ)) :=
    (Measurable.ite (measurableSet_Ioo.preimage measurable_fst)
      (measurable_shePropagatedIntegrand α lam hZ hψ.measurable)
      measurable_const).aestronglyMeasurable
  have hHbox_int : Integrable (fun s : ℝ ↦
      Real.sqrt (∫ q, Hbox s q.1 q.2 ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ))) νI := by
    refine (integrable_const ((2 * R) * Real.sqrt M)).mono' ?_ ?_
    · exact Real.continuous_sqrt.comp_aestronglyMeasurable ((hHbox_meas.pow 2).integral_prod_right')
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hsq_eq : (fun q : (ℝ × ℝ) × Ω ↦ Hbox s q.1 q.2 ^ 2) =
          fun q ↦ (∫ x in Icc (-R) R, sheKernelIntegrand α lam Z ψ (s, x) q.1 q.2) ^ 2 := by
        ext ⟨sz, om⟩
        simp only [Hbox, ite_eq_left hs, ← integral_sheKernelIntegrand_eq_propagated]
        rw [← integral_indicator measurableSet_Icc]
        congr 2; ext x
        by_cases hx : x ∈ Icc (-R) R
        · rw [indicator_of_mem hx]
        · rw [indicator_of_notMem hx, sheKernelIntegrand_eq_mul_one_bridge,
            hsuppR x (not_le.mp fun hle ↦ hx (abs_le.mp hle)), zero_mul]
      rw [hsq_eq]
      have hm_f : Measurable (Function.uncurry fun x (q : (ℝ × ℝ) × Ω) ↦
          sheKernelIntegrand α lam Z ψ (s, x) q.1 q.2) :=
        (measurable_sheKernelIntegrand α lam hZ hψ.measurable).comp
          ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
      have hbound_R := integral_sq_integral_Icc_le hR hM hm_f
        (fun x _ ↦ ⟨hMem (s, x), hM_bound (s, x) ⟨(hsub hs).1, mem_univ x⟩⟩)
      calc Real.sqrt (∫ q, (∫ x in Icc (-R) R, sheKernelIntegrand α lam Z ψ (s, x) q.1 q.2) ^ 2
            ∂(posHalfLineSpaceTimeMeasure.prod μ))
        _ ≤ Real.sqrt ((2 * R) ^ 2 * M) := Real.sqrt_le_sqrt hbound_R
        _ = (2 * R) * Real.sqrt M := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  have hJH_asm : AEStronglyMeasurable
      (fun s : ℝ ↦ (hJ.isometry (Hbox s) (hHbox s)).1.toLp (J (Hbox s))) νI := by
    let w : ℝ → Lp ℝ 2 μ := fun s ↦ ∫ x in Icc (-R) R, v (s, x)
    have hw_cont : ContinuousOn w (S ∩ Ioc (0 : ℝ) T) :=
      continuousOn_setIntegral_Icc_of_continuousOn hv_cont hv_bound
    have hw_asm : AEStronglyMeasurable w νI :=
      (hw_cont.mono hsub).aestronglyMeasurable measurableSet_Ioo
    refine hw_asm.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hHbox_eq : Hbox s = shePropagatedIntegrand α lam Z ψ s := by
      ext z om; simp only [Hbox, ite_eq_left hs]
    obtain ⟨hpred_s, _, hlp_s⟩ := hslice_all s (hsub hs)
    dsimp only [w]; rw [← hlp_s]
    refine Lp.ext ?_
    filter_upwards [(hJ.isometry _ hpred_s).1.coeFn_toLp,
      (hJ.isometry (Hbox s) (hHbox s)).1.coeFn_toLp,
      IsLineWalshIntegralFor.congr_ae hJ (H₂ := shePropagatedIntegrand α lam Z ψ s) (hHbox s)
        (.of_forall fun q ↦ by simp [hHbox_eq])] with om ha hb hc
    rw [ha, hb, hc]
  have hgbox_meas : AEStronglyMeasurable (fun q : ℝ × Ω ↦ gbox q.1 q.2) (νI.prod μ) := by
    have hmZ_pair : Measurable (fun q : ℝ × Ω ↦
        ∫ x : ℝ, (if hs : q.1 ∈ Ioc (0 : ℝ) T then Z q.2 ⟨q.1, hs⟩ x else 0) * ψ x) := by
      have hm_ker : Measurable (Function.uncurry fun (q : ℝ × Ω) (x : ℝ) ↦
          (if hs : q.1 ∈ Ioc (0 : ℝ) T then Z q.2 ⟨q.1, hs⟩ x else 0) * ψ x) := by
        have heval : Measurable (fun p : (ℝ × Ω) × ℝ ↦
            if h : p.1.1 ∈ Ioc (0 : ℝ) T then Z p.1.2 ⟨p.1.1, h⟩ p.2 else 0) :=
          (measurable_uncurry_eval_Ioc hZ).comp
            (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
              (measurable_snd.comp measurable_fst))
        exact heval.mul (hψ.measurable.comp measurable_snd)
      exact hm_ker.stronglyMeasurable.integral_prod_right.measurable
    have hmdet_pair : Measurable (fun s : ℝ ↦ lineSpatialPairing (det s) ψ) := by
      simp_rw [lineSpatialPairing_def]
      exact (hdet_meas.mul
        (hψ.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right.measurable
    have heq_g : (fun q : ℝ × Ω ↦ gbox q.1 q.2) = fun q ↦
        if q.1 ∈ Ioo a t then
          (∫ x : ℝ, (if hs : q.1 ∈ Ioc (0 : ℝ) T then Z q.2 ⟨q.1, hs⟩ x else 0) * ψ x) -
            lineSpatialPairing (det q.1) ψ
        else 0 := by
      ext ⟨s, om⟩
      by_cases hs : s ∈ Ioo a t
      · dsimp only [gbox]; rw [dite_eq_left hs, ite_eq_left hs]
        congr 1; simp only [lineSpatialPairing_def, dite_eq_left (hsub hs).2]
      · dsimp only [gbox]; rw [dite_eq_right hs, ite_eq_right hs]
    rw [heq_g]
    exact (Measurable.ite (measurableSet_Ioo.preimage measurable_fst)
      (hmZ_pair.sub (hmdet_pair.comp measurable_fst)) measurable_const).aestronglyMeasurable
  have hgbox_eq : ∀ᵐ s ∂νI, gbox s =ᵐ[μ] J (Hbox s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    simp only [gbox, Hbox, dite_eq_left hs, ite_eq_left hs]
    exact (hslice_all s (hsub hs)).2.1
  obtain ⟨hpred_box, hae_box⟩ := stochastic_fubini_of_ae_eq_of_aestronglyMeasurable hJ hHbox
    hHbox_meas hHbox_int hJH_asm hgbox_meas hgbox_eq
  have hHbox_strip : (fun z om ↦ ∫ s in Ioo a t, Hbox s z om) =
      fun z om ↦ ∫ s in Ioo a t, shePropagatedIntegrand α lam Z ψ s z om := by
    ext z om
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by simp only [Hbox, ite_eq_left hs]
  rw [hHbox_strip] at hpred_box hae_box
  refine ⟨hpred_box, .trans (.of_forall fun om ↦ ?_) hae_box⟩
  dsimp only
  rw [← intervalIntegral.integral_sub (hZ_int om) hdet_int, intervalIntegral.integral_of_le hat.le,
    integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
    simp only [gbox, dite_eq_left hs, dite_eq_left (hsub hs).2]

/-- **Slice and box stochastic Fubini bridge**: under $L^2$ boundedness and $L^2$-continuity of
`sheKernelIntegrand α lam Z ψ` on `S ×ˢ univ`, if for each $s \in S \cap (0, T]$ and
$x \in \mathbb{R}$, $\psi(x)(Z(s, x) - \mathrm{det}(s, x)) = J(\text{sheKernelIntegrand})$
$\mu$-a.e., then:
1. For every $s \in S \cap (0, T]$, `shePropagatedIntegrand α lam Z ψ s` is predictable and its
   Walsh integral equals $\langle Z_s, \psi \rangle - \langle \mathrm{det}_s, \psi \rangle$
   $\mu$-a.e.
2. For every open interval $(a, t) \subseteq S \cap (0, T]$ with measurable $\mathrm{det}$ and
   interval-integrable pairings, $\int_a^t \text{shePropagatedIntegrand}\,ds$ is predictable and
   its Walsh integral equals $\int_a^t (\langle Z_s, \psi \rangle -
   \langle \mathrm{det}_s, \psi \rangle)\,ds$ $\mu$-a.e. -/
theorem slice_and_box_stochastic_fubini
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    (α lam : ℝ)
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (hZ : Measurable Z)
    {S : Set ℝ} {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hsupp : HasCompactSupport ψ)
    {hMem : ∀ p : ℝ × ℝ,
      MemLp (Function.uncurry (sheKernelIntegrand α lam Z ψ p)) 2
        (posHalfLineSpaceTimeMeasure.prod μ)}
    {M : ℝ} (hM : 0 ≤ M)
    (hM_bound : ∀ p ∈ S ×ˢ (univ : Set ℝ),
      ∫ q, (Function.uncurry (sheKernelIntegrand α lam Z ψ p) q) ^ 2
        ∂(posHalfLineSpaceTimeMeasure.prod μ) ≤ M)
    (hCont : ContinuousOn (fun p : ℝ × ℝ ↦
      (hMem p).toLp (Function.uncurry (sheKernelIntegrand α lam Z ψ p)))
      (S ×ˢ (univ : Set ℝ)))
    {det : ℝ → ℝ → ℝ}
    (hdet_cont : ∀ s ∈ S ∩ Ioc (0 : ℝ) T, Continuous (det s))
    (hH_slice : ∀ (s : ℝ), s ∈ S ∩ Ioc (0 : ℝ) T → ∀ x : ℝ,
      IsLinePredictableWalshIntegrand μ ℱ T (sheKernelIntegrand α lam Z ψ (s, x)))
    (hg_slice : ∀ (s : ℝ) (hs : s ∈ S ∩ Ioc (0 : ℝ) T) (x : ℝ),
      (fun om ↦ ψ x * (Z om ⟨s, hs.2⟩ x - det s x)) =ᵐ[μ]
        J (sheKernelIntegrand α lam Z ψ (s, x))) :
    (∀ (s : ℝ) (hs : s ∈ S ∩ Ioc (0 : ℝ) T),
      IsLinePredictableWalshIntegrand μ ℱ T (shePropagatedIntegrand α lam Z ψ s) ∧
      (fun om ↦ lineSpatialPairing (Z om ⟨s, hs.2⟩) ψ - lineSpatialPairing (det s) ψ) =ᵐ[μ]
        J (shePropagatedIntegrand α lam Z ψ s)) ∧
    (∀ (a t : ℝ), a < t → Ioo a t ⊆ S ∩ Ioc (0 : ℝ) T →
      Measurable (Function.uncurry det) →
      (∀ om : Ω, IntervalIntegrable (fun s : ℝ ↦
        lineSpatialPairing (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0) ψ) volume a t) →
      IntervalIntegrable (fun s : ℝ ↦ lineSpatialPairing (det s) ψ) volume a t →
      IsLinePredictableWalshIntegrand μ ℱ T (fun z om ↦
        ∫ s in Ioo a t, shePropagatedIntegrand α lam Z ψ s z om) ∧
      (fun om ↦
        (∫ s in a..t, lineSpatialPairing (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0) ψ) -
          ∫ s in a..t, lineSpatialPairing (det s) ψ) =ᵐ[μ]
        J (fun z om ↦ ∫ s in Ioo a t, shePropagatedIntegrand α lam Z ψ s z om)) := by
  obtain ⟨R, _, hR, _, hsuppR, _⟩ := compactSupport_bound_and_radius hψ hsupp
  obtain ⟨v, hv_eq, hv_cont, hv_bound⟩ := toLp_walsh_cont_and_bound hJ α lam hM_bound hCont hH_slice
  have hslice_all := fun s hs ↦ slice_stochastic_fubini_aux hJ α lam hZ hψ hsupp hsuppR
    hM_bound hCont hdet_cont hH_slice hg_slice v hv_eq hv_cont hv_bound s hs
  refine ⟨fun s hs ↦ ⟨(hslice_all s hs).1, (hslice_all s hs).2.1⟩,
    fun a t hat hsub hdet_meas hZ_int hdet_int ↦ box_stochastic_fubini_aux hJ α lam hZ hψ
      hR hM hsuppR (hMem := hMem) hM_bound v hv_cont hv_bound hslice_all hat hsub hdet_meas
      hZ_int hdet_int⟩

/-- Continuity of the spatial pairing $s \mapsto \langle z(s), \psi \rangle$ for any
continuous path $z : X \to C(\mathbb{R})$ on a first-countable locally compact space $X$ and
$\psi \in C_c(\mathbb{R})$. -/
theorem continuous_lineSpatialPairing_eval {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [LocallyCompactSpace X] (z : C(X, C(ℝ, ℝ))) {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) (hsupp : HasCompactSupport ψ) :
    Continuous (fun s : X ↦ lineSpatialPairing (z s) ψ) := by
  obtain ⟨R, _, hR, _, hsuppR, _⟩ := compactSupport_bound_and_radius hψ hsupp
  let νR : Measure ℝ := (volume : Measure ℝ).restrict (Icc (-R) R)
  have hνR_vol : νR univ = ENNReal.ofReal (2 * R) := by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]; congr 1; ring
  have hνR_fin : IsFiniteMeasure νR := ⟨by rw [hνR_vol]; exact ENNReal.ofReal_lt_top⟩
  have heq : (fun s : X ↦ lineSpatialPairing (z s) ψ) =
      fun s : X ↦ ∫ x : ℝ, z s x * ψ x ∂νR := funext fun s ↦ by
    rw [lineSpatialPairing_def, ← integral_indicator measurableSet_Icc]
    congr 1; ext x
    by_cases hx : x ∈ Icc (-R) R
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hsuppR x (not_le.mp fun hle ↦ hx (abs_le.mp hle)), mul_zero]
  rw [heq, continuous_iff_continuousAt]
  intro s₀
  obtain ⟨K, hK_cmp, hK_mem⟩ := exists_compact_mem_nhds s₀
  have hcont_prod : Continuous (fun p : X × ℝ ↦ z p.1 p.2 * ψ p.2) :=
    (continuous_eval.comp ((z.continuous.comp continuous_fst).prodMk continuous_snd)).mul
      (hψ.comp continuous_snd)
  obtain ⟨M, hM⟩ := (hK_cmp.prod isCompact_Icc).exists_bound_of_continuousOn hcont_prod.continuousOn
  have hmeas : ∀ s : X, AEStronglyMeasurable (fun x : ℝ ↦ z s x * ψ x) νR := fun s ↦
    ((z s).continuous.mul hψ).aestronglyMeasurable
  exact tendsto_integral_filter_of_dominated_convergence (fun _ ↦ max M 0)
    (Filter.Eventually.of_forall hmeas)
    (eventually_of_mem hK_mem fun s hs ↦ Filter.Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ Icc (-R) R
      · exact (hM (s, x) ⟨hs, hx⟩).trans (le_max_left _ _)
      · rw [hsuppR x (not_le.mp fun hle ↦ hx (abs_le.mp hle)), mul_zero, norm_zero]
        exact le_max_right _ _)
    (integrable_const _)
    (Filter.Eventually.of_forall fun x ↦
      ((continuous_eval.comp (z.continuous.prodMk continuous_const)).mul
        continuous_const).tendsto s₀)

/-- Interval integrability of $s \mapsto \langle z(s), \psi \rangle$ on $[a, b] \subseteq (0, T]$
for any continuous trajectory $z \in C((0, T], C(\mathbb{R}))$ and $\psi \in C_c(\mathbb{R})$. -/
theorem intervalIntegrable_lineSpatialPairing_Ioc {T a b : ℝ} (hab : a ≤ b)
    (ha : 0 < a) (hb : b ≤ T) (z : C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) (hsupp : HasCompactSupport ψ) :
    IntervalIntegrable (fun s : ℝ ↦
      lineSpatialPairing (if hs : s ∈ Ioc (0 : ℝ) T then z ⟨s, hs⟩ else 0) ψ) volume a b := by
  let g : Ioc (0 : ℝ) T → ℝ := fun s ↦ lineSpatialPairing (z s) ψ
  have hg_cont : Continuous g := continuous_lineSpatialPairing_eval z hψ hsupp
  let clamp : ℝ → Ioc (0 : ℝ) T := fun s ↦
    ⟨max a (min b s), ⟨ha.trans_le (le_max_left _ _),
      max_le (hab.trans hb) ((min_le_left b s).trans hb)⟩⟩
  have hclamp_cont : Continuous clamp :=
    (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
  refine ((hg_cont.comp hclamp_cont).intervalIntegrable a b).congr fun s hs ↦ ?_
  rw [uIoc_of_le hab] at hs
  have hs_ioc : s ∈ Ioc (0 : ℝ) T := ⟨ha.trans hs.1, hs.2.trans hb⟩
  have hcl : clamp s = ⟨s, hs_ioc⟩ := Subtype.ext (by
    dsimp only [clamp]; rw [min_eq_right hs.2, max_eq_right hs.1.le])
  dsimp only [Function.comp_apply, g]
  rw [hcl, dite_eq_left hs_ioc]

/-- Interval integrability of $s \mapsto \langle z(s), \psi \rangle$ on $[0, t] \subseteq [0, T]$
for any continuous trajectory $z \in C([0, T], C(\mathbb{R}))$ and $\psi \in C_c(\mathbb{R})$. -/
theorem intervalIntegrable_lineSpatialPairing_Icc {T t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    (z : C(Icc (0 : ℝ) T, C(ℝ, ℝ))) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hsupp : HasCompactSupport ψ) :
    IntervalIntegrable (fun s : ℝ ↦
      lineSpatialPairing (if hs : s ∈ Icc (0 : ℝ) T then z ⟨s, hs⟩ else 0) ψ) volume 0 t := by
  let g : Icc (0 : ℝ) T → ℝ := fun s ↦ lineSpatialPairing (z s) ψ
  have hg_cont : Continuous g := continuous_lineSpatialPairing_eval z hψ hsupp
  let clamp : ℝ → Icc (0 : ℝ) T := fun s ↦
    ⟨max 0 (min t s), ⟨le_max_left _ _, max_le (ht0.trans htT) ((min_le_left t s).trans htT)⟩⟩
  have hclamp_cont : Continuous clamp :=
    (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
  refine ((hg_cont.comp hclamp_cont).intervalIntegrable 0 t).congr fun s hs ↦ ?_
  rw [uIoc_of_le ht0] at hs
  have hs_icc : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.trans htT⟩
  have hcl : clamp s = ⟨s, hs_icc⟩ := Subtype.ext (by
    dsimp only [clamp]; rw [min_eq_right hs.2, max_eq_right hs.1.le])
  dsimp only [Function.comp_apply, g]
  rw [hcl, dite_eq_left hs_icc]

/-- Quadratic-variation reduction for the spatial pairing integrand: when
$H(s, y, \omega) = \mathbf{1}_{(t_{\min}, T]}(s)\,\lambda \varphi(y) Z(\omega, s, y)$,
$\int_0^t \int_{\mathbb{R}} H(s, y, \omega)^2\,dy\,ds =
\lambda^2 \int_{t_{\min}}^t \langle Z(\omega, s)^2, \varphi^2 \rangle\,ds$. -/
theorem quadVar_pairing_eq_Ioc {Ω : Type*} {T tMin t : ℝ} (htMin : 0 ≤ tMin)
    (htMin_t : tMin ≤ t) (htT : t ≤ T) (lam : ℝ) (φ : ℝ → ℝ)
    (H : ℝ × ℝ → Ω → ℝ) (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)))
    (hH_eq : ∀ z om, H z om = if hz : tMin < z.1 ∧ z.1 ≤ T then
      lam * φ z.2 * Z om ⟨z.1, ⟨htMin.trans_lt hz.1, hz.2⟩⟩ z.2 else 0)
    (om : Ω)
    (hint_pair : IntervalIntegrable (fun s : ℝ ↦ lineSpatialPairing
      (if hs : s ∈ Ioc (0 : ℝ) T then fun x ↦ Z om ⟨s, hs⟩ x ^ 2 else 0)
      (fun x ↦ φ x ^ 2)) volume tMin t) :
    (∫ s in Ioc (0 : ℝ) t, ∫ y : ℝ, H (s, y) om ^ 2) =
      lam ^ 2 * ∫ s in tMin..t, lineSpatialPairing
        (if hs : s ∈ Ioc (0 : ℝ) T then fun x ↦ Z om ⟨s, hs⟩ x ^ 2 else 0)
        (fun x ↦ φ x ^ 2) := by
  have hu : Ioc (0 : ℝ) t = Ioc (0 : ℝ) tMin ∪ Ioc tMin t :=
    (Ioc_union_Ioc_eq_Ioc htMin htMin_t).symm
  have heq0 : EqOn (0 : ℝ → ℝ) (fun s : ℝ ↦ ∫ y : ℝ, H (s, y) om ^ 2) (Ioc 0 tMin) :=
    fun s hs ↦ by
      have h0 : ∀ y : ℝ, H (s, y) om ^ 2 = 0 := fun y ↦ by
        rw [hH_eq, dite_eq_right fun h ↦ not_lt.mpr hs.2 h.1]; simp
      simp [h0]
  have hint1 : IntegrableOn (fun s : ℝ ↦ ∫ y : ℝ, H (s, y) om ^ 2) (Ioc 0 tMin) :=
    integrableOn_zero.congr_fun heq0 measurableSet_Ioc
  have hzero_left : ∫ s in Ioc (0 : ℝ) tMin, ∫ y : ℝ, H (s, y) om ^ 2 = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ (heq0 hs).symm
  have hcongr_right : EqOn (fun s : ℝ ↦ lam ^ 2 * lineSpatialPairing
      (if hs : s ∈ Ioc (0 : ℝ) T then fun x ↦ Z om ⟨s, hs⟩ x ^ 2 else 0) (fun x ↦ φ x ^ 2))
      (fun s : ℝ ↦ ∫ y : ℝ, H (s, y) om ^ 2) (Ioc tMin t) := fun s hs ↦ by
    have hsT : tMin < s ∧ s ≤ T := ⟨hs.1, hs.2.trans htT⟩
    have hs0 : s ∈ Ioc (0 : ℝ) T := ⟨htMin.trans_lt hs.1, hs.2.trans htT⟩
    dsimp only
    rw [lineSpatialPairing_def, dite_eq_left hs0, ← MeasureTheory.integral_const_mul]
    symm; exact integral_congr_ae (.of_forall fun y ↦ by
      dsimp only; rw [hH_eq, dite_eq_left hsT]; ring)
  have hint2 : IntegrableOn (fun s : ℝ ↦ ∫ y : ℝ, H (s, y) om ^ 2) (Ioc tMin t) :=
    MeasureTheory.IntegrableOn.congr_fun
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le htMin_t).mp hint_pair).const_mul (lam ^ 2))
      hcongr_right measurableSet_Ioc
  rw [hu, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hint1 hint2,
    hzero_left, zero_add, setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ (hcongr_right hs).symm,
    MeasureTheory.integral_const_mul, intervalIntegral.integral_of_le htMin_t]

end StochasticFubiniBridges

/-! ### standard Lean axioms Non-Vacuity Witnesses -/

section StandardAxiomsWitnesses

/-- **standard Lean axioms Witness 1**: `shePropagatedIntegrand` is strictly positive on
`lineNarrowWedgeCaloricPath` whenever $\alpha > 0$, $\lambda > 0$, $\psi \in C_c(\mathbb{R})$ is
nonnegative and strictly positive somewhere, $t \in (0, T]$, and $0 < r < t$. -/
theorem shePropagatedIntegrand_lineNarrowWedgeCaloricPath_pos {Ω : Type*} {T α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hsupp : HasCompactSupport ψ) (hψ_nn : ∀ y : ℝ, 0 ≤ ψ y) {y₀ : ℝ} (hψ_pos : 0 < ψ y₀)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) {sz : ℝ × ℝ} (hr : 0 < sz.1) (hrt : sz.1 < t) (om : Ω) :
    0 < shePropagatedIntegrand α lam (fun _ ↦ lineNarrowWedgeCaloricPath α T) ψ t sz om := by
  rw [shePropagatedIntegrand_of_mem _ _ _ _ ⟨ht, hr, hrt⟩, lineNarrowWedgeCaloricPath_apply hα,
    lineHeatPropagator_def]
  have htr : 0 < t - sz.1 := sub_pos.mpr hrt
  obtain ⟨_, B, _, _, _, hB⟩ := compactSupport_bound_and_radius hψ hsupp
  have hK_meas : Measurable (fun y : ℝ ↦ lineHeatKernel α (t - sz.1) (sz.2 - y)) := by
    simp_rw [lineHeatKernel_of_pos hα htr]; fun_prop
  have hint : Integrable (fun y : ℝ ↦ lineHeatKernel α (t - sz.1) (sz.2 - y) * ψ y) :=
    ((integrable_lineHeatKernel hα htr).comp_sub_left sz.2 |>.mul_const B).mono'
      (hK_meas.mul hψ.measurable).aestronglyMeasurable (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (lineHeatKernel_nonneg _ _ _)]
        exact mul_le_mul_of_nonneg_left (hB y) (lineHeatKernel_nonneg _ _ _))
  have hcont : Continuous (fun y : ℝ ↦ lineHeatKernel α (t - sz.1) (sz.2 - y) * ψ y) := by
    simp_rw [lineHeatKernel_of_pos hα htr]; fun_prop
  have hnn : ∀ y : ℝ, 0 ≤ lineHeatKernel α (t - sz.1) (sz.2 - y) * ψ y := fun y ↦
    mul_nonneg (lineHeatKernel_nonneg _ _ _) (hψ_nn y)
  have hpos_int : 0 < ∫ y : ℝ, lineHeatKernel α (t - sz.1) (sz.2 - y) * ψ y :=
    integral_pos_of_integrable_nonneg_ne_zero hcont hint hnn
      (ne_of_gt (mul_pos (lineHeatKernel_pos hα htr _) hψ_pos))
  exact mul_pos (mul_pos hlam hpos_int) (lineHeatKernel_pos hα hr _)

/-- **standard Lean axioms Witness 2**: `deterministic_duhamel_subexp_zero` holds
unconditionally for the
exponential initial datum $z_0(x) = e^x$. -/
theorem deterministic_duhamel_subexp_zero_exp_witness {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) :
    lineSpatialPairing (lineHeatPropagator α t Real.exp) φ -
      lineSpatialPairing Real.exp φ -
      (α / 2) * ∫ s in (0 : ℝ)..t,
        lineSpatialPairing (lineHeatPropagator α s Real.exp) (deriv (deriv φ)) = 0 := by
  have hz₀ : HasSubexpGrowth (⟨Real.exp, Real.continuous_exp⟩ : C(ℝ, ℝ)) :=
    (hasSubexpGrowth_iff _).mpr ⟨1, zero_le_one, 1, zero_le_one, fun x ↦ by
      simp [le_abs_self]⟩
  exact deterministic_duhamel_subexp_zero hα ht hz₀ hφ hsupp

end StandardAxiomsWitnesses

end ProbabilityTheory.SheCore

