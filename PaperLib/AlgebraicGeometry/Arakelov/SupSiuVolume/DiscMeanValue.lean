/-
Released under Apache 2.0 license.
-/
module

public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Basic
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Solid-Disc Mean-Value Inequalities and Cauchy–Bergman Pointwise-to-$L^2$ Bounds

Develops the complex-analytic planar solid-disc mean-value inequality and Cauchy–Bergman
$L^2$-to-pointwise and interior supremum bounds on Euclidean discs in `ℂ`, together with the
Hermitian metric-potential oscillation twist for high tensor powers `L^⊗m` and explicit constant
and monomial sharpness witnesses (Zhang 1995, *J. Amer. Math. Soc.* 8, 187–221; Yuan 2008,
*Invent. Math.* 173, 603–649).

## Main declarations

* `volume_ball_eq_ofReal_pi_mul_sq`, `volume_closedBall_eq_ofReal_pi_mul_sq`,
  `measureReal_ball_eq_pi_mul_sq`, `measureReal_closedBall_eq_pi_mul_sq`,
  `intervalIntegral_neg_pi_to_pi_circleMap`,
  `integral_ball_eq_two_pi_smul_setIntegral_circleAverage`,
  `integral_ball_eq_two_pi_smul_intervalIntegral_circleAverage`,
  `integral_ball_eq_two_pi_mul_intervalIntegral_circleAverage`,
  `continuousOn_circleAverage_Icc`: planar disc volume and polar circle-average decomposition.
* `pi_mul_sq_mul_le_integral_ball_of_le_circleAverage`,
  `le_inv_pi_mul_sq_mul_integral_ball_of_le_circleAverage`,
  `le_setAverage_ball_of_le_circleAverage`,
  `le_circleAverage_of_isPlurisubharmonicOn_closedBall`,
  `pi_mul_sq_mul_le_integral_ball_of_isPlurisubharmonicOn`,
  `le_inv_pi_mul_sq_mul_integral_ball_of_isPlurisubharmonicOn`,
  `le_inv_pi_mul_sq_mul_integral_ball_of_isPlurisubharmonicOn_subset`:
  solid-disc subharmonic mean-value inequality and bridge from `Complex.IsPlurisubharmonicOn`.
* `sq_circleAverage_le`, `sq_norm_circleAverage_le`,
  `norm_sq_le_circleAverage_of_diffContOnCl`,
  `isPlurisubharmonicOn_norm_sq_of_differentiableOn`,
  `pi_mul_sq_mul_norm_sq_le_integral_ball`,
  `norm_sq_le_inv_pi_mul_sq_mul_integral_ball`,
  `norm_le_inv_sqrt_pi_mul_mul_sqrt_integral_ball`,
  `norm_sq_le_inv_pi_mul_sq_mul_integral_ball_of_differentiableOn`,
  `norm_sq_le_inv_pi_mul_sub_dist_sq_mul_integral_ball`,
  `norm_le_inv_sqrt_pi_mul_sub_dist_mul_sqrt_integral_ball`,
  `norm_sq_le_inv_pi_mul_sq_on_closedBall_sub`,
  `sSup_norm_sq_closedBall_sub_le`, `sSup_norm_closedBall_sub_le`:
  circle Cauchy–Schwarz inequality and Cauchy–Bergman center, interior, and shrunk-disc sup bounds.
* `hermitianPointwiseNormSq`, `hermitianPointwiseNormSq_def`, `hermitianPointwiseNormSq_apply`,
  `hermitianPointwiseNormSq_nonneg`, `hermitianPointwiseNormSq_zero_pow`,
  `hermitianPointwiseNormSq_zero_pot`, `hermitianDiscEnergy`, `hermitianDiscEnergy_def`,
  `hermitianDiscEnergy_nonneg`, `hermitianDiscEnergy_zero_pow`, `hermitianDiscEnergy_zero_pot`,
  `integrableOn_norm_sq_mul_exp_of_oscillation`, `norm_sq_mul_exp_le_of_oscillation`,
  `norm_sq_mul_exp_le_of_continuousOn`, `hermitianPointwiseNormSq_center_le`,
  `norm_sq_mul_exp_le_on_closedBall_sub_of_oscillation`:
  twisted tensor-power Hermitian density, disc $L^2$-energy, and metric oscillation bounds.
* `integral_ball_norm_const_sq`, `norm_sq_eq_inv_pi_mul_sq_mul_integral_const`,
  `inv_pi_mul_sq_le_of_forall_diffContOnCl_bound`, `sharp_bergman_center_constant`,
  `diffContOnCl_monomial_unitDisc`, `integral_unitDisc_norm_pow_sq`,
  `monomialWitnessPoint_mem_unitDisc`, `exp_neg_two_le_monomial_witness_norm_sq`,
  `monomial_witness_ratio_ge`, `tendsto_monomial_witness_ratio_atTop`,
  `unbounded_interior_evaluation_unitDisc`:
  constant holomorphic equality witness and monomial boundary-concentration sharpness witnesses.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace AlgebraicGeometry.Arakelov.DiscMeanValue

/-! ### Planar disc Lebesgue volume and radial circle-average decomposition -/

section PolarCircleAverage

/-- Planar Lebesgue measure of an open Euclidean disc `Metric.ball z₀ r` in `ℂ` equals
`ENNReal.ofReal (Real.pi * r ^ 2)` for `0 ≤ r`. -/
theorem volume_ball_eq_ofReal_pi_mul_sq (z₀ : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball z₀ r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [Complex.volume_ball, ENNReal.ofReal_mul Real.pi_nonneg, ENNReal.ofReal_pow hr]
  rw [mul_comm, ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]

/-- Planar Lebesgue measure of a closed Euclidean disc `Metric.closedBall z₀ r` in `ℂ` equals
`ENNReal.ofReal (Real.pi * r ^ 2)` for `0 ≤ r`. -/
theorem volume_closedBall_eq_ofReal_pi_mul_sq (z₀ : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall z₀ r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [Complex.volume_closedBall, ENNReal.ofReal_mul Real.pi_nonneg, ENNReal.ofReal_pow hr]
  rw [mul_comm, ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]

/-- Real-valued planar Lebesgue volume of `Metric.ball z₀ r` in `ℂ` equals `Real.pi * r ^ 2`
for `0 ≤ r`. -/
theorem measureReal_ball_eq_pi_mul_sq (z₀ : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball z₀ r) = Real.pi * r ^ 2 := by
  have hnn : 0 ≤ Real.pi * r ^ 2 := by positivity
  rw [Measure.real, volume_ball_eq_ofReal_pi_mul_sq z₀ hr, ENNReal.toReal_ofReal hnn]

/-- Real-valued planar Lebesgue volume of `Metric.closedBall z₀ r` in `ℂ` equals `Real.pi * r ^ 2`
for `0 ≤ r`. -/
theorem measureReal_closedBall_eq_pi_mul_sq (z₀ : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall z₀ r) = Real.pi * r ^ 2 := by
  have hnn : 0 ≤ Real.pi * r ^ 2 := by positivity
  rw [Measure.real, volume_closedBall_eq_ofReal_pi_mul_sq z₀ hr, ENNReal.toReal_ofReal hnn]

/-- Periodicity bridge relating the symmetric angular integral over `[-π, π]` to `(2 * π)` times
`Real.circleAverage`. -/
theorem intervalIntegral_neg_pi_to_pi_circleMap {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℂ → E) (z₀ : ℂ) (ρ : ℝ) :
    (∫ θ in (-Real.pi)..Real.pi, f (circleMap z₀ ρ θ)) =
      (2 * Real.pi) • Real.circleAverage f z₀ ρ := by
  have hper : Function.Periodic (fun θ : ℝ ↦ f (circleMap z₀ ρ θ)) (2 * Real.pi) :=
    fun θ ↦ congrArg f (periodic_circleMap z₀ ρ θ)
  have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hshift
  rw [hshift, Real.circleAverage_def, smul_smul, mul_inv_cancel₀ Real.two_pi_pos.ne', one_smul]

/-- **Polar circle-average decomposition (open radial interval).** For any Bochner integrable
function `f : ℂ → E` on `Metric.ball z₀ r`, the 2D solid-disc integral equals `2 * π` times the
radial integral of `ρ • Real.circleAverage f z₀ ρ` over `Set.Ioo 0 r`. -/
theorem integral_ball_eq_two_pi_smul_setIntegral_circleAverage {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℂ → E} {z₀ : ℂ} {r : ℝ}
    (hf : IntegrableOn f (Metric.ball z₀ r) volume) :
    (∫ w in Metric.ball z₀ r, f w) =
      (2 * Real.pi) • ∫ ρ in Set.Ioo 0 r, ρ • Real.circleAverage f z₀ ρ := by
  let F : ℂ → E := (Metric.ball z₀ r).indicator f
  have hpolar :=
    ((integrable_indicator_iff measurableSet_ball).2 hf).integral_eq_integral_circleMap z₀
  rw [integral_indicator measurableSet_ball] at hpolar
  rw [hpolar]
  let G : ℝ → E := fun ρ ↦ (2 * Real.pi) • (ρ • Real.circleAverage f z₀ ρ)
  have hae : (fun ρ : ℝ ↦ ρ • ∫ θ in (-Real.pi)..Real.pi, F (circleMap z₀ ρ θ)) =ᵐ[
      volume.restrict (Set.Ioi (0 : ℝ))] (Set.Ioo 0 r).indicator G := by
    have hnot_r : ∀ᵐ ρ ∂volume.restrict (Set.Ioi (0 : ℝ)), ρ ≠ r :=
      ae_restrict_of_ae (ae_iff.2 (by simp))
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hnot_r] with ρ hρ_pos hρ_ne
    have hρ0 : 0 < ρ := mem_Ioi.1 hρ_pos
    rcases lt_or_gt_of_ne hρ_ne with hρ_lt | hρ_gt
    · have hmem : ρ ∈ Set.Ioo 0 r := ⟨hρ0, hρ_lt⟩
      have hF_eq : ∀ θ : ℝ, F (circleMap z₀ ρ θ) = f (circleMap z₀ ρ θ) := fun θ ↦
        indicator_of_mem (by
          rw [mem_ball, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hρ0]
          exact hρ_lt) f
      rw [indicator_of_mem hmem, intervalIntegral.integral_congr fun θ _ ↦ hF_eq θ]
      rw [intervalIntegral_neg_pi_to_pi_circleMap]
      exact smul_comm ρ (2 * Real.pi) _
    · have hnot_mem : ρ ∉ Set.Ioo 0 r := fun h ↦ hρ_gt.not_gt h.2
      have hF_zero : ∀ θ : ℝ, F (circleMap z₀ ρ θ) = 0 := fun θ ↦
        indicator_of_notMem (by
          rw [mem_ball, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hρ0]
          exact hρ_gt.le.not_gt) f
      rw [indicator_of_notMem hnot_mem]
      simp_rw [hF_zero]
      rw [intervalIntegral.integral_zero, smul_zero]
  rw [integral_congr_ae hae, setIntegral_indicator measurableSet_Ioo]
  rw [inter_eq_self_of_subset_right Ioo_subset_Ioi_self, integral_smul]

/-- **Polar circle-average decomposition (interval integral).** For any Bochner integrable function
`f : ℂ → E` on `Metric.ball z₀ r` (`0 ≤ r`), `∫ w in Metric.ball z₀ r, f w` equals `2 * π` times
`∫ ρ in (0 : ℝ)..r, ρ • Real.circleAverage f z₀ ρ`. -/
theorem integral_ball_eq_two_pi_smul_intervalIntegral_circleAverage {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E} {z₀ : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hf : IntegrableOn f (Metric.ball z₀ r) volume) :
    (∫ w in Metric.ball z₀ r, f w) =
      (2 * Real.pi) • ∫ ρ in (0 : ℝ)..r, ρ • Real.circleAverage f z₀ ρ := by
  rw [integral_ball_eq_two_pi_smul_setIntegral_circleAverage hf]
  rw [intervalIntegral.integral_of_le hr, integral_Ioc_eq_integral_Ioo]

/-- Scalar `ℝ`-valued polar circle-average formula on `Metric.ball z₀ r`. -/
theorem integral_ball_eq_two_pi_mul_intervalIntegral_circleAverage {u : ℂ → ℝ} {z₀ : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hu : IntegrableOn u (Metric.ball z₀ r) volume) :
    (∫ w in Metric.ball z₀ r, u w) =
      2 * Real.pi * ∫ ρ in (0 : ℝ)..r, ρ * Real.circleAverage u z₀ ρ := by
  simpa only [smul_eq_mul] using
    integral_ball_eq_two_pi_smul_intervalIntegral_circleAverage hr hu

/-- If `f : ℂ → E` is continuous on `Metric.closedBall z₀ r` (`0 ≤ r`), its circle average
`Real.circleAverage f z₀` is continuous on `Set.Icc 0 r`. -/
theorem continuousOn_circleAverage_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} {z₀ : ℂ} {r : ℝ} (hf : ContinuousOn f (Metric.closedBall z₀ r)) :
    ContinuousOn (Real.circleAverage f z₀) (Set.Icc 0 r) := by
  refine Real.ContinuousOn.circleAverage ?_ fun ρ hρ ↦ hρ.1
  have hset : {z : ℂ | ‖z - z₀‖ ∈ Set.Icc 0 r} = Metric.closedBall z₀ r := by
    ext z
    simp [mem_closedBall, dist_eq_norm]
  rwa [hset]

end PolarCircleAverage

/-! ### Solid-disc subharmonic mean-value inequality and plurisubharmonic bridge -/

section SubharmonicMeanValue

/-- **Solid-disc subharmonic mean-value inequality (multiplied form).** If `u : ℂ → ℝ` is
continuous on `Metric.closedBall z₀ r` (`0 < r`) and satisfies the radial circle-average submean
inequality `u z₀ ≤ Real.circleAverage u z₀ ρ` for all `ρ ∈ Set.Ioo 0 r`, then
`Real.pi * r ^ 2 * u z₀ ≤ ∫ w in Metric.ball z₀ r, u w`. -/
theorem pi_mul_sq_mul_le_integral_ball_of_le_circleAverage {u : ℂ → ℝ} {z₀ : ℂ} {r : ℝ}
    (hr : 0 < r) (hu : ContinuousOn u (Metric.closedBall z₀ r))
    (hsub : ∀ ρ ∈ Set.Ioo 0 r, u z₀ ≤ Real.circleAverage u z₀ ρ) :
    Real.pi * r ^ 2 * u z₀ ≤ ∫ w in Metric.ball z₀ r, u w := by
  have hu_int : IntegrableOn u (Metric.ball z₀ r) volume :=
    (hu.integrableOn_compact (isCompact_closedBall z₀ r)).mono_set ball_subset_closedBall
  have hca_cont : ContinuousOn (Real.circleAverage u z₀) (Set.Icc 0 r) :=
    continuousOn_circleAverage_Icc hu
  have hrad_cont : ContinuousOn (fun ρ : ℝ ↦ ρ * Real.circleAverage u z₀ ρ) (Set.Icc 0 r) :=
    continuousOn_id.mul hca_cont
  have hrad_iint : IntervalIntegrable (fun ρ : ℝ ↦ ρ * Real.circleAverage u z₀ ρ) volume 0 r := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [uIcc_of_le hr.le]
  have hconst_iint : IntervalIntegrable (fun ρ : ℝ ↦ ρ * u z₀) volume 0 r :=
    (continuous_id.mul continuous_const).intervalIntegrable 0 r
  have hmono : (∫ ρ in (0 : ℝ)..r, ρ * u z₀) ≤
      ∫ ρ in (0 : ℝ)..r, ρ * Real.circleAverage u z₀ ρ :=
    intervalIntegral.integral_mono_on_of_le_Ioo hr.le hconst_iint hrad_iint
      fun ρ hρ ↦ mul_le_mul_of_nonneg_left (hsub ρ hρ) hρ.1.le
  have hlhs : (∫ ρ in (0 : ℝ)..r, ρ * u z₀) = r ^ 2 / 2 * u z₀ := by
    have hid := integral_pow (a := (0 : ℝ)) (b := r) 1
    simp only [pow_one, Nat.cast_one] at hid
    rw [intervalIntegral.integral_mul_const, hid]
    ring
  rw [integral_ball_eq_two_pi_mul_intervalIntegral_circleAverage hr.le hu_int]
  calc
    Real.pi * r ^ 2 * u z₀ = 2 * Real.pi * (r ^ 2 / 2 * u z₀) := by ring
    _ = 2 * Real.pi * ∫ ρ in (0 : ℝ)..r, ρ * u z₀ := by rw [hlhs]
    _ ≤ 2 * Real.pi * ∫ ρ in (0 : ℝ)..r, ρ * Real.circleAverage u z₀ ρ :=
      mul_le_mul_of_nonneg_left hmono Real.two_pi_pos.le

/-- **Solid-disc subharmonic mean-value inequality.** If `u : ℂ → ℝ` is continuous on
`Metric.closedBall z₀ r` (`0 < r`) and satisfies `u z₀ ≤ Real.circleAverage u z₀ ρ` for all
`ρ ∈ Set.Ioo 0 r`, then `u z₀ ≤ (Real.pi * r ^ 2)⁻¹ * ∫ w in Metric.ball z₀ r, u w`. -/
theorem le_inv_pi_mul_sq_mul_integral_ball_of_le_circleAverage {u : ℂ → ℝ} {z₀ : ℂ} {r : ℝ}
    (hr : 0 < r) (hu : ContinuousOn u (Metric.closedBall z₀ r))
    (hsub : ∀ ρ ∈ Set.Ioo 0 r, u z₀ ≤ Real.circleAverage u z₀ ρ) :
    u z₀ ≤ (Real.pi * r ^ 2)⁻¹ * ∫ w in Metric.ball z₀ r, u w := by
  have harea : 0 < Real.pi * r ^ 2 := by positivity
  have hmul := pi_mul_sq_mul_le_integral_ball_of_le_circleAverage hr hu hsub
  calc
    u z₀ = (Real.pi * r ^ 2)⁻¹ * (Real.pi * r ^ 2 * u z₀) := by
      rw [← mul_assoc, inv_mul_cancel₀ harea.ne', one_mul]
    _ ≤ (Real.pi * r ^ 2)⁻¹ * ∫ w in Metric.ball z₀ r, u w :=
      mul_le_mul_of_nonneg_left hmul (inv_nonneg.2 harea.le)

/-- Measure-average form `u z₀ ≤ ⨍ w in Metric.ball z₀ r, u w` of the solid-disc subharmonic
mean-value inequality. -/
theorem le_setAverage_ball_of_le_circleAverage {u : ℂ → ℝ} {z₀ : ℂ} {r : ℝ}
    (hr : 0 < r) (hu : ContinuousOn u (Metric.closedBall z₀ r))
    (hsub : ∀ ρ ∈ Set.Ioo 0 r, u z₀ ≤ Real.circleAverage u z₀ ρ) :
    u z₀ ≤ ⨍ w in Metric.ball z₀ r, u w := by
  rw [setAverage_eq, measureReal_ball_eq_pi_mul_sq z₀ hr.le, smul_eq_mul]
  exact le_inv_pi_mul_sq_mul_integral_ball_of_le_circleAverage hr hu hsub

/-- **Plurisubharmonic circle-average bridge on `ℂ`.** If `u : ℂ → ℝ` is continuous on
`Metric.closedBall z₀ r` and `z ↦ (u z : EReal)` is plurisubharmonic on `Metric.closedBall z₀ r`,
then `u z₀ ≤ Real.circleAverage u z₀ ρ` for every `0 < ρ` with `ρ ≤ r`. -/
theorem le_circleAverage_of_isPlurisubharmonicOn_closedBall {u : ℂ → ℝ} {z₀ : ℂ} {r ρ : ℝ}
    (hρ : 0 < ρ) (hρr : ρ ≤ r) (hu : ContinuousOn u (Metric.closedBall z₀ r))
    (hpsh : Complex.IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) (Metric.closedBall z₀ r)) :
    u z₀ ≤ Real.circleAverage u z₀ ρ := by
  have hr : 0 ≤ r := hρ.le.trans hρr
  have hz₀ : z₀ ∈ Metric.closedBall z₀ r := mem_closedBall_self hr
  have hD : (fun ζ : ℂ ↦ z₀ + ζ • (1 : ℂ)) '' Metric.closedBall (0 : ℂ) ρ ⊆
      Metric.closedBall z₀ r := by
    rintro _ ⟨ζ, hζ, rfl⟩
    dsimp only
    rw [smul_eq_mul, mul_one, mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact (mem_closedBall_zero_iff.1 hζ).trans hρr
  have hle := hpsh.le_circleAverage_of_pos hu hz₀ hρ hD
  have hfn : (fun ζ : ℂ ↦ u (z₀ + ζ • (1 : ℂ))) = fun ζ : ℂ ↦ u (ζ + z₀) := by
    funext ζ
    rw [smul_eq_mul, mul_one, add_comm]
  rw [hfn, Real.circleAverage_map_add_const] at hle
  exact hle

/-- **Solid-disc mean-value inequality for `Complex.IsPlurisubharmonicOn` (multiplied form).** -/
theorem pi_mul_sq_mul_le_integral_ball_of_isPlurisubharmonicOn {u : ℂ → ℝ} {z₀ : ℂ} {r : ℝ}
    (hr : 0 < r) (hu : ContinuousOn u (Metric.closedBall z₀ r))
    (hpsh : Complex.IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) (Metric.closedBall z₀ r)) :
    Real.pi * r ^ 2 * u z₀ ≤ ∫ w in Metric.ball z₀ r, u w :=
  pi_mul_sq_mul_le_integral_ball_of_le_circleAverage hr hu fun _ hρ ↦
    le_circleAverage_of_isPlurisubharmonicOn_closedBall hρ.1 hρ.2.le hu hpsh

/-- **Solid-disc mean-value inequality for `Complex.IsPlurisubharmonicOn`.** -/
theorem le_inv_pi_mul_sq_mul_integral_ball_of_isPlurisubharmonicOn {u : ℂ → ℝ} {z₀ : ℂ} {r : ℝ}
    (hr : 0 < r) (hu : ContinuousOn u (Metric.closedBall z₀ r))
    (hpsh : Complex.IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) (Metric.closedBall z₀ r)) :
    u z₀ ≤ (Real.pi * r ^ 2)⁻¹ * ∫ w in Metric.ball z₀ r, u w :=
  le_inv_pi_mul_sq_mul_integral_ball_of_le_circleAverage hr hu fun _ hρ ↦
    le_circleAverage_of_isPlurisubharmonicOn_closedBall hρ.1 hρ.2.le hu hpsh

/-- Solid-disc mean-value inequality for a continuous plurisubharmonic function on an ambient set
`U ⊆ ℂ` containing `Metric.closedBall z₀ r`. -/
theorem le_inv_pi_mul_sq_mul_integral_ball_of_isPlurisubharmonicOn_subset {u : ℂ → ℝ} {U : Set ℂ}
    {z₀ : ℂ} {r : ℝ} (hr : 0 < r) (hU : Metric.closedBall z₀ r ⊆ U) (hu : ContinuousOn u U)
    (hpsh : Complex.IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) U) :
    u z₀ ≤ (Real.pi * r ^ 2)⁻¹ * ∫ w in Metric.ball z₀ r, u w :=
  le_inv_pi_mul_sq_mul_integral_ball_of_isPlurisubharmonicOn hr (hu.mono hU) (hpsh.mono hU)

end SubharmonicMeanValue

/-! ### Circle Cauchy–Schwarz inequality and Cauchy–Bergman holomorphic bounds -/

section CauchyBergman

/-- **Scalar circle-average Cauchy–Schwarz inequality.** If `h : ℂ → ℝ` and `w ↦ h w ^ 2` are
circle-integrable on `Metric.sphere z₀ |ρ|`, then
`(Real.circleAverage h z₀ ρ) ^ 2 ≤ Real.circleAverage (fun w ↦ h w ^ 2) z₀ ρ`. -/
theorem sq_circleAverage_le {h : ℂ → ℝ} {z₀ : ℂ} {ρ : ℝ} (hh : CircleIntegrable h z₀ ρ)
    (hh2 : CircleIntegrable (fun w ↦ h w ^ 2) z₀ ρ) :
    (Real.circleAverage h z₀ ρ) ^ 2 ≤ Real.circleAverage (fun w ↦ h w ^ 2) z₀ ρ := by
  let m : ℝ := Real.circleAverage h z₀ ρ
  have hm_int : IntervalIntegrable (fun θ : ℝ ↦ 2 * m * h (circleMap z₀ ρ θ))
      volume 0 (2 * Real.pi) :=
    hh.const_mul (2 * m)
  have hsub_int : IntervalIntegrable
      (fun θ : ℝ ↦ h (circleMap z₀ ρ θ) ^ 2 - 2 * m * h (circleMap z₀ ρ θ))
      volume 0 (2 * Real.pi) :=
    IntervalIntegrable.sub hh2 hm_int
  have hsq_eq : (fun θ : ℝ ↦ (h (circleMap z₀ ρ θ) - m) ^ 2) =
      fun θ : ℝ ↦ (h (circleMap z₀ ρ θ) ^ 2 - 2 * m * h (circleMap z₀ ρ θ)) + m ^ 2 := by
    funext θ
    ring
  have hnonneg : 0 ≤ ∫ θ in (0 : ℝ)..2 * Real.pi, (h (circleMap z₀ ρ θ) - m) ^ 2 :=
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ ↦ sq_nonneg _
  rw [hsq_eq, intervalIntegral.integral_add hsub_int intervalIntegrable_const] at hnonneg
  rw [intervalIntegral.integral_sub hh2 hm_int, intervalIntegral.integral_const_mul] at hnonneg
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hnonneg
  have hm_eq : (∫ θ in (0 : ℝ)..2 * Real.pi, h (circleMap z₀ ρ θ)) = 2 * Real.pi * m := by
    dsimp only [m]
    rw [Real.circleAverage_def, smul_eq_mul, ← mul_assoc]
    rw [mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
  have h2_eq : (∫ θ in (0 : ℝ)..2 * Real.pi, h (circleMap z₀ ρ θ) ^ 2) =
      2 * Real.pi * Real.circleAverage (fun w ↦ h w ^ 2) z₀ ρ := by
    rw [Real.circleAverage_def, smul_eq_mul, ← mul_assoc]
    rw [mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
  rw [hm_eq, h2_eq] at hnonneg
  have hdiff : 0 ≤ 2 * Real.pi * (Real.circleAverage (fun w ↦ h w ^ 2) z₀ ρ - m ^ 2) := by
    nlinarith
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_right hdiff Real.two_pi_pos)

/-- **Banach-space circle-average Cauchy–Schwarz inequality.** For any real normed space `E` and
`f : ℂ → E` such that `w ↦ ‖f w‖ ^ 2` is circle-integrable on `Metric.sphere z₀ |ρ|`,
`‖Real.circleAverage f z₀ ρ‖ ^ 2 ≤ Real.circleAverage (fun w ↦ ‖f w‖ ^ 2) z₀ ρ`. -/
theorem sq_norm_circleAverage_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} {z₀ : ℂ} {ρ : ℝ} (hf2 : CircleIntegrable (fun w ↦ ‖f w‖ ^ 2) z₀ ρ) :
    ‖Real.circleAverage f z₀ ρ‖ ^ 2 ≤ Real.circleAverage (fun w ↦ ‖f w‖ ^ 2) z₀ ρ := by
  have htri : ‖Real.circleAverage f z₀ ρ‖ ≤ Real.circleAverage (fun w ↦ ‖f w‖) z₀ ρ :=
    Real.norm_circleAverage_le_circleAverage_norm
  by_cases hf1 : CircleIntegrable (fun w ↦ ‖f w‖) z₀ ρ
  · have hsq : ‖Real.circleAverage f z₀ ρ‖ ^ 2 ≤
        (Real.circleAverage (fun w ↦ ‖f w‖) z₀ ρ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    exact hsq.trans (sq_circleAverage_le hf1 hf2)
  · have hzero : Real.circleAverage (fun w ↦ ‖f w‖) z₀ ρ = 0 :=
      Real.circleAverage.integral_undef hf1
    have hnorm_zero : ‖Real.circleAverage f z₀ ρ‖ = 0 :=
      le_antisymm (htri.trans_eq hzero) (norm_nonneg _)
    rw [hnorm_zero, zero_pow two_ne_zero]
    exact Real.circleAverage_nonneg_of_nonneg fun w _ ↦ sq_nonneg ‖f w‖

private lemma norm_sq_le_circleAverage_of_diffContOnCl_abs {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hf : DiffContOnCl ℂ f (Metric.ball c |R|)) :
    ‖f c‖ ^ 2 ≤ Real.circleAverage (fun w ↦ ‖f w‖ ^ 2) c R := by
  have hmem : ∀ θ : ℝ, circleMap c R θ ∈ closure (Metric.ball c |R|) := fun θ ↦ by
    rw [abs_of_pos hR, closure_ball c hR.ne']
    exact sphere_subset_closedBall (circleMap_mem_sphere c hR.le θ)
  have hcont_θ : Continuous fun θ : ℝ ↦ ‖f (circleMap c R θ)‖ ^ 2 :=
    (hf.continuousOn.comp_continuous (continuous_circleMap c R) hmem).norm.pow 2
  rw [← hf.circleAverage]
  exact sq_norm_circleAverage_le (hcont_θ.intervalIntegrable 0 (2 * Real.pi))

/-- For `g : ℂ → ℂ` satisfying `DiffContOnCl ℂ g (Metric.ball z₀ r)` (`0 < r`) and any radius
`ρ ∈ Set.Ioo 0 r`, `‖g z₀‖ ^ 2 ≤ Real.circleAverage (fun w ↦ ‖g w‖ ^ 2) z₀ ρ`. -/
theorem norm_sq_le_circleAverage_of_diffContOnCl {g : ℂ → ℂ} {z₀ : ℂ} {r ρ : ℝ}
    (hg : DiffContOnCl ℂ g (Metric.ball z₀ r)) (hρ : ρ ∈ Set.Ioo 0 r) :
    ‖g z₀‖ ^ 2 ≤ Real.circleAverage (fun w ↦ ‖g w‖ ^ 2) z₀ ρ := by
  refine norm_sq_le_circleAverage_of_diffContOnCl_abs hρ.1 ⟨hg.differentiableOn.mono ?_, ?_⟩
  · rw [abs_of_pos hρ.1]
    exact ball_subset_ball hρ.2.le
  · refine hg.continuousOn.mono ?_
    rw [abs_of_pos hρ.1]
    exact closure_mono (ball_subset_ball hρ.2.le)

/-- Every holomorphic function `g : ℂ → ℂ` on an open set `U ⊆ ℂ` has plurisubharmonic squared
norm `z ↦ ((‖g z‖ ^ 2 : ℝ) : EReal)` on `U`. -/
theorem isPlurisubharmonicOn_norm_sq_of_differentiableOn {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) :
    Complex.IsPlurisubharmonicOn (fun z ↦ ((‖g z‖ ^ 2 : ℝ) : EReal)) U := by
  have hcont : ContinuousOn (fun z : ℂ ↦ ‖g z‖ ^ 2) U := (hg.continuousOn.norm).pow 2
  refine (Complex.isPlurisubharmonicOn_coe_iff hcont).2 fun z _ v hD ↦ ?_
  have haff : Differentiable ℂ (fun ζ : ℂ ↦ z + ζ • v) := by fun_prop
  have hdiff_cl : DifferentiableOn ℂ (fun ζ ↦ g (z + ζ • v))
      (closure (Metric.ball (0 : ℂ) |(1 : ℝ)|)) := fun ζ hζ ↦ by
    rw [abs_one, closure_ball (0 : ℂ) one_ne_zero] at hζ
    exact ((hg.differentiableAt (hU.mem_nhds (hD (mem_image_of_mem _ hζ)))).comp ζ
      (haff ζ)).differentiableWithinAt
  have hle := norm_sq_le_circleAverage_of_diffContOnCl_abs zero_lt_one
    ⟨hdiff_cl.mono subset_closure, hdiff_cl.continuousOn⟩
  simpa using hle

private lemma integrableOn_norm_sq_of_diffContOnCl {g : ℂ → ℂ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hg : DiffContOnCl ℂ g (Metric.ball z₀ r)) :
    IntegrableOn (fun w ↦ ‖g w‖ ^ 2) (Metric.ball z₀ r) volume := by
  have hcl : closure (Metric.ball z₀ r) = Metric.closedBall z₀ r := closure_ball z₀ hr.ne'
  have hcont : ContinuousOn (fun w ↦ ‖g w‖ ^ 2) (Metric.closedBall z₀ r) := by
    rw [← hcl]
    exact (hg.continuousOn.norm).pow 2
  exact (hcont.integrableOn_compact (isCompact_closedBall z₀ r)).mono_set ball_subset_closedBall

/-- **Cauchy–Bergman center $L^2$ inequality (multiplied form).** For any holomorphic function
`g : ℂ → ℂ` with `DiffContOnCl ℂ g (Metric.ball z₀ r)` (`0 < r`),
`Real.pi * r ^ 2 * ‖g z₀‖ ^ 2 ≤ ∫ w in Metric.ball z₀ r, ‖g w‖ ^ 2`. -/
theorem pi_mul_sq_mul_norm_sq_le_integral_ball {g : ℂ → ℂ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hg : DiffContOnCl ℂ g (Metric.ball z₀ r)) :
    Real.pi * r ^ 2 * ‖g z₀‖ ^ 2 ≤ ∫ w in Metric.ball z₀ r, ‖g w‖ ^ 2 := by
  have hcl : closure (Metric.ball z₀ r) = Metric.closedBall z₀ r := closure_ball z₀ hr.ne'
  have hcont : ContinuousOn (fun w : ℂ ↦ ‖g w‖ ^ 2) (Metric.closedBall z₀ r) := by
    rw [← hcl]
    exact (hg.continuousOn.norm).pow 2
  exact pi_mul_sq_mul_le_integral_ball_of_le_circleAverage hr hcont fun _ hρ ↦
    norm_sq_le_circleAverage_of_diffContOnCl hg hρ

/-- **Cauchy–Bergman center $L^2$-to-pointwise bound.** For `g : ℂ → ℂ` with
`DiffContOnCl ℂ g (Metric.ball z₀ r)` (`0 < r`),
`‖g z₀‖ ^ 2 ≤ (Real.pi * r ^ 2)⁻¹ * ∫ w in Metric.ball z₀ r, ‖g w‖ ^ 2`. -/
theorem norm_sq_le_inv_pi_mul_sq_mul_integral_ball {g : ℂ → ℂ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hg : DiffContOnCl ℂ g (Metric.ball z₀ r)) :
    ‖g z₀‖ ^ 2 ≤ (Real.pi * r ^ 2)⁻¹ * ∫ w in Metric.ball z₀ r, ‖g w‖ ^ 2 := by
  have harea : 0 < Real.pi * r ^ 2 := by positivity
  calc
    ‖g z₀‖ ^ 2 = (Real.pi * r ^ 2)⁻¹ * (Real.pi * r ^ 2 * ‖g z₀‖ ^ 2) := by
      rw [← mul_assoc, inv_mul_cancel₀ harea.ne', one_mul]
    _ ≤ (Real.pi * r ^ 2)⁻¹ * ∫ w in Metric.ball z₀ r, ‖g w‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (pi_mul_sq_mul_norm_sq_le_integral_ball hr hg)
        (inv_nonneg.2 harea.le)

private lemma le_inv_sqrt_pi_mul_of_sq_le {a t I : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hsq : a ^ 2 ≤ (Real.pi * t ^ 2)⁻¹ * I) :
    a ≤ (Real.sqrt Real.pi * t)⁻¹ * Real.sqrt I := by
  have hsqrt := Real.sqrt_le_sqrt hsq
  have hfac_nn : 0 ≤ (Real.pi * t ^ 2)⁻¹ := by positivity
  rw [Real.sqrt_sq ha, Real.sqrt_mul hfac_nn, Real.sqrt_inv] at hsqrt
  rw [Real.sqrt_mul Real.pi_nonneg, Real.sqrt_sq ht] at hsqrt
  exact hsqrt

/-- Square-root Cauchy–Bergman center bound:
`‖g z₀‖ ≤ (Real.sqrt Real.pi * r)⁻¹ * Real.sqrt (∫ w in Metric.ball z₀ r, ‖g w‖ ^ 2)`. -/
theorem norm_le_inv_sqrt_pi_mul_mul_sqrt_integral_ball {g : ℂ → ℂ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hg : DiffContOnCl ℂ g (Metric.ball z₀ r)) :
    ‖g z₀‖ ≤ (Real.sqrt Real.pi * r)⁻¹ * Real.sqrt (∫ w in Metric.ball z₀ r, ‖g w‖ ^ 2) :=
  le_inv_sqrt_pi_mul_of_sq_le (norm_nonneg _) hr.le
    (norm_sq_le_inv_pi_mul_sq_mul_integral_ball hr hg)

/-- Open-disc Bergman center bound requiring only `DifferentiableOn ℂ g (Metric.ball z₀ r)` and
Bochner integrability of `w ↦ ‖g w‖ ^ 2` on `Metric.ball z₀ r`. -/
theorem norm_sq_le_inv_pi_mul_sq_mul_integral_ball_of_differentiableOn {g : ℂ → ℂ} {z₀ : ℂ}
    {r : ℝ} (hr : 0 < r) (hg : DifferentiableOn ℂ g (Metric.ball z₀ r))
    (hint : IntegrableOn (fun w ↦ ‖g w‖ ^ 2) (Metric.ball z₀ r) volume) :
    ‖g z₀‖ ^ 2 ≤ (Real.pi * r ^ 2)⁻¹ * ∫ w in Metric.ball z₀ r, ‖g w‖ ^ 2 := by
  have harea : 0 < Real.pi * r ^ 2 := by positivity
  have hmul : Real.pi * r ^ 2 * ‖g z₀‖ ^ 2 ≤ ∫ w in Metric.ball z₀ r, ‖g w‖ ^ 2 := by
    have htend : Tendsto (fun ρ : ℝ ↦ Real.pi * ρ ^ 2 * ‖g z₀‖ ^ 2) (𝓝[<] r)
        (𝓝 (Real.pi * r ^ 2 * ‖g z₀‖ ^ 2)) :=
      ((continuous_const.mul (continuous_id.pow 2)).mul
        continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT hr] with ρ hρ
    have hg_cl : DiffContOnCl ℂ g (Metric.ball z₀ ρ) := by
      have hsub_cl : closure (Metric.ball z₀ ρ) ⊆ Metric.ball z₀ r := by
        rw [closure_ball z₀ hρ.1.ne']
        exact closedBall_subset_ball hρ.2
      have hdiff_cl : DifferentiableOn ℂ g (closure (Metric.ball z₀ ρ)) :=
        hg.mono hsub_cl
      exact ⟨hdiff_cl.mono subset_closure, hdiff_cl.continuousOn⟩
    have hρ_le := pi_mul_sq_mul_norm_sq_le_integral_ball hρ.1 hg_cl
    have hmono : (∫ w in Metric.ball z₀ ρ, ‖g w‖ ^ 2) ≤
        ∫ w in Metric.ball z₀ r, ‖g w‖ ^ 2 :=
      setIntegral_mono_set hint (ae_of_all _ fun w ↦ sq_nonneg ‖g w‖)
        (Eventually.of_forall (ball_subset_ball hρ.2.le))
    exact hρ_le.trans hmono
  calc
    ‖g z₀‖ ^ 2 = (Real.pi * r ^ 2)⁻¹ * (Real.pi * r ^ 2 * ‖g z₀‖ ^ 2) := by
      rw [← mul_assoc, inv_mul_cancel₀ harea.ne', one_mul]
    _ ≤ (Real.pi * r ^ 2)⁻¹ * ∫ w in Metric.ball z₀ r, ‖g w‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hmul (inv_nonneg.2 harea.le)

/-- **Off-center interior Cauchy–Bergman bound.** For `g : ℂ → ℂ` with
`DiffContOnCl ℂ g (Metric.ball z₀ r)` and any interior point `z ∈ Metric.ball z₀ r`,
`‖g z‖ ^ 2 ≤ (Real.pi * (r - dist z z₀) ^ 2)⁻¹ * ∫ w in Metric.ball z₀ r, ‖g w‖ ^ 2`. -/
theorem norm_sq_le_inv_pi_mul_sub_dist_sq_mul_integral_ball {g : ℂ → ℂ} {z₀ z : ℂ} {r : ℝ}
    (hg : DiffContOnCl ℂ g (Metric.ball z₀ r)) (hz : z ∈ Metric.ball z₀ r) :
    ‖g z‖ ^ 2 ≤ (Real.pi * (r - dist z z₀) ^ 2)⁻¹ * ∫ w in Metric.ball z₀ r, ‖g w‖ ^ 2 := by
  let ρ : ℝ := r - dist z z₀
  have hdist_lt : dist z z₀ < r := mem_ball.1 hz
  have hρ_pos : 0 < ρ := sub_pos.2 hdist_lt
  have hr_pos : 0 < r := dist_nonneg.trans_lt hdist_lt
  have hball_sub : Metric.ball z ρ ⊆ Metric.ball z₀ r := by
    intro w hw
    rw [mem_ball] at hw ⊢
    calc
      dist w z₀ ≤ dist w z + dist z z₀ := dist_triangle w z z₀
      _ < r := by linarith
  have hcl_sub : closure (Metric.ball z ρ) ⊆ closure (Metric.ball z₀ r) :=
    closure_mono hball_sub
  have hg_z : DiffContOnCl ℂ g (Metric.ball z ρ) :=
    ⟨hg.differentiableOn.mono hball_sub, hg.continuousOn.mono hcl_sub⟩
  have hcenter := norm_sq_le_inv_pi_mul_sq_mul_integral_ball hρ_pos hg_z
  have hmono : (∫ w in Metric.ball z ρ, ‖g w‖ ^ 2) ≤
      ∫ w in Metric.ball z₀ r, ‖g w‖ ^ 2 :=
    setIntegral_mono_set (integrableOn_norm_sq_of_diffContOnCl hr_pos hg)
      (ae_of_all _ fun w ↦ sq_nonneg ‖g w‖) (Eventually.of_forall hball_sub)
  have hfac_nn : 0 ≤ (Real.pi * ρ ^ 2)⁻¹ := by positivity
  exact hcenter.trans (mul_le_mul_of_nonneg_left hmono hfac_nn)

/-- Square-root off-center interior Cauchy–Bergman bound for `z ∈ Metric.ball z₀ r`. -/
theorem norm_le_inv_sqrt_pi_mul_sub_dist_mul_sqrt_integral_ball {g : ℂ → ℂ} {z₀ z : ℂ} {r : ℝ}
    (hg : DiffContOnCl ℂ g (Metric.ball z₀ r)) (hz : z ∈ Metric.ball z₀ r) :
    ‖g z‖ ≤ (Real.sqrt Real.pi * (r - dist z z₀))⁻¹ *
      Real.sqrt (∫ w in Metric.ball z₀ r, ‖g w‖ ^ 2) :=
  le_inv_sqrt_pi_mul_of_sq_le (norm_nonneg _) (sub_pos.2 (mem_ball.1 hz)).le
    (norm_sq_le_inv_pi_mul_sub_dist_sq_mul_integral_ball hg hz)

/-- **Uniform shrunk closed-disc pointwise bound.** If `0 < δ`, then for every
`z ∈ Metric.closedBall z₀ (r - δ)`,
`‖g z‖ ^ 2 ≤ (Real.pi * δ ^ 2)⁻¹ * ∫ w in Metric.ball z₀ r, ‖g w‖ ^ 2`. -/
theorem norm_sq_le_inv_pi_mul_sq_on_closedBall_sub {g : ℂ → ℂ} {z₀ z : ℂ} {r δ : ℝ}
    (hδ : 0 < δ) (hg : DiffContOnCl ℂ g (Metric.ball z₀ r))
    (hz : z ∈ Metric.closedBall z₀ (r - δ)) :
    ‖g z‖ ^ 2 ≤ (Real.pi * δ ^ 2)⁻¹ * ∫ w in Metric.ball z₀ r, ‖g w‖ ^ 2 := by
  have hdist_le : dist z z₀ ≤ r - δ := mem_closedBall.1 hz
  have hz_ball : z ∈ Metric.ball z₀ r := mem_ball.2 (by linarith)
  have hpi_δ_pos : 0 < Real.pi * δ ^ 2 := by positivity
  have hpi_le : Real.pi * δ ^ 2 ≤ Real.pi * (r - dist z z₀) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le (by linarith) 2) Real.pi_nonneg
  have hint_nn : 0 ≤ ∫ w in Metric.ball z₀ r, ‖g w‖ ^ 2 :=
    setIntegral_nonneg measurableSet_ball fun w _ ↦ sq_nonneg ‖g w‖
  exact (norm_sq_le_inv_pi_mul_sub_dist_sq_mul_integral_ball hg hz_ball).trans
    (mul_le_mul_of_nonneg_right (inv_anti₀ hpi_δ_pos hpi_le) hint_nn)

/-- **Uniform shrunk closed-disc supremum-squared bound** on `Metric.closedBall z₀ (r - δ)` for
`0 < δ` and `δ ≤ r`. -/
theorem sSup_norm_sq_closedBall_sub_le {g : ℂ → ℂ} {z₀ : ℂ} {r δ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r)
    (hg : DiffContOnCl ℂ g (Metric.ball z₀ r)) :
    sSup ((fun z ↦ ‖g z‖ ^ 2) '' Metric.closedBall z₀ (r - δ)) ≤
      (Real.pi * δ ^ 2)⁻¹ * ∫ w in Metric.ball z₀ r, ‖g w‖ ^ 2 := by
  refine csSup_le ⟨‖g z₀‖ ^ 2, mem_image_of_mem _ (mem_closedBall_self (sub_nonneg.2 hδr))⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  exact norm_sq_le_inv_pi_mul_sq_on_closedBall_sub hδ hg hz

/-- **Uniform shrunk closed-disc supremum norm bound** on `Metric.closedBall z₀ (r - δ)` for
`0 < δ` and `δ ≤ r`. -/
theorem sSup_norm_closedBall_sub_le {g : ℂ → ℂ} {z₀ : ℂ} {r δ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r)
    (hg : DiffContOnCl ℂ g (Metric.ball z₀ r)) :
    sSup ((fun z ↦ ‖g z‖) '' Metric.closedBall z₀ (r - δ)) ≤
      (Real.sqrt Real.pi * δ)⁻¹ * Real.sqrt (∫ w in Metric.ball z₀ r, ‖g w‖ ^ 2) := by
  refine csSup_le ⟨‖g z₀‖, mem_image_of_mem _ (mem_closedBall_self (sub_nonneg.2 hδr))⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  exact le_inv_sqrt_pi_mul_of_sq_le (norm_nonneg _) hδ.le
    (norm_sq_le_inv_pi_mul_sq_on_closedBall_sub hδ hg hz)

end CauchyBergman

/-! ### Twisted tensor-power Hermitian density and metric-oscillation distortion -/

section MetricPotentialTwist

/-- Twisted tensor-power Hermitian pointwise squared norm `‖g z‖ ^ 2 * exp (-2 m ψ(z))` of a local
section `g` of `L^⊗m` under local metric weight `ψ`. -/
noncomputable def hermitianPointwiseNormSq (g : ℂ → ℂ) (ψ : ℂ → ℝ) (m : ℕ) (z : ℂ) : ℝ :=
  ‖g z‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ z)

/-- Function-level unfolding of `hermitianPointwiseNormSq`. -/
theorem hermitianPointwiseNormSq_def (g : ℂ → ℂ) (ψ : ℂ → ℝ) (m : ℕ) :
    hermitianPointwiseNormSq g ψ m = fun z ↦ ‖g z‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ z) :=
  rfl

/-- Pointwise `@[simp]` evaluation of `hermitianPointwiseNormSq`. -/
@[simp, grind =]
theorem hermitianPointwiseNormSq_apply (g : ℂ → ℂ) (ψ : ℂ → ℝ) (m : ℕ) (z : ℂ) :
    hermitianPointwiseNormSq g ψ m z = ‖g z‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ z) :=
  rfl

/-- `hermitianPointwiseNormSq` is everywhere nonnegative. -/
theorem hermitianPointwiseNormSq_nonneg (g : ℂ → ℂ) (ψ : ℂ → ℝ) (m : ℕ) (z : ℂ) :
    0 ≤ hermitianPointwiseNormSq g ψ m z :=
  mul_nonneg (sq_nonneg ‖g z‖) (Real.exp_nonneg _)

/-- At tensor power `m = 0`, `hermitianPointwiseNormSq` reduces to `‖g z‖ ^ 2`. -/
theorem hermitianPointwiseNormSq_zero_pow (g : ℂ → ℂ) (ψ : ℂ → ℝ) (z : ℂ) :
    hermitianPointwiseNormSq g ψ 0 z = ‖g z‖ ^ 2 := by
  simp [hermitianPointwiseNormSq]

/-- For zero metric potential `ψ = 0`, `hermitianPointwiseNormSq` reduces to `‖g z‖ ^ 2`. -/
theorem hermitianPointwiseNormSq_zero_pot (g : ℂ → ℂ) (m : ℕ) (z : ℂ) :
    hermitianPointwiseNormSq g 0 m z = ‖g z‖ ^ 2 := by
  simp [hermitianPointwiseNormSq]

/-- Twisted tensor-power disc $L^2$-energy `∫ w in Metric.ball z₀ r, ‖g w‖ ^ 2 * exp (-2 m ψ(w))`.
-/
noncomputable def hermitianDiscEnergy (g : ℂ → ℂ) (ψ : ℂ → ℝ) (m : ℕ) (z₀ : ℂ) (r : ℝ) : ℝ :=
  ∫ w in Metric.ball z₀ r, ‖g w‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ w)

/-- `@[simp]` unfolding of `hermitianDiscEnergy`. -/
@[simp, grind =]
theorem hermitianDiscEnergy_def (g : ℂ → ℂ) (ψ : ℂ → ℝ) (m : ℕ) (z₀ : ℂ) (r : ℝ) :
    hermitianDiscEnergy g ψ m z₀ r =
      ∫ w in Metric.ball z₀ r, ‖g w‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ w) :=
  rfl

/-- `hermitianDiscEnergy` is nonnegative for every disc `Metric.ball z₀ r`. -/
theorem hermitianDiscEnergy_nonneg (g : ℂ → ℂ) (ψ : ℂ → ℝ) (m : ℕ) (z₀ : ℂ) (r : ℝ) :
    0 ≤ hermitianDiscEnergy g ψ m z₀ r :=
  setIntegral_nonneg measurableSet_ball fun w _ ↦
    mul_nonneg (sq_nonneg ‖g w‖) (Real.exp_nonneg _)

/-- At tensor power `m = 0`, `hermitianDiscEnergy` reduces to the untwisted Bergman $L^2$ integral.
-/
theorem hermitianDiscEnergy_zero_pow (g : ℂ → ℂ) (ψ : ℂ → ℝ) (z₀ : ℂ) (r : ℝ) :
    hermitianDiscEnergy g ψ 0 z₀ r = ∫ w in Metric.ball z₀ r, ‖g w‖ ^ 2 := by
  simp [hermitianDiscEnergy]

/-- For zero metric potential `ψ = 0`, `hermitianDiscEnergy` reduces to the untwisted Bergman $L^2$
integral. -/
theorem hermitianDiscEnergy_zero_pot (g : ℂ → ℂ) (m : ℕ) (z₀ : ℂ) (r : ℝ) :
    hermitianDiscEnergy g 0 m z₀ r = ∫ w in Metric.ball z₀ r, ‖g w‖ ^ 2 := by
  simp [hermitianDiscEnergy]

/-- Bochner integrability of the twisted Hermitian density `w ↦ ‖g w‖ ^ 2 * exp (-2 m ψ(w))` on
`Metric.ball z₀ r` when `g` satisfies `DiffContOnCl ℂ g (Metric.ball z₀ r)` (`0 < r`) and `ψ` is
measurable and bounded in oscillation on `Metric.ball z₀ r`. -/
theorem integrableOn_norm_sq_mul_exp_of_oscillation {g : ℂ → ℂ} {ψ : ℂ → ℝ} {z₀ : ℂ} {r ω : ℝ}
    (hr : 0 < r) (hg : DiffContOnCl ℂ g (Metric.ball z₀ r))
    (hψ : AEStronglyMeasurable ψ (volume.restrict (Metric.ball z₀ r)))
    (hosc : ∀ w ∈ Metric.ball z₀ r, |ψ w - ψ z₀| ≤ ω) (m : ℕ) :
    IntegrableOn (fun w ↦ ‖g w‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ w))
      (Metric.ball z₀ r) volume := by
  have hg_int := integrableOn_norm_sq_of_diffContOnCl hr hg
  have hexp_meas : AEStronglyMeasurable (fun w ↦ Real.exp (-2 * (m : ℝ) * ψ w))
      (volume.restrict (Metric.ball z₀ r)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable hψ
  let B : ℝ := Real.exp (2 * (m : ℝ) * (ω - ψ z₀))
  have hbound : ∀ᵐ w ∂volume.restrict (Metric.ball z₀ r),
      ‖Real.exp (-2 * (m : ℝ) * ψ w)‖ ≤ B := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hlow : -ω ≤ ψ w - ψ z₀ := neg_le_of_abs_le (hosc w hw)
    have hm_nn : 0 ≤ 2 * (m : ℝ) := by positivity
    exact Real.exp_le_exp.2 (by nlinarith)
  exact (hg_int.bdd_mul hexp_meas hbound).congr (ae_of_all _ fun _ ↦ mul_comm _ _)

private lemma mul_exp_le_of_norm_sq_bound {g : ℂ → ℂ} {ψ : ℂ → ℝ} {z₀ α_pt : ℂ}
    {r A B α : ℝ} {m : ℕ}
    (hr : 0 < r) (hg : DiffContOnCl ℂ g (Metric.ball z₀ r))
    (hbase : IntegrableOn (fun w ↦ ‖g w‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ w))
      (Metric.ball z₀ r) volume)
    (hA : 0 ≤ A) (hnorm : ‖g α_pt‖ ^ 2 ≤ A * ∫ w in Metric.ball z₀ r, ‖g w‖ ^ 2)
    (hpt_exp : ∀ w ∈ Metric.ball z₀ r, Real.exp α ≤ Real.exp B * Real.exp (-2 * (m : ℝ) * ψ w)) :
    ‖g α_pt‖ ^ 2 * Real.exp α ≤
      Real.exp B * A * ∫ w in Metric.ball z₀ r, ‖g w‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ w) := by
  have hg_int := integrableOn_norm_sq_of_diffContOnCl hr hg
  have hrew : (fun w ↦ ‖g w‖ ^ 2 * (Real.exp B * Real.exp (-2 * (m : ℝ) * ψ w))) =
      fun w ↦ Real.exp B * (‖g w‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ w)) := by
    funext w
    ring
  have hw_int : IntegrableOn
      (fun w ↦ ‖g w‖ ^ 2 * (Real.exp B * Real.exp (-2 * (m : ℝ) * ψ w)))
      (Metric.ball z₀ r) volume := by
    rw [hrew]
    exact hbase.const_mul (Real.exp B)
  have hint_mono : (∫ w in Metric.ball z₀ r, ‖g w‖ ^ 2 * Real.exp α) ≤
      ∫ w in Metric.ball z₀ r, ‖g w‖ ^ 2 * (Real.exp B * Real.exp (-2 * (m : ℝ) * ψ w)) :=
    setIntegral_mono_on (hg_int.mul_const _) hw_int measurableSet_ball fun w hw ↦
      mul_le_mul_of_nonneg_left (hpt_exp w hw) (sq_nonneg ‖g w‖)
  calc
    ‖g α_pt‖ ^ 2 * Real.exp α
      ≤ (A * ∫ w in Metric.ball z₀ r, ‖g w‖ ^ 2) * Real.exp α :=
        mul_le_mul_of_nonneg_right hnorm (Real.exp_nonneg _)
    _ = A * ∫ w in Metric.ball z₀ r, ‖g w‖ ^ 2 * Real.exp α := by
        rw [mul_assoc, ← integral_mul_const]
    _ ≤ A * ∫ w in Metric.ball z₀ r,
          ‖g w‖ ^ 2 * (Real.exp B * Real.exp (-2 * (m : ℝ) * ψ w)) :=
        mul_le_mul_of_nonneg_left hint_mono hA
    _ = Real.exp B * A *
          ∫ w in Metric.ball z₀ r, ‖g w‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ w) := by
        rw [hrew, integral_const_mul]
        ring

/-- **Twisted tensor-power Cauchy–Bergman center bound (measurable potential).** If `0 < r`,
`DiffContOnCl ℂ g (Metric.ball z₀ r)`, `ψ` is strongly measurable on `Metric.ball z₀ r`, and
`∀ w ∈ Metric.ball z₀ r, |ψ w - ψ z₀| ≤ ω`, then for every `m : ℕ`:
`‖g z₀‖ ^ 2 * exp (-2 m ψ(z₀)) ≤ exp (2 m ω) / (π r²) * ∫_{B(z₀, r)} ‖g w‖ ^ 2 * exp (-2 m ψ(w))`.
-/
theorem norm_sq_mul_exp_le_of_oscillation {g : ℂ → ℂ} {ψ : ℂ → ℝ} {z₀ : ℂ} {r ω : ℝ}
    (hr : 0 < r) (hg : DiffContOnCl ℂ g (Metric.ball z₀ r))
    (hψ : AEStronglyMeasurable ψ (volume.restrict (Metric.ball z₀ r)))
    (hosc : ∀ w ∈ Metric.ball z₀ r, |ψ w - ψ z₀| ≤ ω) (m : ℕ) :
    ‖g z₀‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ z₀) ≤
      Real.exp (2 * (m : ℝ) * ω) / (Real.pi * r ^ 2) *
        ∫ w in Metric.ball z₀ r, ‖g w‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ w) := by
  have harea_nn : 0 ≤ (Real.pi * r ^ 2)⁻¹ := by positivity
  have hle := mul_exp_le_of_norm_sq_bound (α_pt := z₀) (A := (Real.pi * r ^ 2)⁻¹)
    (B := 2 * (m : ℝ) * ω) (α := -2 * (m : ℝ) * ψ z₀) hr hg
    (integrableOn_norm_sq_mul_exp_of_oscillation hr hg hψ hosc m) harea_nn
    (norm_sq_le_inv_pi_mul_sq_mul_integral_ball hr hg) fun w hw ↦ by
      have hup : ψ w - ψ z₀ ≤ ω := le_of_abs_le (hosc w hw)
      have hm_nn : 0 ≤ 2 * (m : ℝ) := by positivity
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith)
  simpa only [div_eq_mul_inv] using hle

/-- **Twisted tensor-power Cauchy–Bergman center bound (continuous potential).** Specialization of
`norm_sq_mul_exp_le_of_oscillation` when `ψ` is continuous on `Metric.ball z₀ r`. -/
theorem norm_sq_mul_exp_le_of_continuousOn {g : ℂ → ℂ} {ψ : ℂ → ℝ} {z₀ : ℂ} {r ω : ℝ}
    (hr : 0 < r) (hg : DiffContOnCl ℂ g (Metric.ball z₀ r))
    (hψ : ContinuousOn ψ (Metric.ball z₀ r))
    (hosc : ∀ w ∈ Metric.ball z₀ r, |ψ w - ψ z₀| ≤ ω) (m : ℕ) :
    ‖g z₀‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ z₀) ≤
      Real.exp (2 * (m : ℝ) * ω) / (Real.pi * r ^ 2) *
        ∫ w in Metric.ball z₀ r, ‖g w‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ w) :=
  norm_sq_mul_exp_le_of_oscillation hr hg (hψ.aestronglyMeasurable measurableSet_ball) hosc m

/-- Reformulation of the twisted center bound in terms of `hermitianPointwiseNormSq` and
`hermitianDiscEnergy`. -/
theorem hermitianPointwiseNormSq_center_le {g : ℂ → ℂ} {ψ : ℂ → ℝ} {z₀ : ℂ} {r ω : ℝ}
    (hr : 0 < r) (hg : DiffContOnCl ℂ g (Metric.ball z₀ r))
    (hψ : ContinuousOn ψ (Metric.ball z₀ r))
    (hosc : ∀ w ∈ Metric.ball z₀ r, |ψ w - ψ z₀| ≤ ω) (m : ℕ) :
    hermitianPointwiseNormSq g ψ m z₀ ≤
      Real.exp (2 * (m : ℝ) * ω) / (Real.pi * r ^ 2) * hermitianDiscEnergy g ψ m z₀ r :=
  norm_sq_mul_exp_le_of_continuousOn hr hg hψ hosc m

/-- **Shrunk closed-disc twisted Cauchy–Bergman bound.** Under `|ψ w - ψ z₀| ≤ ω` on
`Metric.ball z₀ r`, every `z ∈ Metric.closedBall z₀ (r - δ)` (`0 < δ`, `δ ≤ r`) satisfies
`‖g z‖ ^ 2 * exp (-2 m ψ(z)) ≤ exp (4 m ω) / (π δ²) * ∫_{B(z₀, r)} ‖g w‖ ^ 2 * exp (-2 m ψ(w))`. -/
theorem norm_sq_mul_exp_le_on_closedBall_sub_of_oscillation {g : ℂ → ℂ} {ψ : ℂ → ℝ} {z₀ z : ℂ}
    {r δ ω : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r) (hg : DiffContOnCl ℂ g (Metric.ball z₀ r))
    (hψ : AEStronglyMeasurable ψ (volume.restrict (Metric.ball z₀ r)))
    (hosc : ∀ w ∈ Metric.ball z₀ r, |ψ w - ψ z₀| ≤ ω)
    (hz : z ∈ Metric.closedBall z₀ (r - δ)) (m : ℕ) :
    ‖g z‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ z) ≤
      Real.exp (4 * (m : ℝ) * ω) / (Real.pi * δ ^ 2) *
        ∫ w in Metric.ball z₀ r, ‖g w‖ ^ 2 * Real.exp (-2 * (m : ℝ) * ψ w) := by
  have hr : 0 < r := hδ.trans_le hδr
  have hdist_le : dist z z₀ ≤ r - δ := mem_closedBall.1 hz
  have hz_ball : z ∈ Metric.ball z₀ r := by
    rw [mem_ball]
    linarith
  have hfac_nn : 0 ≤ (Real.pi * δ ^ 2)⁻¹ := by positivity
  have hle := mul_exp_le_of_norm_sq_bound (α_pt := z) (A := (Real.pi * δ ^ 2)⁻¹)
    (B := 4 * (m : ℝ) * ω) (α := -2 * (m : ℝ) * ψ z) hr hg
    (integrableOn_norm_sq_mul_exp_of_oscillation hr hg hψ hosc m) hfac_nn
    (norm_sq_le_inv_pi_mul_sq_on_closedBall_sub hδ hg hz) fun w hw ↦ by
      have hw_up : ψ w - ψ z₀ ≤ ω := le_of_abs_le (hosc w hw)
      have hz_low : -ω ≤ ψ z - ψ z₀ := neg_le_of_abs_le (hosc z hz_ball)
      have hm_nn : 0 ≤ 2 * (m : ℝ) := by positivity
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith)
  simpa only [div_eq_mul_inv] using hle

end MetricPotentialTwist

/-! ### Concrete non-vacuity witnesses and sharpness of constants and boundary distance -/

section WitnessesAndSharpness

/-- Solid-disc $L^2$ integral of a constant holomorphic function `w ↦ c` on `Metric.ball z₀ r`
(`0 ≤ r`) equals `Real.pi * r ^ 2 * ‖c‖ ^ 2`. -/
theorem integral_ball_norm_const_sq (c z₀ : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    (∫ _ in Metric.ball z₀ r, ‖c‖ ^ 2) = Real.pi * r ^ 2 * ‖c‖ ^ 2 := by
  rw [setIntegral_const, measureReal_ball_eq_pi_mul_sq z₀ hr, smul_eq_mul]

/-- **Constant holomorphic equality witness.** On any disc `Metric.ball z₀ r` (`0 < r`), constant
holomorphic functions `w ↦ c` achieve exact equality in the Cauchy–Bergman center bound:
`‖c‖ ^ 2 = (Real.pi * r ^ 2)⁻¹ * ∫ w in Metric.ball z₀ r, ‖c‖ ^ 2`. -/
theorem norm_sq_eq_inv_pi_mul_sq_mul_integral_const (c z₀ : ℂ) {r : ℝ} (hr : 0 < r) :
    ‖c‖ ^ 2 = (Real.pi * r ^ 2)⁻¹ * ∫ _ in Metric.ball z₀ r, ‖c‖ ^ 2 := by
  have harea : Real.pi * r ^ 2 ≠ 0 := by positivity
  rw [integral_ball_norm_const_sq c z₀ hr.le, ← mul_assoc, inv_mul_cancel₀ harea, one_mul]

/-- **Sharpness of the Bergman center constant `(Real.pi * r ^ 2)⁻¹`.** Any constant `C : ℝ` for
which `‖g z₀‖ ^ 2 ≤ C * ∫ w in Metric.ball z₀ r, ‖g w‖ ^ 2` holds for all holomorphic `g` with
`DiffContOnCl ℂ g (Metric.ball z₀ r)` (`0 < r`) satisfies `(Real.pi * r ^ 2)⁻¹ ≤ C`. -/
theorem inv_pi_mul_sq_le_of_forall_diffContOnCl_bound {z₀ : ℂ} {r C : ℝ} (hr : 0 < r)
    (hC : ∀ g : ℂ → ℂ, DiffContOnCl ℂ g (Metric.ball z₀ r) →
      ‖g z₀‖ ^ 2 ≤ C * ∫ w in Metric.ball z₀ r, ‖g w‖ ^ 2) :
    (Real.pi * r ^ 2)⁻¹ ≤ C := by
  have h1 := hC (fun _ ↦ (1 : ℂ)) diffContOnCl_const
  rw [integral_ball_norm_const_sq 1 z₀ hr.le, norm_one, one_pow, mul_one] at h1
  have harea : 0 < Real.pi * r ^ 2 := by positivity
  exact (inv_le_iff_one_le_mul₀ harea).2 h1

/-- Contrapositive witness form of Bergman center sharpness: for any `C < (Real.pi * r ^ 2)⁻¹`
(`0 < r`), there exists a nonvanishing holomorphic function on `Metric.ball z₀ r` continuous up to
the boundary violating the center bound with constant `C`. -/
theorem sharp_bergman_center_constant {z₀ : ℂ} {r C : ℝ} (hr : 0 < r)
    (hC : C < (Real.pi * r ^ 2)⁻¹) :
    ∃ g : ℂ → ℂ, DiffContOnCl ℂ g (Metric.ball z₀ r) ∧ g z₀ ≠ 0 ∧
      C * (∫ w in Metric.ball z₀ r, ‖g w‖ ^ 2) < ‖g z₀‖ ^ 2 := by
  refine ⟨fun _ ↦ (1 : ℂ), diffContOnCl_const, one_ne_zero, ?_⟩
  have harea : 0 < Real.pi * r ^ 2 := by positivity
  rw [integral_ball_norm_const_sq 1 z₀ hr.le, norm_one, one_pow, mul_one]
  exact (mul_lt_mul_of_pos_right hC harea).trans_eq (inv_mul_cancel₀ harea.ne')

/-- Every monomial `w ↦ w ^ k` satisfies `DiffContOnCl ℂ` on the unit disc `Metric.ball 0 1`. -/
theorem diffContOnCl_monomial_unitDisc (k : ℕ) :
    DiffContOnCl ℂ (fun w : ℂ ↦ w ^ k) (Metric.ball (0 : ℂ) 1) :=
  (differentiable_id.pow k).diffContOnCl

/-- **Exact unit-disc $L^2$ norm of monomials.** For every `k : ℕ`,
`∫ w in Metric.ball (0 : ℂ) 1, ‖w ^ k‖ ^ 2 = Real.pi / ((k : ℝ) + 1)`. -/
theorem integral_unitDisc_norm_pow_sq (k : ℕ) :
    (∫ w in Metric.ball (0 : ℂ) 1, ‖w ^ k‖ ^ 2) = Real.pi / ((k : ℝ) + 1) := by
  have hcont : Continuous fun w : ℂ ↦ ‖w ^ k‖ ^ 2 := ((continuous_id.pow k).norm).pow 2
  have hint : IntegrableOn (fun w : ℂ ↦ ‖w ^ k‖ ^ 2) (Metric.ball (0 : ℂ) 1) volume :=
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      ball_subset_closedBall
  rw [integral_ball_eq_two_pi_mul_intervalIntegral_circleAverage zero_le_one hint]
  have hcongr : EqOn (fun ρ : ℝ ↦ ρ * Real.circleAverage (fun w : ℂ ↦ ‖w ^ k‖ ^ 2) 0 ρ)
      (fun ρ : ℝ ↦ ρ ^ (2 * k + 1)) (Set.uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    intro ρ hρ
    have hca : Real.circleAverage (fun w : ℂ ↦ ‖w ^ k‖ ^ 2) 0 ρ = ρ ^ (2 * k) :=
      Real.circleAverage_const_on_circle fun w hw ↦ by
        have hw_norm : ‖w‖ = ρ := by
          simpa [abs_of_nonneg hρ.1] using mem_sphere_zero_iff_norm.1 hw
        rw [norm_pow, hw_norm, ← pow_mul, mul_comm]
    dsimp only
    rw [hca, ← pow_succ']
  rw [intervalIntegral.integral_congr hcongr, integral_pow (2 * k + 1)]
  have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  rw [one_pow, zero_pow (by positivity)]
  field_simp [hk_ne]
  ring

/-- The boundary-approaching real point `z_k = (k : ℝ) / (k + 1)` lies strictly inside the open
unit disc `Metric.ball (0 : ℂ) 1` for every `k : ℕ`. -/
theorem monomialWitnessPoint_mem_unitDisc (k : ℕ) :
    (((k : ℝ) / ((k : ℝ) + 1) : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, Complex.norm_of_nonneg (by positivity), div_lt_one (by positivity)]
  linarith

/-- Quantitative uniform lower bound `Real.exp (-2) ≤ ‖z_k ^ k‖ ^ 2` at
`z_k = ((k : ℝ) / (k + 1) : ℂ)` for every `k ≥ 1`. -/
theorem exp_neg_two_le_monomial_witness_norm_sq {k : ℕ} (hk : 1 ≤ k) :
    Real.exp (-2) ≤ ‖((((k : ℝ) / ((k : ℝ) + 1) : ℝ) : ℂ)) ^ k‖ ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.1 hk))
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hbase_nn : 0 ≤ (k : ℝ) / ((k : ℝ) + 1) := by positivity
  rw [norm_pow, Complex.norm_of_nonneg hbase_nn, ← pow_mul, mul_comm]
  have hstep : (((k : ℝ) + 1) / (k : ℝ)) ≤ Real.exp (1 / (k : ℝ)) := by
    have hsplit : ((k : ℝ) + 1) / (k : ℝ) = 1 / (k : ℝ) + 1 := by
      field_simp [hk_pos.ne']
      ring
    exact hsplit ▸ Real.add_one_le_exp (1 / (k : ℝ))
  have hpow_le : (((k : ℝ) + 1) / (k : ℝ)) ^ (2 * k) ≤ Real.exp 2 := by
    calc
      (((k : ℝ) + 1) / (k : ℝ)) ^ (2 * k) ≤ (Real.exp (1 / (k : ℝ))) ^ (2 * k) :=
        pow_le_pow_left₀ (by positivity) hstep (2 * k)
      _ = Real.exp (↑(2 * k) * (1 / (k : ℝ))) := (Real.exp_nat_mul _ (2 * k)).symm
      _ = Real.exp 2 := by
        congr 1
        push_cast
        field_simp [hk_pos.ne']
  have hprod_one : ((k : ℝ) / ((k : ℝ) + 1)) ^ (2 * k) *
      (((k : ℝ) + 1) / (k : ℝ)) ^ (2 * k) = 1 := by
    rw [← mul_pow, show (k : ℝ) / ((k : ℝ) + 1) * (((k : ℝ) + 1) / (k : ℝ)) = 1 by
      field_simp [hk_pos.ne', hk1_pos.ne'], one_pow]
  have hpow_pos : 0 < ((k : ℝ) / ((k : ℝ) + 1)) ^ (2 * k) := by positivity
  have hmul_le : Real.exp (-2) * Real.exp 2 ≤
      ((k : ℝ) / ((k : ℝ) + 1)) ^ (2 * k) * Real.exp 2 := by
    calc
      Real.exp (-2) * Real.exp 2 = 1 := by
        rw [← Real.exp_add]
        norm_num
      _ = ((k : ℝ) / ((k : ℝ) + 1)) ^ (2 * k) * (((k : ℝ) + 1) / (k : ℝ)) ^ (2 * k) :=
        hprod_one.symm
      _ ≤ ((k : ℝ) / ((k : ℝ) + 1)) ^ (2 * k) * Real.exp 2 :=
        mul_le_mul_of_nonneg_left hpow_le hpow_pos.le
  exact le_of_mul_le_mul_right hmul_le (Real.exp_pos 2)

/-- Linear lower bound `(exp (-2) / π) * (k + 1)` on the pointwise-to-$L^2$ ratio of `w ↦ w ^ k` at
`z_k = ((k : ℝ) / (k + 1) : ℂ)` on the unit disc for every `k ≥ 1`. -/
theorem monomial_witness_ratio_ge {k : ℕ} (hk : 1 ≤ k) :
    Real.exp (-2) / Real.pi * ((k : ℝ) + 1) ≤
      ‖((((k : ℝ) / ((k : ℝ) + 1) : ℝ) : ℂ)) ^ k‖ ^ 2 /
        ∫ w in Metric.ball (0 : ℂ) 1, ‖w ^ k‖ ^ 2 := by
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hint_pos : 0 < Real.pi / ((k : ℝ) + 1) := by positivity
  rw [integral_unitDisc_norm_pow_sq k]
  calc
    Real.exp (-2) / Real.pi * ((k : ℝ) + 1)
      = Real.exp (-2) / (Real.pi / ((k : ℝ) + 1)) := by
          field_simp [Real.pi_pos.ne', hk1_pos.ne']
    _ ≤ ‖((((k : ℝ) / ((k : ℝ) + 1) : ℝ) : ℂ)) ^ k‖ ^ 2 / (Real.pi / ((k : ℝ) + 1)) :=
      div_le_div_of_nonneg_right (exp_neg_two_le_monomial_witness_norm_sq hk) hint_pos.le

/-- **Monomial boundary-concentration divergence.** As `k → ∞`, the ratio
`‖z_k ^ k‖ ^ 2 / ∫_{B(0, 1)} ‖w ^ k‖ ^ 2` at `z_k = ((k : ℝ) / (k + 1) : ℂ) ∈ B(0, 1)` tends to
`+∞`, proving the necessity of the boundary-distance factor `(r - dist z z₀)⁻²`. -/
theorem tendsto_monomial_witness_ratio_atTop :
    Tendsto (fun k : ℕ ↦
      ‖((((k : ℝ) / ((k : ℝ) + 1) : ℝ) : ℂ)) ^ k‖ ^ 2 /
        ∫ w in Metric.ball (0 : ℂ) 1, ‖w ^ k‖ ^ 2) atTop atTop := by
  have hlin : Tendsto (fun k : ℕ ↦ Real.exp (-2) / Real.pi * ((k : ℝ) + 1)) atTop atTop := by
    have hcast : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact Tendsto.const_mul_atTop (by positivity) hcast
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact monomial_witness_ratio_ge hk

/-- **Unboundedness of unshrunk interior evaluation on `B(0, 1)`.** For every real constant `C`,
there exist a degree `k : ℕ` and an interior point `z ∈ Metric.ball (0 : ℂ) 1` such that
`C * ∫_{B(0, 1)} ‖w ^ k‖ ^ 2 < ‖z ^ k‖ ^ 2`. -/
theorem unbounded_interior_evaluation_unitDisc (C : ℝ) :
    ∃ k : ℕ, ∃ z ∈ Metric.ball (0 : ℂ) 1,
      C * (∫ w in Metric.ball (0 : ℂ) 1, ‖w ^ k‖ ^ 2) < ‖z ^ k‖ ^ 2 := by
  obtain ⟨k, hk_gt⟩ := (tendsto_atTop.1 tendsto_monomial_witness_ratio_atTop (max C 0 + 1)).exists
  let z : ℂ := (((k : ℝ) / ((k : ℝ) + 1) : ℝ) : ℂ)
  have hint_pos : 0 < ∫ w in Metric.ball (0 : ℂ) 1, ‖w ^ k‖ ^ 2 := by
    rw [integral_unitDisc_norm_pow_sq k]
    positivity
  have hdiv_gt : C < ‖z ^ k‖ ^ 2 / ∫ w in Metric.ball (0 : ℂ) 1, ‖w ^ k‖ ^ 2 :=
    (by linarith [le_max_left C 0] : C < max C 0 + 1).trans_le hk_gt
  exact ⟨k, z, monomialWitnessPoint_mem_unitDisc k, (lt_div_iff₀ hint_pos).1 hdiv_gt⟩

end WitnessesAndSharpness

end AlgebraicGeometry.Arakelov.DiscMeanValue
