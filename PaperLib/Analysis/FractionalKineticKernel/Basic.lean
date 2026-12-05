module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Sobolev.Translation
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# The Fractional Kinetic Symbol, Heat Kernel, and $L^1$ Interpolation

On a finite-dimensional real inner product space $V$ ($d = \dim_{\mathbb{R}} V$) with
$\alpha > 0$, this module develops the kinetic Fourier symbol $\Phi_{t,\alpha}(\xi, \eta) =
\int_0^t \|s \xi - \eta\|^{\alpha}\,ds$, the fractional kinetic heat kernel
$H_{\alpha}(t, x, v)$, the classical $\alpha = 2$ Kolmogorov Gaussian closed-form evaluation
under standard Lean axioms, and the singular-integral fractional Laplacian $\Lambda^{\gamma}$
($\gamma \in (0, 1)$) with its $L^1$ Gagliardo--Nirenberg interpolation inequality on
$W^{1,1}(V)$, $C^1(V)$, and slicewise on $V \times V$.

## Main declarations

* `FractionalKineticKernel.kineticFourierSymbol`, `FractionalKineticKernel.kineticHeatSymbol`,
  `FractionalKineticKernel.kineticFourierSymbol_bounds`,
  `FractionalKineticKernel.integrable_one_add_norm_pow_mul_kineticHeatSymbol`.
* `FractionalKineticKernel.kineticHeatKernel`,
  `FractionalKineticKernel.kineticHeatKernel_scaling`,
  `FractionalKineticKernel.contDiff_kineticHeatKernel`,
  `FractionalKineticKernel.iteratedFDeriv_kineticHeatKernel_eq`,
  `FractionalKineticKernel.exists_norm_iteratedFDeriv_kineticHeatKernel_le`,
  `FractionalKineticKernel.kineticHeatKernel_zero_pos`,
  `FractionalKineticKernel.abs_kineticHeatKernel_le_zero`.
* `FractionalKineticKernel.kineticHeatKernel_two_eq`,
  `FractionalKineticKernel.integral_kineticHeatKernel_two`.
* `FractionalKineticKernel.singularFracLaplacian`,
  `FractionalKineticKernel.integrable_and_norm_singularFracLaplacian_w1p_le`,
  `FractionalKineticKernel.integrable_and_norm_singularFracLaplacian_le`,
  `FractionalKineticKernel.norm_singularFracLaplacian_slice_fst_le`,
  `FractionalKineticKernel.norm_singularFracLaplacian_slice_snd_le`.
-/

public section
noncomputable section
namespace FractionalKineticKernel

open Complex Filter MeasureTheory Metric Module Real Set TopologicalSpace
open scoped ContDiff ENNReal FourierTransform InnerProductSpace NNReal Real Topology

section SymbolAndCoercivity

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The kinetic Fourier symbol
$\Phi_{t,\alpha}(\xi, \eta) = \int_0^t \|s \xi - \eta\|^{\alpha}\,ds$ on $V \times V$. -/
def kineticFourierSymbol (α t : ℝ) (ξ η : V) : ℝ := ∫ s in (0 : ℝ)..t, ‖s • ξ - η‖ ^ α

theorem kineticFourierSymbol_def (α t : ℝ) (ξ η : V) :
    kineticFourierSymbol α t ξ η = ∫ s in (0 : ℝ)..t, ‖s • ξ - η‖ ^ α := by rfl

@[simp, grind =] theorem kineticFourierSymbol_zero_time (α : ℝ) (ξ η : V) :
    kineticFourierSymbol α 0 ξ η = 0 := by simp [kineticFourierSymbol]

@[simp, grind =] theorem kineticFourierSymbol_zero_freq {α : ℝ} (hα : 0 < α) (t : ℝ) :
    kineticFourierSymbol α t (0 : V) (0 : V) = 0 := by
  simp [kineticFourierSymbol, Real.zero_rpow hα.ne']

/-- Evenness $\Phi_{t,\alpha}(-\xi, -\eta) = \Phi_{t,\alpha}(\xi, \eta)$. -/
@[simp, grind =] theorem kineticFourierSymbol_neg (α t : ℝ) (ξ η : V) :
    kineticFourierSymbol α t (-ξ) (-η) = kineticFourierSymbol α t ξ η := by
  rw [kineticFourierSymbol_def, kineticFourierSymbol_def]
  exact intervalIntegral.integral_congr fun s _ ↦ by
    rw [show s • -ξ - -η = -(s • ξ - η) by module, norm_neg]

/-- Nonnegativity $\Phi_{t,\alpha}(\xi, \eta) \ge 0$ for $t \ge 0$. -/
theorem kineticFourierSymbol_nonneg (α : ℝ) {t : ℝ} (ht : 0 ≤ t) (ξ η : V) :
    0 ≤ kineticFourierSymbol α t ξ η :=
  intervalIntegral.integral_nonneg ht fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _

/-- Homogeneity $\Phi_{1,\alpha}(r \xi, r \eta) = r^{\alpha} \Phi_{1,\alpha}(\xi, \eta)$ for
$\alpha > 0$ and $r \ge 0$. -/
theorem kineticFourierSymbol_one_smul {α r : ℝ} (hα : 0 < α) (hr : 0 ≤ r) (ξ η : V) :
    kineticFourierSymbol α 1 (r • ξ) (r • η) = r ^ α * kineticFourierSymbol α 1 ξ η := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [kineticFourierSymbol_zero_freq hα, Real.zero_rpow hα.ne']
  · rw [kineticFourierSymbol_def, kineticFourierSymbol_def, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      rw [show s • (r • ξ) - r • η = r • (s • ξ - η) by module, norm_smul,
        Real.norm_of_nonneg hr_pos.le, Real.mul_rpow hr_pos.le (norm_nonneg _)]

/-- Time-rescaling $\Phi_{t,\alpha}(\xi, \eta) = t \Phi_{1,\alpha}(t \xi, \eta)$ for $t > 0$. -/
theorem kineticFourierSymbol_scaling (α : ℝ) {t : ℝ} (ht : 0 < t) (ξ η : V) :
    kineticFourierSymbol α t ξ η = t * kineticFourierSymbol α 1 (t • ξ) η := by
  rw [kineticFourierSymbol_def, kineticFourierSymbol_def]
  have hchg := intervalIntegral.integral_comp_mul_left
    (fun s : ℝ ↦ ‖s • ξ - η‖ ^ α) (a := 0) (b := 1) ht.ne'
  simp only [mul_zero, mul_one, smul_eq_mul] at hchg
  calc (∫ s in (0 : ℝ)..t, ‖s • ξ - η‖ ^ α)
      = t * (t⁻¹ * ∫ s in (0 : ℝ)..t, ‖s • ξ - η‖ ^ α) := by
          rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
    _ = t * ∫ s in (0 : ℝ)..1, ‖(t * s) • ξ - η‖ ^ α := by rw [← hchg]
    _ = t * ∫ s in (0 : ℝ)..1, ‖s • (t • ξ) - η‖ ^ α := by
          congr 1; exact intervalIntegral.integral_congr fun s _ ↦ by rw [mul_comm t s, mul_smul]

/-- Unit-time scaling invariance of `kineticFourierSymbol`. -/
theorem kineticFourierSymbol_scaling_unit {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (ξ η : V) :
    kineticFourierSymbol α t (t ^ (-1 - 1 / α) • ξ) (t ^ (-(1 / α)) • η) =
      kineticFourierSymbol α 1 ξ η := by
  rw [kineticFourierSymbol_scaling α ht, show t • (t ^ (-1 - 1 / α) • ξ) = t ^ (-(1 / α)) • ξ by
      rw [smul_smul, ← Real.rpow_one_add' ht.le (by linarith [div_pos zero_lt_one hα])]
      congr 2; ring,
    kineticFourierSymbol_one_smul hα (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le,
    show -(1 / α) * α = -1 by field_simp [hα.ne'], Real.rpow_neg_one, ← mul_assoc,
    mul_inv_cancel₀ ht.ne', one_mul]

/-- Joint continuity of $(\xi, \eta) \mapsto \Phi_{t,\alpha}(\xi, \eta)$ for $\alpha \ge 0$. -/
theorem continuous_kineticFourierSymbol {α : ℝ} (hα : 0 ≤ α) (t : ℝ) :
    Continuous (fun p : V × V ↦ kineticFourierSymbol α t p.1 p.2) := by
  rw [continuous_iff_continuousAt]; intro p₀
  set R : ℝ := max |t| 1 * (‖p₀.1‖ + 1) + (‖p₀.2‖ + 1)
  refine intervalIntegral.continuousAt_of_dominated_interval
    (bound := fun _ ↦ R ^ α) ?_ ?_ intervalIntegrable_const ?_
  · refine .of_forall fun p ↦ Continuous.aestronglyMeasurable ?_
    exact (((continuous_id.smul continuous_const).sub continuous_const).norm).rpow_const fun _ ↦
      Or.inr hα
  · filter_upwards [Metric.ball_mem_nhds p₀ zero_lt_one] with p hp
    refine .of_forall fun s hs ↦ ?_
    have hp_dist : dist p p₀ < 1 := hp; rw [Prod.dist_eq, max_lt_iff] at hp_dist
    have hp1 : ‖p.1‖ ≤ ‖p₀.1‖ + 1 := by
      have hd := hp_dist.1; rw [dist_eq_norm] at hd; linarith [norm_sub_norm_le p.1 p₀.1]
    have hp2 : ‖p.2‖ ≤ ‖p₀.2‖ + 1 := by
      have hd := hp_dist.2; rw [dist_eq_norm] at hd; linarith [norm_sub_norm_le p.2 p₀.2]
    have hs_abs : |s| ≤ max |t| 1 := by
      rw [Set.mem_uIoc] at hs; rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_pos h1]; exact h2.trans ((le_abs_self t).trans (le_max_left _ _))
      · rw [abs_of_nonpos h2]
        exact (neg_le_neg h1.le).trans ((neg_le_abs t).trans (le_max_left _ _))
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ hα
    calc ‖s • p.1 - p.2‖ ≤ |s| * ‖p.1‖ + ‖p.2‖ := by
          simpa [norm_smul, Real.norm_eq_abs] using norm_sub_le (s • p.1) p.2
      _ ≤ max |t| 1 * (‖p₀.1‖ + 1) + (‖p₀.2‖ + 1) := by gcongr
  · refine .of_forall fun s _ ↦ Continuous.continuousAt ?_
    exact (((continuous_const.smul continuous_fst).sub continuous_snd).norm).rpow_const fun _ ↦
      Or.inr hα

private theorem add_rpow_le_max_mul {α u w : ℝ} (hα : 0 < α) (hu : 0 ≤ u) (hw : 0 ≤ w) :
    (u + w) ^ α ≤ max 1 (2 ^ (α - 1)) * (u ^ α + w ^ α) := by
  rcases le_or_gt α 1 with hα1 | hα1
  · calc (u + w) ^ α ≤ 1 * (u ^ α + w ^ α) := by
          linarith [Real.rpow_add_le_add_rpow hu hw hα.le hα1]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hj := (convexOn_rpow hα1.le).2 (show u ∈ Ici (0 : ℝ) from hu)
      (show w ∈ Ici (0 : ℝ) from hw) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at hj
    have hmid : ((u + w) / 2) ^ α ≤ (u ^ α + w ^ α) / 2 := by convert hj using 2 <;> ring
    rw [Real.div_rpow (add_nonneg hu hw) zero_le_two,
      div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ α),
      show (u ^ α + w ^ α) / 2 * 2 ^ α = 2 ^ (α - 1) * (u ^ α + w ^ α) by
        rw [show (2 : ℝ) ^ α = 2 ^ (α - 1) * 2 ^ (1 : ℝ) by
          rw [← Real.rpow_add zero_lt_two]; congr 1; ring, Real.rpow_one]; ring] at hmid
    exact hmid.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- **Explicit two-sided coercivity and upper bounds for `kineticFourierSymbol`.** -/
theorem kineticFourierSymbol_bounds {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) (ξ η : V) :
    (4 * ((2 : ℝ) ^ α + (4 : ℝ) ^ α))⁻¹ * t * (‖t • ξ‖ ^ α + ‖η‖ ^ α) ≤
      kineticFourierSymbol α t ξ η ∧
    kineticFourierSymbol α t ξ η ≤
      max 1 ((2 : ℝ) ^ (α - 1)) * t * (‖t • ξ‖ ^ α + ‖η‖ ^ α) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · rw [kineticFourierSymbol_scaling α ht_pos ξ η]
    set a : V := t • ξ; set b : V := η; set f : ℝ → ℝ := fun s ↦ ‖s • a - b‖ ^ α
    have hf_cont : Continuous f :=
      (((continuous_id.smul continuous_const).sub continuous_const).norm).rpow_const fun _ ↦
        Or.inr hα.le
    have hf_nn : ∀ s : ℝ, 0 ≤ f s := fun s ↦ Real.rpow_nonneg (norm_nonneg _) _
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ α := by positivity
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ α := by positivity
    have h24 : ((2 : ℝ) ^ α) ^ 2 = (4 : ℝ) ^ α := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two, mul_comm α,
        Real.rpow_mul zero_le_two, show (2 : ℝ) ^ ((2 : ℕ) : ℝ) = 4 by norm_num]
    constructor
    · suffices hunit : (4 * ((2 : ℝ) ^ α + (4 : ℝ) ^ α))⁻¹ * (‖a‖ ^ α + ‖b‖ ^ α) ≤
          kineticFourierSymbol α 1 a b by linarith [mul_le_mul_of_nonneg_left hunit ht_pos.le]
      rw [kineticFourierSymbol_def]
      rcases le_or_gt ‖a‖ (2 * ‖b‖) with hab | hab
      · have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hf_cont.intervalIntegrable (μ := volume) 0 (1 / 4))
          (hf_cont.intervalIntegrable (μ := volume) (1 / 4) 1)
        have hnn2 : 0 ≤ ∫ s in (1 / 4 : ℝ)..1, f s :=
          intervalIntegral.integral_nonneg (by norm_num) fun s _ ↦ hf_nn s
        have hlow : ∀ s ∈ Icc (0 : ℝ) (1 / 4), (‖b‖ / 2) ^ α ≤ f s := fun s hs ↦ by
          dsimp [f]; refine Real.rpow_le_rpow (div_nonneg (norm_nonneg b) zero_le_two) ?_ hα.le
          have hsa : ‖s • a‖ ≤ ‖b‖ / 2 := by
            rw [norm_smul, Real.norm_of_nonneg hs.1]
            nlinarith [hs.2, norm_nonneg a, norm_nonneg b]
          linarith [norm_sub_rev (s • a) b ▸ norm_sub_norm_le b (s • a)]
        have hmid : (1 / 4 : ℝ) * (‖b‖ / 2) ^ α ≤ ∫ s in (0 : ℝ)..(1 / 4), f s := by
          calc (1 / 4 : ℝ) * (‖b‖ / 2) ^ α = ∫ _ in (0 : ℝ)..(1 / 4), (‖b‖ / 2) ^ α := by
                rw [intervalIntegral.integral_const, smul_eq_mul]; ring
            _ ≤ _ := intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
                (hf_cont.intervalIntegrable 0 (1 / 4)) hlow
        have ha_le : ‖a‖ ^ α ≤ (2 : ℝ) ^ α * ‖b‖ ^ α :=
          Real.mul_rpow zero_le_two (norm_nonneg b) ▸ Real.rpow_le_rpow (norm_nonneg a) hab hα.le
        have hcoef : (4 * ((2 : ℝ) ^ α + (4 : ℝ) ^ α))⁻¹ * ((2 : ℝ) ^ α + 1) ≤
            (1 / 4 : ℝ) / (2 : ℝ) ^ α := by
          rw [inv_mul_le_iff₀ (by positivity), div_eq_inv_mul]; field_simp [h2pos.ne']
          nlinarith [h24, h2pos]
        have halg : (4 * ((2 : ℝ) ^ α + (4 : ℝ) ^ α))⁻¹ * (‖a‖ ^ α + ‖b‖ ^ α) ≤
            (1 / 4 : ℝ) * (‖b‖ / 2) ^ α := by
          rw [Real.div_rpow (norm_nonneg b) zero_le_two]
          calc _ ≤ (4 * ((2 : ℝ) ^ α + (4 : ℝ) ^ α))⁻¹ * (((2 : ℝ) ^ α + 1) * ‖b‖ ^ α) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = ((4 * ((2 : ℝ) ^ α + (4 : ℝ) ^ α))⁻¹ * ((2 : ℝ) ^ α + 1)) * ‖b‖ ^ α := by ring
            _ ≤ ((1 / 4 : ℝ) / (2 : ℝ) ^ α) * ‖b‖ ^ α :=
                mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (norm_nonneg b) _)
            _ = (1 / 4 : ℝ) * (‖b‖ ^ α / (2 : ℝ) ^ α) := by ring
        linarith
      · have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hf_cont.intervalIntegrable (μ := volume) 0 (3 / 4))
          (hf_cont.intervalIntegrable (μ := volume) (3 / 4) 1)
        have hnn1 : 0 ≤ ∫ s in (0 : ℝ)..(3 / 4), f s :=
          intervalIntegral.integral_nonneg (by norm_num) fun s _ ↦ hf_nn s
        have hlow : ∀ s ∈ Icc (3 / 4 : ℝ) 1, (‖a‖ / 4) ^ α ≤ f s := fun s hs ↦ by
          dsimp [f]; refine Real.rpow_le_rpow (div_nonneg (norm_nonneg a) (by norm_num)) ?_ hα.le
          have hsa : (3 / 4 : ℝ) * ‖a‖ ≤ ‖s • a‖ := by
            rw [norm_smul s a, Real.norm_of_nonneg (by linarith [hs.1])]
            exact mul_le_mul_of_nonneg_right hs.1 (norm_nonneg a)
          linarith [norm_sub_norm_le (s • a) b]
        have hmid : (1 / 4 : ℝ) * (‖a‖ / 4) ^ α ≤ ∫ s in (3 / 4 : ℝ)..1, f s := by
          calc (1 / 4 : ℝ) * (‖a‖ / 4) ^ α = ∫ _ in (3 / 4 : ℝ)..1, (‖a‖ / 4) ^ α := by
                rw [intervalIntegral.integral_const, smul_eq_mul]; ring
            _ ≤ _ := intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
                (hf_cont.intervalIntegrable (3 / 4) 1) hlow
        have hb_le : (2 : ℝ) ^ α * ‖b‖ ^ α ≤ ‖a‖ ^ α :=
          Real.mul_rpow zero_le_two (norm_nonneg b) ▸
            Real.rpow_le_rpow (mul_nonneg zero_le_two (norm_nonneg b)) hab.le hα.le
        have halg : (4 * ((2 : ℝ) ^ α + (4 : ℝ) ^ α))⁻¹ * (‖a‖ ^ α + ‖b‖ ^ α) ≤
            (1 / 4 : ℝ) * (‖a‖ / 4) ^ α := by
          rw [Real.div_rpow (norm_nonneg a) (by norm_num), inv_mul_le_iff₀ (by positivity),
            show (4 * ((2 : ℝ) ^ α + (4 : ℝ) ^ α)) * ((1 / 4 : ℝ) * (‖a‖ ^ α / (4 : ℝ) ^ α)) =
              ((2 : ℝ) ^ α / (4 : ℝ) ^ α + 1) * ‖a‖ ^ α by field_simp [h4pos.ne'],
            show (2 : ℝ) ^ α / (4 : ℝ) ^ α = ((2 : ℝ) ^ α)⁻¹ by
              rw [← h24]; field_simp [h2pos.ne'],
            add_mul, one_mul, add_comm]
          have hb_inv : ‖b‖ ^ α ≤ ((2 : ℝ) ^ α)⁻¹ * ‖a‖ ^ α := by
            rw [inv_mul_eq_div, le_div_iff₀' h2pos]; exact hb_le
          linarith
        linarith
    · suffices hunit : kineticFourierSymbol α 1 a b ≤
          max 1 ((2 : ℝ) ^ (α - 1)) * (‖a‖ ^ α + ‖b‖ ^ α) by
        linarith [mul_le_mul_of_nonneg_left hunit ht_pos.le]
      rw [kineticFourierSymbol_def]
      calc (∫ s in (0 : ℝ)..1, f s)
          ≤ ∫ _ in (0 : ℝ)..1, max 1 ((2 : ℝ) ^ (α - 1)) * (‖a‖ ^ α + ‖b‖ ^ α) := by
            refine intervalIntegral.integral_mono_on zero_le_one (hf_cont.intervalIntegrable 0 1)
              intervalIntegrable_const fun s hs ↦ ?_
            have h1 : ‖s • a - b‖ ≤ ‖a‖ + ‖b‖ := by
              calc ‖s • a - b‖ ≤ s * ‖a‖ + ‖b‖ := by
                    simpa [norm_smul, Real.norm_of_nonneg hs.1] using norm_sub_le (s • a) b
                _ ≤ 1 * ‖a‖ + ‖b‖ := by gcongr; exact hs.2
                _ = ‖a‖ + ‖b‖ := by ring
            exact (Real.rpow_le_rpow (norm_nonneg _) h1 hα.le).trans
              (add_rpow_le_max_mul hα (norm_nonneg a) (norm_nonneg b))
        _ = max 1 ((2 : ℝ) ^ (α - 1)) * (‖a‖ ^ α + ‖b‖ ^ α) := by simp

/-- Exact quadratic evaluation $\Phi_{t,2}(\xi, \eta) =
\frac{t^3}{12} \|\xi\|^2 + t \|\eta - \frac{t}{2}\xi\|^2$. -/
theorem kineticFourierSymbol_two_eq (t : ℝ) (ξ η : V) :
    kineticFourierSymbol 2 t ξ η = (t ^ 3 / 12) * ‖ξ‖ ^ 2 + t * ‖η - (t / 2) • ξ‖ ^ 2 := by
  rw [kineticFourierSymbol_def]
  have hpt : ∀ s : ℝ, ‖s • ξ - η‖ ^ (2 : ℝ) =
      ‖η‖ ^ 2 - (2 * ⟪η, ξ⟫_ℝ) * s + ‖ξ‖ ^ 2 * s ^ 2 := fun s ↦ by
    rw [Real.rpow_two, norm_sub_rev, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, inner_smul_right]; ring
  simp_rw [hpt]
  set F : ℝ → ℝ := fun s ↦ ‖η‖ ^ 2 * s - ⟪η, ξ⟫_ℝ * s ^ 2 + (‖ξ‖ ^ 2 / 3) * s ^ 3
  have hderiv : ∀ s : ℝ, HasDerivAt F (‖η‖ ^ 2 - (2 * ⟪η, ξ⟫_ℝ) * s + ‖ξ‖ ^ 2 * s ^ 2) s :=
    fun s ↦ by
      have d1 : HasDerivAt (fun x : ℝ ↦ ‖η‖ ^ 2 * x) (‖η‖ ^ 2 * 1) s :=
        (hasDerivAt_id s).const_mul (‖η‖ ^ 2)
      convert ((d1.sub ((hasDerivAt_pow 2 s).const_mul ⟪η, ξ⟫_ℝ)).add
        ((hasDerivAt_pow 3 s).const_mul (‖ξ‖ ^ 2 / 3))) using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
    (Continuous.intervalIntegrable (by fun_prop) 0 t)]; dsimp [F]
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]; ring

/-- The $2\pi$-normalized damped Fourier symbol
$m_{t,\alpha}(\xi, \eta) = \exp(-\Phi_{t,\alpha}(2\pi \xi, 2\pi \eta))$. -/
def kineticHeatSymbol (α t : ℝ) (ξ η : V) : ℝ :=
  Real.exp (-kineticFourierSymbol α t ((2 * Real.pi) • ξ) ((2 * Real.pi) • η))

theorem kineticHeatSymbol_def (α t : ℝ) (ξ η : V) :
    kineticHeatSymbol α t ξ η =
      Real.exp (-kineticFourierSymbol α t ((2 * Real.pi) • ξ) ((2 * Real.pi) • η)) := by rfl

/-- Strict positivity of `kineticHeatSymbol`. -/
theorem kineticHeatSymbol_pos (α t : ℝ) (ξ η : V) : 0 < kineticHeatSymbol α t ξ η :=
  Real.exp_pos _

@[simp, grind =] theorem kineticHeatSymbol_zero_time (α : ℝ) (ξ η : V) :
    kineticHeatSymbol α 0 ξ η = 1 := by simp [kineticHeatSymbol]

/-- Evenness $m_{t,\alpha}(-\xi, -\eta) = m_{t,\alpha}(\xi, \eta)$. -/
@[simp, grind =] theorem kineticHeatSymbol_neg (α t : ℝ) (ξ η : V) :
    kineticHeatSymbol α t (-ξ) (-η) = kineticHeatSymbol α t ξ η := by
  rw [kineticHeatSymbol_def, kineticHeatSymbol_def, smul_neg, smul_neg, kineticFourierSymbol_neg]

/-- Boundedness $m_{t,\alpha}(\xi, \eta) \le 1$ for $t \ge 0$. -/
theorem kineticHeatSymbol_le_one (α : ℝ) {t : ℝ} (ht : 0 ≤ t) (ξ η : V) :
    kineticHeatSymbol α t ξ η ≤ 1 := by
  rw [kineticHeatSymbol_def, Real.exp_le_one_iff]
  linarith [kineticFourierSymbol_nonneg α ht ((2 * Real.pi) • ξ) ((2 * Real.pi) • η)]

/-- Unit-time scaling invariance of `kineticHeatSymbol`. -/
theorem kineticHeatSymbol_scaling_unit {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (ξ η : V) :
    kineticHeatSymbol α t (t ^ (-1 - 1 / α) • ξ) (t ^ (-(1 / α)) • η) =
      kineticHeatSymbol α 1 ξ η := by
  rw [kineticHeatSymbol_def, kineticHeatSymbol_def, smul_comm (2 * Real.pi),
    smul_comm (2 * Real.pi), kineticFourierSymbol_scaling_unit hα ht]

@[simp, grind =] theorem kineticHeatSymbol_zero_freq {α : ℝ} (hα : 0 < α) (t : ℝ) :
    kineticHeatSymbol α t (0 : V) (0 : V) = 1 := by
  simp [kineticHeatSymbol, kineticFourierSymbol_zero_freq hα]

/-- Joint continuity of $(\xi, \eta) \mapsto m_{t,\alpha}(\xi, \eta)$ for $\alpha \ge 0$. -/
theorem continuous_kineticHeatSymbol {α : ℝ} (hα : 0 ≤ α) (t : ℝ) :
    Continuous (fun p : V × V ↦ kineticHeatSymbol α t p.1 p.2) :=
  Real.continuous_exp.comp (((continuous_kineticFourierSymbol hα t).comp
    ((continuous_const.smul continuous_fst).prodMk (continuous_const.smul continuous_snd))).neg)

end SymbolAndCoercivity

section SymbolIntegrability

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

private theorem integrable_norm_pow_exp_neg_rpow (j : ℕ) {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    Integrable (fun x : V ↦ ‖x‖ ^ j * Real.exp (-c * ‖x‖ ^ α)) volume := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · exact (continuous_of_discreteTopology).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · rw [MeasureTheory.integrable_fun_norm_addHaar (μ := volume)
      (f := fun r : ℝ ↦ r ^ j * Real.exp (-c * r ^ α))]
    set m : ℕ := Module.finrank ℝ V - 1 + j
    refine (integrableOn_rpow_mul_exp_neg_mul_rpow
      (by linarith [Nat.cast_nonneg (α := ℝ) m] : (-1 : ℝ) < (m : ℝ)) hα hc).congr_fun
      (fun y hy ↦ ?_) measurableSet_Ioi
    simp only [smul_eq_mul, m]
    rw [Nat.cast_add, Real.rpow_add (show 0 < y from hy), Real.rpow_natCast, Real.rpow_natCast]
    ring

private theorem integrable_one_add_norm_pow_exp_neg_rpow (k : ℕ) {α c : ℝ}
    (hα : 0 < α) (hc : 0 < c) :
    Integrable (fun x : V ↦ (1 + ‖x‖) ^ k * Real.exp (-c * ‖x‖ ^ α)) volume := by
  have hdom : Integrable (fun x : V ↦ (2 : ℝ) ^ k *
      ((1 : ℝ) * Real.exp (-c * ‖x‖ ^ α) + ‖x‖ ^ k * Real.exp (-c * ‖x‖ ^ α))) volume :=
    ((integrable_norm_pow_exp_neg_rpow (V := V) 0 hα hc).congr (by filter_upwards with x; simp)
      |>.add (integrable_norm_pow_exp_neg_rpow (V := V) k hα hc)).const_mul ((2 : ℝ) ^ k)
  refine hdom.mono' (((continuous_const.add continuous_norm).pow k).mul
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_norm.rpow_const fun _ ↦ Or.inr hα.le)))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hpow : (1 + ‖x‖) ^ k ≤ (2 : ℝ) ^ k * (1 + ‖x‖ ^ k) := by
    rcases le_total ‖x‖ 1 with hx | hx
    · calc (1 + ‖x‖) ^ k ≤ (2 : ℝ) ^ k * 1 := by rw [mul_one]; gcongr; linarith
        _ ≤ (2 : ℝ) ^ k * (1 + ‖x‖ ^ k) := by gcongr; linarith [pow_nonneg (norm_nonneg x) k]
    · calc (1 + ‖x‖) ^ k ≤ (2 * ‖x‖) ^ k := by gcongr; linarith
        _ ≤ (2 : ℝ) ^ k * (1 + ‖x‖ ^ k) := by rw [mul_pow]; gcongr; linarith
  calc (1 + ‖x‖) ^ k * Real.exp (-c * ‖x‖ ^ α)
      ≤ ((2 : ℝ) ^ k * (1 + ‖x‖ ^ k)) * Real.exp (-c * ‖x‖ ^ α) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
    _ = _ := by ring

/-- **Polynomial-moment integrability of `kineticHeatSymbol`** on $V \times V$
for $\alpha, t > 0$. -/
theorem integrable_one_add_norm_pow_mul_kineticHeatSymbol
    {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (k : ℕ) :
    Integrable
      (fun p : V × V ↦ (1 + ‖p.1‖ + ‖p.2‖) ^ k * kineticHeatSymbol α t p.1 p.2) volume := by
  set c₀ : ℝ := (4 * ((2 : ℝ) ^ α + (4 : ℝ) ^ α))⁻¹
  have hc₀ : 0 < c₀ := inv_pos.mpr (by positivity)
  set c₁ : ℝ := c₀ * t * (2 * Real.pi * t) ^ α; set c₂ : ℝ := c₀ * t * (2 * Real.pi) ^ α
  have hc₁ : 0 < c₁ :=
    mul_pos (mul_pos hc₀ ht) (Real.rpow_pos_of_pos (mul_pos Real.two_pi_pos ht) _)
  have hc₂ : 0 < c₂ := mul_pos (mul_pos hc₀ ht) (Real.rpow_pos_of_pos Real.two_pi_pos _)
  have hprod : Integrable (fun p : V × V ↦
      ((1 + ‖p.1‖) ^ k * Real.exp (-c₁ * ‖p.1‖ ^ α)) *
        ((1 + ‖p.2‖) ^ k * Real.exp (-c₂ * ‖p.2‖ ^ α))) volume := by
    rw [Measure.volume_eq_prod]
    exact (integrable_one_add_norm_pow_exp_neg_rpow (V := V) k hα hc₁).mul_prod
      (integrable_one_add_norm_pow_exp_neg_rpow (V := V) k hα hc₂)
  have hmeas : AEStronglyMeasurable
      (fun p : V × V ↦ (1 + ‖p.1‖ + ‖p.2‖) ^ k * kineticHeatSymbol α t p.1 p.2) volume :=
    (((aestronglyMeasurable_const.add measurable_fst.norm.aestronglyMeasurable).add
      measurable_snd.norm.aestronglyMeasurable).pow k).mul
      (continuous_kineticHeatSymbol hα.le t).aestronglyMeasurable
  refine hprod.mono' hmeas (Filter.Eventually.of_forall fun p ↦ ?_)
  have hsym_pos := (kineticHeatSymbol_pos α t p.1 p.2).le
  have h2pt : 0 ≤ 2 * Real.pi * t := (mul_pos Real.two_pi_pos ht).le
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hsym_pos)]
  have hpoly : (1 + ‖p.1‖ + ‖p.2‖) ^ k ≤ (1 + ‖p.1‖) ^ k * (1 + ‖p.2‖) ^ k := by
    rw [← mul_pow]; gcongr; nlinarith [norm_nonneg p.1, norm_nonneg p.2]
  have hlow := (kineticFourierSymbol_bounds hα ht.le ((2 * Real.pi) • p.1)
    ((2 * Real.pi) • p.2)).1
  rw [smul_smul, mul_comm t, norm_smul, Real.norm_of_nonneg h2pt,
    Real.mul_rpow h2pt (norm_nonneg p.1), norm_smul,
    Real.norm_of_nonneg Real.two_pi_pos.le, Real.mul_rpow Real.two_pi_pos.le (norm_nonneg p.2)]
    at hlow
  have hexp : kineticHeatSymbol α t p.1 p.2 ≤
      Real.exp (-c₁ * ‖p.1‖ ^ α) * Real.exp (-c₂ * ‖p.2‖ ^ α) := by
    rw [kineticHeatSymbol_def, ← Real.exp_add]; apply Real.exp_le_exp.mpr
    dsimp [c₁, c₂, c₀]; linarith
  calc (1 + ‖p.1‖ + ‖p.2‖) ^ k * kineticHeatSymbol α t p.1 p.2
      ≤ ((1 + ‖p.1‖) ^ k * (1 + ‖p.2‖) ^ k) *
          (Real.exp (-c₁ * ‖p.1‖ ^ α) * Real.exp (-c₂ * ‖p.2‖ ^ α)) :=
        mul_le_mul hpoly hexp hsym_pos (by positivity)
    _ = _ := by ring

/-- Moment integrability of `‖p‖ ^ k * kineticHeatSymbol α t p.1 p.2` on $V \times V$. -/
theorem integrable_norm_pow_mul_kineticHeatSymbol
    {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (k : ℕ) :
    Integrable (fun p : V × V ↦ ‖p‖ ^ k * kineticHeatSymbol α t p.1 p.2) volume := by
  refine (integrable_one_add_norm_pow_mul_kineticHeatSymbol (V := V) hα ht k).mono'
    (((continuous_norm.pow k).mul (continuous_kineticHeatSymbol hα.le t)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun p ↦ ?_)
  have hsym := (kineticHeatSymbol_pos α t p.1 p.2).le
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg p) k) hsym)]; gcongr
  rw [Prod.norm_def]; exact max_le (by linarith [norm_nonneg p.2]) (by linarith [norm_nonneg p.1])

/-- Integrability of `kineticHeatSymbol` on $V \times V$ for $\alpha > 0$ and $t > 0$. -/
theorem integrable_kineticHeatSymbol {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    Integrable (fun p : V × V ↦ kineticHeatSymbol α t p.1 p.2) volume := by
  simpa using integrable_one_add_norm_pow_mul_kineticHeatSymbol (V := V) hα ht 0

/-- Degeneracy at $t = 0$: when $\dim_{\mathbb{R}} V \ge 1$, $m_{0,\alpha}(\xi, \eta) \equiv 1$ is
not integrable on $V \times V$. -/
theorem not_integrable_kineticHeatSymbol_zero [Nontrivial V] (α : ℝ) :
    ¬ Integrable (fun p : V × V ↦ kineticHeatSymbol α 0 p.1 p.2) volume := by
  intro hint; simp only [kineticHeatSymbol_zero_time, Measure.volume_eq_prod] at hint
  have h1 : Integrable (fun _ : V ↦ (1 : ℝ)) volume :=
    hint.of_comp_fst (Measure.measure_univ_ne_zero.mp
      (isOpen_univ.measure_pos volume Set.univ_nonempty).ne')
  rw [MeasureTheory.integrable_fun_norm_addHaar (μ := volume) (f := fun _ : ℝ ↦ (1 : ℝ))] at h1
  exact not_integrableOn_Ioi_rpow ((Module.finrank ℝ V - 1 : ℕ) : ℝ)
    (h1.congr_fun (fun _ _ ↦ by simp [Real.rpow_natCast]) measurableSet_Ioi)
end SymbolIntegrability

section HeatKernelAux
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
/-- Continuous bilinear pairing $L((\xi, \eta), (x, v)) = -(\langle x, \xi\rangle +
\langle v, \eta\rangle)$ linking `kineticHeatKernelComplex` to `VectorFourier.fourierIntegral`. -/
def negProdInnerCLM : (V × V) →L[ℝ] (V × V) →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun p ↦
        { toFun := fun q ↦ -(⟪q.1, p.1⟫_ℝ + ⟪q.2, p.2⟫_ℝ)
          map_add' := fun _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, inner_add_left]; ring
          map_smul' := fun _ _ ↦ by
            simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_left, RCLike.conj_to_real,
              RingHom.id_apply, smul_eq_mul]; ring }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, inner_add_right, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.add_apply]; ring
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_right, RingHom.id_apply,
          LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul]; ring }
    2 fun p q ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, abs_neg]
      calc |⟪q.1, p.1⟫_ℝ + ⟪q.2, p.2⟫_ℝ|
          ≤ ‖q.1‖ * ‖p.1‖ + ‖q.2‖ * ‖p.2‖ := (abs_add_le _ _).trans
              (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))
        _ ≤ ‖q‖ * ‖p‖ + ‖q‖ * ‖p‖ := add_le_add
              (mul_le_mul (norm_fst_le q) (norm_fst_le p) (norm_nonneg _) (norm_nonneg _))
              (mul_le_mul (norm_snd_le q) (norm_snd_le p) (norm_nonneg _) (norm_nonneg _))
        _ = 2 * ‖p‖ * ‖q‖ := by ring

@[simp, grind =] theorem negProdInnerCLM_apply (p q : V × V) :
    negProdInnerCLM p q = -(⟪q.1, p.1⟫_ℝ + ⟪q.2, p.2⟫_ℝ) := by rfl
end HeatKernelAux

section HeatKernel
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
/-- Complex oscillatory Fourier integral $\widetilde{H}_{\alpha}(t, x, v)$ on $V \times V$. -/
def kineticHeatKernelComplex (α t : ℝ) (x v : V) : ℂ :=
  ∫ p : V × V, Complex.exp (2 * Real.pi * Complex.I * ((⟪x, p.1⟫_ℝ + ⟪v, p.2⟫_ℝ : ℝ) : ℂ)) *
    (kineticHeatSymbol α t p.1 p.2 : ℂ)

theorem kineticHeatKernelComplex_def (α t : ℝ) (x v : V) :
    kineticHeatKernelComplex α t x v =
      ∫ p : V × V, Complex.exp (2 * Real.pi * Complex.I * ((⟪x, p.1⟫_ℝ + ⟪v, p.2⟫_ℝ : ℝ) : ℂ)) *
        (kineticHeatSymbol α t p.1 p.2 : ℂ) := by rfl

/-- Fractional kinetic heat kernel $H_{\alpha}(t, x, v) =
\mathrm{Re}\,\widetilde{H}_{\alpha}(t, x, v)$. -/
def kineticHeatKernel (α t : ℝ) (x v : V) : ℝ := (kineticHeatKernelComplex α t x v).re

theorem kineticHeatKernel_def (α t : ℝ) (x v : V) :
    kineticHeatKernel α t x v = (kineticHeatKernelComplex α t x v).re := by rfl

/-- Reflection symmetry $\widetilde{H}_{\alpha}(t, -x, -v) = \widetilde{H}_{\alpha}(t, x, v)$. -/
@[simp, grind =] theorem kineticHeatKernelComplex_neg (α t : ℝ) (x v : V) :
    kineticHeatKernelComplex α t (-x) (-v) = kineticHeatKernelComplex α t x v := by
  rw [kineticHeatKernelComplex_def, kineticHeatKernelComplex_def, Measure.volume_eq_prod]
  set e := LinearIsometryEquiv.neg ℝ (E := V)
  rw [← (e.measurePreserving.prod e.measurePreserving).integral_comp
    (e.toMeasurableEquiv.prodCongr e.toMeasurableEquiv).measurableEmbedding]
  exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by
    simp [e, inner_neg_left, inner_neg_right, kineticHeatSymbol_neg])

/-- Reality of `kineticHeatKernelComplex`: conjugation fixes $\widetilde{H}_{\alpha}(t, x, v)$. -/
theorem conj_kineticHeatKernelComplex (α t : ℝ) (x v : V) :
    starRingEnd ℂ (kineticHeatKernelComplex α t x v) = kineticHeatKernelComplex α t x v := by
  conv_lhs => rw [kineticHeatKernelComplex_def, ← integral_conj]
  have hcongr : (∫ p : V × V, starRingEnd ℂ
      (Complex.exp (2 * Real.pi * Complex.I * ((⟪x, p.1⟫_ℝ + ⟪v, p.2⟫_ℝ : ℝ) : ℂ)) *
        (kineticHeatSymbol α t p.1 p.2 : ℂ))) = kineticHeatKernelComplex α t (-x) (-v) := by
    rw [kineticHeatKernelComplex_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only; rw [map_mul, ← Complex.exp_conj, Complex.conj_ofReal]; congr 2
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, inner_neg_left]
    push_cast; ring
  rw [hcongr, kineticHeatKernelComplex_neg]

/-- The imaginary part of `kineticHeatKernelComplex` vanishes identically. -/
@[simp, grind =] theorem im_kineticHeatKernelComplex_eq_zero (α t : ℝ) (x v : V) :
    (kineticHeatKernelComplex α t x v).im = 0 :=
  Complex.conj_eq_iff_im.mp (conj_kineticHeatKernelComplex α t x v)

/-- Coercion identity `(kineticHeatKernel α t x v : ℂ) = kineticHeatKernelComplex α t x v`. -/
@[simp, grind =] theorem ofReal_kineticHeatKernel (α t : ℝ) (x v : V) :
    (kineticHeatKernel α t x v : ℂ) = kineticHeatKernelComplex α t x v :=
  Complex.ext rfl (by simp)

/-- Evenness $H_{\alpha}(t, -x, -v) = H_{\alpha}(t, x, v)$. -/
@[simp, grind =] theorem kineticHeatKernel_neg (α t : ℝ) (x v : V) :
    kineticHeatKernel α t (-x) (-v) = kineticHeatKernel α t x v := by
  rw [kineticHeatKernel_def, kineticHeatKernel_def, kineticHeatKernelComplex_neg]

/-- Origin formula
$H_{\alpha}(t, 0, 0) = \int_{V \times V} m_{t,\alpha}(\xi, \eta)\,d(\xi, \eta)$. -/
theorem kineticHeatKernel_zero (α t : ℝ) :
    kineticHeatKernel α t (0 : V) (0 : V) = ∫ p : V × V, kineticHeatSymbol α t p.1 p.2 := by
  rw [kineticHeatKernel_def, kineticHeatKernelComplex_def]
  simp only [inner_zero_left, add_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  have heq : (∫ p : V × V, (kineticHeatSymbol α t p.1 p.2 : ℂ)) =
      ((∫ p : V × V, kineticHeatSymbol α t p.1 p.2 : ℝ) : ℂ) :=
    Complex.ofRealLI.integral_comp_comm _
  rw [heq, Complex.ofReal_re]

private theorem integrable_oscillatory_kineticHeatSymbol
    {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (x v : V) :
    Integrable (fun p : V × V ↦
      Complex.exp (2 * Real.pi * Complex.I * ((⟪x, p.1⟫_ℝ + ⟪v, p.2⟫_ℝ : ℝ) : ℂ)) *
        (kineticHeatSymbol α t p.1 p.2 : ℂ)) volume := by
  have hphase : Continuous (fun p : V × V ↦ ((⟪x, p.1⟫_ℝ + ⟪v, p.2⟫_ℝ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      ((continuous_const.inner continuous_fst).add (continuous_const.inner continuous_snd))
  refine (integrable_kineticHeatSymbol (V := V) hα ht).mono'
    (((Complex.continuous_exp.comp (continuous_const.mul hphase)).mul
      (Complex.continuous_ofReal.comp
        (continuous_kineticHeatSymbol hα.le t))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [norm_mul, show 2 * Real.pi * Complex.I * ((⟪x, p.1⟫_ℝ + ⟪v, p.2⟫_ℝ : ℝ) : ℂ) =
      (((2 * Real.pi * (⟪x, p.1⟫_ℝ + ⟪v, p.2⟫_ℝ) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (kineticHeatSymbol_pos α t p.1 p.2).le]

/-- **Anisotropic scaling of `kineticHeatKernel`.** -/
theorem kineticHeatKernel_scaling {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (x v : V) :
    kineticHeatKernel α t x v =
      t ^ (-(Module.finrank ℝ V : ℝ) - 2 * (Module.finrank ℝ V : ℝ) / α) *
        kineticHeatKernel α 1 (t ^ (-1 - 1 / α) • x) (t ^ (-(1 / α)) • v) := by
  suffices hc : kineticHeatKernelComplex α t x v =
      ((t ^ (-(Module.finrank ℝ V : ℝ) - 2 * (Module.finrank ℝ V : ℝ) / α) : ℝ) : ℂ) *
        kineticHeatKernelComplex α 1 (t ^ (-1 - 1 / α) • x) (t ^ (-(1 / α)) • v) by
    rw [kineticHeatKernel_def, kineticHeatKernel_def, hc, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  set d : ℕ := Module.finrank ℝ V
  set r₁ : ℝ := t ^ (-1 - 1 / α); set r₂ : ℝ := t ^ (-(1 / α))
  have hr₁ : 0 < r₁ := Real.rpow_pos_of_pos ht _; have hr₂ : 0 < r₂ := Real.rpow_pos_of_pos ht _
  have hint_t := integrable_oscillatory_kineticHeatSymbol hα ht x v
  have hint_1 := integrable_oscillatory_kineticHeatSymbol hα zero_lt_one (r₁ • x) (r₂ • v)
  rw [kineticHeatKernelComplex_def, kineticHeatKernelComplex_def, Measure.volume_eq_prod,
    MeasureTheory.integral_prod _ (by rwa [← Measure.volume_eq_prod]),
    MeasureTheory.integral_prod _ (by rwa [← Measure.volume_eq_prod])]
  have hinner : ∀ ξ : V,
      (∫ η : V, Complex.exp (2 * Real.pi * Complex.I * ((⟪x, ξ⟫_ℝ + ⟪v, η⟫_ℝ : ℝ) : ℂ)) *
        (kineticHeatSymbol α t ξ η : ℂ)) =
      (r₂ ^ d : ℝ) • ∫ η' : V,
        Complex.exp (2 * Real.pi * Complex.I * ((⟪x, ξ⟫_ℝ + ⟪r₂ • v, η'⟫_ℝ : ℝ) : ℂ)) *
          (kineticHeatSymbol α t ξ (r₂ • η') : ℂ) := fun ξ ↦ by
    set H : V → ℂ := fun η ↦
      Complex.exp (2 * Real.pi * Complex.I * ((⟪x, ξ⟫_ℝ + ⟪v, η⟫_ℝ : ℝ) : ℂ)) *
        (kineticHeatSymbol α t ξ η : ℂ)
    calc (∫ η : V, H η) = (r₂ ^ d : ℝ) • ((r₂ ^ d)⁻¹ • ∫ η : V, H η) := by
          rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero d hr₂.ne'), one_smul]
      _ = (r₂ ^ d : ℝ) • ∫ η' : V, H (r₂ • η') := by
          rw [← MeasureTheory.Measure.integral_comp_smul_of_nonneg
            (μ := volume) H r₂ (hR := hr₂.le)]
      _ = _ := by
          congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun η' ↦ ?_)
          dsimp only [H]; rw [inner_smul_right, inner_smul_left, RCLike.conj_to_real]
  simp_rw [hinner, integral_smul]
  set G : V → ℂ := fun ξ ↦ ∫ η' : V,
    Complex.exp (2 * Real.pi * Complex.I * ((⟪x, ξ⟫_ℝ + ⟪r₂ • v, η'⟫_ℝ : ℝ) : ℂ)) *
      (kineticHeatSymbol α t ξ (r₂ • η') : ℂ)
  have hG_smul : ∀ ξ' : V, G (r₁ • ξ') = ∫ η' : V,
      Complex.exp (2 * Real.pi * Complex.I * ((⟪r₁ • x, ξ'⟫_ℝ + ⟪r₂ • v, η'⟫_ℝ : ℝ) : ℂ)) *
        (kineticHeatSymbol α 1 ξ' η' : ℂ) := fun ξ' ↦ by
    dsimp [G]; refine integral_congr_ae (Filter.Eventually.of_forall fun η' ↦ ?_)
    dsimp only [r₁, r₂]
    rw [inner_smul_right, show t ^ (-1 - 1 / α) * ⟪x, ξ'⟫_ℝ = ⟪t ^ (-1 - 1 / α) • x, ξ'⟫_ℝ by
      rw [inner_smul_left, RCLike.conj_to_real], kineticHeatSymbol_scaling_unit hα ht]
  have hjac : (r₂ ^ d : ℝ) * (r₁ ^ d : ℝ) = t ^ (-(d : ℝ) - 2 * (d : ℝ) / α) := by
    dsimp [r₁, r₂]
    rw [← Real.rpow_natCast _ d, ← Real.rpow_natCast _ d, ← Real.rpow_mul ht.le,
      ← Real.rpow_mul ht.le, ← Real.rpow_add ht]; congr 1; ring
  calc (r₂ ^ d : ℝ) • ∫ ξ : V, G ξ
      = (r₂ ^ d : ℝ) • ((r₁ ^ d : ℝ) • ((r₁ ^ d)⁻¹ • ∫ ξ : V, G ξ)) := by
          rw [smul_smul (r₁ ^ d) (r₁ ^ d)⁻¹, mul_inv_cancel₀ (pow_ne_zero d hr₁.ne'), one_smul]
    _ = ((r₂ ^ d : ℝ) * (r₁ ^ d : ℝ)) • ∫ ξ' : V, G (r₁ • ξ') := by
          rw [← MeasureTheory.Measure.integral_comp_smul_of_nonneg
            (μ := volume) G r₁ (hR := hr₁.le), smul_smul]
    _ = ((t ^ (-(d : ℝ) - 2 * (d : ℝ) / α) : ℝ) : ℂ) * ∫ ξ' : V, G (r₁ • ξ') := by
          rw [hjac, Complex.real_smul]
    _ = _ := by simp_rw [hG_smul]

/-- Representation of `kineticHeatKernelComplex` via `VectorFourier.fourierIntegral`. -/
theorem kineticHeatKernelComplex_eq_fourierIntegral (α t : ℝ) :
    (fun q : V × V ↦ kineticHeatKernelComplex α t q.1 q.2) =
      VectorFourier.fourierIntegral Real.fourierChar volume
        (negProdInnerCLM (V := V)).toLinearMap₁₂
        (fun p : V × V ↦ (kineticHeatSymbol α t p.1 p.2 : ℂ)) := by
  ext q; rw [kineticHeatKernelComplex_def, Real.vector_fourierIntegral_eq_integral_exp_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_); dsimp only
  have harg : -2 * Real.pi * ((negProdInnerCLM (V := V)).toLinearMap₁₂ p q) =
      2 * Real.pi * (⟪q.1, p.1⟫_ℝ + ⟪q.2, p.2⟫_ℝ) := by
    change -2 * Real.pi * negProdInnerCLM p q = _; rw [negProdInnerCLM_apply]; ring
  rw [harg, smul_eq_mul]; congr 1; push_cast; ring_nf

/-- $C^{\infty}$ smoothness of `kineticHeatKernelComplex` for $\alpha, t > 0$. -/
theorem contDiff_kineticHeatKernelComplex {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : V × V ↦ kineticHeatKernelComplex α t p.1 p.2) := by
  rw [kineticHeatKernelComplex_eq_fourierIntegral]
  refine VectorFourier.contDiff_fourierIntegral (negProdInnerCLM (V := V)) (N := ⊤) fun n _ ↦ ?_
  refine (integrable_norm_pow_mul_kineticHeatSymbol (V := V) hα ht n).congr
    (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only; rw [Complex.norm_real, Real.norm_of_nonneg (kineticHeatSymbol_pos α t p.1 p.2).le]

/-- **$C^{\infty}$ smoothness of `kineticHeatKernel`** on $V \times V$ for $\alpha, t > 0$. -/
theorem contDiff_kineticHeatKernel {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : V × V ↦ kineticHeatKernel α t p.1 p.2) :=
  Complex.reCLM.contDiff.comp (contDiff_kineticHeatKernelComplex hα ht)

/-- **Fourier-monomial representation of iterated derivatives of `kineticHeatKernel`.** -/
theorem iteratedFDeriv_kineticHeatKernel_eq
    {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (k : ℕ) (p : V × V) :
    iteratedFDeriv ℝ k (fun q : V × V ↦ kineticHeatKernel α t q.1 q.2) p =
      Complex.reCLM.compContinuousMultilinearMap
        (VectorFourier.fourierIntegral Real.fourierChar volume
          (negProdInnerCLM (V := V)).toLinearMap₁₂
          (fun v : V × V ↦ VectorFourier.fourierPowSMulRight (negProdInnerCLM (V := V))
            (fun r : V × V ↦ (kineticHeatSymbol α t r.1 r.2 : ℂ)) v k) p) := by
  set f : V × V → ℂ := fun r ↦ (kineticHeatSymbol α t r.1 r.2 : ℂ)
  set L := negProdInnerCLM (V := V)
  have hf_meas : AEStronglyMeasurable f volume :=
    (Complex.continuous_ofReal.comp (continuous_kineticHeatSymbol hα.le t)).aestronglyMeasurable
  have hf_mom : ∀ (n : ℕ), (n : ℕ∞) ≤ ⊤ → Integrable (fun v ↦ ‖v‖ ^ n * ‖f v‖) volume :=
    fun n _ ↦ (integrable_norm_pow_mul_kineticHeatSymbol (V := V) hα ht n).congr
      (Filter.Eventually.of_forall fun v ↦ by
        dsimp only [f]
        rw [Complex.norm_real, Real.norm_of_nonneg (kineticHeatSymbol_pos α t v.1 v.2).le])
  change iteratedFDeriv ℝ k (⇑Complex.reCLM ∘
    (fun q : V × V ↦ kineticHeatKernelComplex α t q.1 q.2)) p = _
  rw [Complex.reCLM.iteratedFDeriv_comp_left
    (contDiff_kineticHeatKernelComplex hα ht).contDiffAt
    (WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞) ≤ ⊤))]; congr 1
  have hiter :=
    congrFun (VectorFourier.iteratedFDeriv_fourierIntegral L hf_mom hf_meas (n := k) le_top) p
  rw [← kineticHeatKernelComplex_eq_fourierIntegral] at hiter; exact hiter

/-- **Uniform boundedness of all spatial-velocity derivatives of `kineticHeatKernel`.** -/
theorem exists_norm_iteratedFDeriv_kineticHeatKernel_le
    {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (k : ℕ) :
    ∃ C ≥ 0, ∀ p : V × V,
      ‖iteratedFDeriv ℝ k (fun q : V × V ↦ kineticHeatKernel α t q.1 q.2) p‖ ≤ C := by
  set g : V × V → (V × V) [×k]→L[ℝ] ℂ := fun v ↦
    VectorFourier.fourierPowSMulRight (negProdInnerCLM (V := V))
      (fun r : V × V ↦ (kineticHeatSymbol α t r.1 r.2 : ℂ)) v k
  refine ⟨‖Complex.reCLM‖ * ∫ v : V × V, ‖g v‖,
    mul_nonneg (norm_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _), fun p ↦ ?_⟩
  rw [iteratedFDeriv_kineticHeatKernel_eq hα ht k p]
  exact (Complex.reCLM.norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul_of_nonneg_left (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _)
      (norm_nonneg _))

/-- **Strict origin positivity of `kineticHeatKernel`** for $\alpha > 0$ and $t > 0$. -/
theorem kineticHeatKernel_zero_pos {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    0 < kineticHeatKernel α t (0 : V) (0 : V) := by
  have hsupp : Function.support (fun p : V × V ↦ kineticHeatSymbol α t p.1 p.2) = Set.univ :=
    Set.eq_univ_of_forall fun p ↦ (kineticHeatSymbol_pos α t p.1 p.2).ne'
  have hnn : 0 ≤ᵐ[volume] (fun p : V × V ↦ kineticHeatSymbol α t p.1 p.2) :=
    Filter.Eventually.of_forall fun p ↦ (kineticHeatSymbol_pos α t p.1 p.2).le
  rw [kineticHeatKernel_zero,
    MeasureTheory.integral_pos_iff_support_of_nonneg_ae hnn (integrable_kineticHeatSymbol hα ht),
    hsupp]
  exact isOpen_univ.measure_pos volume Set.univ_nonempty

/-- **Global pointwise upper bound and sharp origin decay of `kineticHeatKernel`.** -/
theorem abs_kineticHeatKernel_le_zero {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (x v : V) :
    |kineticHeatKernel α t x v| ≤ kineticHeatKernel α t (0 : V) (0 : V) ∧
      kineticHeatKernel α t (0 : V) (0 : V) = kineticHeatKernel α 1 (0 : V) (0 : V) *
        t ^ (-(Module.finrank ℝ V : ℝ) - 2 * (Module.finrank ℝ V : ℝ) / α) := by
  refine ⟨?_, by
    have hsc := kineticHeatKernel_scaling hα ht (0 : V) (0 : V); simp at hsc; linarith⟩
  rw [kineticHeatKernel_def, kineticHeatKernel_zero]
  have hfeq := congrFun (kineticHeatKernelComplex_eq_fourierIntegral (V := V) α t) (x, v)
  calc |(kineticHeatKernelComplex α t x v).re|
      ≤ ‖kineticHeatKernelComplex α t x v‖ := Complex.abs_re_le_norm _
    _ ≤ ∫ p : V × V, ‖(kineticHeatSymbol α t p.1 p.2 : ℂ)‖ := by
        rw [hfeq]; exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
    _ = ∫ p : V × V, kineticHeatSymbol α t p.1 p.2 :=
        integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by
          dsimp only
          rw [Complex.norm_real, Real.norm_of_nonneg (kineticHeatSymbol_pos _ _ _ _).le])
end HeatKernel

section KolmogorovGaussian
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
/-- **Classical $\alpha = 2$ Kolmogorov Gaussian closed form** on $V \times V$ ($t > 0$). -/
theorem kineticHeatKernel_two_eq {t : ℝ} (ht : 0 < t) (x v : V) :
    kineticHeatKernel 2 t x v =
      (Real.sqrt 3 / (2 * Real.pi * t ^ 2)) ^ (Module.finrank ℝ V) *
        Real.exp (-(3 / t ^ 3) * ‖x + (t / 2) • v‖ ^ 2 - ‖v‖ ^ 2 / (4 * t)) := by
  set d : ℕ := Module.finrank ℝ V; set w : V := x + (t / 2) • v
  suffices hc : kineticHeatKernelComplex 2 t x v =
      (((Real.sqrt 3 / (2 * Real.pi * t ^ 2)) ^ d *
        Real.exp (-(3 / t ^ 3) * ‖w‖ ^ 2 - ‖v‖ ^ 2 / (4 * t)) : ℝ) : ℂ) by
    rw [kineticHeatKernel_def, hc, Complex.ofReal_re]
  have hint := integrable_oscillatory_kineticHeatSymbol zero_lt_two ht x v
  rw [kineticHeatKernelComplex_def, Measure.volume_eq_prod,
    MeasureTheory.integral_prod _ (by rwa [← Measure.volume_eq_prod])]
  set b₁ : ℝ := Real.pi ^ 2 * t ^ 3 / 3; set b₂ : ℝ := 4 * Real.pi ^ 2 * t
  have hb₁ : 0 < b₁ := by positivity
  have hb₂ : 0 < b₂ := by positivity
  have hd_cast : ((Module.finrank ℝ V : ℂ) / 2) = (((d : ℝ) / 2 : ℝ) : ℂ) := by
    dsimp [d]; push_cast; rfl
  have hinner : ∀ ξ : V,
      (∫ η : V, Complex.exp (2 * Real.pi * Complex.I * ((⟪x, ξ⟫_ℝ + ⟪v, η⟫_ℝ : ℝ) : ℂ)) *
        (kineticHeatSymbol 2 t ξ η : ℂ)) =
      Complex.exp (-(b₁ : ℂ) * (‖ξ‖ : ℂ) ^ 2 + (2 * Real.pi * Complex.I) * (⟪w, ξ⟫_ℝ : ℂ)) *
        (((1 / (4 * Real.pi * t)) ^ ((d : ℝ) / 2) * Real.exp (-(‖v‖ ^ 2 / (4 * t))) : ℝ) : ℂ) :=
    fun ξ ↦ by
      rw [← MeasureTheory.integral_add_right_eq_self _ ((t / 2) • ξ)]
      have hfactor : ∀ u : V,
          Complex.exp (2 * Real.pi * Complex.I *
              ((⟪x, ξ⟫_ℝ + ⟪v, u + (t / 2) • ξ⟫_ℝ : ℝ) : ℂ)) *
            (kineticHeatSymbol 2 t ξ (u + (t / 2) • ξ) : ℂ) =
          Complex.exp (-(b₁ : ℂ) * (‖ξ‖ : ℂ) ^ 2 + (2 * Real.pi * Complex.I) * (⟪w, ξ⟫_ℝ : ℂ)) *
            Complex.exp (-(b₂ : ℂ) * (‖u‖ : ℂ) ^ 2 +
              (2 * Real.pi * Complex.I) * (⟪v, u⟫_ℝ : ℂ)) := fun u ↦ by
        rw [kineticHeatSymbol_def, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        have hsym := kineticFourierSymbol_two_eq t ((2 * Real.pi) • ξ)
          ((2 * Real.pi) • (u + (t / 2) • ξ))
        rw [show (2 * Real.pi) • (u + (t / 2) • ξ) - (t / 2) • ((2 * Real.pi) • ξ) =
            (2 * Real.pi) • u by module, norm_smul, norm_smul,
          Real.norm_of_nonneg Real.two_pi_pos.le] at hsym
        have hph : ⟪x, ξ⟫_ℝ + ⟪v, u + (t / 2) • ξ⟫_ℝ = ⟪w, ξ⟫_ℝ + ⟪v, u⟫_ℝ := by
          dsimp [w]
          rw [inner_add_right, inner_smul_right, inner_add_left, inner_smul_left,
            RCLike.conj_to_real]; ring
        rw [hsym, hph]; dsimp [b₁, b₂]; push_cast; ring
      simp_rw [hfactor]; rw [integral_const_mul]; congr 1
      rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := V) (b := (b₂ : ℂ))
        (by rw [Complex.ofReal_re]; exact hb₂) (2 * Real.pi * Complex.I) v]
      have hdiv : (Real.pi : ℂ) / (b₂ : ℂ) = ((1 / (4 * Real.pi * t) : ℝ) : ℂ) := by
        dsimp [b₂]; push_cast; field_simp [Real.pi_ne_zero, ht.ne']
      have hexp_arg : (2 * Real.pi * Complex.I) ^ 2 * (‖v‖ : ℂ) ^ 2 / (4 * (b₂ : ℂ)) =
          ((-(‖v‖ ^ 2 / (4 * t)) : ℝ) : ℂ) := by
        dsimp [b₂]; push_cast; rw [mul_pow, Complex.I_sq]
        field_simp [Real.pi_ne_zero, ht.ne']; ring
      rw [hdiv, hd_cast, ← Complex.ofReal_cpow (by positivity), hexp_arg, ← Complex.ofReal_exp,
        Complex.ofReal_mul]
  simp_rw [hinner]; rw [integral_mul_const]
  rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := V) (b := (b₁ : ℂ))
    (by rw [Complex.ofReal_re]; exact hb₁) (2 * Real.pi * Complex.I) w]
  have hdiv₁ : (Real.pi : ℂ) / (b₁ : ℂ) = ((3 / (Real.pi * t ^ 3) : ℝ) : ℂ) := by
    dsimp [b₁]; push_cast; field_simp [Real.pi_ne_zero, ht.ne']
  have hexp_arg₁ : (2 * Real.pi * Complex.I) ^ 2 * (‖w‖ : ℂ) ^ 2 / (4 * (b₁ : ℂ)) =
      ((-(3 / t ^ 3) * ‖w‖ ^ 2 : ℝ) : ℂ) := by
    dsimp [b₁]; push_cast; rw [mul_pow, Complex.I_sq]; field_simp [Real.pi_ne_zero, ht.ne']; ring
  rw [hdiv₁, hd_cast, ← Complex.ofReal_cpow (by positivity), hexp_arg₁, ← Complex.ofReal_exp,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
  have hpref : (3 / (Real.pi * t ^ 3)) ^ ((d : ℝ) / 2) *
      (1 / (4 * Real.pi * t)) ^ ((d : ℝ) / 2) = (Real.sqrt 3 / (2 * Real.pi * t ^ 2)) ^ d := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      show (3 / (Real.pi * t ^ 3)) * (1 / (4 * Real.pi * t)) =
        (Real.sqrt 3 / (2 * Real.pi * t ^ 2)) ^ 2 by
          rw [div_pow, Real.sq_sqrt (by norm_num)]; field_simp [Real.pi_ne_zero, ht.ne']; ring,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
      show (2 : ℕ) * ((d : ℝ) / 2) = (d : ℝ) by push_cast; ring, Real.rpow_natCast]
  calc (3 / (Real.pi * t ^ 3)) ^ ((d : ℝ) / 2) * Real.exp (-(3 / t ^ 3) * ‖w‖ ^ 2) *
        ((1 / (4 * Real.pi * t)) ^ ((d : ℝ) / 2) * Real.exp (-(‖v‖ ^ 2 / (4 * t))))
      = ((3 / (Real.pi * t ^ 3)) ^ ((d : ℝ) / 2) * (1 / (4 * Real.pi * t)) ^ ((d : ℝ) / 2)) *
          (Real.exp (-(3 / t ^ 3) * ‖w‖ ^ 2) * Real.exp (-(‖v‖ ^ 2 / (4 * t)))) := by ring
    _ = _ := by rw [hpref, ← Real.exp_add]; ring_nf

/-- Strict global positivity $H_2(t, x, v) > 0$ for $t > 0$ and all $(x, v) \in V \times V$. -/
theorem kineticHeatKernel_two_pos {t : ℝ} (ht : 0 < t) (x v : V) :
    0 < kineticHeatKernel 2 t x v := by rw [kineticHeatKernel_two_eq ht]; positivity

private theorem integrable_rexp_neg_mul_norm_sq {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : V ↦ Real.exp (-b * ‖x‖ ^ 2)) volume :=
  (integrable_norm_pow_exp_neg_rpow (V := V) 0 zero_lt_two hb).congr
    (Filter.Eventually.of_forall fun _ ↦ by simp)

private theorem integral_slice_kineticHeatKernel_two {t : ℝ} (ht : 0 < t) (v : V) :
    (∫ x : V, kineticHeatKernel 2 t x v) =
      (Real.sqrt 3 / (2 * Real.pi * t ^ 2)) ^ (Module.finrank ℝ V) *
        (Real.pi / (3 / t ^ 3)) ^ ((Module.finrank ℝ V : ℝ) / 2) *
        Real.exp (-(1 / (4 * t)) * ‖v‖ ^ 2) := by
  set d : ℕ := Module.finrank ℝ V; simp_rw [kineticHeatKernel_two_eq ht]
  rw [← MeasureTheory.integral_add_right_eq_self _ (-((t / 2) • v))]
  have hcongr :
      (∫ y : V, (Real.sqrt 3 / (2 * Real.pi * t ^ 2)) ^ d *
        Real.exp (-(3 / t ^ 3) * ‖y + -((t / 2) • v) + (t / 2) • v‖ ^ 2 - ‖v‖ ^ 2 / (4 * t))) =
      ∫ y : V, ((Real.sqrt 3 / (2 * Real.pi * t ^ 2)) ^ d * Real.exp (-(1 / (4 * t)) * ‖v‖ ^ 2)) *
        Real.exp (-(3 / t ^ 3) * ‖y‖ ^ 2) :=
    integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
      dsimp only; rw [show y + -((t / 2) • v) + (t / 2) • v = y by abel, sub_eq_add_neg,
        Real.exp_add]; ring_nf)
  rw [hcongr, integral_const_mul,
    GaussianFourier.integral_rexp_neg_mul_sq_norm (V := V) (by positivity)]; ring

/-- Integrability of $(x, v) \mapsto H_2(t, x, v)$ on $V \times V$ for $t > 0$. -/
theorem integrable_kineticHeatKernel_two {t : ℝ} (ht : 0 < t) :
    Integrable (fun p : V × V ↦ kineticHeatKernel 2 t p.1 p.2) volume := by
  have hmeas : AEStronglyMeasurable
      (fun p : V × V ↦ kineticHeatKernel 2 t p.1 p.2) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (contDiff_kineticHeatKernel zero_lt_two ht).continuous.aestronglyMeasurable
  rw [Measure.volume_eq_prod]
  refine (MeasureTheory.integrable_prod_iff' hmeas).mpr
    ⟨Filter.Eventually.of_forall fun v ↦ ?_, ?_⟩
  · refine ((integrable_rexp_neg_mul_norm_sq (V := V) (show 0 < 3 / t ^ 3 by positivity))
      |>.comp_add_right ((t / 2) • v) |>.const_mul
        ((Real.sqrt 3 / (2 * Real.pi * t ^ 2)) ^ (Module.finrank ℝ V) *
          Real.exp (-(‖v‖ ^ 2 / (4 * t))))).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp; rw [kineticHeatKernel_two_eq ht, sub_eq_add_neg, Real.exp_add]; ring
  · refine ((integrable_rexp_neg_mul_norm_sq (V := V)
      (show 0 < 1 / (4 * t) by positivity)).const_mul
      ((Real.sqrt 3 / (2 * Real.pi * t ^ 2)) ^ (Module.finrank ℝ V) *
        (Real.pi / (3 / t ^ 3)) ^ ((Module.finrank ℝ V : ℝ) / 2))).congr
      (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only
    rw [integral_congr_ae (Filter.Eventually.of_forall fun x ↦
      Real.norm_of_nonneg (kineticHeatKernel_two_pos ht x v).le),
      integral_slice_kineticHeatKernel_two ht v]

/-- **Unit total mass of the $\alpha = 2$ Kolmogorov Gaussian kernel** on $V \times V$. -/
theorem integral_kineticHeatKernel_two {t : ℝ} (ht : 0 < t) :
    (∫ p : V × V, kineticHeatKernel 2 t p.1 p.2) = 1 := by
  set d : ℕ := Module.finrank ℝ V
  have hint := integrable_kineticHeatKernel_two (V := V) ht
  rw [Measure.volume_eq_prod,
    MeasureTheory.integral_prod_symm _ (by rwa [← Measure.volume_eq_prod])]
  simp_rw [integral_slice_kineticHeatKernel_two ht]
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (V := V) (by positivity)]
  have hprod : (Real.pi / (3 / t ^ 3)) ^ ((d : ℝ) / 2) *
      (Real.pi / (1 / (4 * t))) ^ ((d : ℝ) / 2) = (2 * Real.pi * t ^ 2 / Real.sqrt 3) ^ d := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      show (Real.pi / (3 / t ^ 3)) * (Real.pi / (1 / (4 * t))) =
        (2 * Real.pi * t ^ 2 / Real.sqrt 3) ^ 2 by
          rw [div_pow, Real.sq_sqrt (by norm_num)]; field_simp [ht.ne']; ring,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
      show (2 : ℕ) * ((d : ℝ) / 2) = (d : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [mul_assoc, hprod, ← mul_pow, show Real.sqrt 3 / (2 * Real.pi * t ^ 2) *
    (2 * Real.pi * t ^ 2 / Real.sqrt 3) = 1 by
      field_simp [Real.pi_ne_zero, ht.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'],
    one_pow]
end KolmogorovGaussian

section FractionalLaplacianInterpolation
/-- Normalization constant $c_{d,\gamma}$ for the singular-integral fractional Laplacian
$\Lambda^{\gamma}$ in dimension $d$. -/
def fracLaplacianConst (d : ℕ) (γ : ℝ) : ℝ :=
  γ * (2 : ℝ) ^ (γ - 1) * Real.Gamma (((d : ℝ) + γ) / 2) /
    (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (1 - γ / 2))

theorem fracLaplacianConst_def (d : ℕ) (γ : ℝ) :
    fracLaplacianConst d γ = γ * (2 : ℝ) ^ (γ - 1) * Real.Gamma (((d : ℝ) + γ) / 2) /
      (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (1 - γ / 2)) := by rfl

/-- Strict positivity $c_{d,\gamma} > 0$ for $\gamma \in (0, 2)$. -/
theorem fracLaplacianConst_pos (d : ℕ) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₂ : γ < 2) :
    0 < fracLaplacianConst d γ := by
  rw [fracLaplacianConst_def]
  have hg₁ := Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) d] :
    0 < ((d : ℝ) + γ) / 2)
  have hg₂ : 0 < Real.Gamma (1 - γ / 2) := Real.Gamma_pos_of_pos (by linarith)
  positivity

/-- Explicit constant $C_{d,\gamma}$ in the $L^1$ fractional Gagliardo--Nirenberg interpolation
inequality. -/
def fracLaplacianInterpConst (d : ℕ) (γ : ℝ) : ℝ :=
  fracLaplacianConst d γ * (2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2)) *
    ((1 - γ)⁻¹ + 2 * γ⁻¹)

theorem fracLaplacianInterpConst_def (d : ℕ) (γ : ℝ) :
    fracLaplacianInterpConst d γ =
      fracLaplacianConst d γ * (2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2)) *
        ((1 - γ)⁻¹ + 2 * γ⁻¹) := by rfl

private def sphereArea (d : ℕ) : ℝ := 2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2)

private theorem sphereArea_pos {d : ℕ} (hd : 0 < d) : 0 < sphereArea d := by
  have hgd := Real.Gamma_pos_of_pos (div_pos (Nat.cast_pos.mpr hd) zero_lt_two)
  dsimp [sphereArea]; positivity

/-- Strict positivity $C_{d,\gamma} > 0$ for $d \ge 1$ and $\gamma \in (0, 1)$. -/
theorem fracLaplacianInterpConst_pos {d : ℕ} (hd : 0 < d) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    0 < fracLaplacianInterpConst d γ := by
  rw [fracLaplacianInterpConst_def]
  have hc := fracLaplacianConst_pos d hγ₀ (by linarith)
  have hs : 0 < 2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) := sphereArea_pos hd
  have hsum : 0 < (1 - γ)⁻¹ + 2 * γ⁻¹ :=
    add_pos (inv_pos.mpr (sub_pos.mpr hγ₁)) (mul_pos zero_lt_two (inv_pos.mpr hγ₀))
  positivity

/-- Nonnegativity $C_{d,\gamma} \ge 0$ for all $d \in \mathbb{N}$ and $\gamma \in (0, 1)$. -/
theorem fracLaplacianInterpConst_nonneg (d : ℕ) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    0 ≤ fracLaplacianInterpConst d γ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [fracLaplacianInterpConst_def, Real.Gamma_zero]
  · exact (fracLaplacianInterpConst_pos hd hγ₀ hγ₁).le
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
/-- Singular-integral fractional Laplacian $\Lambda^{\gamma} u(x) =
c_{d,\gamma} \int_V \frac{u(x) - u(x - b)}{\|b\|^{d + \gamma}}\,db$ on $V$. -/
def singularFracLaplacian (γ : ℝ) (u : V → ℝ) (x : V) : ℝ :=
  fracLaplacianConst (Module.finrank ℝ V) γ *
    ∫ b : V, (u x - u (x - b)) / ‖b‖ ^ ((Module.finrank ℝ V : ℝ) + γ)

theorem singularFracLaplacian_def (γ : ℝ) (u : V → ℝ) (x : V) :
    singularFracLaplacian γ u x = fracLaplacianConst (Module.finrank ℝ V) γ *
      ∫ b : V, (u x - u (x - b)) / ‖b‖ ^ ((Module.finrank ℝ V : ℝ) + γ) := by rfl

@[simp, grind =] theorem singularFracLaplacian_zero (γ : ℝ) (x : V) :
    singularFracLaplacian γ (0 : V → ℝ) x = 0 := by simp [singularFracLaplacian]

private theorem finrank_mul_volume_unitBall_eq [Nontrivial V] :
    (Module.finrank ℝ V : ℝ) * (volume : Measure V).real (ball (0 : V) 1) =
      sphereArea (Module.finrank ℝ V) := by
  rw [← MeasureTheory.Measure.toSphere_real_apply_univ, Measure.real_def,
    TauCeti.toSphere_volume_apply_univ]
  exact ENNReal.toReal_ofReal (sphereArea_pos Module.finrank_pos).le

private theorem lintegral_norm_rpow_ball_eq [Nontrivial V] {γ r : ℝ} (hγ₁ : γ < 1) (hr : 0 < r) :
    (∫⁻ b : V in ball (0 : V) r, ENNReal.ofReal (‖b‖ ^ (1 - (Module.finrank ℝ V : ℝ) - γ))) =
      ENNReal.ofReal (sphereArea (Module.finrank ℝ V) * (r ^ (1 - γ) / (1 - γ))) := by
  set d : ℕ := Module.finrank ℝ V
  have hs : -(d : ℝ) < 1 - (d : ℝ) - γ := by linarith
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (TauCeti.integrableOn_norm_rpow_ball (E := V) (mu := volume) hs (R := r))
      (Filter.Eventually.of_forall fun b ↦ Real.rpow_nonneg (norm_nonneg b) _),
    TauCeti.integral_norm_rpow_ball (E := V) (mu := volume) hs hr.le,
    finrank_mul_volume_unitBall_eq]
  congr 2; rw [show (d : ℝ) + (1 - (d : ℝ) - γ) = 1 - γ by ring]

private theorem lintegral_norm_rpow_compl_ball_eq [Nontrivial V] {γ r : ℝ}
    (hγ₀ : 0 < γ) (hr : 0 < r) :
    (∫⁻ b : V in (ball (0 : V) r)ᶜ, ENNReal.ofReal (‖b‖ ^ (-(Module.finrank ℝ V : ℝ) - γ))) =
      ENNReal.ofReal (sphereArea (Module.finrank ℝ V) * (r ^ (-γ) / γ)) := by
  set d : ℕ := Module.finrank ℝ V; have hd : 1 ≤ d := Module.finrank_pos
  set g : ℝ → ℝ := (Ici r).indicator (fun y : ℝ ↦ y ^ (-(d : ℝ) - γ))
  have hIci_ae : (Ici r : Set ℝ) =ᵐ[volume] Ioi r := MeasureTheory.Ioi_ae_eq_Ici.symm
  have hg_rad : ∀ b : V, g ‖b‖ =
      ((ball (0 : V) r)ᶜ).indicator (fun b : V ↦ ‖b‖ ^ (-(d : ℝ) - γ)) b := fun b ↦ by
    by_cases hb : r ≤ ‖b‖
    · have hbc : b ∈ (ball (0 : V) r)ᶜ := by simp [hb]
      simp [g, hb, hbc]
    · have hbc : b ∉ (ball (0 : V) r)ᶜ := by simp; linarith
      simp [g, hb, hbc]
  have hIoi_eq : Ici r ∩ Ioi (0 : ℝ) = Ici r :=
    Set.inter_eq_self_of_subset_left (Ici_subset_Ioi.mpr hr)
  have hpow_eq : ∀ y ∈ Ioi r, y ^ (d - 1) • (y ^ (-(d : ℝ) - γ)) = y ^ (-1 - γ) := fun y hy ↦ by
    simp only [smul_eq_mul]
    rw [← Real.rpow_natCast y (d - 1), ← Real.rpow_add (hr.trans hy), Nat.cast_sub hd]
    congr 1; push_cast; ring
  have hind : (fun y : ℝ ↦ y ^ (d - 1) • g y) =
      (Ici r).indicator (fun y : ℝ ↦ y ^ (d - 1) • y ^ (-(d : ℝ) - γ)) := by
    ext y; by_cases hy : y ∈ Ici r <;> simp [g, hy]
  have h1d_int : IntegrableOn (fun y : ℝ ↦ y ^ (d - 1) • g y) (Ioi 0) volume := by
    rw [hind, MeasureTheory.integrableOn_indicator_iff measurableSet_Ici.nullMeasurableSet,
      hIoi_eq, integrableOn_congr_set_ae hIci_ae]
    exact (integrableOn_Ioi_rpow_of_lt (by linarith : -1 - γ < -1) hr).congr_fun
      (fun y hy ↦ (hpow_eq y hy).symm) measurableSet_Ioi
  have hint_V : IntegrableOn (fun b : V ↦ ‖b‖ ^ (-(d : ℝ) - γ)) (ball (0 : V) r)ᶜ volume := by
    rw [← integrable_indicator_iff measurableSet_ball.compl]
    exact ((MeasureTheory.integrable_fun_norm_addHaar (μ := volume) (f := g)).mpr h1d_int).congr
      (Filter.Eventually.of_forall hg_rad)
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_V
      (Filter.Eventually.of_forall fun b ↦ Real.rpow_nonneg (norm_nonneg b) _),
    ← MeasureTheory.integral_indicator measurableSet_ball.compl,
    integral_congr_ae (Filter.Eventually.of_forall fun b ↦ (hg_rad b).symm),
    MeasureTheory.integral_fun_norm_addHaar (μ := volume) g]
  have h1d_val : (∫ y : ℝ in Ioi 0, y ^ (d - 1) • g y) = r ^ (-γ) / γ := by
    rw [hind, setIntegral_indicator measurableSet_Ici, inter_comm, hIoi_eq,
      setIntegral_congr_set hIci_ae, setIntegral_congr_fun measurableSet_Ioi hpow_eq,
      integral_Ioi_rpow_of_lt (by linarith : -1 - γ < -1) hr, show -1 - γ + 1 = -γ by ring]; ring
  rw [h1d_val, nsmul_eq_mul, smul_eq_mul, ← mul_assoc, finrank_mul_volume_unitBall_eq]

private theorem quasiMeasurePreserving_sub_volume :
    MeasureTheory.QuasiMeasurePreserving (fun p : V × V ↦ p.1 - p.2)
      (volume.prod volume) volume :=
  MeasureTheory.Measure.quasiMeasurePreserving_snd.comp
    ((MeasureTheory.MeasurePreserving.skew_product (MeasureTheory.MeasurePreserving.id volume)
      (measurable_snd.sub measurable_fst)
      (Filter.Eventually.of_forall fun b ↦ MeasureTheory.map_sub_right_eq_self volume b)).comp
      MeasureTheory.Measure.measurePreserving_swap).quasiMeasurePreserving

private theorem integrable_and_norm_singularFracLaplacian_of_diff_bound
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {u : V → ℝ} (hu_int : Integrable u volume)
    {G : ℝ} (hG₀ : 0 ≤ G)
    (hdiff : ∀ b : V, (∫⁻ x : V, ‖u x - u (x - b)‖ₑ) ≤ ‖b‖ₑ * ENNReal.ofReal G) :
    Integrable (singularFracLaplacian γ u) volume ∧
      (∫ x : V, |singularFracLaplacian γ u x|) ≤
        fracLaplacianInterpConst (Module.finrank ℝ V) γ * (∫ x : V, |u x|) ^ (1 - γ) * G ^ γ := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · have hzero : singularFracLaplacian γ u = 0 := by
      ext x; rw [singularFracLaplacian_def]
      simp [fun b : V ↦ show u x - u (x - b) = 0 by rw [Subsingleton.elim (x - b) x, sub_self]]
    rw [hzero]; refine ⟨integrable_zero _ _ _, ?_⟩
    simp only [Pi.zero_apply, abs_zero, integral_zero]
    exact mul_nonneg (mul_nonneg (fracLaplacianInterpConst_nonneg _ hγ₀ hγ₁)
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) _)) (Real.rpow_nonneg hG₀ _)
  · set d : ℕ := Module.finrank ℝ V; have hd : 0 < d := Module.finrank_pos
    have hS_pos : 0 < sphereArea d := sphereArea_pos hd; have hS₀ : 0 ≤ sphereArea d := hS_pos.le
    set A : ℝ := ∫ x : V, |u x|; have hA₀ : 0 ≤ A := integral_nonneg fun _ ↦ abs_nonneg _
    set K : V × V → ℝ := fun p ↦ (u p.1 - u (p.1 - p.2)) / ‖p.2‖ ^ ((d : ℝ) + γ)
    have hK_meas : AEStronglyMeasurable K (volume.prod volume) :=
      (((hu_int.aestronglyMeasurable.comp_fst.sub
        (hu_int.aestronglyMeasurable.comp_quasiMeasurePreserving
          quasiMeasurePreserving_sub_volume)).aemeasurable.div
        (continuous_snd.norm.rpow_const fun _ ↦
          Or.inr (by positivity)).aemeasurable).aestronglyMeasurable)
    have hslice_pull : ∀ {b : V}, b ≠ 0 → (∫⁻ x : V, ‖K (x, b)‖ₑ) =
        (∫⁻ x : V, ‖u x - u (x - b)‖ₑ) * ENNReal.ofReal (‖b‖ ^ (-(d : ℝ) - γ)) := fun {b} hb ↦ by
      have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
      have hfac : ∀ x : V, ‖K (x, b)‖ₑ =
          ‖u x - u (x - b)‖ₑ * ENNReal.ofReal (‖b‖ ^ (-(d : ℝ) - γ)) := fun x ↦ by
        dsimp [K]
        rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_div,
          abs_of_pos (Real.rpow_pos_of_pos hb_pos _), div_eq_mul_inv,
          ← Real.rpow_neg hb_pos.le, show -((d : ℝ) + γ) = -(d : ℝ) - γ by ring,
          ENNReal.ofReal_mul (abs_nonneg _)]
      simp_rw [hfac]
      exact lintegral_mul_const'' _ ((hu_int.aestronglyMeasurable.sub
        (hu_int.comp_sub_right b).aestronglyMeasurable).aemeasurable.eNorm)
    have hlin_bound : ∀ {r : ℝ}, 0 < r → (∫⁻ p : V × V, ‖K p‖ₑ ∂(volume.prod volume)) ≤
        ENNReal.ofReal (sphereArea d * (r ^ (1 - γ) / (1 - γ) * G + 2 * (r ^ (-γ) / γ) * A)) :=
      fun {r} hr ↦ by
        rw [lintegral_prod_symm _ hK_meas.eNorm, ← lintegral_add_compl
          (fun b : V ↦ ∫⁻ x : V, ‖K (x, b)‖ₑ) (measurableSet_ball (x := (0 : V)) (ε := r))]
        have hnear : ∀ b : V, (∫⁻ x : V, ‖K (x, b)‖ₑ) ≤
            ENNReal.ofReal (G * ‖b‖ ^ (1 - (d : ℝ) - γ)) := fun b ↦ by
          rcases eq_or_ne b 0 with rfl | hb
          · simp [K]
          · have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
            rw [hslice_pull hb]
            calc _ ≤ (‖b‖ₑ * ENNReal.ofReal G) * ENNReal.ofReal (‖b‖ ^ (-(d : ℝ) - γ)) := by
                  gcongr; exact hdiff b
              _ = ENNReal.ofReal (G * ‖b‖ ^ (1 - (d : ℝ) - γ)) := by
                  rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg b),
                    ← ENNReal.ofReal_mul (by positivity)]; congr 1
                  rw [show ‖b‖ * G * ‖b‖ ^ (-(d : ℝ) - γ) =
                    G * (‖b‖ ^ (1 : ℝ) * ‖b‖ ^ (-(d : ℝ) - γ)) by rw [Real.rpow_one]; ring,
                    ← Real.rpow_add hb_pos]; congr 2; ring
        have hfar : ∀ b ∈ (ball (0 : V) r)ᶜ, (∫⁻ x : V, ‖K (x, b)‖ₑ) ≤
            ENNReal.ofReal (2 * A * ‖b‖ ^ (-(d : ℝ) - γ)) := fun b hb ↦ by
          have hrb : r ≤ ‖b‖ := by simpa using hb
          rw [hslice_pull (norm_pos_iff.mp (hr.trans_le hrb))]
          have h2A : (∫⁻ x : V, ‖u x - u (x - b)‖ₑ) ≤ ENNReal.ofReal (2 * A) := by
            calc _ ≤ ∫⁻ x : V, (‖u x‖ₑ + ‖u (x - b)‖ₑ) := lintegral_mono fun _ ↦ eNorm_sub_le
              _ = (∫⁻ x : V, ‖u x‖ₑ) + ∫⁻ x : V, ‖u (x - b)‖ₑ :=
                  lintegral_add_left' hu_int.aestronglyMeasurable.eNorm _
              _ = ENNReal.ofReal A + ENNReal.ofReal A := by
                  rw [MeasureTheory.lintegral_sub_right_eq_self (fun x ↦ ‖u x‖ₑ) b,
                    ← MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm hu_int]
                  simp [A, Real.norm_eq_abs]
              _ = ENNReal.ofReal (2 * A) := by rw [← ENNReal.ofReal_add hA₀ hA₀]; ring_nf
          calc (∫⁻ x : V, ‖u x - u (x - b)‖ₑ) * ENNReal.ofReal (‖b‖ ^ (-(d : ℝ) - γ))
              ≤ ENNReal.ofReal (2 * A) * ENNReal.ofReal (‖b‖ ^ (-(d : ℝ) - γ)) := by gcongr
            _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
        have hnear_int : (∫⁻ b : V in ball (0 : V) r, ∫⁻ x : V, ‖K (x, b)‖ₑ) ≤
            ENNReal.ofReal (G * (sphereArea d * (r ^ (1 - γ) / (1 - γ)))) := by
          calc _ ≤ ∫⁻ b : V in ball (0 : V) r, ENNReal.ofReal (G * ‖b‖ ^ (1 - (d : ℝ) - γ)) :=
                lintegral_mono hnear
            _ = ENNReal.ofReal G *
                  ∫⁻ b : V in ball (0 : V) r, ENNReal.ofReal (‖b‖ ^ (1 - (d : ℝ) - γ)) := by
                simp_rw [ENNReal.ofReal_mul hG₀]
                exact lintegral_const_mul _ (measurable_norm.pow_const _).ennreal_ofReal
            _ = _ := by rw [lintegral_norm_rpow_ball_eq hγ₁ hr, ← ENNReal.ofReal_mul hG₀]
        have hfar_int : (∫⁻ b : V in (ball (0 : V) r)ᶜ, ∫⁻ x : V, ‖K (x, b)‖ₑ) ≤
            ENNReal.ofReal (2 * A * (sphereArea d * (r ^ (-γ) / γ))) := by
          calc _ ≤ ∫⁻ b : V in (ball (0 : V) r)ᶜ, ENNReal.ofReal (2 * A * ‖b‖ ^ (-(d : ℝ) - γ)) :=
                setLIntegral_mono
                  (((measurable_norm.pow_const _).const_mul _).ennreal_ofReal) hfar
            _ = ENNReal.ofReal (2 * A) *
                  ∫⁻ b : V in (ball (0 : V) r)ᶜ, ENNReal.ofReal (‖b‖ ^ (-(d : ℝ) - γ)) := by
                simp_rw [ENNReal.ofReal_mul (mul_nonneg zero_le_two hA₀)]
                exact lintegral_const_mul _ (measurable_norm.pow_const _).ennreal_ofReal
            _ = _ := by rw [lintegral_norm_rpow_compl_ball_eq hγ₀ hr,
                ← ENNReal.ofReal_mul (mul_nonneg zero_le_two hA₀)]
        refine (add_le_add hnear_int hfar_int).trans_eq ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    have hK_int : Integrable K (volume.prod volume) :=
      ⟨hK_meas, lt_of_le_of_lt (hlin_bound zero_lt_one) ENNReal.ofReal_lt_top⟩
    refine ⟨(hK_int.integral_prod_left.const_mul (fracLaplacianConst d γ)).congr
      (Filter.Eventually.of_forall fun _ ↦ rfl), ?_⟩
    have hc_pos : 0 < fracLaplacianConst d γ := fracLaplacianConst_pos d hγ₀ (by linarith)
    set L : ℝ := ∫ x : V, |singularFracLaplacian γ u x|
    have hr_bound : ∀ {r : ℝ}, 0 < r → L ≤ fracLaplacianConst d γ * sphereArea d *
        (r ^ (1 - γ) / (1 - γ) * G + 2 * (r ^ (-γ) / γ) * A) := fun {r} hr ↦ by
      have hbase : (∫ x : V, |∫ b : V, K (x, b)|) ≤
          sphereArea d * (r ^ (1 - γ) / (1 - γ) * G + 2 * (r ^ (-γ) / γ) * A) := by
        calc _ ≤ ∫ x : V, ∫ b : V, ‖K (x, b)‖ :=
              integral_mono_ae hK_int.integral_prod_left.abs hK_int.integral_norm_prod_left
                (Filter.Eventually.of_forall fun x ↦ by
                  dsimp only; rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _)
          _ = ∫ p : V × V, ‖K p‖ ∂(volume.prod volume) :=
              (MeasureTheory.integral_prod _ hK_int.norm).symm
          _ = (∫⁻ p : V × V, ‖K p‖ₑ ∂(volume.prod volume)).toReal := by
              rw [← MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm hK_int,
                ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
          _ ≤ _ := by
              rw [← ENNReal.toReal_ofReal (show 0 ≤ sphereArea d *
                (r ^ (1 - γ) / (1 - γ) * G + 2 * (r ^ (-γ) / γ) * A) by positivity)]
              exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hlin_bound hr)
      have hpull : L = fracLaplacianConst d γ * ∫ x : V, |∫ b : V, K (x, b)| := by
        dsimp [L]
        rw [show (fun x : V ↦ |singularFracLaplacian γ u x|) =
          fun x ↦ fracLaplacianConst d γ * |∫ b : V, K (x, b)| by
            ext x; rw [singularFracLaplacian_def, abs_mul, abs_of_pos hc_pos],
          integral_const_mul]
      rw [hpull, mul_assoc]; exact mul_le_mul_of_nonneg_left hbase hc_pos.le
    rcases hA₀.eq_or_lt with hA0 | hA_pos
    · rw [← hA0, Real.zero_rpow (sub_ne_zero.mpr hγ₁.ne'), mul_zero, zero_mul]
      by_contra! hL; set B : ℝ := fracLaplacianConst d γ * sphereArea d * (G / (1 - γ))
      have hB₀ : 0 ≤ B := by positivity
      set r₀ : ℝ := (L / (2 * (B + 1))) ^ ((1 - γ)⁻¹)
      have hb := hr_bound (show 0 < r₀ from Real.rpow_pos_of_pos (by positivity) _)
      have hpow : r₀ ^ (1 - γ) = L / (2 * (B + 1)) := by
        dsimp [r₀]
        rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (sub_ne_zero.mpr hγ₁.ne'),
          Real.rpow_one]
      rw [← hA0, mul_zero, add_zero, show fracLaplacianConst d γ * sphereArea d *
        (r₀ ^ (1 - γ) / (1 - γ) * G) = B * r₀ ^ (1 - γ) by dsimp [B]; ring, hpow] at hb
      have hlt : B * (L / (2 * (B + 1))) < L := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
      linarith
    · rcases hG₀.eq_or_lt with hG0 | hG_pos
      · rw [← hG0, Real.zero_rpow hγ₀.ne', mul_zero]; by_contra! hL
        set B : ℝ := fracLaplacianConst d γ * sphereArea d * (2 * A / γ)
        have hB_pos : 0 < B := by positivity
        set r₀ : ℝ := (2 * B / L) ^ (γ⁻¹)
        have hb := hr_bound (show 0 < r₀ from Real.rpow_pos_of_pos (by positivity) _)
        have hpow : r₀ ^ (-γ) = L / (2 * B) := by
          dsimp [r₀]
          rw [← Real.rpow_mul (by positivity), show γ⁻¹ * -γ = -1 by field_simp [hγ₀.ne'],
            Real.rpow_neg_one, inv_div]
        rw [← hG0, mul_zero, zero_add, show fracLaplacianConst d γ * sphereArea d *
          (2 * (r₀ ^ (-γ) / γ) * A) = B * r₀ ^ (-γ) by dsimp [B]; ring, hpow,
          show B * (L / (2 * B)) = L / 2 by field_simp [hB_pos.ne']] at hb
        linarith
      · refine (hr_bound (div_pos hA_pos hG_pos)).trans_eq ?_
        have hr1 : (A / G) ^ (1 - γ) * G = A ^ (1 - γ) * G ^ γ := by
          rw [Real.div_rpow hA_pos.le hG_pos.le, div_eq_mul_inv, ← Real.rpow_neg hG_pos.le,
            mul_assoc, ← Real.rpow_add_one hG_pos.ne']; congr 2; ring
        have hr2 : (A / G) ^ (-γ) * A = A ^ (1 - γ) * G ^ γ := by
          rw [Real.div_rpow hA_pos.le hG_pos.le, div_eq_mul_inv, ← Real.rpow_neg hG_pos.le,
            neg_neg, mul_comm (A ^ (-γ)), mul_assoc, ← Real.rpow_add_one hA_pos.ne', mul_comm]
          congr 2; ring
        calc fracLaplacianConst d γ * sphereArea d *
              ((A / G) ^ (1 - γ) / (1 - γ) * G + 2 * ((A / G) ^ (-γ) / γ) * A)
            = fracLaplacianConst d γ * sphereArea d *
                ((1 - γ)⁻¹ * ((A / G) ^ (1 - γ) * G) + 2 * γ⁻¹ * ((A / G) ^ (-γ) * A)) := by ring
          _ = fracLaplacianInterpConst d γ * A ^ (1 - γ) * G ^ γ := by
                rw [hr1, hr2, fracLaplacianInterpConst_def]; dsimp [sphereArea, d]; ring

private theorem lintegral_sub_le_of_w1p_ae
    (U : TauCeti.W1p (volume : Measure V) ⊤ 1) {u : V → ℝ}
    (hU_val : (TauCeti.W1p.value U : V → ℝ) =ᵐ[volume] u) (b : V) :
    (∫⁻ x : V, ‖u x - u (x - b)‖ₑ) ≤ ‖b‖ₑ * ENNReal.ofReal ‖TauCeti.W1p.gradient U‖ := by
  have htr := TauCeti.W1p.eLpNorm_value_comp_add_sub_value_le_mul_enorm_gradient (-b)
    (TauCeti.W1p.mem_w1p0Submodule_top (by simp) U)
  have hval_meas : AEStronglyMeasurable (TauCeti.W1p.value U : V → ℝ) volume := by
    simpa [Opens.coe_top, Measure.restrict_univ] using
      Lp.aestronglyMeasurable (TauCeti.W1p.value U)
  have hmeas : AEStronglyMeasurable
      (fun x : V ↦ TauCeti.W1p.value U (x + -b) - TauCeti.W1p.value U x) volume :=
    (hval_meas.comp_quasiMeasurePreserving
      (MeasureTheory.measurePreserving_add_right volume (-b)).quasiMeasurePreserving).sub
      hval_meas
  rw [MeasureTheory.eLpNorm_one_eq_lintegral_eNorm hmeas, eNorm_neg,
    ← ofReal_norm (TauCeti.W1p.gradient U)] at htr
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) htr
  filter_upwards [hU_val, (MeasureTheory.measurePreserving_sub_right volume b)
    |>.quasiMeasurePreserving.ae_eq_comp hU_val] with x hx1 hx2
  dsimp only [Function.comp_apply] at hx2; rw [← sub_eq_add_neg, hx1, hx2, eNorm_sub_rev]

/-- **$L^1$ fractional Gagliardo--Nirenberg interpolation inequality on $W^{1,1}(V)$.** -/
theorem integrable_and_norm_singularFracLaplacian_w1p_le
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (u : TauCeti.W1p (volume : Measure V) ⊤ 1) :
    Integrable (singularFracLaplacian γ (TauCeti.W1p.value u)) volume ∧
      (∫ x : V, |singularFracLaplacian γ (TauCeti.W1p.value u) x|) ≤
        fracLaplacianInterpConst (Module.finrank ℝ V) γ *
          ‖TauCeti.W1p.value u‖ ^ (1 - γ) * ‖TauCeti.W1p.gradient u‖ ^ γ := by
  have hu_int : Integrable (TauCeti.W1p.value u) volume := memLp_one_iff_integrable.mp
    (by simpa [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (TauCeti.W1p.value u))
  have hnorm_val : (∫ x : V, |TauCeti.W1p.value u x|) = ‖TauCeti.W1p.value u‖ := by
    rw [Lp.norm_def]; simp only [Opens.coe_top, Measure.restrict_univ]
    rw [MeasureTheory.eLpNorm_one_eq_lintegral_eNorm hu_int.aestronglyMeasurable,
      ← MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm hu_int,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]; simp [Real.norm_eq_abs]
  rw [← hnorm_val]
  exact integrable_and_norm_singularFracLaplacian_of_diff_bound hγ₀ hγ₁ hu_int (norm_nonneg _)
    (lintegral_sub_le_of_w1p_ae u Filter.EventuallyEq.rfl)

/-- **$L^1$ fractional Gagliardo--Nirenberg interpolation inequality for $C^1$ functions.** -/
theorem integrable_and_norm_singularFracLaplacian_le
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {u : V → ℝ} (hu_c1 : ContDiff ℝ 1 u)
    (hu_int : Integrable u volume) (hdu_int : Integrable (fun x : V ↦ ‖fderiv ℝ u x‖) volume) :
    Integrable (singularFracLaplacian γ u) volume ∧
      (∫ x : V, |singularFracLaplacian γ u x|) ≤
        fracLaplacianInterpConst (Module.finrank ℝ V) γ *
          (∫ x : V, |u x|) ^ (1 - γ) * (∫ x : V, ‖fderiv ℝ u x‖) ^ γ := by
  have hgrad_norm : ∀ x : V, ‖gradient u x‖ = ‖fderiv ℝ u x‖ := fun x ↦
    (InnerProductSpace.toDual ℝ V).symm.norm_map (fderiv ℝ u x)
  have hgrad_int : Integrable (gradient u) volume :=
    hdu_int.mono' (((InnerProductSpace.toDual ℝ V).symm.continuous.comp
      (hu_c1.continuous_fderiv one_ne_zero)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ (hgrad_norm x).le)
  obtain ⟨U, hU_val, hU_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn (mu := volume) (Omega := ⊤) (p := 1)
      hu_c1.contDiffOn (by simpa using memLp_one_iff_integrable.mpr hu_int)
      (by simpa using memLp_one_iff_integrable.mpr hgrad_int)
  simp only [Opens.coe_top, Measure.restrict_univ] at hU_val hU_grad
  have hgrad_meas : AEStronglyMeasurable (TauCeti.W1p.gradient U : V → V) volume := by
    simpa [Opens.coe_top, Measure.restrict_univ] using
      Lp.aestronglyMeasurable (TauCeti.W1p.gradient U)
  have hnorm_grad : ‖TauCeti.W1p.gradient U‖ = ∫ x : V, ‖fderiv ℝ u x‖ := by
    rw [Lp.norm_def]; simp only [Opens.coe_top, Measure.restrict_univ]
    rw [MeasureTheory.eLpNorm_one_eq_lintegral_eNorm hgrad_meas,
      lintegral_congr_ae (by filter_upwards [hU_grad] with x hx; rw [hx]),
      ← MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm hgrad_int,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact integral_congr_ae (Filter.Eventually.of_forall hgrad_norm)
  exact integrable_and_norm_singularFracLaplacian_of_diff_bound hγ₀ hγ₁ hu_int
    (integral_nonneg fun _ ↦ norm_nonneg _) fun b ↦
      hnorm_grad ▸ lintegral_sub_le_of_w1p_ae U hU_val b

private theorem aestronglyMeasurable_singularFracLaplacian_slice_fst
    {γ : ℝ} (hγ₀ : 0 < γ) {w : V × V → ℝ} (hw : AEStronglyMeasurable w (volume.prod volume)) :
    AEStronglyMeasurable (fun p : V × V ↦ singularFracLaplacian γ (fun x : V ↦ w (x, p.2)) p.1)
      (volume.prod volume) := by
  set d : ℕ := Module.finrank ℝ V
  have hskew : MeasurePreserving (fun q : V × (V × V) ↦ (q.1, (q.2.1 - q.1, q.2.2)))
      (volume.prod (volume.prod volume)) (volume.prod (volume.prod volume)) := by
    refine MeasureTheory.MeasurePreserving.skew_product
      (g := fun (b : V) (p : V × V) ↦ (p.1 - b, p.2)) (MeasureTheory.MeasurePreserving.id volume)
      ((measurable_snd.fst.sub measurable_fst).prodMk measurable_snd.snd)
      (Filter.Eventually.of_forall fun b ↦ ?_)
    change Measure.map (Prod.map (· - b) id) (volume.prod volume) = volume.prod volume
    rw [← Measure.map_prod_map _ _ (measurable_sub_const b) measurable_id,
      MeasureTheory.map_sub_right_eq_self volume b, Measure.map_id]
  have hqmp : MeasureTheory.QuasiMeasurePreserving (fun q : (V × V) × V ↦ (q.1.1 - q.2, q.1.2))
      ((volume.prod volume).prod volume) (volume.prod volume) :=
    MeasureTheory.Measure.quasiMeasurePreserving_snd.comp
      (hskew.comp MeasureTheory.Measure.measurePreserving_swap).quasiMeasurePreserving
  exact (((hw.comp_fst.sub (hw.comp_quasiMeasurePreserving hqmp)).aemeasurable.div
    (continuous_snd.norm.rpow_const fun _ ↦ Or.inr (by positivity)).aemeasurable
    |>.aestronglyMeasurable).integral_prod_right').const_mul (fracLaplacianConst d γ)

/-- **Slicewise $L^1$ fractional interpolation inequality in the first variable on $V \times V$.**
-/
theorem norm_singularFracLaplacian_slice_fst_le
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {w : V × V → ℝ}
    (hw_c1 : ∀ v : V, ContDiff ℝ 1 (fun x : V ↦ w (x, v))) (hw_int : Integrable w volume)
    (hdx_int : Integrable (fun p : V × V ↦ ‖fderiv ℝ (fun x : V ↦ w (x, p.2)) p.1‖) volume) :
    Integrable (fun p : V × V ↦ singularFracLaplacian γ (fun x : V ↦ w (x, p.2)) p.1) volume ∧
      (∫ p : V × V, |singularFracLaplacian γ (fun x : V ↦ w (x, p.2)) p.1|) ≤
        fracLaplacianInterpConst (Module.finrank ℝ V) γ * (∫ p : V × V, |w p|) ^ (1 - γ) *
          (∫ p : V × V, ‖fderiv ℝ (fun x : V ↦ w (x, p.2)) p.1‖) ^ γ := by
  set C : ℝ := fracLaplacianInterpConst (Module.finrank ℝ V) γ
  have hC₀ : 0 ≤ C := fracLaplacianInterpConst_nonneg _ hγ₀ hγ₁
  set S : V × V → ℝ := fun p ↦ singularFracLaplacian γ (fun x : V ↦ w (x, p.2)) p.1
  set D : V × V → ℝ := fun p ↦ ‖fderiv ℝ (fun x : V ↦ w (x, p.2)) p.1‖
  have hw_prod : Integrable w (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
  have hdx_prod : Integrable D (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
  have hS_meas :=
    aestronglyMeasurable_singularFracLaplacian_slice_fst hγ₀ hw_prod.aestronglyMeasurable
  set F : V → ℝ≥0∞ := fun v ↦ ∫⁻ x : V, ‖w (x, v)‖ₑ
  set G : V → ℝ≥0∞ := fun v ↦ ∫⁻ x : V, ‖D (x, v)‖ₑ
  have hF_meas : AEMeasurable F volume := hw_prod.aestronglyMeasurable.eNorm.lintegral_prod_left'
  have hG_meas : AEMeasurable G volume := hdx_prod.aestronglyMeasurable.eNorm.lintegral_prod_left'
  have hae_slice : ∀ᵐ v : V ∂volume,
      (∫⁻ x : V, ‖S (x, v)‖ₑ) ≤ ENNReal.ofReal C * (F v ^ (1 - γ) * G v ^ γ) := by
    filter_upwards [hw_prod.prod_left_ae, hdx_prod.prod_left_ae] with v hvw hvdx
    obtain ⟨hSv_int, hSv_le⟩ :=
      integrable_and_norm_singularFracLaplacian_le hγ₀ hγ₁ (hw_c1 v) hvw hvdx
    rw [show (∫⁻ x : V, ‖S (x, v)‖ₑ) = ENNReal.ofReal (∫ x : V, |S (x, v)|) by
      simpa [S, Real.norm_eq_abs] using
        (MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm hSv_int).symm]
    refine (ENNReal.ofReal_le_ofReal hSv_le).trans_eq ?_
    have hw0 : 0 ≤ ∫ x : V, |w (x, v)| := integral_nonneg fun _ ↦ abs_nonneg _
    have hd0 : 0 ≤ ∫ x : V, ‖fderiv ℝ (fun y : V ↦ w (y, v)) x‖ :=
      integral_nonneg fun _ ↦ norm_nonneg _
    have hF_eq : ENNReal.ofReal (∫ x : V, |w (x, v)|) = F v := by
      simpa [F, Real.norm_eq_abs] using MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm hvw
    have hnn : ∀ x : V, |D (x, v)| = ‖fderiv ℝ (fun y : V ↦ w (y, v)) x‖ :=
      fun _ ↦ abs_of_nonneg (norm_nonneg _)
    have hG_eq : ENNReal.ofReal (∫ x : V, ‖fderiv ℝ (fun y : V ↦ w (y, v)) x‖) = G v := by
      simpa [G, Real.norm_eq_abs, hnn] using
        MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm hvdx
    rw [ENNReal.ofReal_mul (mul_nonneg hC₀ (Real.rpow_nonneg hw0 _)), ENNReal.ofReal_mul hC₀,
      ← ENNReal.ofReal_rpow_of_nonneg hw0 (by linarith),
      ← ENNReal.ofReal_rpow_of_nonneg hd0 hγ₀.le, hF_eq, hG_eq, mul_assoc]
  have htot : (∫⁻ p : V × V, ‖S p‖ₑ ∂(volume.prod volume)) ≤
      ENNReal.ofReal (C * (∫ p : V × V, |w p|) ^ (1 - γ) * (∫ p : V × V, D p) ^ γ) := by
    have hhold := ENNReal.lintegral_mul_norm_pow_le hF_meas hG_meas
      (show 0 ≤ 1 - γ by linarith) hγ₀.le (by ring)
    have hF_tot : (∫⁻ v : V, F v) = ENNReal.ofReal (∫ p : V × V, |w p|) := by
      rw [← lintegral_prod_symm _ hw_prod.aestronglyMeasurable.eNorm, ← Measure.volume_eq_prod,
        ← MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm hw_int]; simp [Real.norm_eq_abs]
    have hG_tot : (∫⁻ v : V, G v) = ENNReal.ofReal (∫ p : V × V, D p) := by
      rw [← lintegral_prod_symm _ hdx_prod.aestronglyMeasurable.eNorm, ← Measure.volume_eq_prod,
        ← MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm hdx_int]
      congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦
        Real.norm_of_nonneg (norm_nonneg _))
    calc _ = ∫⁻ v : V, ∫⁻ x : V, ‖S (x, v)‖ₑ := lintegral_prod_symm _ hS_meas.eNorm
      _ ≤ ∫⁻ v : V, ENNReal.ofReal C * (F v ^ (1 - γ) * G v ^ γ) := lintegral_mono_ae hae_slice
      _ = ENNReal.ofReal C * ∫⁻ v : V, F v ^ (1 - γ) * G v ^ γ :=
          lintegral_const_mul'' _ ((hF_meas.pow_const (1 - γ)).mul (hG_meas.pow_const γ))
      _ ≤ ENNReal.ofReal C * ((∫⁻ v : V, F v) ^ (1 - γ) * (∫⁻ v : V, G v) ^ γ) := by gcongr
      _ = _ := by
          have hw0 : 0 ≤ ∫ p : V × V, |w p| := integral_nonneg fun _ ↦ abs_nonneg _
          have hd0 : 0 ≤ ∫ p : V × V, D p := integral_nonneg fun _ ↦ norm_nonneg _
          rw [hF_tot, hG_tot, ENNReal.ofReal_rpow_of_nonneg hw0 (by linarith),
            ENNReal.ofReal_rpow_of_nonneg hd0 hγ₀.le, ← mul_assoc, ← ENNReal.ofReal_mul hC₀,
            ← ENNReal.ofReal_mul (mul_nonneg hC₀ (Real.rpow_nonneg hw0 _))]
  have hS_int : Integrable S volume := by
    rw [Measure.volume_eq_prod]; exact ⟨hS_meas, lt_of_le_of_lt htot ENNReal.ofReal_lt_top⟩
  refine ⟨hS_int, ?_⟩
  rw [show (∫ p : V × V, |S p|) = (∫⁻ p : V × V, ‖S p‖ₑ ∂(volume.prod volume)).toReal by
      rw [← Measure.volume_eq_prod,
        ← MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm hS_int,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]; simp [Real.norm_eq_abs],
    ← ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hC₀
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) _))
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) _))]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top htot

/-- **Slicewise $L^1$ fractional interpolation inequality in the second variable on
$V \times V$.** -/
theorem norm_singularFracLaplacian_slice_snd_le
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {w : V × V → ℝ}
    (hw_c1 : ∀ x : V, ContDiff ℝ 1 (fun v : V ↦ w (x, v))) (hw_int : Integrable w volume)
    (hdv_int : Integrable (fun p : V × V ↦ ‖fderiv ℝ (fun v : V ↦ w (p.1, v)) p.2‖) volume) :
    Integrable (fun p : V × V ↦ singularFracLaplacian γ (fun v : V ↦ w (p.1, v)) p.2) volume ∧
      (∫ p : V × V, |singularFracLaplacian γ (fun v : V ↦ w (p.1, v)) p.2|) ≤
        fracLaplacianInterpConst (Module.finrank ℝ V) γ * (∫ p : V × V, |w p|) ^ (1 - γ) *
          (∫ p : V × V, ‖fderiv ℝ (fun v : V ↦ w (p.1, v)) p.2‖) ^ γ := by
  have hw_swap : Integrable (w ∘ Prod.swap) volume := by
    rw [Measure.volume_eq_prod] at hw_int ⊢; exact hw_int.swap
  have hdv_swap : Integrable
      (fun p : V × V ↦ ‖fderiv ℝ (fun v : V ↦ (w ∘ Prod.swap) (v, p.2)) p.1‖) volume := by
    rw [Measure.volume_eq_prod] at hdv_int ⊢; exact hdv_int.swap
  obtain ⟨hint_sw, hle_sw⟩ :=
    norm_singularFracLaplacian_slice_fst_le hγ₀ hγ₁ hw_c1 hw_swap hdv_swap
  refine ⟨by rw [Measure.volume_eq_prod] at hint_sw ⊢; exact hint_sw.swap, ?_⟩
  rw [Measure.volume_eq_prod] at hle_sw ⊢
  have h1 : (∫ p : V × V, |singularFracLaplacian γ (fun v : V ↦ w (p.1, v)) p.2|
      ∂(volume.prod volume)) =
      ∫ p : V × V, |singularFracLaplacian γ (fun x : V ↦ (w ∘ Prod.swap) (x, p.2)) p.1|
        ∂(volume.prod volume) := (MeasureTheory.integral_prod_swap _).symm
  have h2 : (∫ p : V × V, |(w ∘ Prod.swap) p| ∂(volume.prod volume)) =
      ∫ p : V × V, |w p| ∂(volume.prod volume) :=
    MeasureTheory.integral_prod_swap (fun p : V × V ↦ |w p|)
  have h3 : (∫ p : V × V, ‖fderiv ℝ (fun x : V ↦ (w ∘ Prod.swap) (x, p.2)) p.1‖
      ∂(volume.prod volume)) =
      ∫ p : V × V, ‖fderiv ℝ (fun v : V ↦ w (p.1, v)) p.2‖ ∂(volume.prod volume) :=
    MeasureTheory.integral_prod_swap (fun p : V × V ↦ ‖fderiv ℝ (fun v : V ↦ w (p.1, v)) p.2‖)
  rw [h1]; rwa [h2, h3] at hle_sw

end FractionalLaplacianInterpolation
end FractionalKineticKernel
end
