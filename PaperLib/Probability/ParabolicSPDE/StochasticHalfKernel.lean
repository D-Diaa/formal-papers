module

public import PaperLib.Probability.ParabolicSPDE.BesselKernel
public import PaperLib.Probability.ParabolicSPDE.HeatLaplacianKernel
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.Analysis.PDE.HeatKernel.Semigroup

/-!
# Stochastic Half-Order Parabolic Kernel `N_u = (1 - Δ)^{1/2} K_u`

This module defines the heat-subordinated decomposition of the half-order parabolic kernel
$N_u = (1 - \Delta)^{1/2} K_u = (1 - \Delta) (G_1 \star K_u) = N_u^{(0)} + N_u^{(1)}$ for $u > 0$:

* `stochasticSmoothKernel d u x` ($N_u^{(0)} = G_1 \star K_u \ge 0$, unit $L^1$ mass),
* `stochasticLapKernel d u x` ($N_u^{(1)} = -G_1 \star \Delta K_u$),
* `stochasticHalfKernel d u x := stochasticSmoothKernel d u x + stochasticLapKernel d u x` ($N_u$),

and proves all kernel, Fourier, semigroup, and Calderón–Zygmund difference estimates needed for the
parabolic stochastic square operator $L^p$ bound in `StochasticKernelLp.lean`.
-/

@[expose] public section

open MeasureTheory Filter Set Topology TauCeti
open scoped Convolution ENNReal NNReal Real Laplacian FourierTransform RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Section 1: Elementary 1D Gamma and power-subordination integrals -/

section OneDimIntegrals

/-- Scaled Gamma integral on `(0, ∞)`:
`∫ r in Ioi 0, r ^ (α - 1) * exp (-(c * r)) = c ^ (-α) * Γ(α)` for `α > 0`, `c > 0`. -/
theorem integral_Ioi_rpow_mul_exp_neg_mul {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    ∫ r in Ioi (0 : ℝ), r ^ (α - 1) * Real.exp (-(c * r)) = c ^ (-α) * Real.Gamma α := by
  have h := integral_rpow_mul_exp_neg_mul_rpow zero_lt_one (by linarith : -1 < α - 1) hc
  have h1 : ∀ r ∈ Ioi (0 : ℝ),
      r ^ (α - 1) * Real.exp (-(c * r)) = r ^ (α - 1) * Real.exp (-c * r ^ (1 : ℝ)) := by
    intro r _
    rw [Real.rpow_one, neg_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi h1, h]
  have hsub : α - 1 + 1 = α := by ring
  rw [hsub]
  simp only [div_one, mul_one]

theorem integrableOn_Ioi_rpow_mul_exp_neg_mul {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    IntegrableOn (fun r : ℝ => r ^ (α - 1) * Real.exp (-(c * r))) (Ioi 0) volume := by
  have hconv : IntegrableOn (fun s : ℝ => Real.exp (-s) * s ^ (α - 1)) (Ioi 0) volume :=
    Real.GammaIntegral_convergent hα
  have hscaled : IntegrableOn
      (fun r : ℝ => Real.exp (-(c * r)) * (c * r) ^ (α - 1)) (Ioi 0) volume := by
    have hind : Integrable
        ((Ioi (0 : ℝ)).indicator (fun s : ℝ => Real.exp (-s) * s ^ (α - 1))) volume :=
      (integrable_indicator_iff measurableSet_Ioi).2 hconv
    have h1 : IntegrableOn (fun r : ℝ =>
        (Ioi (0 : ℝ)).indicator (fun s : ℝ => Real.exp (-s) * s ^ (α - 1)) (c * r))
        (Ioi 0) volume := (hind.comp_mul_left' hc.ne').integrableOn
    refine h1.congr_fun (fun r hr => ?_) measurableSet_Ioi
    have hcr : c * r ∈ Ioi (0 : ℝ) := mul_pos hc hr
    simp [Set.indicator_of_mem hcr]
  have heq : EqOn (fun r : ℝ => r ^ (α - 1) * Real.exp (-(c * r)))
      (fun r : ℝ => c ^ (-(α - 1)) * (Real.exp (-(c * r)) * (c * r) ^ (α - 1))) (Ioi 0) := by
    intro r hr
    have hr0 : 0 < r := hr
    dsimp only
    rw [Real.mul_rpow hc.le hr0.le]
    have hcancel : c ^ (-(α - 1)) * c ^ (α - 1) = 1 := by
      rw [← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero]
    calc r ^ (α - 1) * Real.exp (-(c * r))
        = (c ^ (-(α - 1)) * c ^ (α - 1)) * (r ^ (α - 1) * Real.exp (-(c * r))) := by
          rw [hcancel, one_mul]
      _ = c ^ (-(α - 1)) * (Real.exp (-(c * r)) * (c ^ (α - 1) * r ^ (α - 1))) := by ring
  have hscaled' : IntegrableOn
      (fun r : ℝ => c ^ (-(α - 1)) * (Real.exp (-(c * r)) * (c * r) ^ (α - 1))) (Ioi 0) volume :=
    hscaled.const_mul (c ^ (-(α - 1)))
  exact hscaled'.congr_fun heq.symm measurableSet_Ioi

private lemma integrableOn_Ioc_rpow_neg_half {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun r : ℝ => r ^ (-1 / 2 : ℝ)) (Ioc 0 a) volume :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).1
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2))

private lemma integral_Ioc_rpow_neg_half {a : ℝ} (ha : 0 < a) :
    ∫ r in Ioc (0 : ℝ) a, r ^ (-1 / 2 : ℝ) = 2 * a ^ (1 / 2 : ℝ) := by
  rw [← intervalIntegral.integral_of_le ha.le,
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2))]
  have h1 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rw [h1, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), sub_zero]
  ring

private lemma integrableOn_rpow_neg_half_mul_add_rpow {u α : ℝ} (hu : 0 < u) (hα : α < -1 / 2) :
    IntegrableOn (fun r : ℝ => r ^ (-1 / 2 : ℝ) * (r + u) ^ α) (Ioi 0) volume := by
  have hα0 : α ≤ 0 := by linarith
  have hmeas : AEStronglyMeasurable (fun r : ℝ => r ^ (-1 / 2 : ℝ) * (r + u) ^ α)
      (volume.restrict (Ioi 0)) :=
    ((measurable_id.pow_const (-1 / 2 : ℝ)).mul
      ((measurable_id.add measurable_const).pow_const α)).aestronglyMeasurable
  have h1 : IntegrableOn (fun r : ℝ => r ^ (-1 / 2 : ℝ) * (r + u) ^ α) (Ioc 0 u) volume := by
    refine ((integrableOn_Ioc_rpow_neg_half hu).mul_const (u ^ α)).mono'
      (hmeas.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr0 : 0 < r := hr.1
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hu (by linarith) hα0) (by positivity)
  have h2 : IntegrableOn (fun r : ℝ => r ^ (-1 / 2 : ℝ) * (r + u) ^ α) (Ioi u) volume := by
    have hdom : IntegrableOn (fun r : ℝ => r ^ (α - 1 / 2)) (Ioi u) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith : α - 1 / 2 < -1) hu
    refine hdom.mono' (hmeas.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi hu.le) le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := hu.trans hr
    rw [Real.norm_of_nonneg (by positivity),
      show α - 1 / 2 = (-1 / 2 : ℝ) + α by ring, Real.rpow_add hr0]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hr0 (by linarith) hα0) (by positivity)
  rw [← Set.Ioc_union_Ioi_eq_Ioi hu.le]
  exact h1.union h2

private lemma integral_rpow_neg_half_mul_add_rpow_le {u α : ℝ} (hu : 0 < u) (hα : α < -1 / 2) :
    ∫ r in Ioi (0 : ℝ), r ^ (-1 / 2 : ℝ) * (r + u) ^ α ≤
      (2 - 1 / (α + 1 / 2)) * u ^ (α + 1 / 2) := by
  have hα0 : α ≤ 0 := by linarith
  have hint := integrableOn_rpow_neg_half_mul_add_rpow hu hα
  have h1_int : IntegrableOn (fun r : ℝ => r ^ (-1 / 2 : ℝ) * (r + u) ^ α) (Ioc 0 u) volume :=
    hint.mono_set Ioc_subset_Ioi_self
  have h2_int : IntegrableOn (fun r : ℝ => r ^ (-1 / 2 : ℝ) * (r + u) ^ α) (Ioi u) volume :=
    hint.mono_set (Ioi_subset_Ioi hu.le)
  rw [← Set.Ioc_union_Ioi_eq_Ioi hu.le,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi h1_int h2_int]
  have hpart1 : ∫ r in Ioc (0 : ℝ) u, r ^ (-1 / 2 : ℝ) * (r + u) ^ α ≤
      2 * u ^ (α + 1 / 2) := by
    calc ∫ r in Ioc (0 : ℝ) u, r ^ (-1 / 2 : ℝ) * (r + u) ^ α
        ≤ ∫ r in Ioc (0 : ℝ) u, r ^ (-1 / 2 : ℝ) * u ^ α := by
          refine setIntegral_mono_on h1_int ((integrableOn_Ioc_rpow_neg_half hu).mul_const _)
            measurableSet_Ioc fun r hr => ?_
          have hr0 : 0 < r := hr.1
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hu (by linarith) hα0) (by positivity)
      _ = (∫ r in Ioc (0 : ℝ) u, r ^ (-1 / 2 : ℝ)) * u ^ α := integral_mul_const _ _
      _ = 2 * u ^ (1 / 2 : ℝ) * u ^ α := by rw [integral_Ioc_rpow_neg_half hu]
      _ = 2 * u ^ (α + 1 / 2) := by
          rw [mul_assoc, ← Real.rpow_add hu, add_comm]
  have hpart2 : ∫ r in Ioi u, r ^ (-1 / 2 : ℝ) * (r + u) ^ α ≤
      (-1 / (α + 1 / 2)) * u ^ (α + 1 / 2) := by
    have hdom : IntegrableOn (fun r : ℝ => r ^ (α - 1 / 2)) (Ioi u) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith : α - 1 / 2 < -1) hu
    calc ∫ r in Ioi u, r ^ (-1 / 2 : ℝ) * (r + u) ^ α
        ≤ ∫ r in Ioi u, r ^ (α - 1 / 2) := by
          refine setIntegral_mono_on h2_int hdom measurableSet_Ioi fun r hr => ?_
          have hr0 : 0 < r := hu.trans hr
          rw [show α - 1 / 2 = (-1 / 2 : ℝ) + α by ring, Real.rpow_add hr0]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hr0 (by linarith) hα0) (by positivity)
      _ = -u ^ (α - 1 / 2 + 1) / (α - 1 / 2 + 1) :=
          integral_Ioi_rpow_of_lt (by linarith : α - 1 / 2 < -1) hu
      _ = (-1 / (α + 1 / 2)) * u ^ (α + 1 / 2) := by
          rw [show α - 1 / 2 + 1 = α + 1 / 2 by ring]; ring
  calc (∫ r in Ioc (0 : ℝ) u, r ^ (-1 / 2 : ℝ) * (r + u) ^ α) +
          ∫ r in Ioi u, r ^ (-1 / 2 : ℝ) * (r + u) ^ α
      ≤ 2 * u ^ (α + 1 / 2) + (-1 / (α + 1 / 2)) * u ^ (α + 1 / 2) := add_le_add hpart1 hpart2
    _ = (2 - 1 / (α + 1 / 2)) * u ^ (α + 1 / 2) := by ring

end OneDimIntegrals

/-! ### Section 2: Smooth half-order kernel `N_u^{(0)} = G_1 ⋆ K_u` -/

section StochasticSmoothKernel

variable {d : ℕ}

/-- Smooth nonnegative component `N_u^{(0)} = G_1 ⋆ K_u` of the stochastic half-order kernel. -/
noncomputable def stochasticSmoothKernel (d : ℕ) (u : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if 0 < u then
    (Real.Gamma (1 / 2))⁻¹ *
      ∫ r in Ioi (0 : ℝ), r ^ (-1 / 2 : ℝ) * Real.exp (-r) * heatKernel (r + u) x
  else 0

theorem stochasticSmoothKernel_def (d : ℕ) (u : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    stochasticSmoothKernel d u x =
      if 0 < u then
        (Real.Gamma (1 / 2))⁻¹ *
          ∫ r in Ioi (0 : ℝ), r ^ (-1 / 2 : ℝ) * Real.exp (-r) * heatKernel (r + u) x
      else 0 := rfl

@[simp]
theorem stochasticSmoothKernel_of_nonpos {u : ℝ} (hu : u ≤ 0) (x : EuclideanSpace ℝ (Fin d)) :
    stochasticSmoothKernel d u x = 0 := by
  simp [stochasticSmoothKernel, not_lt.2 hu]

theorem stochasticSmoothKernel_of_pos {u : ℝ} (hu : 0 < u) (x : EuclideanSpace ℝ (Fin d)) :
    stochasticSmoothKernel d u x =
      (Real.Gamma (1 / 2))⁻¹ *
        ∫ r in Ioi (0 : ℝ), r ^ (-1 / 2 : ℝ) * Real.exp (-r) * heatKernel (r + u) x := by
  simp [stochasticSmoothKernel, hu]

@[simp]
theorem stochasticSmoothKernel_neg (u : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    stochasticSmoothKernel d u (-x) = stochasticSmoothKernel d u x := by
  simp [stochasticSmoothKernel]

theorem stochasticSmoothKernel_nonneg (u : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ stochasticSmoothKernel d u x := by
  by_cases hu : 0 < u
  · rw [stochasticSmoothKernel_of_pos hu]
    have hγ : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by positivity)
    refine mul_nonneg (inv_nonneg.2 hγ.le) (setIntegral_nonneg measurableSet_Ioi fun r hr => ?_)
    have hr0 : 0 < r := hr
    have hK : 0 < heatKernel (r + u) x := heatKernel_pos (by linarith) x
    positivity
  · rw [stochasticSmoothKernel_of_nonpos (not_lt.1 hu)]

private lemma measurable_smoothSubordinate (d : ℕ) :
    Measurable (fun p : (ℝ × ℝ) × EuclideanSpace ℝ (Fin d) =>
      p.1.1 ^ (-1 / 2 : ℝ) * Real.exp (-p.1.1) * heatKernel (p.1.1 + p.1.2) p.2) := by
  have h1 : Measurable (fun p : (ℝ × ℝ) × EuclideanSpace ℝ (Fin d) =>
      p.1.1 ^ (-1 / 2 : ℝ) * Real.exp (-p.1.1)) :=
    ((measurable_fst.comp measurable_fst).pow_const _).mul
      (Real.continuous_exp.measurable.comp (measurable_fst.comp measurable_fst).neg)
  have h2 : Measurable (fun p : (ℝ × ℝ) × EuclideanSpace ℝ (Fin d) =>
      heatKernel (p.1.1 + p.1.2) p.2) :=
    (measurable_heatKernel_uncurry d).comp
      (((measurable_fst.comp measurable_fst).add (measurable_snd.comp measurable_fst)).prodMk
        measurable_snd)
  exact h1.mul h2

theorem measurable_stochasticSmoothKernel_uncurry (d : ℕ) :
    Measurable (fun z : ℝ × EuclideanSpace ℝ (Fin d) => stochasticSmoothKernel d z.1 z.2) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hinner : Measurable (fun z : ℝ × E =>
      ∫ r in Ioi (0 : ℝ), r ^ (-1 / 2 : ℝ) * Real.exp (-r) * heatKernel (r + z.1) z.2) := by
    have hm : StronglyMeasurable (fun p : ℝ × (ℝ × E) =>
        p.1 ^ (-1 / 2 : ℝ) * Real.exp (-p.1) * heatKernel (p.1 + p.2.1) p.2.2) :=
      ((measurable_smoothSubordinate d).comp
        ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd))).stronglyMeasurable
    exact hm.integral_prod_left.measurable
  have hset : MeasurableSet {z : ℝ × E | 0 < z.1} :=
    measurableSet_lt measurable_const measurable_fst
  have heq : (fun z : ℝ × E => stochasticSmoothKernel d z.1 z.2) =
      {z : ℝ × E | 0 < z.1}.indicator (fun z => (Real.Gamma (1 / 2))⁻¹ *
        ∫ r in Ioi (0 : ℝ), r ^ (-1 / 2 : ℝ) * Real.exp (-r) * heatKernel (r + z.1) z.2) := by
    ext z; simp [stochasticSmoothKernel, Set.indicator]
  rw [heq]
  exact (measurable_const.mul hinner).indicator hset

private lemma integrable_smoothSubordinate_prod {u : ℝ} (hu : 0 < u) :
    Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      p.1 ^ (-1 / 2 : ℝ) * Real.exp (-p.1) * heatKernel (p.1 + u) p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hm : Measurable (fun p : ℝ × E =>
      p.1 ^ (-1 / 2 : ℝ) * Real.exp (-p.1) * heatKernel (p.1 + u) p.2) :=
    (measurable_smoothSubordinate d).comp
      ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm.eNorm.aemeasurable]
  have hinner : ∀ r ∈ Ioi (0 : ℝ),
      ∫⁻ x : E, ‖r ^ (-1 / 2 : ℝ) * Real.exp (-r) * heatKernel (r + u) x‖ₑ =
        ENNReal.ofReal (r ^ (-1 / 2 : ℝ) * Real.exp (-r)) := by
    intro r hr
    have hr0 : 0 < r := hr
    have hru : 0 < r + u := by linarith
    have hc : 0 ≤ r ^ (-1 / 2 : ℝ) * Real.exp (-r) := by positivity
    have hcongr : ∀ x : E,
        ‖r ^ (-1 / 2 : ℝ) * Real.exp (-r) * heatKernel (r + u) x‖ₑ =
          ENNReal.ofReal (r ^ (-1 / 2 : ℝ) * Real.exp (-r)) *
            ENNReal.ofReal (heatKernel (r + u) x) := fun x => by
      rw [Real.eNorm_eq_ofReal (mul_nonneg hc (heatKernel_pos hru x).le), ENNReal.ofReal_mul hc]
    simp_rw [hcongr]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_heatKernel hru)
        (.of_forall fun x => (heatKernel_pos hru x).le),
      integral_heatKernel hru, ENNReal.ofReal_one, mul_one]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
  have hγ : IntegrableOn (fun r : ℝ => r ^ (-1 / 2 : ℝ) * Real.exp (-r)) (Ioi 0) volume := by
    have h := integrableOn_Ioi_rpow_mul_exp_neg_mul (α := 1 / 2) (c := 1) (by norm_num) zero_lt_one
    have heq : (fun r : ℝ => r ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(1 * r))) =
        fun r : ℝ => r ^ (-1 / 2 : ℝ) * Real.exp (-r) := by
      ext r; rw [one_mul, show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num]
    rwa [heq] at h
  rw [← ofReal_integral_eq_lintegral_ofReal hγ
    ((ae_restrict_mem measurableSet_Ioi).mono fun r hr => by have : 0 < r := hr; positivity)]
  exact ENNReal.ofReal_lt_top

theorem integrable_stochasticSmoothKernel {u : ℝ} (hu : 0 < u) :
    Integrable (stochasticSmoothKernel d u) volume := by
  have heq : stochasticSmoothKernel d u = fun x =>
      (Real.Gamma (1 / 2))⁻¹ *
        ∫ r in Ioi (0 : ℝ), r ^ (-1 / 2 : ℝ) * Real.exp (-r) * heatKernel (r + u) x := by
    ext x; exact stochasticSmoothKernel_of_pos hu x
  rw [heq]
  exact ((integrable_smoothSubordinate_prod (d := d) hu).integral_prod_right).const_mul _

@[simp]
theorem integral_stochasticSmoothKernel {u : ℝ} (hu : 0 < u) :
    ∫ x : EuclideanSpace ℝ (Fin d), stochasticSmoothKernel d u x = 1 := by
  have hprod := integrable_smoothSubordinate_prod (d := d) hu
  have heq : stochasticSmoothKernel d u = fun x =>
      (Real.Gamma (1 / 2))⁻¹ *
        ∫ r in Ioi (0 : ℝ), r ^ (-1 / 2 : ℝ) * Real.exp (-r) * heatKernel (r + u) x := by
    ext x; exact stochasticSmoothKernel_of_pos hu x
  rw [heq, integral_const_mul, ← integral_integral_swap hprod]
  have hinner : ∀ r ∈ Ioi (0 : ℝ),
      ∫ x : EuclideanSpace ℝ (Fin d),
        r ^ (-1 / 2 : ℝ) * Real.exp (-r) * heatKernel (r + u) x =
      r ^ (-1 / 2 : ℝ) * Real.exp (-r) := fun r hr => by
    have hru : 0 < r + u := by have : 0 < r := hr; linarith
    rw [integral_const_mul, integral_heatKernel hru, mul_one]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner]
  have hγ := integral_Ioi_rpow_mul_exp_neg_mul (α := 1 / 2) (c := 1) (by norm_num) zero_lt_one
  have hγeq : (fun r : ℝ => r ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(1 * r))) =
      fun r : ℝ => r ^ (-1 / 2 : ℝ) * Real.exp (-r) := by
    ext r; rw [one_mul, show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num]
  rw [hγeq, Real.one_rpow, one_mul] at hγ
  rw [hγ, inv_mul_cancel₀ (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).ne']

@[simp]
theorem eLpNorm_one_stochasticSmoothKernel {u : ℝ} (hu : 0 < u) :
    eLpNorm (stochasticSmoothKernel d u) 1 volume = 1 := by
  rw [eLpNorm_one_eq_lintegral_eNorm (integrable_stochasticSmoothKernel hu).aestronglyMeasurable]
  have hcongr : ∀ x, ‖stochasticSmoothKernel d u x‖ₑ =
      ENNReal.ofReal (stochasticSmoothKernel d u x) := fun x =>
    Real.eNorm_eq_ofReal (stochasticSmoothKernel_nonneg u x)
  simp_rw [hcongr]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_stochasticSmoothKernel hu)
    (.of_forall (stochasticSmoothKernel_nonneg u)), integral_stochasticSmoothKernel hu,
    ENNReal.ofReal_one]

/-- `N_u^{(0)} = G_1 ⋆ K_u` pointwise for `u > 0`. -/
theorem stochasticSmoothKernel_eq_besselKernel_conv_heatKernel {u : ℝ} (hu : 0 < u) :
    stochasticSmoothKernel d u =
      (besselKernel 1 : EuclideanSpace ℝ (Fin d) → ℝ) ⋆ heatKernel u := by
  let E := EuclideanSpace ℝ (Fin d)
  ext x
  rw [stochasticSmoothKernel_of_pos hu, convolution_lsmul_swap]
  simp only [smul_eq_mul, besselKernel_def, show (1 : ℝ) / 2 - 1 = -1 / 2 by norm_num]
  have hmul : ∀ y : E,
      (Real.Gamma (1 / 2))⁻¹ *
          (∫ r in Ioi (0 : ℝ), r ^ (-1 / 2 : ℝ) * Real.exp (-r) * heatKernel r (x - y)) *
        heatKernel u y =
      (Real.Gamma (1 / 2))⁻¹ *
        ((∫ r in Ioi (0 : ℝ), r ^ (-1 / 2 : ℝ) * Real.exp (-r) * heatKernel r (x - y)) *
          heatKernel u y) := fun _ => by ring
  simp_rw [hmul, integral_const_mul]
  congr 1
  have hprod : Integrable (fun p : E × ℝ =>
      p.2 ^ (-1 / 2 : ℝ) * Real.exp (-p.2) * heatKernel p.2 (x - p.1) * heatKernel u p.1)
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hm1 : Measurable (fun p : E × ℝ => p.2 ^ (-1 / 2 : ℝ) * Real.exp (-p.2)) :=
      (measurable_snd.pow_const _).mul (Real.continuous_exp.measurable.comp measurable_snd.neg)
    have hm2 : Measurable (fun p : E × ℝ => heatKernel p.2 (x - p.1)) :=
      (measurable_heatKernel_uncurry d).comp
        (measurable_snd.prodMk (measurable_const.sub measurable_fst))
    have hm3 : Measurable (fun p : E × ℝ => heatKernel u p.1) :=
      ((contDiff_heatKernel (k := ⊤) u).continuous.comp continuous_fst).measurable
    have hm : Measurable (fun p : E × ℝ =>
        p.2 ^ (-1 / 2 : ℝ) * Real.exp (-p.2) * heatKernel p.2 (x - p.1) * heatKernel u p.1) :=
      (hm1.mul hm2).mul hm3
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hm.eNorm.aemeasurable]
    have hinner : ∀ r ∈ Ioi (0 : ℝ),
        ∫⁻ y : E, ‖r ^ (-1 / 2 : ℝ) * Real.exp (-r) * heatKernel r (x - y) * heatKernel u y‖ₑ =
          ENNReal.ofReal (r ^ (-1 / 2 : ℝ) * Real.exp (-r) * heatKernel (r + u) x) := by
      intro r hr
      have hr0 : 0 < r := hr
      have hru : 0 < r + u := by linarith
      have hc : 0 ≤ r ^ (-1 / 2 : ℝ) * Real.exp (-r) := by positivity
      have hcongr : ∀ y : E,
          ‖r ^ (-1 / 2 : ℝ) * Real.exp (-r) * heatKernel r (x - y) * heatKernel u y‖ₑ =
            ENNReal.ofReal (r ^ (-1 / 2 : ℝ) * Real.exp (-r)) *
              ENNReal.ofReal (heatKernel r (x - y) * heatKernel u y) := fun y => by
        have hpos : 0 ≤ heatKernel r (x - y) * heatKernel u y :=
          mul_nonneg (heatKernel_pos hr0 _).le (heatKernel_pos hu _).le
        rw [mul_assoc, Real.eNorm_eq_ofReal (mul_nonneg hc hpos), ENNReal.ofReal_mul hc]
      simp_rw [hcongr]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hint_y : Integrable (fun y : E => heatKernel r (x - y) * heatKernel u y) volume := by
        have hbd : ∀ y : E, ‖heatKernel r (x - y) * heatKernel u y‖ ≤
            (4 * π * u) ^ (-(Module.finrank ℝ E : ℝ) / 2) * heatKernel r (x - y) := fun y => by
          rw [Real.norm_of_nonneg (mul_nonneg (heatKernel_pos hr0 _).le (heatKernel_pos hu _).le),
            mul_comm]
          exact mul_le_mul_of_nonneg_right (heatKernel_le hu y) (heatKernel_pos hr0 _).le
        exact ((integrable_heatKernel hr0).comp_sub_left x).const_mul _ |>.mono'
          (((contDiff_heatKernel (k := ⊤) r).continuous.comp (continuous_const.sub continuous_id)
            |>.mul (contDiff_heatKernel (k := ⊤) u).continuous).aestronglyMeasurable)
          (.of_forall hbd)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_y
          (.of_forall fun y => mul_nonneg (heatKernel_pos hr0 _).le (heatKernel_pos hu _).le)]
      have hsg := congrFun (heatKernel_convolution_heatKernel (E := E) hr0 hu) x
      rw [convolution_lsmul_swap] at hsg
      simp only [smul_eq_mul] at hsg
      rw [hsg, ENNReal.ofReal_mul hc]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
    have hbd_r : IntegrableOn (fun r : ℝ =>
        r ^ (-1 / 2 : ℝ) * Real.exp (-r) * heatKernel (r + u) x) (Ioi 0) volume := by
      have hγ : IntegrableOn (fun r : ℝ => r ^ (-1 / 2 : ℝ) * Real.exp (-r)) (Ioi 0) volume := by
        have h := integrableOn_Ioi_rpow_mul_exp_neg_mul
          (α := 1 / 2) (c := 1) (by norm_num) zero_lt_one
        have heq : (fun r : ℝ => r ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(1 * r))) =
            fun r : ℝ => r ^ (-1 / 2 : ℝ) * Real.exp (-r) := by
          ext r; rw [one_mul, show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num]
        rwa [heq] at h
      set C : ℝ := (4 * π * u) ^ (-(Module.finrank ℝ E : ℝ) / 2)
      have hm_r : Measurable (fun r : ℝ =>
          r ^ (-1 / 2 : ℝ) * Real.exp (-r) * heatKernel (r + u) x) :=
        (measurable_smoothSubordinate d).comp
          ((measurable_id.prodMk measurable_const).prodMk measurable_const)
      refine (hγ.mul_const C).mono' hm_r.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : 0 < r := hr
      have hru : 0 < r + u := by linarith
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (heatKernel_pos hru x).le)]
      refine mul_le_mul_of_nonneg_left ((heatKernel_le hru x).trans ?_) (by positivity)
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos])
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg _)) zero_le_two)
    rw [← ofReal_integral_eq_lintegral_ofReal hbd_r
      ((ae_restrict_mem measurableSet_Ioi).mono fun r hr => by
        have hr0 : 0 < r := hr
        exact mul_nonneg (by positivity) (heatKernel_pos (by linarith) x).le)]
    exact ENNReal.ofReal_lt_top
  have hpush : ∀ y : E,
      (∫ r in Ioi (0 : ℝ), r ^ (-1 / 2 : ℝ) * Real.exp (-r) * heatKernel r (x - y)) *
          heatKernel u y =
        ∫ r in Ioi (0 : ℝ),
          r ^ (-1 / 2 : ℝ) * Real.exp (-r) * heatKernel r (x - y) * heatKernel u y := fun y =>
    (integral_mul_const _ _).symm
  simp_rw [hpush]
  rw [integral_integral_swap hprod]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 : 0 < r := hr
  simp_rw [mul_assoc, integral_const_mul]
  congr 1
  have hsg := congrFun (heatKernel_convolution_heatKernel (E := E) hr0 hu) x
  rw [convolution_lsmul_swap] at hsg
  simpa [smul_eq_mul] using hsg.symm

/-- Spatial Fourier transform of `N_u^{(0)}`:
`𝓕 N_u^{(0)}(ξ) = (1 + 4π² ‖ξ‖²)^{-1/2} exp(-4π² u ‖ξ‖²)`. -/
theorem fourier_stochasticSmoothKernel {u : ℝ} (hu : 0 < u) (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin d) => (stochasticSmoothKernel d u x : ℂ)) ξ =
      (((1 + 4 * π ^ 2 * ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) *
        Real.exp (-(4 * π ^ 2 * u * ‖ξ‖ ^ 2)) : ℝ) : ℂ) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hprod := integrable_smoothSubordinate_prod (d := d) hu
  have hprod_c : Integrable (fun p : ℝ × E =>
      𝐞 (-⟪p.2, ξ⟫) •
        ((p.1 ^ (-1 / 2 : ℝ) * Real.exp (-p.1) * heatKernel (p.1 + u) p.2 : ℝ) : ℂ))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hchar : Continuous (fun p : ℝ × E => 𝐞 (-⟪p.2, ξ⟫)) :=
      Real.continuous_fourierChar.comp
        ((continuous_inner.comp (continuous_snd.prodMk continuous_const)).neg)
    have hm : AEStronglyMeasurable (fun p : ℝ × E =>
        𝐞 (-⟪p.2, ξ⟫) •
          ((p.1 ^ (-1 / 2 : ℝ) * Real.exp (-p.1) * heatKernel (p.1 + u) p.2 : ℝ) : ℂ))
        ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
      hchar.aestronglyMeasurable.smul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hprod.aestronglyMeasurable)
    refine hprod.norm.mono' hm (.of_forall fun p => ?_)
    rw [Circle.norm_smul, Complex.norm_real]
  rw [Real.fourier_eq]
  have hrew : ∀ x : E,
      𝐞 (-⟪x, ξ⟫) • (stochasticSmoothKernel d u x : ℂ) =
        (((Real.Gamma (1 / 2))⁻¹ : ℝ) : ℂ) *
          ∫ r in Ioi (0 : ℝ), 𝐞 (-⟪x, ξ⟫) •
            ((r ^ (-1 / 2 : ℝ) * Real.exp (-r) * heatKernel (r + u) x : ℝ) : ℂ) := fun x => by
    simp_rw [Circle.smul_def, smul_eq_mul]
    rw [stochasticSmoothKernel_of_pos hu, Complex.ofReal_mul, ← integral_complex_ofReal,
      mul_left_comm, ← integral_const_mul]
  simp_rw [hrew]
  rw [integral_const_mul, ← integral_integral_swap hprod_c]
  have hinner : ∀ r ∈ Ioi (0 : ℝ),
      ∫ x : E, 𝐞 (-⟪x, ξ⟫) •
          ((r ^ (-1 / 2 : ℝ) * Real.exp (-r) * heatKernel (r + u) x : ℝ) : ℂ) =
        ((r ^ (-1 / 2 : ℝ) * Real.exp (-((1 + 4 * π ^ 2 * ‖ξ‖ ^ 2) * r)) *
          Real.exp (-(4 * π ^ 2 * u * ‖ξ‖ ^ 2)) : ℝ) : ℂ) := fun r hr => by
    have hru : 0 < r + u := by have : 0 < r := hr; linarith
    have hpull : ∀ x : E,
        𝐞 (-⟪x, ξ⟫) •
            ((r ^ (-1 / 2 : ℝ) * Real.exp (-r) * heatKernel (r + u) x : ℝ) : ℂ) =
          ((r ^ (-1 / 2 : ℝ) * Real.exp (-r) : ℝ) : ℂ) *
            (𝐞 (-⟪x, ξ⟫) • (heatKernel (r + u) x : ℂ)) := fun x => by
      rw [Complex.ofReal_mul, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]; ring
    simp_rw [hpull, integral_const_mul]
    have hf := fourier_heatKernel (E := E) hru ξ
    rw [Real.fourier_eq] at hf
    rw [hf, ← Complex.ofReal_mul]
    congr 1
    rw [mul_assoc, mul_assoc (r ^ (-1 / 2 : ℝ)), ← Real.exp_add, ← Real.exp_add]
    congr 2; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_complex_ofReal,
    ← Complex.ofReal_mul]
  congr 1
  rw [integral_mul_const,
    show (-1 / 2 : ℝ) = (1 / 2 : ℝ) - 1 by norm_num,
    integral_Ioi_rpow_mul_exp_neg_mul (by norm_num : (0 : ℝ) < 1 / 2) (by positivity)]
  have hγ : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).ne'
  field_simp
  rw [show -(1 / 2 : ℝ) = (1 - 2) / 2 by norm_num]

/-- Semigroup compatibility of `N_u^{(0)}`: `N_u^{(0)} ⋆ K_ε = N_{u + ε}^{(0)}`. -/
theorem stochasticSmoothKernel_conv_heatKernel {u ε : ℝ} (hu : 0 < u) (hε : 0 < ε) :
    stochasticSmoothKernel d u ⋆ heatKernel ε = stochasticSmoothKernel d (u + ε) := by
  let E := EuclideanSpace ℝ (Fin d)
  ext x
  rw [convolution_lsmul_swap, stochasticSmoothKernel_of_pos (by linarith : 0 < u + ε)]
  simp only [smul_eq_mul]
  have hrew : ∀ y : E,
      stochasticSmoothKernel d u (x - y) * heatKernel ε y =
        (Real.Gamma (1 / 2))⁻¹ *
          ∫ r in Ioi (0 : ℝ), r ^ (-1 / 2 : ℝ) * Real.exp (-r) *
            heatKernel (r + u) (x - y) * heatKernel ε y := fun y => by
    rw [stochasticSmoothKernel_of_pos hu, mul_assoc, ← integral_mul_const]
  simp_rw [hrew, integral_const_mul]
  congr 1
  have hprod : Integrable (fun p : E × ℝ =>
      p.2 ^ (-1 / 2 : ℝ) * Real.exp (-p.2) *
        heatKernel (p.2 + u) (x - p.1) * heatKernel ε p.1)
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hbase := integrable_smoothSubordinate_prod (d := d) hu
    have hflip : Integrable (fun p : E × ℝ =>
        p.2 ^ (-1 / 2 : ℝ) * Real.exp (-p.2) * heatKernel (p.2 + u) (x - p.1))
        (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
      have hmp : MeasurePreserving (fun p : E × ℝ => (p.2, x - p.1))
          (volume.prod (volume.restrict (Ioi (0 : ℝ))))
          ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
        Measure.measurePreserving_swap.comp
          ((Measure.measurePreserving_sub_left volume x).prod (MeasurePreserving.id _))
      exact hmp.integrable_comp_of_integrable hbase
    set C : ℝ := (4 * π * ε) ^ (-(Module.finrank ℝ E : ℝ) / 2)
    refine (hflip.norm.mul_const C).mono'
      (hflip.aestronglyMeasurable.mul
        ((contDiff_heatKernel (k := ⊤) ε).continuous.comp continuous_fst).aestronglyMeasurable)
      (.of_forall fun p => ?_)
    rw [norm_mul, Real.norm_of_nonneg (heatKernel_pos hε p.1).le]
    exact mul_le_mul_of_nonneg_left (heatKernel_le hε p.1) (norm_nonneg _)
  rw [integral_integral_swap hprod]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hru : 0 < r + u := by have : 0 < r := hr; linarith
  simp_rw [mul_assoc, integral_const_mul]
  congr 1
  have hsg := congrFun (heatKernel_convolution_heatKernel (E := E) hru hε) x
  rw [convolution_lsmul_swap] at hsg
  rw [show r + (u + ε) = (r + u) + ε by ring]
  simpa [smul_eq_mul] using hsg

end StochasticSmoothKernel

/-! ### Section 3: Laplacian half-order kernel `N_u^{(1)} = -G_1 ⋆ Δ K_u` -/

section StochasticLapKernel

variable {d : ℕ}

/-- Laplacian component `N_u^{(1)} = -G_1 ⋆ Δ K_u` of the stochastic half-order kernel. -/
noncomputable def stochasticLapKernel (d : ℕ) (u : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if 0 < u then
    -(Real.Gamma (1 / 2))⁻¹ *
      ∫ r in Ioi (0 : ℝ), r ^ (-1 / 2 : ℝ) * Real.exp (-r) *
        Δ (heatKernel (r + u) : EuclideanSpace ℝ (Fin d) → ℝ) x
  else 0

theorem stochasticLapKernel_def (d : ℕ) (u : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    stochasticLapKernel d u x =
      if 0 < u then
        -(Real.Gamma (1 / 2))⁻¹ *
          ∫ r in Ioi (0 : ℝ), r ^ (-1 / 2 : ℝ) * Real.exp (-r) *
            Δ (heatKernel (r + u) : EuclideanSpace ℝ (Fin d) → ℝ) x
      else 0 := rfl

@[simp]
theorem stochasticLapKernel_of_nonpos {u : ℝ} (hu : u ≤ 0) (x : EuclideanSpace ℝ (Fin d)) :
    stochasticLapKernel d u x = 0 := by
  simp [stochasticLapKernel, not_lt.2 hu]

theorem stochasticLapKernel_of_pos {u : ℝ} (hu : 0 < u) (x : EuclideanSpace ℝ (Fin d)) :
    stochasticLapKernel d u x =
      -(Real.Gamma (1 / 2))⁻¹ *
        ∫ r in Ioi (0 : ℝ), r ^ (-1 / 2 : ℝ) * Real.exp (-r) *
          Δ (heatKernel (r + u) : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  simp [stochasticLapKernel, hu]

@[simp]
theorem stochasticLapKernel_neg (u : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    stochasticLapKernel d u (-x) = stochasticLapKernel d u x := by
  by_cases hu : 0 < u
  · rw [stochasticLapKernel_of_pos hu, stochasticLapKernel_of_pos hu]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    simp only [laplacian_heatKernel, norm_neg, heatKernel_neg]
  · simp [stochasticLapKernel_of_nonpos (not_lt.1 hu)]

/-- Explicit constant in the `L¹` bound `‖N_u^{(1)}‖₁ ≤ stochasticLapL1Const d * u^{-1/2}`. -/
noncomputable def stochasticLapL1Const (d : ℕ) : ℝ :=
  4 * (Real.Gamma (1 / 2))⁻¹ * lapHeatL1Const d

theorem stochasticLapL1Const_pos (d : ℕ) : 0 < stochasticLapL1Const d := by
  unfold stochasticLapL1Const
  have h1 := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  have h2 := lapHeatL1Const_pos d
  positivity

/-- Explicit constant in the uniform spatial tail bound `∫_{‖x‖ ≥ 2r} |N_u^{(1)}| ≤ C / r`. -/
noncomputable def stochasticLapTailConst (d : ℕ) : ℝ :=
  2 * (Real.Gamma (1 / 2))⁻¹ *
    (4 * (2 + (d : ℝ) / 2) * (4 : ℝ) ^ ((d : ℝ) / 2) + lapHeatL1Const d)

theorem stochasticLapTailConst_pos (d : ℕ) : 0 < stochasticLapTailConst d := by
  unfold stochasticLapTailConst
  have h1 := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  have h2 := lapHeatL1Const_pos d
  positivity

private lemma measurable_lapSubordinate (d : ℕ) :
    Measurable (fun p : (ℝ × ℝ) × EuclideanSpace ℝ (Fin d) =>
      p.1.1 ^ (-1 / 2 : ℝ) * Real.exp (-p.1.1) *
        Δ (heatKernel (p.1.1 + p.1.2) : EuclideanSpace ℝ (Fin d) → ℝ) p.2) := by
  let E := EuclideanSpace ℝ (Fin d)
  have heq : (fun p : (ℝ × ℝ) × E =>
        p.1.1 ^ (-1 / 2 : ℝ) * Real.exp (-p.1.1) *
          Δ (heatKernel (p.1.1 + p.1.2) : E → ℝ) p.2) =
      fun p : (ℝ × ℝ) × E =>
        p.1.1 ^ (-1 / 2 : ℝ) * Real.exp (-p.1.1) *
          ((‖p.2‖ ^ 2 / (4 * (p.1.1 + p.1.2) ^ 2) -
            (Module.finrank ℝ E : ℝ) / (2 * (p.1.1 + p.1.2))) *
            heatKernel (p.1.1 + p.1.2) p.2) := by
    ext p; rw [laplacian_heatKernel]
  rw [heq]
  have h1 : Measurable (fun p : (ℝ × ℝ) × E => p.1.1 ^ (-1 / 2 : ℝ) * Real.exp (-p.1.1)) :=
    ((measurable_fst.comp measurable_fst).pow_const _).mul
      (Real.continuous_exp.measurable.comp (measurable_fst.comp measurable_fst).neg)
  have hsum : Measurable (fun p : (ℝ × ℝ) × E => p.1.1 + p.1.2) :=
    (measurable_fst.comp measurable_fst).add (measurable_snd.comp measurable_fst)
  have hcoeff : Measurable (fun p : (ℝ × ℝ) × E =>
      ‖p.2‖ ^ 2 / (4 * (p.1.1 + p.1.2) ^ 2) -
        (Module.finrank ℝ E : ℝ) / (2 * (p.1.1 + p.1.2))) :=
    (((continuous_norm.measurable.comp measurable_snd).pow_const 2).div
      (measurable_const.mul (hsum.pow_const 2))).sub
      (measurable_const.div (measurable_const.mul hsum))
  have hK : Measurable (fun p : (ℝ × ℝ) × E => heatKernel (p.1.1 + p.1.2) p.2) :=
    (measurable_heatKernel_uncurry d).comp (hsum.prodMk measurable_snd)
  exact h1.mul (hcoeff.mul hK)

theorem measurable_stochasticLapKernel_uncurry (d : ℕ) :
    Measurable (fun z : ℝ × EuclideanSpace ℝ (Fin d) => stochasticLapKernel d z.1 z.2) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hinner : Measurable (fun z : ℝ × E =>
      ∫ r in Ioi (0 : ℝ), r ^ (-1 / 2 : ℝ) * Real.exp (-r) *
        Δ (heatKernel (r + z.1) : E → ℝ) z.2) := by
    have hm : StronglyMeasurable (fun p : ℝ × (ℝ × E) =>
        p.1 ^ (-1 / 2 : ℝ) * Real.exp (-p.1) *
          Δ (heatKernel (p.1 + p.2.1) : E → ℝ) p.2.2) :=
      ((measurable_lapSubordinate d).comp
        ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd))).stronglyMeasurable
    exact hm.integral_prod_left.measurable
  have hset : MeasurableSet {z : ℝ × E | 0 < z.1} :=
    measurableSet_lt measurable_const measurable_fst
  have heq : (fun z : ℝ × E => stochasticLapKernel d z.1 z.2) =
      {z : ℝ × E | 0 < z.1}.indicator (fun z => -(Real.Gamma (1 / 2))⁻¹ *
        ∫ r in Ioi (0 : ℝ), r ^ (-1 / 2 : ℝ) * Real.exp (-r) *
          Δ (heatKernel (r + z.1) : E → ℝ) z.2) := by
    ext z; simp [stochasticLapKernel, Set.indicator]
  rw [heq]
  exact (measurable_const.mul hinner).indicator hset

private lemma integrable_lapSubordinate_prod {u : ℝ} (hu : 0 < u) :
    Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      p.1 ^ (-1 / 2 : ℝ) * Real.exp (-p.1) *
        Δ (heatKernel (p.1 + u) : EuclideanSpace ℝ (Fin d) → ℝ) p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hm : Measurable (fun p : ℝ × E =>
      p.1 ^ (-1 / 2 : ℝ) * Real.exp (-p.1) * Δ (heatKernel (p.1 + u) : E → ℝ) p.2) :=
    (measurable_lapSubordinate d).comp
      ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm.eNorm.aemeasurable]
  have hinner : ∀ r ∈ Ioi (0 : ℝ),
      ∫⁻ x : E, ‖r ^ (-1 / 2 : ℝ) * Real.exp (-r) * Δ (heatKernel (r + u) : E → ℝ) x‖ₑ ≤
        ENNReal.ofReal (lapHeatL1Const d * (r ^ (-1 / 2 : ℝ) * (r + u) ^ (-1 : ℝ))) := by
    intro r hr
    have hr0 : 0 < r := hr
    have hru : 0 < r + u := by linarith
    have hc : 0 ≤ r ^ (-1 / 2 : ℝ) * Real.exp (-r) := by positivity
    have hcongr : ∀ x : E,
        ‖r ^ (-1 / 2 : ℝ) * Real.exp (-r) * Δ (heatKernel (r + u) : E → ℝ) x‖ₑ =
          ENNReal.ofReal (r ^ (-1 / 2 : ℝ) * Real.exp (-r)) *
            ENNReal.ofReal |Δ (heatKernel (r + u) : E → ℝ) x| := fun x => by
      rw [eNorm_mul, Real.eNorm_eq_ofReal hc, ← ofReal_norm, Real.norm_eq_abs]
    simp_rw [hcongr]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_laplacian_heatKernel hru).abs
        (.of_forall fun _ => abs_nonneg _),
      ← ENNReal.ofReal_mul hc]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    calc r ^ (-1 / 2 : ℝ) * Real.exp (-r) *
            ∫ x : E, |Δ (heatKernel (r + u) : E → ℝ) x|
        ≤ r ^ (-1 / 2 : ℝ) * 1 * (lapHeatL1Const d / (r + u)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity))
            (integral_abs_laplacian_heatKernel_le hru)
            (integral_nonneg fun _ => abs_nonneg _) (by positivity)
      _ = lapHeatL1Const d * (r ^ (-1 / 2 : ℝ) * (r + u) ^ (-1 : ℝ)) := by
          rw [Real.rpow_neg_one, div_eq_mul_inv]; ring
  have hle := setLIntegral_mono' (μ := volume) measurableSet_Ioi hinner
  have hdom_int :=
    (integrableOn_rpow_neg_half_mul_add_rpow hu (by norm_num : (-1 : ℝ) < -1 / 2)).const_mul
      (lapHeatL1Const d)
  refine hle.trans_lt ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hdom_int
    ((ae_restrict_mem measurableSet_Ioi).mono fun r hr => by
      have : 0 < r := hr; have := lapHeatL1Const_pos d; positivity)]
  exact ENNReal.ofReal_lt_top

theorem integrable_stochasticLapKernel {u : ℝ} (hu : 0 < u) :
    Integrable (stochasticLapKernel d u) volume := by
  have heq : stochasticLapKernel d u = fun x =>
      -(Real.Gamma (1 / 2))⁻¹ *
        ∫ r in Ioi (0 : ℝ), r ^ (-1 / 2 : ℝ) * Real.exp (-r) *
          Δ (heatKernel (r + u) : EuclideanSpace ℝ (Fin d) → ℝ) x := by
    ext x; exact stochasticLapKernel_of_pos hu x
  rw [heq]
  exact ((integrable_lapSubordinate_prod (d := d) hu).integral_prod_right).const_mul _

/-- `L¹` bound for `N_u^{(1)}`: `∫ |N_u^{(1)}(x)| dx ≤ stochasticLapL1Const d * u^{-1/2}`. -/
theorem integral_abs_stochasticLapKernel_le {u : ℝ} (hu : 0 < u) :
    ∫ x : EuclideanSpace ℝ (Fin d), |stochasticLapKernel d u x| ≤
      stochasticLapL1Const d * u ^ (-1 / 2 : ℝ) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hprod := integrable_lapSubordinate_prod (d := d) hu
  have hγ : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  have hpt : ∀ x : E, |stochasticLapKernel d u x| ≤
      (Real.Gamma (1 / 2))⁻¹ *
        ∫ r in Ioi (0 : ℝ),
          |r ^ (-1 / 2 : ℝ) * Real.exp (-r) * Δ (heatKernel (r + u) : E → ℝ) x| := fun x => by
    rw [stochasticLapKernel_of_pos hu, abs_mul, abs_neg, abs_of_pos (inv_pos.2 hγ)]
    exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) (inv_nonneg.2 hγ.le)
  calc ∫ x : E, |stochasticLapKernel d u x|
      ≤ ∫ x : E, (Real.Gamma (1 / 2))⁻¹ *
          ∫ r in Ioi (0 : ℝ),
            |r ^ (-1 / 2 : ℝ) * Real.exp (-r) * Δ (heatKernel (r + u) : E → ℝ) x| :=
        integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
          (hprod.abs.integral_prod_right.const_mul _) (.of_forall hpt)
    _ = (Real.Gamma (1 / 2))⁻¹ *
          ∫ r in Ioi (0 : ℝ), ∫ x : E,
            |r ^ (-1 / 2 : ℝ) * Real.exp (-r) * Δ (heatKernel (r + u) : E → ℝ) x| := by
        rw [integral_const_mul, ← integral_integral_swap hprod.abs]
    _ ≤ (Real.Gamma (1 / 2))⁻¹ *
          ∫ r in Ioi (0 : ℝ), lapHeatL1Const d * (r ^ (-1 / 2 : ℝ) * (r + u) ^ (-1 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_on hprod.abs.integral_prod_left
          ((integrableOn_rpow_neg_half_mul_add_rpow hu (by norm_num)).const_mul _)
          measurableSet_Ioi fun r hr => ?_) (inv_nonneg.2 hγ.le)
        have hr0 : 0 < r := hr
        have hru : 0 < r + u := by linarith
        have hc : 0 ≤ r ^ (-1 / 2 : ℝ) * Real.exp (-r) := by positivity
        have hexp : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
        have hpull : ∀ x : E,
            |r ^ (-1 / 2 : ℝ) * Real.exp (-r) * Δ (heatKernel (r + u) : E → ℝ) x| =
              (r ^ (-1 / 2 : ℝ) * Real.exp (-r)) * |Δ (heatKernel (r + u) : E → ℝ) x| := fun x => by
          rw [abs_mul, abs_of_nonneg hc]
        simp_rw [hpull, integral_const_mul]
        calc r ^ (-1 / 2 : ℝ) * Real.exp (-r) * ∫ x : E, |Δ (heatKernel (r + u) : E → ℝ) x|
            ≤ r ^ (-1 / 2 : ℝ) * 1 * (lapHeatL1Const d / (r + u)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity))
                (integral_abs_laplacian_heatKernel_le hru)
                (integral_nonneg fun _ => abs_nonneg _) (by positivity)
          _ = lapHeatL1Const d * (r ^ (-1 / 2 : ℝ) * (r + u) ^ (-1 : ℝ)) := by
              rw [Real.rpow_neg_one, div_eq_mul_inv]; ring
    _ = (Real.Gamma (1 / 2))⁻¹ * (lapHeatL1Const d *
          ∫ r in Ioi (0 : ℝ), r ^ (-1 / 2 : ℝ) * (r + u) ^ (-1 : ℝ)) := by
        rw [integral_const_mul]
    _ ≤ (Real.Gamma (1 / 2))⁻¹ * (lapHeatL1Const d *
          ((2 - 1 / ((-1 : ℝ) + 1 / 2)) * u ^ ((-1 : ℝ) + 1 / 2))) := by
        have := lapHeatL1Const_pos d
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (integral_rpow_neg_half_mul_add_rpow_le hu (by norm_num)) this.le) (inv_nonneg.2 hγ.le)
    _ = stochasticLapL1Const d * u ^ (-1 / 2 : ℝ) := by
        unfold stochasticLapL1Const
        rw [show (-1 : ℝ) + 1 / 2 = -1 / 2 by norm_num]
        ring

/-- Uniform spatial tail bound: for ALL `u > 0` and `r > 0`,
`∫_{2r ≤ ‖x‖} |N_u^{(1)}(x)| dx ≤ stochasticLapTailConst d / r`. -/
theorem setIntegral_abs_stochasticLapKernel_le_of_norm_ge {u r : ℝ} (hu : 0 < u) (hr : 0 < r) :
    ∫ x in {x : EuclideanSpace ℝ (Fin d) | 2 * r ≤ ‖x‖}, |stochasticLapKernel d u x| ≤
      stochasticLapTailConst d / r := by
  let E := EuclideanSpace ℝ (Fin d)
  set S : Set E := {x : E | 2 * r ≤ ‖x‖}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_const continuous_norm.measurable
  have hprod : Integrable (fun p : ℝ × E =>
      |p.1 ^ (-1 / 2 : ℝ) * Real.exp (-p.1) * Δ (heatKernel (p.1 + u) : E → ℝ) p.2|)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict S)) :=
    (integrable_lapSubordinate_prod (d := d) hu).abs.mono_measure
      (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have hγ : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  set Cd : ℝ := 4 * (2 + (d : ℝ) / 2) * (4 : ℝ) ^ ((d : ℝ) / 2)
  have hCd_nn : 0 ≤ Cd := by positivity
  have hpt : ∀ x : E, |stochasticLapKernel d u x| ≤
      (Real.Gamma (1 / 2))⁻¹ *
        ∫ t in Ioi (0 : ℝ),
          |t ^ (-1 / 2 : ℝ) * Real.exp (-t) * Δ (heatKernel (t + u) : E → ℝ) x| := fun x => by
    rw [stochasticLapKernel_of_pos hu, abs_mul, abs_neg, abs_of_pos (inv_pos.2 hγ)]
    exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (inv_nonneg.2 hγ.le)
  have hstep1 : ∫ x in S, |stochasticLapKernel d u x| ≤
      (Real.Gamma (1 / 2))⁻¹ *
        ∫ t in Ioi (0 : ℝ), ∫ x in S,
          |t ^ (-1 / 2 : ℝ) * Real.exp (-t) * Δ (heatKernel (t + u) : E → ℝ) x| := by
    calc ∫ x in S, |stochasticLapKernel d u x|
        ≤ ∫ x in S, (Real.Gamma (1 / 2))⁻¹ *
            ∫ t in Ioi (0 : ℝ),
              |t ^ (-1 / 2 : ℝ) * Real.exp (-t) * Δ (heatKernel (t + u) : E → ℝ) x| :=
          setIntegral_mono_on (integrable_stochasticLapKernel hu).abs.integrableOn
            (hprod.integral_prod_right.const_mul _) hS_meas fun x _ => hpt x
      _ = (Real.Gamma (1 / 2))⁻¹ *
            ∫ t in Ioi (0 : ℝ), ∫ x in S,
              |t ^ (-1 / 2 : ℝ) * Real.exp (-t) * Δ (heatKernel (t + u) : E → ℝ) x| := by
          rw [integral_const_mul, ← integral_integral_swap hprod]
  have hinner_int : IntegrableOn (fun t : ℝ => ∫ x in S,
      |t ^ (-1 / 2 : ℝ) * Real.exp (-t) * Δ (heatKernel (t + u) : E → ℝ) x|) (Ioi 0) volume :=
    hprod.integral_prod_left
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hI1 : IntegrableOn (fun t : ℝ => ∫ x in S,
      |t ^ (-1 / 2 : ℝ) * Real.exp (-t) * Δ (heatKernel (t + u) : E → ℝ) x|)
      (Ioc 0 (r ^ 2)) volume := hinner_int.mono_set Ioc_subset_Ioi_self
  have hI2 : IntegrableOn (fun t : ℝ => ∫ x in S,
      |t ^ (-1 / 2 : ℝ) * Real.exp (-t) * Δ (heatKernel (t + u) : E → ℝ) x|)
      (Ioi (r ^ 2)) volume := hinner_int.mono_set (Ioi_subset_Ioi hr2.le)
  have hpart1 : ∫ t in Ioc (0 : ℝ) (r ^ 2), ∫ x in S,
      |t ^ (-1 / 2 : ℝ) * Real.exp (-t) * Δ (heatKernel (t + u) : E → ℝ) x| ≤
      2 * Cd / r := by
    calc ∫ t in Ioc (0 : ℝ) (r ^ 2), ∫ x in S,
            |t ^ (-1 / 2 : ℝ) * Real.exp (-t) * Δ (heatKernel (t + u) : E → ℝ) x|
        ≤ ∫ t in Ioc (0 : ℝ) (r ^ 2), (Cd / r ^ 2) * t ^ (-1 / 2 : ℝ) := by
          refine setIntegral_mono_on hI1
            ((integrableOn_Ioc_rpow_neg_half hr2).const_mul _) measurableSet_Ioc fun t ht => ?_
          have ht0 : 0 < t := ht.1
          have htu : 0 < t + u := by linarith
          have hc : 0 ≤ t ^ (-1 / 2 : ℝ) * Real.exp (-t) := by positivity
          have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
          have hpull : ∀ x : E,
              |t ^ (-1 / 2 : ℝ) * Real.exp (-t) * Δ (heatKernel (t + u) : E → ℝ) x| =
                (t ^ (-1 / 2 : ℝ) * Real.exp (-t)) * |Δ (heatKernel (t + u) : E → ℝ) x| :=
            fun x => by rw [abs_mul, abs_of_nonneg hc]
          simp_rw [hpull, integral_const_mul]
          calc t ^ (-1 / 2 : ℝ) * Real.exp (-t) *
                  ∫ x in S, |Δ (heatKernel (t + u) : E → ℝ) x|
              ≤ t ^ (-1 / 2 : ℝ) * 1 * (Cd / r ^ 2) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity))
                  (setIntegral_abs_laplacian_heatKernel_le_of_norm_ge htu hr)
                  (setIntegral_nonneg hS_meas fun _ _ => abs_nonneg _) (by positivity)
            _ = (Cd / r ^ 2) * t ^ (-1 / 2 : ℝ) := by ring
      _ = (Cd / r ^ 2) * (2 * (r ^ 2) ^ (1 / 2 : ℝ)) := by
          rw [integral_const_mul, integral_Ioc_rpow_neg_half hr2]
      _ = 2 * Cd / r := by
          rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
          norm_num
          field_simp [hr.ne']
  have hpart2 : ∫ t in Ioi (r ^ 2), ∫ x in S,
      |t ^ (-1 / 2 : ℝ) * Real.exp (-t) * Δ (heatKernel (t + u) : E → ℝ) x| ≤
      2 * lapHeatL1Const d / r := by
    have hdom : IntegrableOn (fun t : ℝ => lapHeatL1Const d * t ^ (-3 / 2 : ℝ)) (Ioi (r ^ 2))
        volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) hr2).const_mul _
    calc ∫ t in Ioi (r ^ 2), ∫ x in S,
            |t ^ (-1 / 2 : ℝ) * Real.exp (-t) * Δ (heatKernel (t + u) : E → ℝ) x|
        ≤ ∫ t in Ioi (r ^ 2), lapHeatL1Const d * t ^ (-3 / 2 : ℝ) := by
          refine setIntegral_mono_on hI2 hdom measurableSet_Ioi fun t ht => ?_
          have ht0 : 0 < t := hr2.trans ht
          have htu : 0 < t + u := by linarith
          have hc : 0 ≤ t ^ (-1 / 2 : ℝ) * Real.exp (-t) := by positivity
          have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
          have hpull : ∀ x : E,
              |t ^ (-1 / 2 : ℝ) * Real.exp (-t) * Δ (heatKernel (t + u) : E → ℝ) x| =
                (t ^ (-1 / 2 : ℝ) * Real.exp (-t)) * |Δ (heatKernel (t + u) : E → ℝ) x| :=
            fun x => by rw [abs_mul, abs_of_nonneg hc]
          simp_rw [hpull, integral_const_mul]
          have htail_le : ∫ x in S, |Δ (heatKernel (t + u) : E → ℝ) x| ≤
              lapHeatL1Const d / t :=
            (setIntegral_le_integral (integrable_laplacian_heatKernel htu).abs
              (.of_forall fun _ => abs_nonneg _)).trans
              ((integral_abs_laplacian_heatKernel_le htu).trans
                (div_le_div_of_nonneg_left (lapHeatL1Const_pos d).le ht0 (by linarith)))
          calc t ^ (-1 / 2 : ℝ) * Real.exp (-t) *
                  ∫ x in S, |Δ (heatKernel (t + u) : E → ℝ) x|
              ≤ t ^ (-1 / 2 : ℝ) * 1 * (lapHeatL1Const d / t) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity))
                  htail_le (setIntegral_nonneg hS_meas fun _ _ => abs_nonneg _) (by positivity)
            _ = lapHeatL1Const d * t ^ (-3 / 2 : ℝ) := by
                rw [show (-3 / 2 : ℝ) = (-1 / 2 : ℝ) + (-1 : ℝ) by norm_num, Real.rpow_add ht0,
                  Real.rpow_neg_one, div_eq_mul_inv]
                ring
      _ = lapHeatL1Const d * (-(r ^ 2) ^ (-3 / 2 + 1 : ℝ) / (-3 / 2 + 1)) := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) hr2]
      _ = 2 * lapHeatL1Const d / r := by
          rw [show (-3 / 2 + 1 : ℝ) = -1 / 2 by norm_num, ← Real.rpow_natCast r 2,
            ← Real.rpow_mul hr.le]
          norm_num
          rw [Real.rpow_neg_one]
          ring
  refine hstep1.trans ?_
  rw [← Set.Ioc_union_Ioi_eq_Ioi hr2.le,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hI1 hI2]
  calc (Real.Gamma (1 / 2))⁻¹ *
          ((∫ t in Ioc (0 : ℝ) (r ^ 2), ∫ x in S,
              |t ^ (-1 / 2 : ℝ) * Real.exp (-t) * Δ (heatKernel (t + u) : E → ℝ) x|) +
           (∫ t in Ioi (r ^ 2), ∫ x in S,
              |t ^ (-1 / 2 : ℝ) * Real.exp (-t) * Δ (heatKernel (t + u) : E → ℝ) x|))
      ≤ (Real.Gamma (1 / 2))⁻¹ * (2 * Cd / r + 2 * lapHeatL1Const d / r) :=
        mul_le_mul_of_nonneg_left (add_le_add hpart1 hpart2) (inv_nonneg.2 hγ.le)
    _ = stochasticLapTailConst d / r := by
        unfold stochasticLapTailConst; simp only [Cd]; ring

/-- Scale-invariant spatial translation `L¹` bound for `N_u^{(1)}`. -/
theorem exists_integral_abs_stochasticLapKernel_sub_space_le (d : ℕ) :
    ∃ C > 0, ∀ u : ℝ, 0 < u → ∀ h : EuclideanSpace ℝ (Fin d),
      ∫ x : EuclideanSpace ℝ (Fin d),
        |stochasticLapKernel d u (x - h) - stochasticLapKernel d u x| ≤
        C * ‖h‖ * u ^ (-1 : ℝ) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨Csp, hCsp, hsp⟩ := exists_integral_abs_laplacian_heatKernel_sub_space_le d
  have hγ : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨3 * (Real.Gamma (1 / 2))⁻¹ * Csp, by positivity, fun u hu h => ?_⟩
  have hprod1 := integrable_lapSubordinate_prod (d := d) hu
  have hprod2 : Integrable (fun p : ℝ × E =>
      p.1 ^ (-1 / 2 : ℝ) * Real.exp (-p.1) * Δ (heatKernel (p.1 + u) : E → ℝ) (p.2 - h))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hmp : MeasurePreserving (fun p : ℝ × E => (p.1, p.2 - h))
        ((volume.restrict (Ioi (0 : ℝ))).prod volume)
        ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
      (MeasurePreserving.id _).prod (measurePreserving_sub_right volume h)
    exact hmp.integrable_comp_of_integrable hprod1
  have hdiff := hprod2.sub hprod1
  have hpt : ∀ᵐ x : E ∂volume,
      |stochasticLapKernel d u (x - h) - stochasticLapKernel d u x| ≤
        (Real.Gamma (1 / 2))⁻¹ * ∫ r in Ioi (0 : ℝ),
          |r ^ (-1 / 2 : ℝ) * Real.exp (-r) *
            (Δ (heatKernel (r + u) : E → ℝ) (x - h) - Δ (heatKernel (r + u) : E → ℝ) x)| := by
    filter_upwards [hprod2.prod_left_ae, hprod1.prod_left_ae] with x hx2 hx1
    rw [stochasticLapKernel_of_pos hu, stochasticLapKernel_of_pos hu, ← mul_sub,
      ← integral_sub hx2 hx1, abs_mul, abs_neg, abs_of_pos (inv_pos.2 hγ)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hγ.le)
    refine abs_integral_le_integral_abs.trans_eq ?_
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => by ring_nf
  have hdiff_eq : (fun p : ℝ × E =>
      |p.1 ^ (-1 / 2 : ℝ) * Real.exp (-p.1) *
        (Δ (heatKernel (p.1 + u) : E → ℝ) (p.2 - h) - Δ (heatKernel (p.1 + u) : E → ℝ) p.2)|) =
      fun p : ℝ × E =>
        |p.1 ^ (-1 / 2 : ℝ) * Real.exp (-p.1) * Δ (heatKernel (p.1 + u) : E → ℝ) (p.2 - h) -
          p.1 ^ (-1 / 2 : ℝ) * Real.exp (-p.1) * Δ (heatKernel (p.1 + u) : E → ℝ) p.2| := by
    ext p; ring_nf
  have hdiff_abs : Integrable (fun p : ℝ × E =>
      |p.1 ^ (-1 / 2 : ℝ) * Real.exp (-p.1) *
        (Δ (heatKernel (p.1 + u) : E → ℝ) (p.2 - h) - Δ (heatKernel (p.1 + u) : E → ℝ) p.2)|)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    rw [hdiff_eq]; exact hdiff.abs
  calc ∫ x : E, |stochasticLapKernel d u (x - h) - stochasticLapKernel d u x|
      ≤ ∫ x : E, (Real.Gamma (1 / 2))⁻¹ * ∫ r in Ioi (0 : ℝ),
          |r ^ (-1 / 2 : ℝ) * Real.exp (-r) *
            (Δ (heatKernel (r + u) : E → ℝ) (x - h) - Δ (heatKernel (r + u) : E → ℝ) x)| :=
        integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
          (hdiff_abs.integral_prod_right.const_mul _) hpt
    _ = (Real.Gamma (1 / 2))⁻¹ * ∫ r in Ioi (0 : ℝ), ∫ x : E,
          |r ^ (-1 / 2 : ℝ) * Real.exp (-r) *
            (Δ (heatKernel (r + u) : E → ℝ) (x - h) - Δ (heatKernel (r + u) : E → ℝ) x)| := by
        rw [integral_const_mul, ← integral_integral_swap hdiff_abs]
    _ ≤ (Real.Gamma (1 / 2))⁻¹ * ∫ r in Ioi (0 : ℝ),
          (Csp * ‖h‖) * (r ^ (-1 / 2 : ℝ) * (r + u) ^ (-3 / 2 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_on hdiff_abs.integral_prod_left
          ((integrableOn_rpow_neg_half_mul_add_rpow hu (by norm_num)).const_mul _)
          measurableSet_Ioi fun r hr => ?_) (inv_nonneg.2 hγ.le)
        have hr0 : 0 < r := hr
        have hru : 0 < r + u := by linarith
        have hc : 0 ≤ r ^ (-1 / 2 : ℝ) * Real.exp (-r) := by positivity
        have hexp : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
        have hpull : ∀ x : E,
            |r ^ (-1 / 2 : ℝ) * Real.exp (-r) *
              (Δ (heatKernel (r + u) : E → ℝ) (x - h) - Δ (heatKernel (r + u) : E → ℝ) x)| =
            (r ^ (-1 / 2 : ℝ) * Real.exp (-r)) *
              |Δ (heatKernel (r + u) : E → ℝ) (x - h) - Δ (heatKernel (r + u) : E → ℝ) x| :=
          fun x => by rw [abs_mul, abs_of_nonneg hc]
        simp_rw [hpull, integral_const_mul]
        calc r ^ (-1 / 2 : ℝ) * Real.exp (-r) * ∫ x : E,
                |Δ (heatKernel (r + u) : E → ℝ) (x - h) - Δ (heatKernel (r + u) : E → ℝ) x|
            ≤ r ^ (-1 / 2 : ℝ) * 1 * (Csp * ‖h‖ * (r + u) ^ (-3 / 2 : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity))
                (hsp (r + u) hru h) (integral_nonneg fun _ => abs_nonneg _) (by positivity)
          _ = (Csp * ‖h‖) * (r ^ (-1 / 2 : ℝ) * (r + u) ^ (-3 / 2 : ℝ)) := by ring
    _ = (Real.Gamma (1 / 2))⁻¹ * ((Csp * ‖h‖) *
          ∫ r in Ioi (0 : ℝ), r ^ (-1 / 2 : ℝ) * (r + u) ^ (-3 / 2 : ℝ)) := by
        rw [integral_const_mul]
    _ ≤ (Real.Gamma (1 / 2))⁻¹ * ((Csp * ‖h‖) *
          ((2 - 1 / ((-3 / 2 : ℝ) + 1 / 2)) * u ^ ((-3 / 2 : ℝ) + 1 / 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (integral_rpow_neg_half_mul_add_rpow_le hu (by norm_num)) (by positivity))
          (inv_nonneg.2 hγ.le)
    _ = (3 * (Real.Gamma (1 / 2))⁻¹ * Csp) * ‖h‖ * u ^ (-1 : ℝ) := by
        rw [show (-3 / 2 : ℝ) + 1 / 2 = -1 by norm_num]; ring

/-- Scale-invariant temporal difference `L¹` bound for `N_u^{(1)}`. -/
theorem exists_integral_abs_stochasticLapKernel_sub_time_le (d : ℕ) :
    ∃ C > 0, ∀ a b : ℝ, 0 < a → a ≤ b → b ≤ 2 * a →
      ∫ x : EuclideanSpace ℝ (Fin d),
        |stochasticLapKernel d b x - stochasticLapKernel d a x| ≤
        C * (b - a) * a ^ (-3 / 2 : ℝ) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨Ctm, hCtm, htm⟩ := exists_integral_abs_laplacian_heatKernel_sub_time_le d
  have hγ : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨(8 / 3) * (Real.Gamma (1 / 2))⁻¹ * Ctm, by positivity, fun a b ha hab hb2 => ?_⟩
  have hb : 0 < b := ha.trans_le hab
  have hprod_b := integrable_lapSubordinate_prod (d := d) hb
  have hprod_a := integrable_lapSubordinate_prod (d := d) ha
  have hdiff := hprod_b.sub hprod_a
  have hpt : ∀ᵐ x : E ∂volume,
      |stochasticLapKernel d b x - stochasticLapKernel d a x| ≤
        (Real.Gamma (1 / 2))⁻¹ * ∫ r in Ioi (0 : ℝ),
          |r ^ (-1 / 2 : ℝ) * Real.exp (-r) *
            (Δ (heatKernel (r + b) : E → ℝ) x - Δ (heatKernel (r + a) : E → ℝ) x)| := by
    filter_upwards [hprod_b.prod_left_ae, hprod_a.prod_left_ae] with x hxb hxa
    rw [stochasticLapKernel_of_pos hb, stochasticLapKernel_of_pos ha, ← mul_sub,
      ← integral_sub hxb hxa, abs_mul, abs_neg, abs_of_pos (inv_pos.2 hγ)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hγ.le)
    refine abs_integral_le_integral_abs.trans_eq ?_
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => by ring_nf
  have hdiff_eq : (fun p : ℝ × E =>
      |p.1 ^ (-1 / 2 : ℝ) * Real.exp (-p.1) *
        (Δ (heatKernel (p.1 + b) : E → ℝ) p.2 - Δ (heatKernel (p.1 + a) : E → ℝ) p.2)|) =
      fun p : ℝ × E =>
        |p.1 ^ (-1 / 2 : ℝ) * Real.exp (-p.1) * Δ (heatKernel (p.1 + b) : E → ℝ) p.2 -
          p.1 ^ (-1 / 2 : ℝ) * Real.exp (-p.1) * Δ (heatKernel (p.1 + a) : E → ℝ) p.2| := by
    ext p; ring_nf
  have hdiff_abs : Integrable (fun p : ℝ × E =>
      |p.1 ^ (-1 / 2 : ℝ) * Real.exp (-p.1) *
        (Δ (heatKernel (p.1 + b) : E → ℝ) p.2 - Δ (heatKernel (p.1 + a) : E → ℝ) p.2)|)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    rw [hdiff_eq]; exact hdiff.abs
  have hba0 : 0 ≤ b - a := sub_nonneg.2 hab
  calc ∫ x : E, |stochasticLapKernel d b x - stochasticLapKernel d a x|
      ≤ ∫ x : E, (Real.Gamma (1 / 2))⁻¹ * ∫ r in Ioi (0 : ℝ),
          |r ^ (-1 / 2 : ℝ) * Real.exp (-r) *
            (Δ (heatKernel (r + b) : E → ℝ) x - Δ (heatKernel (r + a) : E → ℝ) x)| :=
        integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
          (hdiff_abs.integral_prod_right.const_mul _) hpt
    _ = (Real.Gamma (1 / 2))⁻¹ * ∫ r in Ioi (0 : ℝ), ∫ x : E,
          |r ^ (-1 / 2 : ℝ) * Real.exp (-r) *
            (Δ (heatKernel (r + b) : E → ℝ) x - Δ (heatKernel (r + a) : E → ℝ) x)| := by
        rw [integral_const_mul, ← integral_integral_swap hdiff_abs]
    _ ≤ (Real.Gamma (1 / 2))⁻¹ * ∫ r in Ioi (0 : ℝ),
          (Ctm * (b - a)) * (r ^ (-1 / 2 : ℝ) * (r + a) ^ (-2 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_on hdiff_abs.integral_prod_left
          ((integrableOn_rpow_neg_half_mul_add_rpow ha (by norm_num)).const_mul _)
          measurableSet_Ioi fun r hr => ?_) (inv_nonneg.2 hγ.le)
        have hr0 : 0 < r := hr
        have hra : 0 < r + a := by linarith
        have hc : 0 ≤ r ^ (-1 / 2 : ℝ) * Real.exp (-r) := by positivity
        have hexp : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
        have hpull : ∀ x : E,
            |r ^ (-1 / 2 : ℝ) * Real.exp (-r) *
              (Δ (heatKernel (r + b) : E → ℝ) x - Δ (heatKernel (r + a) : E → ℝ) x)| =
            (r ^ (-1 / 2 : ℝ) * Real.exp (-r)) *
              |Δ (heatKernel (r + b) : E → ℝ) x - Δ (heatKernel (r + a) : E → ℝ) x| :=
          fun x => by rw [abs_mul, abs_of_nonneg hc]
        simp_rw [hpull, integral_const_mul]
        have hbd := htm (r + a) (r + b) hra (by linarith) (by linarith)
        rw [show r + b - (r + a) = b - a by ring] at hbd
        calc r ^ (-1 / 2 : ℝ) * Real.exp (-r) * ∫ x : E,
                |Δ (heatKernel (r + b) : E → ℝ) x - Δ (heatKernel (r + a) : E → ℝ) x|
            ≤ r ^ (-1 / 2 : ℝ) * 1 * (Ctm * (b - a) * (r + a) ^ (-2 : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity))
                hbd (integral_nonneg fun _ => abs_nonneg _) (by positivity)
          _ = (Ctm * (b - a)) * (r ^ (-1 / 2 : ℝ) * (r + a) ^ (-2 : ℝ)) := by ring
    _ = (Real.Gamma (1 / 2))⁻¹ * ((Ctm * (b - a)) *
          ∫ r in Ioi (0 : ℝ), r ^ (-1 / 2 : ℝ) * (r + a) ^ (-2 : ℝ)) := by
        rw [integral_const_mul]
    _ ≤ (Real.Gamma (1 / 2))⁻¹ * ((Ctm * (b - a)) *
          ((2 - 1 / ((-2 : ℝ) + 1 / 2)) * a ^ ((-2 : ℝ) + 1 / 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (integral_rpow_neg_half_mul_add_rpow_le ha (by norm_num)) (by positivity))
          (inv_nonneg.2 hγ.le)
    _ = ((8 / 3) * (Real.Gamma (1 / 2))⁻¹ * Ctm) * (b - a) * a ^ (-3 / 2 : ℝ) := by
        rw [show (-2 : ℝ) + 1 / 2 = -3 / 2 by norm_num]; ring

/-- Spatial Fourier transform of `N_u^{(1)}`:
`𝓕 N_u^{(1)}(ξ) = 4π² ‖ξ‖² (1 + 4π² ‖ξ‖²)^{-1/2} exp(-4π² u ‖ξ‖²)`. -/
theorem fourier_stochasticLapKernel {u : ℝ} (hu : 0 < u) (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin d) => (stochasticLapKernel d u x : ℂ)) ξ =
      ((4 * π ^ 2 * ‖ξ‖ ^ 2 * (1 + 4 * π ^ 2 * ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) *
        Real.exp (-(4 * π ^ 2 * u * ‖ξ‖ ^ 2)) : ℝ) : ℂ) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hprod := integrable_lapSubordinate_prod (d := d) hu
  have hprod_c : Integrable (fun p : ℝ × E =>
      𝐞 (-⟪p.2, ξ⟫) •
        ((p.1 ^ (-1 / 2 : ℝ) * Real.exp (-p.1) *
          Δ (heatKernel (p.1 + u) : E → ℝ) p.2 : ℝ) : ℂ))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hchar : Continuous (fun p : ℝ × E => 𝐞 (-⟪p.2, ξ⟫)) :=
      Real.continuous_fourierChar.comp
        ((continuous_inner.comp (continuous_snd.prodMk continuous_const)).neg)
    have hm : AEStronglyMeasurable (fun p : ℝ × E =>
        𝐞 (-⟪p.2, ξ⟫) •
          ((p.1 ^ (-1 / 2 : ℝ) * Real.exp (-p.1) *
            Δ (heatKernel (p.1 + u) : E → ℝ) p.2 : ℝ) : ℂ))
        ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
      hchar.aestronglyMeasurable.smul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hprod.aestronglyMeasurable)
    refine hprod.norm.mono' hm (.of_forall fun p => ?_)
    rw [Circle.norm_smul, Complex.norm_real]
  rw [Real.fourier_eq]
  have hrew : ∀ x : E,
      𝐞 (-⟪x, ξ⟫) • (stochasticLapKernel d u x : ℂ) =
        ((-(Real.Gamma (1 / 2))⁻¹ : ℝ) : ℂ) *
          ∫ r in Ioi (0 : ℝ), 𝐞 (-⟪x, ξ⟫) •
            ((r ^ (-1 / 2 : ℝ) * Real.exp (-r) *
              Δ (heatKernel (r + u) : E → ℝ) x : ℝ) : ℂ) := fun x => by
    simp_rw [Circle.smul_def, smul_eq_mul]
    rw [stochasticLapKernel_of_pos hu, Complex.ofReal_mul, ← integral_complex_ofReal,
      mul_left_comm, ← integral_const_mul]
  simp_rw [hrew]
  rw [integral_const_mul, ← integral_integral_swap hprod_c]
  have hinner : ∀ r ∈ Ioi (0 : ℝ),
      ∫ x : E, 𝐞 (-⟪x, ξ⟫) •
          ((r ^ (-1 / 2 : ℝ) * Real.exp (-r) * Δ (heatKernel (r + u) : E → ℝ) x : ℝ) : ℂ) =
        ((-(4 * π ^ 2 * ‖ξ‖ ^ 2) *
          (r ^ (-1 / 2 : ℝ) * Real.exp (-((1 + 4 * π ^ 2 * ‖ξ‖ ^ 2) * r))) *
          Real.exp (-(4 * π ^ 2 * u * ‖ξ‖ ^ 2)) : ℝ) : ℂ) := fun r hr => by
    have hru : 0 < r + u := by have : 0 < r := hr; linarith
    have hpull : ∀ x : E,
        𝐞 (-⟪x, ξ⟫) •
            ((r ^ (-1 / 2 : ℝ) * Real.exp (-r) * Δ (heatKernel (r + u) : E → ℝ) x : ℝ) : ℂ) =
          ((r ^ (-1 / 2 : ℝ) * Real.exp (-r) : ℝ) : ℂ) *
            (𝐞 (-⟪x, ξ⟫) • (Δ (heatKernel (r + u) : E → ℝ) x : ℂ)) := fun x => by
      rw [Complex.ofReal_mul, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]; ring
    simp_rw [hpull, integral_const_mul]
    have hf := fourier_laplacian_heatKernel (d := d) hru ξ
    rw [Real.fourier_eq] at hf
    rw [hf, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    calc r ^ (-1 / 2 : ℝ) * Real.exp (-r) *
          (-(4 * π ^ 2 * ‖ξ‖ ^ 2) * Real.exp (-(4 * π ^ 2 * (r + u) * ‖ξ‖ ^ 2)))
        = -(4 * π ^ 2 * ‖ξ‖ ^ 2) *
            (r ^ (-1 / 2 : ℝ) *
              (Real.exp (-r) * Real.exp (-(4 * π ^ 2 * (r + u) * ‖ξ‖ ^ 2)))) := by ring
      _ = -(4 * π ^ 2 * ‖ξ‖ ^ 2) *
            (r ^ (-1 / 2 : ℝ) *
              (Real.exp (-((1 + 4 * π ^ 2 * ‖ξ‖ ^ 2) * r)) *
                Real.exp (-(4 * π ^ 2 * u * ‖ξ‖ ^ 2)))) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 3; ring
      _ = -(4 * π ^ 2 * ‖ξ‖ ^ 2) *
            (r ^ (-1 / 2 : ℝ) * Real.exp (-((1 + 4 * π ^ 2 * ‖ξ‖ ^ 2) * r))) *
            Real.exp (-(4 * π ^ 2 * u * ‖ξ‖ ^ 2)) := by ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_complex_ofReal,
    ← Complex.ofReal_mul]
  congr 1
  rw [integral_mul_const, integral_const_mul,
    show (-1 / 2 : ℝ) = (1 / 2 : ℝ) - 1 by norm_num,
    integral_Ioi_rpow_mul_exp_neg_mul (by norm_num : (0 : ℝ) < 1 / 2) (by positivity)]
  have hγ : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).ne'
  field_simp
  rw [show -(1 / 2 : ℝ) = (1 - 2) / 2 by norm_num]

/-- Semigroup compatibility of `N_u^{(1)}`: `N_u^{(1)} ⋆ K_ε = N_{u + ε}^{(1)}`. -/
theorem stochasticLapKernel_conv_heatKernel {u ε : ℝ} (hu : 0 < u) (hε : 0 < ε) :
    stochasticLapKernel d u ⋆ heatKernel ε = stochasticLapKernel d (u + ε) := by
  let E := EuclideanSpace ℝ (Fin d)
  ext x
  rw [convolution_lsmul_swap, stochasticLapKernel_of_pos (by linarith : 0 < u + ε)]
  simp only [smul_eq_mul]
  have hrew : ∀ y : E,
      stochasticLapKernel d u (x - y) * heatKernel ε y =
        -(Real.Gamma (1 / 2))⁻¹ *
          ∫ r in Ioi (0 : ℝ), r ^ (-1 / 2 : ℝ) * Real.exp (-r) *
            Δ (heatKernel (r + u) : E → ℝ) (x - y) * heatKernel ε y := fun y => by
    rw [stochasticLapKernel_of_pos hu, mul_assoc, ← integral_mul_const]
  simp_rw [hrew, integral_const_mul]
  congr 1
  have hprod : Integrable (fun p : E × ℝ =>
      p.2 ^ (-1 / 2 : ℝ) * Real.exp (-p.2) *
        Δ (heatKernel (p.2 + u) : E → ℝ) (x - p.1) * heatKernel ε p.1)
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hbase := integrable_lapSubordinate_prod (d := d) hu
    have hflip : Integrable (fun p : E × ℝ =>
        p.2 ^ (-1 / 2 : ℝ) * Real.exp (-p.2) *
          Δ (heatKernel (p.2 + u) : E → ℝ) (x - p.1))
        (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
      have hmp : MeasurePreserving (fun p : E × ℝ => (p.2, x - p.1))
          (volume.prod (volume.restrict (Ioi (0 : ℝ))))
          ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
        Measure.measurePreserving_swap.comp
          ((Measure.measurePreserving_sub_left volume x).prod (MeasurePreserving.id _))
      exact hmp.integrable_comp_of_integrable hbase
    set C : ℝ := (4 * π * ε) ^ (-(Module.finrank ℝ E : ℝ) / 2)
    refine (hflip.norm.mul_const C).mono'
      (hflip.aestronglyMeasurable.mul
        ((contDiff_heatKernel (k := ⊤) ε).continuous.comp continuous_fst).aestronglyMeasurable)
      (.of_forall fun p => ?_)
    rw [norm_mul, Real.norm_of_nonneg (heatKernel_pos hε p.1).le]
    exact mul_le_mul_of_nonneg_left (heatKernel_le hε p.1) (norm_nonneg _)
  rw [integral_integral_swap hprod]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hru : 0 < r + u := by have : 0 < r := hr; linarith
  simp_rw [mul_assoc, integral_const_mul]
  congr 1
  have hsg := congrFun (laplacian_heatKernel_convolution_heatKernel (d := d) hru hε) x
  rw [convolution_lsmul_swap] at hsg
  rw [show r + (u + ε) = (r + u) + ε by ring]
  simpa [smul_eq_mul] using hsg

end StochasticLapKernel

/-! ### Section 4: Combined stochastic half-order kernel `N_u = N_u^{(0)} + N_u^{(1)}` -/

section StochasticHalfKernel

variable {d : ℕ}

/-- Full stochastic half-order kernel `N_u = (1 - Δ)^{1/2} K_u = N_u^{(0)} + N_u^{(1)}`. -/
noncomputable def stochasticHalfKernel (d : ℕ) (u : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  stochasticSmoothKernel d u x + stochasticLapKernel d u x

theorem stochasticHalfKernel_def (d : ℕ) (u : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    stochasticHalfKernel d u x =
      stochasticSmoothKernel d u x + stochasticLapKernel d u x := rfl

@[simp]
theorem stochasticHalfKernel_of_nonpos {u : ℝ} (hu : u ≤ 0) (x : EuclideanSpace ℝ (Fin d)) :
    stochasticHalfKernel d u x = 0 := by
  simp [stochasticHalfKernel, hu]

@[simp]
theorem stochasticHalfKernel_neg (u : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    stochasticHalfKernel d u (-x) = stochasticHalfKernel d u x := by
  simp [stochasticHalfKernel]

theorem measurable_stochasticHalfKernel_uncurry (d : ℕ) :
    Measurable (fun z : ℝ × EuclideanSpace ℝ (Fin d) => stochasticHalfKernel d z.1 z.2) :=
  (measurable_stochasticSmoothKernel_uncurry d).add (measurable_stochasticLapKernel_uncurry d)

theorem integrable_stochasticHalfKernel {u : ℝ} (hu : 0 < u) :
    Integrable (stochasticHalfKernel d u) volume :=
  (integrable_stochasticSmoothKernel hu).add (integrable_stochasticLapKernel hu)

/-- Spatial Fourier transform of `N_u`:
`𝓕 N_u(ξ) = (1 + 4π² ‖ξ‖²)^{1/2} exp(-4π² u ‖ξ‖²)`. -/
theorem fourier_stochasticHalfKernel {u : ℝ} (hu : 0 < u) (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin d) => (stochasticHalfKernel d u x : ℂ)) ξ =
      (((1 + 4 * π ^ 2 * ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) *
        Real.exp (-(4 * π ^ 2 * u * ‖ξ‖ ^ 2)) : ℝ) : ℂ) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hchar : Continuous (fun x : E => 𝐞 (-⟪x, ξ⟫)) :=
    Real.continuous_fourierChar.comp
      ((continuous_inner.comp (continuous_id.prodMk continuous_const)).neg)
  have h1 : Integrable (fun x : E => 𝐞 (-⟪x, ξ⟫) • (stochasticSmoothKernel d u x : ℂ))
      volume := by
    refine (integrable_stochasticSmoothKernel hu).norm.mono'
      (hchar.aestronglyMeasurable.smul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable
          (integrable_stochasticSmoothKernel hu).aestronglyMeasurable))
      (.of_forall fun x => ?_)
    rw [Circle.norm_smul, Complex.norm_real]
  have h2 : Integrable (fun x : E => 𝐞 (-⟪x, ξ⟫) • (stochasticLapKernel d u x : ℂ))
      volume := by
    refine (integrable_stochasticLapKernel hu).norm.mono'
      (hchar.aestronglyMeasurable.smul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable
          (integrable_stochasticLapKernel hu).aestronglyMeasurable))
      (.of_forall fun x => ?_)
    rw [Circle.norm_smul, Complex.norm_real]
  have hadd : 𝓕 (fun x : E => (stochasticHalfKernel d u x : ℂ)) ξ =
      𝓕 (fun x : E => (stochasticSmoothKernel d u x : ℂ)) ξ +
      𝓕 (fun x : E => (stochasticLapKernel d u x : ℂ)) ξ := by
    rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq, ← integral_add h1 h2]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [stochasticHalfKernel_def, Complex.ofReal_add, smul_add]
  rw [hadd, fourier_stochasticSmoothKernel hu ξ, fourier_stochasticLapKernel hu ξ,
    ← Complex.ofReal_add]
  congr 1
  set a : ℝ := 1 + 4 * π ^ 2 * ‖ξ‖ ^ 2
  have ha : 0 < a := by positivity
  calc a ^ (-1 / 2 : ℝ) * Real.exp (-(4 * π ^ 2 * u * ‖ξ‖ ^ 2)) +
        4 * π ^ 2 * ‖ξ‖ ^ 2 * a ^ (-1 / 2 : ℝ) * Real.exp (-(4 * π ^ 2 * u * ‖ξ‖ ^ 2))
      = (a ^ (1 : ℝ) * a ^ (-1 / 2 : ℝ)) * Real.exp (-(4 * π ^ 2 * u * ‖ξ‖ ^ 2)) := by
        rw [Real.rpow_one]; simp only [a]; ring
    _ = a ^ (1 / 2 : ℝ) * Real.exp (-(4 * π ^ 2 * u * ‖ξ‖ ^ 2)) := by
        rw [← Real.rpow_add ha]; norm_num

/-- Semigroup compatibility of `N_u`: `N_u ⋆ K_ε = N_{u + ε}`. -/
theorem stochasticHalfKernel_conv_heatKernel {u ε : ℝ} (hu : 0 < u) (hε : 0 < ε) :
    stochasticHalfKernel d u ⋆ heatKernel ε = stochasticHalfKernel d (u + ε) := by
  let E := EuclideanSpace ℝ (Fin d)
  ext x
  set C : ℝ := (4 * π * ε) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hint1 : Integrable (fun y : E => stochasticSmoothKernel d u (x - y) * heatKernel ε y)
      volume := by
    have hshift := (integrable_stochasticSmoothKernel (d := d) hu).comp_sub_left x
    refine (hshift.norm.mul_const C).mono'
      (hshift.aestronglyMeasurable.mul
        (contDiff_heatKernel (k := ⊤) ε).continuous.aestronglyMeasurable)
      (.of_forall fun y => ?_)
    rw [norm_mul, Real.norm_of_nonneg (heatKernel_pos hε y).le]
    exact mul_le_mul_of_nonneg_left (heatKernel_le hε y) (norm_nonneg _)
  have hint2 : Integrable (fun y : E => stochasticLapKernel d u (x - y) * heatKernel ε y)
      volume := by
    have hshift := (integrable_stochasticLapKernel (d := d) hu).comp_sub_left x
    refine (hshift.norm.mul_const C).mono'
      (hshift.aestronglyMeasurable.mul
        (contDiff_heatKernel (k := ⊤) ε).continuous.aestronglyMeasurable)
      (.of_forall fun y => ?_)
    rw [norm_mul, Real.norm_of_nonneg (heatKernel_pos hε y).le]
    exact mul_le_mul_of_nonneg_left (heatKernel_le hε y) (norm_nonneg _)
  have h1 := congrFun (stochasticSmoothKernel_conv_heatKernel (d := d) hu hε) x
  have h2 := congrFun (stochasticLapKernel_conv_heatKernel (d := d) hu hε) x
  rw [convolution_lsmul_swap] at h1 h2 ⊢
  simp only [smul_eq_mul] at h1 h2 ⊢
  rw [stochasticHalfKernel_def, ← h1, ← h2, ← integral_add hint1 hint2]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [stochasticHalfKernel_def, add_mul]

end StochasticHalfKernel

end ProbabilityTheory
