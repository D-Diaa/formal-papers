/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MagneticSchrodinger.PolarMagnetic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Laptev–Weidl Magnetic Hardy Inequalities and Sharpness Witnesses

Proves the planar Laptev–Weidl magnetic Hardy inequality and its uniform self-similarly rescaled
counterpart on `ComplexW12 volume ⊤` for compactly supported continuous magnetic fields with
non-integer total flux (`0 < fluxDist B`), together with concrete positive (`radialTentField`) and
negative (`B = 0`) sharpness witnesses.

## Main declarations

* `MagneticSchrodinger.laptevWeidlConst`, `MagneticSchrodinger.laptevWeidlConst_def`,
  `MagneticSchrodinger.laptevWeidlConst_pos`: explicit positive constant
  `((fluxDist B)⁻¹² + 8 R² / (3 fluxDist B²) + 4 R²)⁻¹` when `B` vanishes outside radius `R > 0`.
* `MagneticSchrodinger.laptevWeidl_hardy_ofContDiffCompactSupport`: explicit-constant Laptev–Weidl
  magnetic Hardy inequality on `C¹_c(ℝ²; ℂ)`.
* `MagneticSchrodinger.laptevWeidl_hardy`, `MagneticSchrodinger.exists_laptevWeidl_hardy`:
  explicit-constant and existential Laptev–Weidl magnetic Hardy inequalities on all of
  `ComplexW12 volume ⊤` by test-function density.
* `MagneticSchrodinger.rescaled_laptevWeidl_hardy`,
  `MagneticSchrodinger.exists_rescaled_laptevWeidl_hardy`: uniform-in-`s` self-similarly rescaled
  Laptev–Weidl magnetic Hardy inequality with weight `(exp (-s) + ‖y‖²)⁻¹`.
* `MagneticSchrodinger.exists_laptevWeidl_hardy_radialTentField`,
  `MagneticSchrodinger.exists_rescaled_laptevWeidl_hardy_radialTentField`: positive non-vacuity
  witnesses for `radialTentField` (`fluxDist = 1 / 6 > 0`) with explicit constant `1 / 136`.
* `MagneticSchrodinger.not_laptevWeidl_hardy_zero`,
  `MagneticSchrodinger.not_laptevWeidl_hardy_transversePotential_zero`: sharpness / criticality
  refutation showing that no positive Hardy constant exists when `B = 0` (`fluxDist 0 = 0`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Real Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Topology

namespace MagneticSchrodinger

open PaperLib.MeasureTheory.Integral (polarPoint2 integral_euclideanTwo_eq_polar)

/-! ### Section 1: Explicit Constant and Polar Radial-Interior Estimates -/

/-- Explicit inverse-constant prefactor for the Laptev–Weidl magnetic Hardy inequality when
`B` vanishes on `{x | R ≤ ‖x‖}` (`R > 0`) and `0 < fluxDist B`. -/
def laptevWeidlConst (B : EuclideanSpace ℝ (Fin 2) → ℝ) (R : ℝ) : ℝ :=
  ((fluxDist B)⁻¹ ^ 2 + 8 * R ^ 2 / (3 * fluxDist B ^ 2) + 4 * R ^ 2)⁻¹

theorem laptevWeidlConst_def (B : EuclideanSpace ℝ (Fin 2) → ℝ) (R : ℝ) :
    laptevWeidlConst B R =
      ((fluxDist B)⁻¹ ^ 2 + 8 * R ^ 2 / (3 * fluxDist B ^ 2) + 4 * R ^ 2)⁻¹ :=
  (rfl)

/-- Positivity of `laptevWeidlConst B R` whenever `R > 0` and `0 < fluxDist B`. -/
theorem laptevWeidlConst_pos {B : EuclideanSpace ℝ (Fin 2) → ℝ} {R : ℝ}
    (hR : 0 < R) (hβ : 0 < fluxDist B) : 0 < laptevWeidlConst B R := by
  rw [laptevWeidlConst_def]; positivity

private theorem ae_of_ae_restrict_top {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    {μ : Measure E} {p : E → Prop} (h : ∀ᵐ x ∂μ.restrict (⊤ : Opens E), p x) :
    ∀ᵐ x ∂μ, p x := by rwa [Opens.coe_top, Measure.restrict_univ] at h

private theorem setIntegral_top_eq {E F : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E} {f : E → F} :
    ∫ x in ((⊤ : Opens E) : Set E), f x ∂μ = ∫ x, f x ∂μ := by
  rw [Opens.coe_top, setIntegral_univ]

private theorem integrableOn_Ioi_of_continuousOn_vanish {g : ℝ → ℝ} {a b : ℝ}
    (hmeas : Measurable g) (hcont : ContinuousOn g (Set.Icc a b))
    (hvan : ∀ r, a < r → b < r → g r = 0) :
    IntegrableOn g (Set.Ioi a) volume := by
  rw [← MeasureTheory.integrable_indicator_iff measurableSet_Ioi]
  refine ((MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr
    (hcont.integrableOn_compact isCompact_Icc)).mono
    (hmeas.aestronglyMeasurable.indicator measurableSet_Ioi) (ae_of_all _ fun r ↦ ?_)
  by_cases hr : r ∈ Set.Ioi a
  · rw [Set.indicator_of_mem hr]
    by_cases hle : r ≤ b
    · have hmem : r ∈ Set.Icc a b := ⟨hr.le, hle⟩
      rw [Set.indicator_of_mem hmem]
    · rw [hvan r hr (not_le.mp hle), norm_zero]; exact norm_nonneg _
  · rw [Set.indicator_of_notMem hr, norm_zero]; exact norm_nonneg _

private theorem integrableOn_polar_Ioi_of_continuousOn_vanish {g : ℝ × ℝ → ℝ} {a b : ℝ}
    (hmeas : Measurable g)
    (hcont : ContinuousOn g (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)))
    (hvan : ∀ r θ, a < r → b < r → g (r, θ) = 0) :
    IntegrableOn g (Set.Ioi a ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)) volume := by
  have hS : MeasurableSet (Set.Ioi a ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)) :=
    measurableSet_Ioi.prod measurableSet_Ioo
  rw [← MeasureTheory.integrable_indicator_iff hS]
  refine ((MeasureTheory.integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).mpr
    (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))).mono
    (hmeas.aestronglyMeasurable.indicator hS) (ae_of_all _ fun p ↦ ?_)
  by_cases hp : p ∈ Set.Ioi a ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)
  · rw [Set.indicator_of_mem hp]
    by_cases hle : p.1 ≤ b
    · have hmem : p ∈ Set.Icc a b ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi) :=
        ⟨⟨hp.1.le, hle⟩, Set.Ioo_subset_Icc_self hp.2⟩
      rw [Set.indicator_of_mem hmem]
    · rw [hvan p.1 p.2 hp.1 (not_le.mp hle), norm_zero]; exact norm_nonneg _
  · rw [Set.indicator_of_notMem hp, norm_zero]; exact norm_nonneg _

private theorem memLp_two_of_continuousOn_Icc {g : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) : MemLp g 2 (volume.restrict (Set.Ioc a b)) :=
  (memLp_two_iff_integrable_sq ((hg.aestronglyMeasurable measurableSet_Icc).mono_measure
    (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl))).2
    (((hg.pow 2).integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self)

private theorem weighted_inv_one_add_sq_polar {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : ContDiff ℝ 1 f) (hfs : HasCompactSupport f) :
    ∫ x, ‖f x‖ ^ 2 / (1 + ‖x‖ ^ 2) =
      ∫ r in Set.Ioi (0 : ℝ),
        (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ‖f (polarPoint r θ)‖ ^ 2) * (r / (1 + r ^ 2)) ∧
    IntegrableOn
      (fun r : ℝ ↦ (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ‖f (polarPoint r θ)‖ ^ 2) *
        (r / (1 + r ^ 2)))
      (Set.Ioi (0 : ℝ)) volume := by
  obtain ⟨R₀, hR₀_pos, htsupp_ball⟩ := exists_support_radius_complex hfs
  obtain ⟨Cf, hCf⟩ := hfs.bddAbove_image hf.continuous.norm.continuousOn
  have hF_bound : ∀ x, 0 ≤ ‖f x‖ ^ 2 / (1 + ‖x‖ ^ 2) ∧
      ‖f x‖ ^ 2 / (1 + ‖x‖ ^ 2) ≤ (max Cf 0) ^ 2 := fun x ↦ ⟨by positivity, by
    by_cases hx : x ∈ tsupport f
    · exact (div_le_self (sq_nonneg _) (by linarith [sq_nonneg ‖x‖])).trans
        (pow_le_pow_left₀ (norm_nonneg _) ((hCf ⟨x, hx, rfl⟩).trans (le_max_left _ _)) 2)
    · rw [image_eq_zero_of_notMem_tsupport hx]; simp only [norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]; positivity⟩
  have hF_van : ∀ x, R₀ < ‖x‖ → ‖f x‖ ^ 2 / (1 + ‖x‖ ^ 2) = 0 := fun x hx ↦ by
    have hnot : x ∉ tsupport f := fun hm ↦ by
      have hb := htsupp_ball hm; rw [Metric.mem_closedBall, dist_zero_right] at hb; linarith
    rw [image_eq_zero_of_notMem_tsupport hnot]; simp
  obtain ⟨hF_int, hF_polar⟩ := polar_integrable_of_bounded_ball
    (G := fun x ↦ ‖f x‖ ^ 2 / (1 + ‖x‖ ^ 2))
    ((hf.continuous.norm.measurable.pow_const 2).div
      (measurable_const.add (continuous_norm.measurable.pow_const 2)))
    hR₀_pos (by positivity) hF_bound hF_van
  have hcongr : ∀ r ∈ Set.Ioi (0 : ℝ),
      (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        r • (‖f (polarPoint2 r θ)‖ ^ 2 / (1 + ‖polarPoint2 r θ‖ ^ 2))) =
      (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ‖f (polarPoint r θ)‖ ^ 2) * (r / (1 + r ^ 2)) :=
    fun r hr ↦ by
      rw [← MeasureTheory.integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
      rw [polarPoint2_eq_polarPoint, norm_polarPoint hr.le, smul_eq_mul]; ring
  have hr_int : IntegrableOn
      (fun r : ℝ ↦ ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        r • (‖f (polarPoint2 r θ)‖ ^ 2 / (1 + ‖polarPoint2 r θ‖ ^ 2)))
      (Set.Ioi (0 : ℝ)) volume :=
    Integrable.integral_prod_left
      (f := fun p : ℝ × ℝ ↦ p.1 • (‖f (polarPoint2 p.1 p.2)‖ ^ 2 /
        (1 + ‖polarPoint2 p.1 p.2‖ ^ 2)))
      (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (ν := volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi)))
      (by rwa [Measure.prod_restrict, ← Measure.volume_eq_prod])
  refine ⟨?_, hr_int.congr_fun hcongr measurableSet_Ioi⟩
  rw [integral_euclideanTwo_eq_polar _ hF_int, Measure.volume_eq_prod,
    setIntegral_prod _ (by rwa [← Measure.volume_eq_prod])]
  exact setIntegral_congr_fun measurableSet_Ioi hcongr

private theorem radial_ftc_sq_bound {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : ContDiff ℝ 1 f)
    (hfs : HasCompactSupport f) {R r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂ : r₂ < 2 * R)
    (θ : ℝ) :
    ‖f (polarPoint r₁ θ)‖ ^ 2 * r₁ ≤
      2 * ‖f (polarPoint r₂ θ)‖ ^ 2 * r₁ +
        4 * R * ∫ ρ in Set.Ioi (0 : ℝ), ‖deriv (fun t ↦ f (polarPoint t θ)) ρ‖ ^ 2 * ρ := by
  have hslice : ContDiff ℝ 1 (fun ρ ↦ f (polarPoint ρ θ)) :=
    hf.comp (contDiff_polarPoint.comp (contDiff_id.prodMk contDiff_const))
  have hderiv_cont : Continuous (fun ρ ↦ deriv (fun t ↦ f (polarPoint t θ)) ρ) :=
    hslice.continuous_deriv le_rfl
  have hftc : f (polarPoint r₁ θ) =
      f (polarPoint r₂ θ) - ∫ ρ in r₁..r₂, deriv (fun t ↦ f (polarPoint t θ)) ρ := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun ρ _ ↦ (hslice.differentiable one_ne_zero ρ).hasDerivAt)
      (hderiv_cont.intervalIntegrable r₁ r₂)
    rw [h]; abel
  have hnorm_sub : ‖f (polarPoint r₁ θ)‖ ≤
      ‖f (polarPoint r₂ θ)‖ + ∫ ρ in Set.Ioc r₁ r₂, ‖deriv (fun t ↦ f (polarPoint t θ)) ρ‖ := by
    rw [hftc]
    refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
    rw [intervalIntegral.integral_of_le hr₁₂]; exact norm_integral_le_integral_norm _
  have hsq_split : ‖f (polarPoint r₁ θ)‖ ^ 2 ≤
      2 * ‖f (polarPoint r₂ θ)‖ ^ 2 +
        2 * (∫ ρ in Set.Ioc r₁ r₂, ‖deriv (fun t ↦ f (polarPoint t θ)) ρ‖) ^ 2 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hnorm_sub 2,
      sq_nonneg (‖f (polarPoint r₂ θ)‖ -
        ∫ ρ in Set.Ioc r₁ r₂, ‖deriv (fun t ↦ f (polarPoint t θ)) ρ‖)]
  have hcs : (∫ ρ in Set.Ioc r₁ r₂, ‖deriv (fun t ↦ f (polarPoint t θ)) ρ‖) ^ 2 ≤
      (∫ ρ in Set.Ioc r₁ r₂, ρ⁻¹) *
        ∫ ρ in Set.Ioc r₁ r₂, ‖deriv (fun t ↦ f (polarPoint t θ)) ρ‖ ^ 2 * ρ := by
    let g₁ : ℝ → ℝ := fun ρ ↦ (Real.sqrt ρ)⁻¹
    let g₂ : ℝ → ℝ := fun ρ ↦ Real.sqrt ρ * ‖deriv (fun t ↦ f (polarPoint t θ)) ρ‖
    have hg₁ : MemLp g₁ 2 (volume.restrict (Set.Ioc r₁ r₂)) :=
      memLp_two_of_continuousOn_Icc (Real.continuous_sqrt.continuousOn.inv₀ fun ρ hρ ↦
        (Real.sqrt_pos.mpr (lt_of_lt_of_le hr₁ hρ.1)).ne')
    have hg₂ : MemLp g₂ 2 (volume.restrict (Set.Ioc r₁ r₂)) :=
      memLp_two_of_continuousOn_Icc (Real.continuous_sqrt.mul hderiv_cont.norm).continuousOn
    have hmul : ∫ ρ in Set.Ioc r₁ r₂, ‖deriv (fun t ↦ f (polarPoint t θ)) ρ‖ =
        ∫ ρ in Set.Ioc r₁ r₂, g₁ ρ * g₂ ρ :=
      setIntegral_congr_fun measurableSet_Ioc fun ρ hρ ↦ by
        dsimp only [g₁, g₂]
        rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr (lt_of_lt_of_le hr₁ hρ.1.le)).ne',
          one_mul]
    have hsq1 : ∫ ρ in Set.Ioc r₁ r₂, g₁ ρ ^ 2 = ∫ ρ in Set.Ioc r₁ r₂, ρ⁻¹ :=
      setIntegral_congr_fun measurableSet_Ioc fun ρ hρ ↦ by
        dsimp only [g₁]; rw [inv_pow, Real.sq_sqrt (lt_of_lt_of_le hr₁ hρ.1.le).le]
    have hsq2 : ∫ ρ in Set.Ioc r₁ r₂, g₂ ρ ^ 2 =
        ∫ ρ in Set.Ioc r₁ r₂, ‖deriv (fun t ↦ f (polarPoint t θ)) ρ‖ ^ 2 * ρ :=
      setIntegral_congr_fun measurableSet_Ioc fun ρ hρ ↦ by
        dsimp only [g₂]; rw [mul_pow, Real.sq_sqrt (lt_of_lt_of_le hr₁ hρ.1.le).le, mul_comm]
    rw [hmul, ← hsq1, ← hsq2]
    exact TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hg₁ hg₂
  have hinv_le : ∫ ρ in Set.Ioc r₁ r₂, ρ⁻¹ ≤ 2 * R / r₁ := by
    have hint_inv : IntegrableOn (fun ρ : ℝ ↦ ρ⁻¹) (Set.Ioc r₁ r₂) volume :=
      ((continuousOn_inv₀.mono (t := Set.Icc r₁ r₂)
        fun ρ hρ ↦ (lt_of_lt_of_le hr₁ hρ.1).ne').integrableOn_compact
        isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    calc ∫ ρ in Set.Ioc r₁ r₂, ρ⁻¹
        ≤ ∫ _ in Set.Ioc r₁ r₂, r₁⁻¹ :=
          setIntegral_mono_on hint_inv (integrableOn_const (hs := measure_Ioc_lt_top.ne))
            measurableSet_Ioc fun ρ hρ ↦ inv_anti₀ hr₁ hρ.1.le
      _ = (r₂ - r₁) * r₁⁻¹ := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hr₁₂]
      _ ≤ 2 * R / r₁ := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hr₁.le)
  obtain ⟨R₀, _, htsupp_ball⟩ := exists_support_radius_complex hfs
  have hrad_int_Ioi : IntegrableOn
      (fun ρ : ℝ ↦ ‖deriv (fun t ↦ f (polarPoint t θ)) ρ‖ ^ 2 * ρ) (Set.Ioi (0 : ℝ)) volume :=
    integrableOn_Ioi_of_continuousOn_vanish (b := R₀)
      ((hderiv_cont.norm.pow 2).mul continuous_id).measurable
      ((hderiv_cont.norm.pow 2).mul continuous_id).continuousOn fun ρ hρ hgt ↦ by
        have hnot : polarPoint ρ θ ∉ tsupport f := fun hm ↦ by
          have hb := htsupp_ball hm
          rw [Metric.mem_closedBall, dist_zero_right, norm_polarPoint hρ.le] at hb; linarith
        rw [(deriv_polar_eq_zero_of_notMem_tsupport hnot).2.1]; simp
  have hrad_mono : ∫ ρ in Set.Ioc r₁ r₂, ‖deriv (fun t ↦ f (polarPoint t θ)) ρ‖ ^ 2 * ρ ≤
      ∫ ρ in Set.Ioi (0 : ℝ), ‖deriv (fun t ↦ f (polarPoint t θ)) ρ‖ ^ 2 * ρ :=
    setIntegral_mono_set hrad_int_Ioi
      (ae_restrict_of_forall_mem measurableSet_Ioi fun ρ hρ ↦ mul_nonneg (sq_nonneg _) hρ.le)
      (Eventually.of_forall fun ρ hρ ↦ lt_trans hr₁ hρ.1)
  have hprod_le : (∫ ρ in Set.Ioc r₁ r₂, ‖deriv (fun t ↦ f (polarPoint t θ)) ρ‖) ^ 2 * r₁ ≤
      2 * R * ∫ ρ in Set.Ioi (0 : ℝ), ‖deriv (fun t ↦ f (polarPoint t θ)) ρ‖ ^ 2 * ρ := by
    have hnn : 0 ≤ ∫ ρ in Set.Ioc r₁ r₂, ‖deriv (fun t ↦ f (polarPoint t θ)) ρ‖ ^ 2 * ρ :=
      setIntegral_nonneg measurableSet_Ioc fun ρ hρ ↦
        mul_nonneg (sq_nonneg _) (lt_trans hr₁ hρ.1).le
    have hR_pos : 0 < R := by linarith
    have hstep := hcs.trans (mul_le_mul hinv_le hrad_mono hnn (by positivity))
    calc (∫ ρ in Set.Ioc r₁ r₂, ‖deriv (fun t ↦ f (polarPoint t θ)) ρ‖) ^ 2 * r₁
        ≤ (2 * R / r₁ *
            ∫ ρ in Set.Ioi (0 : ℝ), ‖deriv (fun t ↦ f (polarPoint t θ)) ρ‖ ^ 2 * ρ) * r₁ :=
          mul_le_mul_of_nonneg_right hstep hr₁.le
      _ = 2 * R * ∫ ρ in Set.Ioi (0 : ℝ), ‖deriv (fun t ↦ f (polarPoint t θ)) ρ‖ ^ 2 * ρ := by
          field_simp [hr₁.ne']
  linarith [mul_le_mul_of_nonneg_right hsq_split hr₁.le]

private theorem interior_ray_bound {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : ContDiff ℝ 1 f)
    (hfs : HasCompactSupport f) {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    ∫ r₁ in Set.Ioo (0 : ℝ) R, ‖f (polarPoint r₁ θ)‖ ^ 2 * r₁ ≤
      (8 * R ^ 2 / 3) * (∫ r₂ in Set.Ioi R, ‖f (polarPoint r₂ θ)‖ ^ 2 * r₂⁻¹) +
        4 * R ^ 2 * ∫ ρ in Set.Ioi (0 : ℝ), ‖deriv (fun t ↦ f (polarPoint t θ)) ρ‖ ^ 2 * ρ := by
  let E_r : ℝ := ∫ ρ in Set.Ioi (0 : ℝ), ‖deriv (fun t ↦ f (polarPoint t θ)) ρ‖ ^ 2 * ρ
  have hf_cont : Continuous (fun r : ℝ ↦ ‖f (polarPoint r θ)‖ ^ 2) :=
    (hf.continuous.comp (continuous_polarPoint.comp
      (continuous_id.prodMk continuous_const))).norm.pow 2
  have hint_Ioo {g : ℝ → ℝ} (hg : Continuous g) (a b : ℝ) :
      IntegrableOn g (Set.Ioo a b) volume :=
    (hg.continuousOn.integrableOn_compact (μ := volume) isCompact_Icc).mono_set
      Set.Ioo_subset_Icc_self
  have hstep1 : ∀ r₂ ∈ Set.Ioo R (2 * R),
      ∫ r₁ in Set.Ioo (0 : ℝ) R, ‖f (polarPoint r₁ θ)‖ ^ 2 * r₁ ≤
        R ^ 2 * ‖f (polarPoint r₂ θ)‖ ^ 2 + 4 * R ^ 2 * E_r := fun r₂ hr₂ ↦ by
    have hle : ∫ r₁ in Set.Ioo (0 : ℝ) R, ‖f (polarPoint r₁ θ)‖ ^ 2 * r₁ ≤
        ∫ r₁ in Set.Ioo (0 : ℝ) R, (2 * ‖f (polarPoint r₂ θ)‖ ^ 2 * r₁ + 4 * R * E_r) :=
      setIntegral_mono_on (hint_Ioo (hf_cont.mul continuous_id) 0 R)
        (hint_Ioo ((continuous_const.mul continuous_id).add continuous_const) 0 R)
        measurableSet_Ioo fun r₁ hr₁ ↦
          radial_ftc_sq_bound hf hfs hr₁.1 (hr₁.2.le.trans hr₂.1.le) hr₂.2 θ
    have hcalc : ∫ r₁ in Set.Ioo (0 : ℝ) R, (2 * ‖f (polarPoint r₂ θ)‖ ^ 2 * r₁ + 4 * R * E_r) =
        R ^ 2 * ‖f (polarPoint r₂ θ)‖ ^ 2 + 4 * R ^ 2 * E_r := by
      have hi1 : IntervalIntegrable (fun r₁ : ℝ ↦ 2 * ‖f (polarPoint r₂ θ)‖ ^ 2 * r₁) volume 0 R :=
        (continuous_const.mul continuous_id).intervalIntegrable 0 R
      have hi2 : IntervalIntegrable (fun _ : ℝ ↦ 4 * R * E_r) volume 0 R :=
        continuous_const.intervalIntegrable 0 R
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
        intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul, integral_id,
        intervalIntegral.integral_const, smul_eq_mul]; ring
    linarith
  have hint_ann : IntegrableOn (fun r₂ : ℝ ↦ ‖f (polarPoint r₂ θ)‖ ^ 2 * r₂)
      (Set.Ioo R (2 * R)) volume := hint_Ioo (hf_cont.mul continuous_id) R (2 * R)
  have hint_r2 : ∫ r₂ in Set.Ioo R (2 * R), r₂ = 3 / 2 * R ^ 2 := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith : R ≤ 2 * R), integral_id]; ring
  have hstep2 : (3 / 2 * R ^ 2) * (∫ r₁ in Set.Ioo (0 : ℝ) R, ‖f (polarPoint r₁ θ)‖ ^ 2 * r₁) ≤
      R ^ 2 * (∫ r₂ in Set.Ioo R (2 * R), ‖f (polarPoint r₂ θ)‖ ^ 2 * r₂) +
        (3 / 2 * R ^ 2) * (4 * R ^ 2 * E_r) := by
    let I₁ : ℝ := ∫ r₁ in Set.Ioo (0 : ℝ) R, ‖f (polarPoint r₁ θ)‖ ^ 2 * r₁
    have hlin_int : IntegrableOn (fun r₂ : ℝ ↦ (4 * R ^ 2 * E_r) * r₂) (Set.Ioo R (2 * R)) volume :=
      hint_Ioo (continuous_const.mul continuous_id) R (2 * R)
    have hmono : ∫ r₂ in Set.Ioo R (2 * R), I₁ * r₂ ≤
        ∫ r₂ in Set.Ioo R (2 * R), (R ^ 2 * (‖f (polarPoint r₂ θ)‖ ^ 2 * r₂) +
          (4 * R ^ 2 * E_r) * r₂) :=
      setIntegral_mono_on (hint_Ioo (continuous_const.mul continuous_id) R (2 * R))
        ((hint_ann.const_mul _).add hlin_int) measurableSet_Ioo fun r₂ hr₂ ↦ by
          linarith [mul_le_mul_of_nonneg_right (hstep1 r₂ hr₂) (lt_trans hR hr₂.1).le]
    rw [MeasureTheory.integral_const_mul, hint_r2, integral_add (hint_ann.const_mul _) hlin_int,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hint_r2] at hmono
    linarith
  obtain ⟨R₀, _, htsupp_ball⟩ := exists_support_radius_complex hfs
  have hint_ext : IntegrableOn (fun r₂ : ℝ ↦ ‖f (polarPoint r₂ θ)‖ ^ 2 * r₂⁻¹)
      (Set.Ioi R) volume :=
    integrableOn_Ioi_of_continuousOn_vanish (b := max R R₀)
      (hf_cont.measurable.mul measurable_id.inv)
      (hf_cont.continuousOn.mul (continuousOn_inv₀.mono fun r₂ hr₂ ↦ (lt_of_lt_of_le hR hr₂.1).ne'))
      fun r₂ hr₂ hgt ↦ by
        have hnot : polarPoint r₂ θ ∉ tsupport f := fun hm ↦ by
          have hb := htsupp_ball hm
          rw [Metric.mem_closedBall, dist_zero_right, norm_polarPoint (lt_trans hR hr₂).le] at hb
          linarith [le_max_right R R₀]
        rw [image_eq_zero_of_notMem_tsupport hnot]; simp
  have hann_le : ∫ r₂ in Set.Ioo R (2 * R), ‖f (polarPoint r₂ θ)‖ ^ 2 * r₂ ≤
      4 * R ^ 2 * ∫ r₂ in Set.Ioi R, ‖f (polarPoint r₂ θ)‖ ^ 2 * r₂⁻¹ := by
    have h1 : ∫ r₂ in Set.Ioo R (2 * R), ‖f (polarPoint r₂ θ)‖ ^ 2 * r₂ ≤
        4 * R ^ 2 * ∫ r₂ in Set.Ioo R (2 * R), ‖f (polarPoint r₂ θ)‖ ^ 2 * r₂⁻¹ := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_mono_on hint_ann ((hint_ext.mono_set Set.Ioo_subset_Ioi_self).const_mul _)
        measurableSet_Ioo fun r₂ hr₂ ↦ ?_
      have hsq : r₂ ≤ 4 * R ^ 2 * r₂⁻¹ := by
        rw [le_mul_inv_iff₀ (lt_trans hR hr₂.1)]; nlinarith [hr₂.1, hr₂.2]
      linarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg ‖f (polarPoint r₂ θ)‖)]
    refine h1.trans (mul_le_mul_of_nonneg_left (setIntegral_mono_set hint_ext
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r₂ hr₂ ↦
        mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (lt_trans hR hr₂).le))
      (Eventually.of_forall fun _ hr₂ ↦ hr₂.1)) (by positivity))
  exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left hann_le (sq_nonneg R)])
    (by positivity : 0 < 3 / 2 * R ^ 2)

/-! ### Section 2: Laptev–Weidl Magnetic Hardy Inequality on `C¹_c` and `ComplexW12` -/

/-- **Laptev–Weidl Magnetic Hardy Inequality on `C¹_c(ℝ²)`**:
For `B ∈ C_c(ℝ²)` supported in `{x | ‖x‖ ≤ R}` (`R > 0`) with non-integer total magnetic flux
(`0 < fluxDist B`), every `f ∈ C¹_c(ℝ²; ℂ)` satisfies
`∫ ‖f x‖² / (1 + ‖x‖²) ≤ ((fluxDist B)⁻¹² + 8 R² / (3 fluxDist B²) + 4 R²) * magneticEnergy A u`. -/
theorem laptevWeidl_hardy_ofContDiffCompactSupport
    {B : EuclideanSpace ℝ (Fin 2) → ℝ} (hB_cont : Continuous B) (hB_supp : HasCompactSupport B)
    {R : ℝ} (hR : 0 < R) (hB_van : ∀ x, R ≤ ‖x‖ → B x = 0) (hβ : 0 < fluxDist B)
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : ContDiff ℝ 1 f) (hfs : HasCompactSupport f) :
    ∫ x, ‖f x‖ ^ 2 / (1 + ‖x‖ ^ 2) ≤
      ((fluxDist B)⁻¹ ^ 2 + (8 * R ^ 2) / (3 * (fluxDist B) ^ 2) + 4 * R ^ 2) *
        magneticEnergy (transversePotential B)
          (ComplexW12.ofContDiffCompactSupport (μ := volume) hf hfs) := by
  obtain ⟨⟨C, _, hC⟩, _⟩ := transversePotential_bounded_and_tendsto_zero hB_cont hB_supp
  obtain ⟨hE_eq, hE_int⟩ := magneticEnergy_eq_polar_and_integrable hf hfs
    (continuous_transversePotential hB_cont).measurable (fun x _ ↦ hC x)
    (fun r θ hr _ _ _ ↦ transversePotential_polarPoint B hr θ)
  set E := magneticEnergy (transversePotential B)
    (ComplexW12.ofContDiffCompactSupport (μ := volume) hf hfs)
  obtain ⟨R₀, _, htsupp_ball⟩ := exists_support_radius_complex hfs
  obtain ⟨hLHS_polar, hLHS_r_int⟩ := weighted_inv_one_add_sq_polar hf hfs
  have hsplit_lhs : ∫ x, ‖f x‖ ^ 2 / (1 + ‖x‖ ^ 2) =
      (∫ r in Set.Ioc (0 : ℝ) R,
        (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ‖f (polarPoint r θ)‖ ^ 2) * (r / (1 + r ^ 2))) +
      (∫ r in Set.Ioi R,
        (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ‖f (polarPoint r θ)‖ ^ 2) * (r / (1 + r ^ 2))) := by
    rw [hLHS_polar, ← Set.Ioc_union_Ioi_eq_Ioi hR.le,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hLHS_r_int.mono_set Set.Ioc_subset_Ioi_self)
        (hLHS_r_int.mono_set (Set.Ioi_subset_Ioi hR.le))]
  have hExt_prod_int : IntegrableOn (fun p : ℝ × ℝ ↦ ‖f (polarPoint p.1 p.2)‖ ^ 2 * p.1⁻¹)
      (Set.Ioi R ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)) volume :=
    integrableOn_polar_Ioi_of_continuousOn_vanish (b := max R R₀)
      (((hf.continuous.comp continuous_polarPoint).norm.measurable.pow_const 2).mul
        measurable_fst.inv)
      (((hf.continuous.comp continuous_polarPoint).norm.pow 2).continuousOn.mul
        (continuous_fst.continuousOn.inv₀ fun p hp ↦ (lt_of_lt_of_le hR hp.1.1).ne'))
      fun r θ hr hgt ↦ by
        have hnot : polarPoint r θ ∉ tsupport f := fun hm ↦ by
          have hb := htsupp_ball hm
          rw [Metric.mem_closedBall, dist_zero_right, norm_polarPoint (lt_trans hR hr).le] at hb
          linarith [le_max_right R R₀]
        rw [image_eq_zero_of_notMem_tsupport hnot]; simp
  have hExt_r_int := integrableOn_polar_mul_weight (g := fun r θ ↦ ‖f (polarPoint r θ)‖ ^ 2)
    (w := fun r ↦ r⁻¹) measurableSet_Ioi hExt_prod_int
  have hExt_inv_bound : ∫ r in Set.Ioi R,
        (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ‖f (polarPoint r θ)‖ ^ 2) * r⁻¹ ≤
      (fluxDist B)⁻¹ ^ 2 * E := by
    suffices h : fluxDist B ^ 2 * ∫ r in Set.Ioi R,
        (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ‖f (polarPoint r θ)‖ ^ 2) * r⁻¹ ≤ E by
      calc _ = (fluxDist B)⁻¹ ^ 2 * (fluxDist B ^ 2 * ∫ r in Set.Ioi R,
              (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ‖f (polarPoint r θ)‖ ^ 2) * r⁻¹) := by
            field_simp [hβ.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
    rw [← MeasureTheory.integral_const_mul, hE_eq]
    refine (setIntegral_mono_on (hExt_r_int.const_mul _)
      (hE_int.mono_set (Set.Ioi_subset_Ioi hR.le)) measurableSet_Ioi fun r hr ↦ ?_).trans
      (setIntegral_mono_set hE_int
        (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦
          mul_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by positivity) hr.le)
        (Eventually.of_forall (Set.Ioi_subset_Ioi hR.le)))
    have hr_pos : 0 < r := lt_trans hR hr
    have hα_eq : polarAlpha B r = polarAlphaInf B :=
      funext fun θ ↦ polarAlpha_eq_polarAlphaInf_of_support_radius hR hB_van hr.le θ
    have hpoinc := angular_poincare_circle (continuous_polarAlphaInf hB_cont hB_supp)
      (polarAlphaInf_periodic B) hf r
    dsimp only at hpoinc
    rw [average_polarAlphaInf_eq_totalFlux hB_cont hB_supp, ← fluxDist_def] at hpoinc
    rw [hα_eq, circle_energy_split (continuous_polarAlphaInf hB_cont hB_supp) hf hr_pos]
    calc fluxDist B ^ 2 * ((∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ‖f (polarPoint r θ)‖ ^ 2) * r⁻¹)
        = r⁻¹ * (fluxDist B ^ 2 *
            ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ‖f (polarPoint r θ)‖ ^ 2) := by ring
      _ ≤ r⁻¹ * ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
            ‖deriv (fun τ ↦ f (polarPoint r τ)) θ -
              Complex.I * (polarAlphaInf B θ : ℂ) * f (polarPoint r θ)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hpoinc (inv_nonneg.mpr hr_pos.le)
      _ ≤ _ := le_add_of_nonneg_left
          (mul_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _) hr_pos.le)
  have hExt_bound : ∫ r in Set.Ioi R,
        (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ‖f (polarPoint r θ)‖ ^ 2) * (r / (1 + r ^ 2)) ≤
      (fluxDist B)⁻¹ ^ 2 * E := by
    refine (setIntegral_mono_on (hLHS_r_int.mono_set (Set.Ioi_subset_Ioi hR.le)) hExt_r_int
      measurableSet_Ioi fun r hr ↦ ?_).trans hExt_inv_bound
    have hr_le : r / (1 + r ^ 2) ≤ r⁻¹ := by
      rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (lt_trans hR hr)]; nlinarith
    exact mul_le_mul_of_nonneg_left hr_le
      (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)
  have hRad_prod_int : IntegrableOn
      (fun p : ℝ × ℝ ↦ ‖deriv (fun t ↦ f (polarPoint t p.2)) p.1‖ ^ 2 * p.1)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)) volume :=
    integrableOn_polar_Ioi_of_continuousOn_vanish (b := R₀)
      (((continuous_deriv_polar_radius hf).norm.pow 2).mul continuous_fst).measurable
      (((continuous_deriv_polar_radius hf).norm.pow 2).mul continuous_fst).continuousOn
      fun r θ hr hgt ↦ by
        have hnot : polarPoint r θ ∉ tsupport f := fun hm ↦ by
          have hb := htsupp_ball hm
          rw [Metric.mem_closedBall, dist_zero_right, norm_polarPoint hr.le] at hb; linarith
        rw [(deriv_polar_eq_zero_of_notMem_tsupport hnot).2.1]; simp
  have hRad_bound : ∫ r in Set.Ioi (0 : ℝ),
        (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ‖deriv (fun t ↦ f (polarPoint t θ)) r‖ ^ 2) * r ≤
      E := by
    rw [hE_eq]
    refine setIntegral_mono_on
      (integrableOn_polar_mul_weight (g := fun r θ ↦ ‖deriv (fun t ↦ f (polarPoint t θ)) r‖ ^ 2)
        (w := fun r ↦ r) measurableSet_Ioi hRad_prod_int)
      hE_int measurableSet_Ioi fun r hr ↦ ?_
    have hα_cont : Continuous (polarAlpha B r) :=
      (continuous_polarAlpha hB_cont).comp (continuous_const.prodMk continuous_id)
    rw [circle_energy_split (α := polarAlpha B r) hα_cont hf hr]
    exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hr.le)
      (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _))
  have hInt_prod_int : IntegrableOn (fun p : ℝ × ℝ ↦ ‖f (polarPoint p.1 p.2)‖ ^ 2 * p.1)
      (Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)) volume :=
    ((((hf.continuous.comp continuous_polarPoint).norm.pow 2).mul continuous_fst).continuousOn
      |>.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  have hInt_bound : ∫ r in Set.Ioc (0 : ℝ) R,
        (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ‖f (polarPoint r θ)‖ ^ 2) * (r / (1 + r ^ 2)) ≤
      (8 * R ^ 2 / (3 * fluxDist B ^ 2) + 4 * R ^ 2) * E := by
    have hIoc_le : ∫ r in Set.Ioc (0 : ℝ) R,
          (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ‖f (polarPoint r θ)‖ ^ 2) * (r / (1 + r ^ 2)) ≤
        ∫ r in Set.Ioo (0 : ℝ) R,
          (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ‖f (polarPoint r θ)‖ ^ 2) * r := by
      rw [MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_mono_on (hLHS_r_int.mono_set Set.Ioo_subset_Ioi_self)
        (integrableOn_polar_mul_weight (g := fun r θ ↦ ‖f (polarPoint r θ)‖ ^ 2)
          (w := fun r ↦ r) measurableSet_Ioo hInt_prod_int)
        measurableSet_Ioo fun r hr ↦
          mul_le_mul_of_nonneg_left (div_le_self hr.1.le (by linarith [sq_nonneg r]))
            (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)
    have hint_θ_ext : IntegrableOn
        (fun θ ↦ ∫ r in Set.Ioi R, ‖f (polarPoint r θ)‖ ^ 2 * r⁻¹)
        (Set.Ioo (0 : ℝ) (2 * Real.pi)) volume :=
      Integrable.integral_prod_right (f := fun p : ℝ × ℝ ↦ ‖f (polarPoint p.1 p.2)‖ ^ 2 * p.1⁻¹)
        (μ := volume.restrict (Set.Ioi R)) (ν := volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi)))
        (by rwa [Measure.prod_restrict, ← Measure.volume_eq_prod])
    have hint_θ_rad : IntegrableOn
        (fun θ ↦ ∫ ρ in Set.Ioi (0 : ℝ), ‖deriv (fun t ↦ f (polarPoint t θ)) ρ‖ ^ 2 * ρ)
        (Set.Ioo (0 : ℝ) (2 * Real.pi)) volume :=
      Integrable.integral_prod_right
        (f := fun p : ℝ × ℝ ↦ ‖deriv (fun t ↦ f (polarPoint t p.2)) p.1‖ ^ 2 * p.1)
        (μ := volume.restrict (Set.Ioi (0 : ℝ)))
        (ν := volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi)))
        (by rwa [Measure.prod_restrict, ← Measure.volume_eq_prod])
    have hθ_mono : ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          ∫ r in Set.Ioo (0 : ℝ) R, ‖f (polarPoint r θ)‖ ^ 2 * r ≤
        ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          ((8 * R ^ 2 / 3) * (∫ r in Set.Ioi R, ‖f (polarPoint r θ)‖ ^ 2 * r⁻¹) +
            4 * R ^ 2 * ∫ ρ in Set.Ioi (0 : ℝ), ‖deriv (fun t ↦ f (polarPoint t θ)) ρ‖ ^ 2 * ρ) :=
      setIntegral_mono_on
        (Integrable.integral_prod_right (f := fun p : ℝ × ℝ ↦ ‖f (polarPoint p.1 p.2)‖ ^ 2 * p.1)
          (μ := volume.restrict (Set.Ioo (0 : ℝ) R))
          (ν := volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi)))
          (by rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]))
        ((hint_θ_ext.const_mul _).add (hint_θ_rad.const_mul _)) measurableSet_Ioo fun θ _ ↦
          interior_ray_bound hf hfs hR θ
    rw [integral_add (hint_θ_ext.const_mul _) (hint_θ_rad.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      polar_fubini_mul_weight (g := fun r θ ↦ ‖f (polarPoint r θ)‖ ^ 2) (w := fun r ↦ r)
        measurableSet_Ioo hInt_prod_int,
      polar_fubini_mul_weight (g := fun r θ ↦ ‖f (polarPoint r θ)‖ ^ 2) (w := fun r ↦ r⁻¹)
        measurableSet_Ioi hExt_prod_int,
      polar_fubini_mul_weight (g := fun r θ ↦ ‖deriv (fun t ↦ f (polarPoint t θ)) r‖ ^ 2)
        (w := fun r ↦ r) measurableSet_Ioi hRad_prod_int] at hθ_mono
    have h1 : (8 * R ^ 2 / 3) * (∫ r in Set.Ioi R,
          (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ‖f (polarPoint r θ)‖ ^ 2) * r⁻¹) ≤
        (8 * R ^ 2 / (3 * fluxDist B ^ 2)) * E :=
      (mul_le_mul_of_nonneg_left hExt_inv_bound (by positivity : 0 ≤ 8 * R ^ 2 / 3)).trans_eq
        (by field_simp [hβ.ne'])
    have h2 : 4 * R ^ 2 * (∫ ρ in Set.Ioi (0 : ℝ),
          (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
            ‖deriv (fun t ↦ f (polarPoint t θ)) ρ‖ ^ 2) * ρ) ≤
        4 * R ^ 2 * E := mul_le_mul_of_nonneg_left hRad_bound (by positivity)
    linarith [hIoc_le, hθ_mono, h1, h2]
  linarith [hsplit_lhs, hInt_bound, hExt_bound]

private theorem ofComplexTestFunction_eq_ofContDiffCompactSupport
    (p : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ) ×
      𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) :
    let f : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ (p.1 x : ℂ) + Complex.I * (p.2 x : ℂ)
    ∃ (hf : ContDiff ℝ 1 f) (hfs : HasCompactSupport f),
      ComplexW12.ofComplexTestFunction (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ p =
        ComplexW12.ofContDiffCompactSupport (μ := volume) hf hfs ∧
      (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
        ComplexW12.toLp (ComplexW12.ofComplexTestFunction volume ⊤ p) x = f x) := by
  intro f
  have hf : ContDiff ℝ 1 f :=
    (Complex.ofRealCLM.contDiff.comp (p.1.contDiff.of_le (by simp))).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (p.2.contDiff.of_le (by simp))))
  have hfs : HasCompactSupport f :=
    (p.1.hasCompactSupport.comp_left Complex.ofReal_zero).add
      ((p.2.hasCompactSupport.comp_left Complex.ofReal_zero).mul_left)
  have htoLp_p : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      ComplexW12.toLp (ComplexW12.ofComplexTestFunction volume ⊤ p) x = f x := by
    filter_upwards [ae_of_ae_restrict_top
        (ComplexW12.toLp_apply_ae (ComplexW12.ofComplexTestFunction volume ⊤ p)),
      TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) p.1,
      TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) p.2] with x hx h1 h2
    rw [hx, ComplexW12.rePart_apply, ComplexW12.imPart_apply,
      ComplexW12.re_ofComplexTestFunction, ComplexW12.im_ofComplexTestFunction, h1, h2]
  refine ⟨hf, hfs, ComplexW12.toLp_injective (Lp.ext (ae_restrict_of_ae ?_)), htoLp_p⟩
  filter_upwards [htoLp_p,
    ComplexW12.toLp_ofContDiffCompactSupport_ae (μ := volume) hf hfs] with x h1 h2
  exact h1.trans h2.symm

private def smulRealWeightLp {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {ν : Measure E} {w : E → ℝ} (hw_meas : Measurable w) {M : ℝ} (hM : 0 ≤ M)
    (hw_bdd : ∀ x, |w x| ≤ M) : Lp F 2 ν →L[ℝ] Lp F 2 ν :=
  have hmem (f : Lp F 2 ν) : MemLp (fun x ↦ w x • f x) 2 ν :=
    MemLp.of_le ((Lp.memLp f).const_smul M)
      (hw_meas.aestronglyMeasurable.smul (Lp.memLp f).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hM]
        exact mul_le_mul_of_nonneg_right (hw_bdd x) (norm_nonneg (f x)))
  LinearMap.mkContinuous
    { toFun f := (hmem f).toLp _
      map_add' f g := Lp.ext <| by
        filter_upwards [(hmem (f + g)).coeFn_toLp, Lp.coeFn_add ((hmem f).toLp _) ((hmem g).toLp _),
          (hmem f).coeFn_toLp, (hmem g).coeFn_toLp, Lp.coeFn_add f g] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, smul_add]
      map_smul' c f := Lp.ext <| by
        filter_upwards [(hmem (c • f)).coeFn_toLp, Lp.coeFn_smul c ((hmem f).toLp _),
          (hmem f).coeFn_toLp, Lp.coeFn_smul c f] with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_comm] }
    M fun f ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
        ← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq, ← integral_const_mul]
      refine integral_mono_ae (Lp.memLp _).norm.integrable_sq
        ((Lp.memLp f).norm.integrable_sq.const_mul (M ^ 2)) ?_
      filter_upwards [(hmem f).coeFn_toLp] with x hx
      rw [hx, norm_smul, Real.norm_eq_abs, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hw_bdd x) 2) (sq_nonneg _)

private theorem smulRealWeightLp_ae {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {ν : Measure E} {w : E → ℝ} (hw_meas : Measurable w) {M : ℝ} (hM : 0 ≤ M)
    (hw_bdd : ∀ x, |w x| ≤ M) (f : Lp F 2 ν) :
    ∀ᵐ x ∂ν, smulRealWeightLp (F := F) (ν := ν) hw_meas hM hw_bdd f x = w x • f x := by
  dsimp only [smulRealWeightLp, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

private def mulBoundedVecLp {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [SecondCountableTopology E] [BorelSpace E] {ν : Measure E} {A : E → E}
    (hA_meas : Measurable A) {M : ℝ} (hM : 0 ≤ M) (hA_bdd : ∀ x, ‖A x‖ ≤ M) :
    Lp ℝ 2 ν →L[ℝ] Lp E 2 ν :=
  have hmem (f : Lp ℝ 2 ν) : MemLp (fun x ↦ f x • A x) 2 ν :=
    MemLp.of_le ((Lp.memLp f).const_mul M)
      ((Lp.memLp f).aestronglyMeasurable.smul hA_meas.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM]
        rw [mul_comm M]; exact mul_le_mul_of_nonneg_left (hA_bdd x) (abs_nonneg _))
  LinearMap.mkContinuous
    { toFun f := (hmem f).toLp _
      map_add' f g := Lp.ext <| by
        filter_upwards [(hmem (f + g)).coeFn_toLp, Lp.coeFn_add ((hmem f).toLp _) ((hmem g).toLp _),
          (hmem f).coeFn_toLp, (hmem g).coeFn_toLp, Lp.coeFn_add f g] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, add_smul]
      map_smul' c f := Lp.ext <| by
        filter_upwards [(hmem (c • f)).coeFn_toLp, Lp.coeFn_smul c ((hmem f).toLp _),
          (hmem f).coeFn_toLp, Lp.coeFn_smul c f] with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul,
          mul_smul] }
    M fun f ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
        ← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq, ← integral_const_mul]
      refine integral_mono_ae (Lp.memLp _).norm.integrable_sq
        ((Lp.memLp f).norm.integrable_sq.const_mul (M ^ 2)) ?_
      filter_upwards [(hmem f).coeFn_toLp] with x hx
      rw [hx, norm_smul, mul_pow, mul_comm (M ^ 2)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hA_bdd x) 2) (sq_nonneg _)

private theorem mulBoundedVecLp_ae {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [SecondCountableTopology E] [BorelSpace E] {ν : Measure E} {A : E → E}
    (hA_meas : Measurable A) {M : ℝ} (hM : 0 ≤ M) (hA_bdd : ∀ x, ‖A x‖ ≤ M) (f : Lp ℝ 2 ν) :
    ∀ᵐ x ∂ν, mulBoundedVecLp (ν := ν) hA_meas hM hA_bdd f x = f x • A x := by
  dsimp only [mulBoundedVecLp, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

private theorem continuous_weighted_L2_sq {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hw_meas : Measurable w) {W : ℝ} (hw_bound : ∀ x, 0 ≤ w x ∧ w x ≤ W) :
    Continuous (fun u : ComplexW12 (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ ↦
      ∫ x, ‖ComplexW12.toLp u x‖ ^ 2 * w x) := by
  let ν := (volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict
    (⊤ : Opens (EuclideanSpace ℝ (Fin 2)))
  have hsw : Measurable (fun x ↦ √(w x)) := Real.continuous_sqrt.measurable.comp hw_meas
  have hbdd : ∀ x, |√(w x)| ≤ √W := fun x ↦ by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (hw_bound x).2
  let S := smulRealWeightLp (F := ℂ) (ν := ν) hsw (Real.sqrt_nonneg W) hbdd
  have hcont : Continuous (fun u : ComplexW12 (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ ↦
      ‖S (ComplexW12.toLp u)‖ ^ 2) :=
    ((S.continuous.comp ComplexW12.toLp.continuous).norm).pow 2
  have heq : (fun u : ComplexW12 (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ ↦
        ∫ x, ‖ComplexW12.toLp u x‖ ^ 2 * w x) = fun u ↦ ‖S (ComplexW12.toLp u)‖ ^ 2 :=
    funext fun u ↦ by
      rw [← Lp.integral_norm_sq_eq_norm_sq, setIntegral_top_eq]
      refine integral_congr_ae (ae_of_ae_restrict_top
        ((smulRealWeightLp_ae (F := ℂ) (ν := ν) hsw (Real.sqrt_nonneg W) hbdd
          (ComplexW12.toLp u)).mono fun x hx ↦ ?_))
      dsimp only; rw [hx, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (hw_bound x).1, mul_comm]
  rwa [heq]

private theorem continuous_magneticEnergy_of_bounded
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
    {A : E → E} (hA_meas : Measurable A) {M : ℝ} (hA_bdd : ∀ x, ‖A x‖ ≤ M) :
    Continuous (magneticEnergy A : ComplexW12 μ Ω → ℝ) := by
  let ν := μ.restrict Ω
  have hM : 0 ≤ M := (norm_nonneg (A 0)).trans (hA_bdd 0)
  let MulA := mulBoundedVecLp (ν := ν) hA_meas hM hA_bdd
  have hcont : Continuous (fun u : ComplexW12 μ Ω ↦
      ‖ComplexW12.reGrad u + MulA (TauCeti.W1p.value (ComplexW12.imPart u))‖ ^ 2 +
        ‖ComplexW12.imGrad u - MulA (TauCeti.W1p.value (ComplexW12.rePart u))‖ ^ 2) := by
    have hv_cont : Continuous (fun w : TauCeti.W1p μ Ω 2 ↦ TauCeti.W1p.value w) := by
      simpa only [funext TauCeti.W1p.valueL_apply] using
        (TauCeti.W1p.valueL (mu := μ) (Omega := Ω) (p := 2)).continuous
    exact (((ComplexW12.reGrad.continuous.add
        (MulA.continuous.comp (hv_cont.comp ComplexW12.imPart.continuous))).norm).pow 2).add
      (((ComplexW12.imGrad.continuous.sub
        (MulA.continuous.comp (hv_cont.comp ComplexW12.rePart.continuous))).norm).pow 2)
  have heq : (magneticEnergy A : ComplexW12 μ Ω → ℝ) = fun u ↦
      ‖ComplexW12.reGrad u + MulA (TauCeti.W1p.value (ComplexW12.imPart u))‖ ^ 2 +
        ‖ComplexW12.imGrad u - MulA (TauCeti.W1p.value (ComplexW12.rePart u))‖ ^ 2 :=
    funext fun u ↦ by
      rw [magneticEnergy_def, ← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq,
        ← integral_add (Lp.memLp _).norm.integrable_sq (Lp.memLp _).norm.integrable_sq]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add (ComplexW12.reGrad u)
          (MulA (TauCeti.W1p.value (ComplexW12.imPart u))),
        Lp.coeFn_sub (ComplexW12.imGrad u)
          (MulA (TauCeti.W1p.value (ComplexW12.rePart u))),
        mulBoundedVecLp_ae (ν := ν) hA_meas hM hA_bdd (TauCeti.W1p.value (ComplexW12.imPart u)),
        mulBoundedVecLp_ae (ν := ν) hA_meas hM hA_bdd (TauCeti.W1p.value (ComplexW12.rePart u))]
        with x h1 h2 h3 h4
      dsimp only [MulA] at h1 h2 ⊢
      rw [h1, h2, Pi.add_apply, Pi.sub_apply, h3, h4, magneticGradNormSq_def, magGradRe_def,
        magGradIm_def]
  rwa [heq]

/-- **Explicit-Constant Laptev–Weidl Magnetic Hardy Inequality on `ComplexW12 volume ⊤`**:
For `B ∈ C_c(ℝ²)` supported in `{x | ‖x‖ ≤ R}` (`R > 0`) with `0 < fluxDist B`, every
`u ∈ ComplexW12 volume ⊤` satisfies
`laptevWeidlConst B R * ∫ ‖toLp u x‖² / (1 + ‖x‖²) ≤ magneticEnergy (transversePotential B) u`. -/
theorem laptevWeidl_hardy
    {B : EuclideanSpace ℝ (Fin 2) → ℝ} (hB_cont : Continuous B) (hB_supp : HasCompactSupport B)
    {R : ℝ} (hR : 0 < R) (hB_van : ∀ x, R ≤ ‖x‖ → B x = 0) (hβ : 0 < fluxDist B)
    (u : ComplexW12 (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤) :
    laptevWeidlConst B R * ∫ x, ‖ComplexW12.toLp u x‖ ^ 2 / (1 + ‖x‖ ^ 2) ≤
      magneticEnergy (transversePotential B) u := by
  obtain ⟨⟨C, _, hC⟩, _⟩ := transversePotential_bounded_and_tendsto_zero hB_cont hB_supp
  have hcont_lhs : Continuous (fun v : ComplexW12 (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ ↦
      laptevWeidlConst B R * ∫ x, ‖ComplexW12.toLp v x‖ ^ 2 / (1 + ‖x‖ ^ 2)) := by
    simpa only [div_eq_mul_inv] using
      (continuous_weighted_L2_sq (w := fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 + ‖x‖ ^ 2)⁻¹)
        ((measurable_const.add (continuous_norm.measurable.pow_const 2)).inv) (W := 1)
        (fun x ↦ ⟨by positivity, inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖x‖])⟩)).const_mul _
  refine ComplexW12.denseRange_ofComplexTestFunction_top.induction_on u
    (isClosed_le hcont_lhs
      (continuous_magneticEnergy_of_bounded (continuous_transversePotential hB_cont).measurable hC))
    fun p ↦ ?_
  obtain ⟨hf, hfs, heq, htoLp⟩ := ofComplexTestFunction_eq_ofContDiffCompactSupport p
  have hint_congr : ∫ x, ‖ComplexW12.toLp (ComplexW12.ofComplexTestFunction volume ⊤ p) x‖ ^ 2 /
        (1 + ‖x‖ ^ 2) =
      ∫ x, ‖((p.1 x : ℂ) + Complex.I * (p.2 x : ℂ))‖ ^ 2 / (1 + ‖x‖ ^ 2) :=
    integral_congr_ae (htoLp.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hint_congr, heq, laptevWeidlConst_def, inv_mul_le_iff₀ (by positivity)]
  exact laptevWeidl_hardy_ofContDiffCompactSupport hB_cont hB_supp hR hB_van hβ hf hfs

/-- **Laptev–Weidl Magnetic Hardy Inequality**:
For every `B ∈ C_c(ℝ²)` with non-integer total flux (`0 < fluxDist B`), there exists `c > 0` such
that `c * ∫ ‖toLp u x‖² / (1 + ‖x‖²) ≤ magneticEnergy (transversePotential B) u` for all
`u : ComplexW12 volume ⊤`. -/
theorem exists_laptevWeidl_hardy
    {B : EuclideanSpace ℝ (Fin 2) → ℝ} (hB_cont : Continuous B) (hB_supp : HasCompactSupport B)
    (hβ : 0 < fluxDist B) :
    ∃ c > 0, ∀ u : ComplexW12 (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤,
      c * ∫ x, ‖ComplexW12.toLp u x‖ ^ 2 / (1 + ‖x‖ ^ 2) ≤
        magneticEnergy (transversePotential B) u := by
  obtain ⟨R, hR, hB_van⟩ := exists_support_radius hB_supp
  exact ⟨laptevWeidlConst B R, laptevWeidlConst_pos hR hβ,
    fun u ↦ laptevWeidl_hardy hB_cont hB_supp hR hB_van hβ u⟩

/-! ### Section 3: Uniform Rescaled Laptev–Weidl Magnetic Hardy Inequality -/

private theorem gradient_comp_smul_real {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : ContDiff ℝ 1 h)
    (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ (fun y ↦ h (a • y)) x = a • ∇ h (a • x) := by
  have hfd_h : HasFDerivAt h
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (∇ h (a • x))) (a • x) :=
    (hh.differentiable one_ne_zero (a • x)).hasGradientAt.hasFDerivAt
  have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ h (a • y))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (∇ h (a • x))).comp
        (a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) x :=
    hfd_h.comp x ((hasFDerivAt_id x).const_smul a)
  rw [gradient, hfd.fderiv]
  have hclm : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (∇ h (a • x))).comp
        (a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (a • ∇ h (a • x)) := by
    ext v; simp
  rw [hclm, LinearIsometryEquiv.symm_apply_apply]

private theorem gradient_const_mul_comp_smul_real {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : ContDiff ℝ 1 h) (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ (fun y ↦ a * h (a • y)) x = (a ^ 2) • ∇ h (a • x) := by
  have hcomp : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ h (a • y)) :=
    hh.comp ((contDiff_const (c := a)).smul contDiff_id)
  have hfd := (hcomp.differentiable one_ne_zero x).hasGradientAt.hasFDerivAt.const_mul a
  rw [gradient, hfd.fderiv, map_smul, LinearIsometryEquiv.symm_apply_apply,
    gradient_comp_smul_real hh a x, smul_smul, sq]

private theorem rescaled_laptevWeidl_hardy_ofContDiffCompactSupport
    {B : EuclideanSpace ℝ (Fin 2) → ℝ} (hB_cont : Continuous B) (hB_supp : HasCompactSupport B)
    {R : ℝ} (hR : 0 < R) (hB_van : ∀ x, R ≤ ‖x‖ → B x = 0) (hβ : 0 < fluxDist B)
    (s : ℝ) {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : ContDiff ℝ 1 f) (hfs : HasCompactSupport f) :
    laptevWeidlConst B R * ∫ y, ‖f y‖ ^ 2 / (Real.exp (-s) + ‖y‖ ^ 2) ≤
      magneticEnergy (rescaledPotential B s)
        (ComplexW12.ofContDiffCompactSupport (μ := volume) hf hfs) := by
  let a : ℝ := Real.exp (-s / 2)
  have ha_pos : 0 < a := Real.exp_pos _
  have ha_sq : a ^ 2 = Real.exp (-s) := by dsimp only [a]; rw [← Real.exp_nat_mul]; congr 1; ring
  have ha_inv : a⁻¹ = Real.exp (s / 2) := by dsimp only [a]; rw [← Real.exp_neg]; congr 1; ring
  let g : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ (a : ℂ) * f (a • x)
  have hg : ContDiff ℝ 1 g :=
    contDiff_const.mul (hf.comp ((contDiff_const (c := a)).smul contDiff_id))
  have hgs : HasCompactSupport g :=
    (hfs.comp_homeomorph (Homeomorph.smulOfNeZero a ha_pos.ne')).mul_left
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have hlhs_scale : ∫ x, ‖g x‖ ^ 2 / (1 + ‖x‖ ^ 2) =
      a ^ 2 * ∫ y, ‖f y‖ ^ 2 / (Real.exp (-s) + ‖y‖ ^ 2) := by
    have hcov := Measure.integral_comp_smul_of_nonneg (μ := volume)
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖f y‖ ^ 2 / (Real.exp (-s) + ‖y‖ ^ 2)) a
      (hR := ha_pos.le)
    rw [hfinrank, smul_eq_mul] at hcov
    have hpt : ∀ x : EuclideanSpace ℝ (Fin 2),
        ‖g x‖ ^ 2 / (1 + ‖x‖ ^ 2) =
          a ^ 4 * (‖f (a • x)‖ ^ 2 / (Real.exp (-s) + ‖a • x‖ ^ 2)) := fun x ↦ by
      dsimp only [g]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha_pos.le, norm_smul,
        Real.norm_of_nonneg ha_pos.le, mul_pow, mul_pow, ← ha_sq]
      have hden1 : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
      have hden2 : (0 : ℝ) < a ^ 2 + a ^ 2 * ‖x‖ ^ 2 := by positivity
      field_simp [hden1.ne', hden2.ne']
    simp_rw [hpt, MeasureTheory.integral_const_mul, hcov]; field_simp [ha_pos.ne']
  have hgrad_re_g (x : EuclideanSpace ℝ (Fin 2)) :
      ∇ (fun y ↦ (g y).re) x = (a ^ 2) • ∇ (fun y ↦ (f y).re) (a • x) := by
    rw [show (fun y ↦ (g y).re) = fun y ↦ a * (f (a • y)).re from funext fun y ↦ by simp [g]]
    exact gradient_const_mul_comp_smul_real (Complex.reCLM.contDiff.comp hf) a x
  have hgrad_im_g (x : EuclideanSpace ℝ (Fin 2)) :
      ∇ (fun y ↦ (g y).im) x = (a ^ 2) • ∇ (fun y ↦ (f y).im) (a • x) := by
    rw [show (fun y ↦ (g y).im) = fun y ↦ a * (f (a • y)).im from funext fun y ↦ by simp [g]]
    exact gradient_const_mul_comp_smul_real (Complex.imCLM.contDiff.comp hf) a x
  have hA_scale (x : EuclideanSpace ℝ (Fin 2)) :
      transversePotential B x = a • rescaledPotential B s (a • x) := by
    rw [rescaledPotential_def, smul_smul, smul_smul, ← ha_inv, mul_inv_cancel₀ ha_pos.ne',
      inv_mul_cancel₀ ha_pos.ne', one_smul, one_smul]
  have hrhs_scale : magneticEnergy (transversePotential B)
        (ComplexW12.ofContDiffCompactSupport (μ := volume) hg hgs) =
      a ^ 2 * magneticEnergy (rescaledPotential B s)
        (ComplexW12.ofContDiffCompactSupport (μ := volume) hf hfs) := by
    rw [magneticEnergy_ofContDiffCompactSupport_eq_integral hg hgs,
      magneticEnergy_ofContDiffCompactSupport_eq_integral hf hfs]
    have hpt : ∀ x : EuclideanSpace ℝ (Fin 2),
        ‖∇ (fun y ↦ (g y).re) x + (g x).im • transversePotential B x‖ ^ 2 +
          ‖∇ (fun y ↦ (g y).im) x - (g x).re • transversePotential B x‖ ^ 2 =
        a ^ 4 * (‖∇ (fun y ↦ (f y).re) (a • x) +
            (f (a • x)).im • rescaledPotential B s (a • x)‖ ^ 2 +
          ‖∇ (fun y ↦ (f y).im) (a • x) -
            (f (a • x)).re • rescaledPotential B s (a • x)‖ ^ 2) := fun x ↦ by
      rw [hgrad_re_g x, hgrad_im_g x, hA_scale x]
      have hgre : (g x).re = a * (f (a • x)).re := by simp [g]
      have hgim : (g x).im = a * (f (a • x)).im := by simp [g]
      rw [hgre, hgim, smul_smul, smul_smul,
        show a * (f (a • x)).im * a = a ^ 2 * (f (a • x)).im by ring,
        show a * (f (a • x)).re * a = a ^ 2 * (f (a • x)).re by ring,
        mul_smul, mul_smul, ← smul_add, ← smul_sub, norm_smul, norm_smul,
        Real.norm_of_nonneg (sq_nonneg a), mul_pow, mul_pow]; ring
    simp_rw [hpt, MeasureTheory.integral_const_mul]
    have hcov := Measure.integral_comp_smul_of_nonneg (μ := volume)
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        ‖∇ (fun z ↦ (f z).re) y + (f y).im • rescaledPotential B s y‖ ^ 2 +
          ‖∇ (fun z ↦ (f z).im) y - (f y).re • rescaledPotential B s y‖ ^ 2)
      a (hR := ha_pos.le)
    rw [hfinrank, smul_eq_mul] at hcov; rw [hcov]; field_simp [ha_pos.ne']
  have hhardy := laptevWeidl_hardy_ofContDiffCompactSupport hB_cont hB_supp hR hB_van hβ hg hgs
  rw [hlhs_scale, hrhs_scale] at hhardy
  rw [laptevWeidlConst_def, inv_mul_le_iff₀ (by positivity)]
  exact le_of_mul_le_mul_left (by linarith) (pow_pos ha_pos 2)

/-- **Explicit-Constant Rescaled Laptev–Weidl Hardy Inequality**:
For `B ∈ C_c(ℝ²)` supported in `{x | ‖x‖ ≤ R}` (`R > 0`) with `0 < fluxDist B`, every `s ∈ ℝ`
and `u ∈ ComplexW12 volume ⊤` satisfy
`laptevWeidlConst B R * ∫ ‖toLp u y‖² / (exp (-s) + ‖y‖²) ≤
  magneticEnergy (rescaledPotential B s) u`
with constant independent of `s`. -/
theorem rescaled_laptevWeidl_hardy
    {B : EuclideanSpace ℝ (Fin 2) → ℝ} (hB_cont : Continuous B) (hB_supp : HasCompactSupport B)
    {R : ℝ} (hR : 0 < R) (hB_van : ∀ x, R ≤ ‖x‖ → B x = 0) (hβ : 0 < fluxDist B)
    (s : ℝ) (u : ComplexW12 (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤) :
    laptevWeidlConst B R * ∫ y, ‖ComplexW12.toLp u y‖ ^ 2 / (Real.exp (-s) + ‖y‖ ^ 2) ≤
      magneticEnergy (rescaledPotential B s) u := by
  obtain ⟨hcont_res, M, _, hM⟩ := continuous_and_bounded_rescaledPotential hB_cont hB_supp s
  have hcont_lhs : Continuous (fun v : ComplexW12 (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ ↦
      laptevWeidlConst B R * ∫ y, ‖ComplexW12.toLp v y‖ ^ 2 / (Real.exp (-s) + ‖y‖ ^ 2)) := by
    simpa only [div_eq_mul_inv] using
      (continuous_weighted_L2_sq
        (w := fun y : EuclideanSpace ℝ (Fin 2) ↦ (Real.exp (-s) + ‖y‖ ^ 2)⁻¹)
        ((measurable_const.add (continuous_norm.measurable.pow_const 2)).inv) (W := Real.exp s)
        (fun y ↦ ⟨by positivity, by
          have hexp : (Real.exp (-s))⁻¹ = Real.exp s := by rw [Real.exp_neg, inv_inv]
          rw [← hexp]
          exact inv_anti₀ (Real.exp_pos (-s)) (by linarith [sq_nonneg ‖y‖])⟩)).const_mul _
  refine ComplexW12.denseRange_ofComplexTestFunction_top.induction_on u
    (isClosed_le hcont_lhs (continuous_magneticEnergy_of_bounded hcont_res.measurable hM))
    fun p ↦ ?_
  obtain ⟨hf, hfs, heq, htoLp⟩ := ofComplexTestFunction_eq_ofContDiffCompactSupport p
  have hint_congr : ∫ y, ‖ComplexW12.toLp (ComplexW12.ofComplexTestFunction volume ⊤ p) y‖ ^ 2 /
        (Real.exp (-s) + ‖y‖ ^ 2) =
      ∫ y, ‖((p.1 y : ℂ) + Complex.I * (p.2 y : ℂ))‖ ^ 2 / (Real.exp (-s) + ‖y‖ ^ 2) :=
    integral_congr_ae (htoLp.mono fun y hy ↦ by dsimp only; rw [hy])
  rw [hint_congr, heq]
  exact rescaled_laptevWeidl_hardy_ofContDiffCompactSupport hB_cont hB_supp hR hB_van hβ s hf hfs

/-- **Uniform-in-`s` Rescaled Laptev–Weidl Magnetic Hardy Inequality**:
For every `B ∈ C_c(ℝ²)` with `0 < fluxDist B`, there exists `c > 0` independent of `s` such that
`c * ∫ ‖toLp u y‖² / (exp (-s) + ‖y‖²) ≤ magneticEnergy (rescaledPotential B s) u` for all
`s : ℝ` and `u : ComplexW12 volume ⊤`. -/
theorem exists_rescaled_laptevWeidl_hardy
    {B : EuclideanSpace ℝ (Fin 2) → ℝ} (hB_cont : Continuous B) (hB_supp : HasCompactSupport B)
    (hβ : 0 < fluxDist B) :
    ∃ c > 0, ∀ (s : ℝ) (u : ComplexW12 (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤),
      c * ∫ y, ‖ComplexW12.toLp u y‖ ^ 2 / (Real.exp (-s) + ‖y‖ ^ 2) ≤
        magneticEnergy (rescaledPotential B s) u := by
  obtain ⟨R, hR, hB_van⟩ := exists_support_radius hB_supp
  exact ⟨laptevWeidlConst B R, laptevWeidlConst_pos hR hβ,
    fun s u ↦ rescaled_laptevWeidl_hardy hB_cont hB_supp hR hB_van hβ s u⟩

/-! ### Section 4: Positive and Negative Sharpness Witnesses -/

/-- Positive non-vacuity witness: `radialTentField` (`fluxDist = 1 / 6 > 0`, supported in the unit
ball) satisfies the Laptev–Weidl magnetic Hardy inequality with explicit constant `1 / 136`. -/
theorem exists_laptevWeidl_hardy_radialTentField :
    ∃ c > 0, ∀ u : ComplexW12 (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤,
      c * ∫ x, ‖ComplexW12.toLp u x‖ ^ 2 / (1 + ‖x‖ ^ 2) ≤
        magneticEnergy (transversePotential radialTentField) u := by
  have hvan : ∀ x : EuclideanSpace ℝ (Fin 2), 1 ≤ ‖x‖ → radialTentField x = 0 := fun x hx ↦ by
    rw [radialTentField_def]; exact max_eq_right (by linarith)
  refine ⟨1 / 136, by norm_num, fun u ↦ ?_⟩
  rw [show (1 / 136 : ℝ) = laptevWeidlConst radialTentField 1 by
    rw [laptevWeidlConst_def, fluxDist_radialTentField]; norm_num]
  exact laptevWeidl_hardy continuous_radialTentField hasCompactSupport_radialTentField
    zero_lt_one hvan fluxDist_radialTentField_pos u

/-- Positive non-vacuity witness for the rescaled inequality: `radialTentField` satisfies the
uniform-in-`s` rescaled Laptev–Weidl Hardy inequality with explicit constant `1 / 136`. -/
theorem exists_rescaled_laptevWeidl_hardy_radialTentField :
    ∃ c > 0, ∀ (s : ℝ) (u : ComplexW12 (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤),
      c * ∫ y, ‖ComplexW12.toLp u y‖ ^ 2 / (Real.exp (-s) + ‖y‖ ^ 2) ≤
        magneticEnergy (rescaledPotential radialTentField s) u := by
  have hvan : ∀ x : EuclideanSpace ℝ (Fin 2), 1 ≤ ‖x‖ → radialTentField x = 0 := fun x hx ↦ by
    rw [radialTentField_def]; exact max_eq_right (by linarith)
  refine ⟨1 / 136, by norm_num, fun s u ↦ ?_⟩
  rw [show (1 / 136 : ℝ) = laptevWeidlConst radialTentField 1 by
    rw [laptevWeidlConst_def, fluxDist_radialTentField]; norm_num]
  exact rescaled_laptevWeidl_hardy continuous_radialTentField hasCompactSupport_radialTentField
    zero_lt_one hvan fluxDist_radialTentField_pos s u

/-- **Sharpness / Criticality Witness (`B = 0`)**:
In the absence of a magnetic field (`A = 0`, equivalently `transversePotential 0`), no positive
constant `c > 0` satisfies the 2D Hardy inequality
`c * ∫ ‖toLp u x‖² / (1 + ‖x‖²) ≤ magneticEnergy 0 u` for all `u : ComplexW12 volume ⊤`.
The scale-invariant family `x ↦ χ(ε • x)` keeps `magneticEnergy 0` constant while the weighted
`L²` norm diverges logarithmically as `ε → 0⁺`. -/
theorem not_laptevWeidl_hardy_zero :
    ¬ ∃ c > 0, ∀ u : ComplexW12 (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤,
      c * ∫ x, ‖ComplexW12.toLp u x‖ ^ 2 / (1 + ‖x‖ ^ 2) ≤ magneticEnergy 0 u := by
  rintro ⟨c, hc_pos, hhardy⟩
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let E₀ : ℝ := ∫ y : EuclideanSpace ℝ (Fin 2), ‖∇ (b : EuclideanSpace ℝ (Fin 2) → ℝ) y‖ ^ 2
  have hE₀_nn : 0 ≤ E₀ := integral_nonneg fun _ ↦ sq_nonneg _
  let M : ℝ := (E₀ + 1) / (c * Real.pi) + 1
  have hM_pos : 0 < M := by positivity
  let ε : ℝ := Real.exp (-M)
  have hε_pos : 0 < ε := Real.exp_pos (-M)
  have hε_inv : ε⁻¹ = Real.exp M := by dsimp only [ε]; rw [Real.exp_neg, inv_inv]
  have h1_lt_inv : 1 < ε⁻¹ := by rw [hε_inv]; exact Real.one_lt_exp_iff.mpr hM_pos
  let f : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ ((b (ε • x) : ℝ) : ℂ)
  have hb_cd : ContDiff ℝ 1 (b : EuclideanSpace ℝ (Fin 2) → ℝ) := b.contDiff
  have hf : ContDiff ℝ 1 f :=
    Complex.ofRealCLM.contDiff.comp (hb_cd.comp ((contDiff_const (c := ε)).smul contDiff_id))
  have hfs : HasCompactSupport f :=
    (b.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero ε hε_pos.ne')).comp_left
      Complex.ofReal_zero
  let u := ComplexW12.ofContDiffCompactSupport (μ := volume) hf hfs
  have hE_eq : magneticEnergy 0 u = E₀ := by
    rw [magneticEnergy_ofContDiffCompactSupport_eq_integral hf hfs]
    have hpt : ∀ x : EuclideanSpace ℝ (Fin 2),
        ‖∇ (fun y ↦ (f y).re) x + (f x).im • (0 : EuclideanSpace ℝ (Fin 2) → _) x‖ ^ 2 +
          ‖∇ (fun y ↦ (f y).im) x - (f x).re • (0 : EuclideanSpace ℝ (Fin 2) → _) x‖ ^ 2 =
        ε ^ 2 * ‖∇ (b : EuclideanSpace ℝ (Fin 2) → ℝ) (ε • x)‖ ^ 2 := fun x ↦ by
      have hre : ∇ (fun y ↦ (f y).re) x = ε • ∇ (b : EuclideanSpace ℝ (Fin 2) → ℝ) (ε • x) :=
        gradient_comp_smul_real hb_cd ε x
      have him : ∇ (fun y ↦ (f y).im) x = 0 :=
        gradient_eq_zero_of_eventuallyEq_zero (Eventually.of_forall fun _ ↦ rfl)
      rw [hre, him]; simp [norm_smul, Real.norm_of_nonneg hε_pos.le, mul_pow]
    simp_rw [hpt, MeasureTheory.integral_const_mul]
    have hcov := Measure.integral_comp_smul_of_nonneg (μ := volume)
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖∇ (b : EuclideanSpace ℝ (Fin 2) → ℝ) y‖ ^ 2)
      ε (hR := hε_pos.le)
    have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
    rw [hfinrank, smul_eq_mul] at hcov; rw [hcov]; field_simp [hε_pos.ne']; rfl
  have hLHS_ge : Real.pi * M ≤ ∫ x, ‖ComplexW12.toLp u x‖ ^ 2 / (1 + ‖x‖ ^ 2) := by
    have hto : ∫ x, ‖ComplexW12.toLp u x‖ ^ 2 / (1 + ‖x‖ ^ 2) =
        ∫ x, ‖f x‖ ^ 2 / (1 + ‖x‖ ^ 2) :=
      integral_congr_ae ((ComplexW12.toLp_ofContDiffCompactSupport_ae (μ := volume) hf hfs).mono
        fun x hx ↦ by dsimp only; rw [hx])
    obtain ⟨hpolar, hr_int⟩ := weighted_inv_one_add_sq_polar hf hfs
    rw [hto, hpolar]
    have hsub : ∫ r in Set.Ioc (1 : ℝ) ε⁻¹,
          (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ‖f (polarPoint r θ)‖ ^ 2) * (r / (1 + r ^ 2)) ≤
        ∫ r in Set.Ioi (0 : ℝ),
          (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ‖f (polarPoint r θ)‖ ^ 2) * (r / (1 + r ^ 2)) :=
      setIntegral_mono_set hr_int
        (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦
          mul_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)
            (div_nonneg hr.le (by positivity)))
        (Eventually.of_forall fun r hr ↦ lt_trans zero_lt_one hr.1)
    have hlog_eq : Real.pi * M = ∫ r in Set.Ioc (1 : ℝ) ε⁻¹, Real.pi * r⁻¹ := by
      rw [← intervalIntegral.integral_of_le h1_lt_inv.le, intervalIntegral.integral_const_mul,
        integral_inv_of_pos zero_lt_one (lt_trans zero_lt_one h1_lt_inv), div_one, hε_inv,
        Real.log_exp]
    have hcont_inv : ContinuousOn (fun r : ℝ ↦ r⁻¹) (Set.Icc (1 : ℝ) ε⁻¹) :=
      continuousOn_inv₀.mono fun r hr ↦ (lt_of_lt_of_le zero_lt_one hr.1).ne'
    rw [hlog_eq]
    refine (setIntegral_mono_on
      (((hcont_inv.integrableOn_compact isCompact_Icc).mono_set
        Set.Ioc_subset_Icc_self).const_mul Real.pi)
      (hr_int.mono_set fun r hr ↦ lt_trans zero_lt_one hr.1) measurableSet_Ioc fun r hr ↦ ?_).trans
      hsub
    have hr_pos : 0 < r := lt_trans zero_lt_one hr.1
    have hθ_eq : ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ‖f (polarPoint r θ)‖ ^ 2 = 2 * Real.pi := by
      have hcongr_θ : ∀ θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi), ‖f (polarPoint r θ)‖ ^ 2 = 1 :=
        fun θ _ ↦ by
          have hmem : ε • polarPoint r θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hε_pos.le,
              norm_polarPoint hr_pos.le]
            exact (mul_le_mul_of_nonneg_left hr.2 hε_pos.le).trans_eq (mul_inv_cancel₀ hε_pos.ne')
          dsimp only [f]; rw [b.one_of_mem_closedBall hmem]; simp
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr_θ, setIntegral_const, smul_eq_mul,
        Real.volume_real_Ioo_of_le Real.two_pi_pos.le, sub_zero, mul_one]
    rw [hθ_eq]
    have hineq : r⁻¹ ≤ 2 * (r / (1 + r ^ 2)) := by
      rw [inv_le_iff_one_le_mul₀ hr_pos,
        show 2 * (r / (1 + r ^ 2)) * r = 2 * r ^ 2 / (1 + r ^ 2) by ring,
        le_div_iff₀ (by positivity)]
      nlinarith [hr.1]
    linarith [mul_le_mul_of_nonneg_left hineq Real.pi_pos.le]
  have hcontra := hhardy u
  rw [hE_eq] at hcontra
  have hmul_c : c * (Real.pi * M) ≤ E₀ :=
    (mul_le_mul_of_nonneg_left hLHS_ge hc_pos.le).trans hcontra
  have hcpi_pos : 0 < c * Real.pi := mul_pos hc_pos Real.pi_pos
  have hval : c * (Real.pi * M) = E₀ + 1 + c * Real.pi := by
    dsimp only [M]; field_simp [hcpi_pos.ne']
  linarith

/-- Equivalent sharpness formulation in terms of `transversePotential 0`. -/
theorem not_laptevWeidl_hardy_transversePotential_zero :
    ¬ ∃ c > 0, ∀ u : ComplexW12 (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤,
      c * ∫ x, ‖ComplexW12.toLp u x‖ ^ 2 / (1 + ‖x‖ ^ 2) ≤
        magneticEnergy (transversePotential 0) u := by
  rw [show transversePotential 0 = 0 from funext transversePotential_zero]
  exact not_laptevWeidl_hardy_zero

end MagneticSchrodinger

end
end
