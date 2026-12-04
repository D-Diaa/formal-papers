/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import PaperLib.Analysis.Complex.SmirnovDomains.Class
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

import PaperLib.Analysis.Complex.DiskSpace.QuasiRadialLimit

import PaperLib.Analysis.Complex.DiskSpace.RadialDensity
import PaperLib.Analysis.Complex.HardySpace.HardyOne
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.Complex.Poisson.Basic
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.Analysis.Fourier.Hardy.Basic
import TauCeti.Analysis.Fourier.Hardy.BoundaryUniqueness
import TauCeti.Analysis.Fourier.Hardy.DiskFunction
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Boundary Convergence, Uniqueness, and Poisson Defect in $H^1(\mathbb{D})$

This module bridges the interval-integral Hardy class on `PaperLib.SmirnovDomains.unitDisc` with the
`AddCircle 1`
and circle-measure Hardy frameworks, establishing under standard Lean axioms:

1. **$H^1(\mathbb{D})$ radial boundary theory**: `satisfiesHardyBound_one_of_intervalIntegral_le`,
   `ae_tendsto_unitDiscRadialLimit_of_hardyOne`, `ae_tendsto_unitDiscRadialLimit_of_hardyOne_Icc`,
   `intervalIntegrable_unitDiscRadialLimit_of_hardyOne`,
   `intervalIntegrable_norm_unitDiscRadialLimit_of_hardyOne`, and
   `tendsto_integral_norm_sub_unitDiscRadialLimit_of_hardyOne`.
2. **Boundary nonvanishing and Privalov radial uniqueness**:
   `ae_unitDiscRadialLimit_ne_zero_of_hardyOne`,
   `ae_unitDiscRadialLimit_ne_zero_of_hardyOne_Icc`, and
   `eqOn_zero_unitDisc_of_hardyOne_ae_radialLimit_zero`.
3. **Poisson representation, Poisson defect, and bounded harmonic uniqueness**:
   `eq_poissonIntegral_unitDiscRadialLimit_of_hardyOne`, `harmonicOnNhd_poissonIntegral`,
   `harmonicOnNhd_poissonDefect`, `poissonDefect_le_zero_of_hardyOne`, and
   `eq_zero_of_bounded_harmonicOnNhd_ae_tendsto_radial_zero`.

Nontangential Stolz-angle convergence for Poisson integrals and $H^1(\mathbb{D})$ functions is
developed in `PaperLib.Analysis.Complex.SmirnovDomains.HardyOneStolz`.

## Main results

* `PaperLib.SmirnovDomains.ae_tendsto_unitDiscRadialLimit_of_hardyOne`,
  `PaperLib.SmirnovDomains.tendsto_integral_norm_sub_unitDiscRadialLimit_of_hardyOne`: a.e.
  and $L^1$ radial boundary limits in $H^1(\mathbb{D})$.
* `PaperLib.SmirnovDomains.ae_unitDiscRadialLimit_ne_zero_of_hardyOne`,
  `PaperLib.SmirnovDomains.eqOn_zero_unitDisc_of_hardyOne_ae_radialLimit_zero`: Riesz–Hardy
  boundary nonvanishing and uniqueness.
* `PaperLib.SmirnovDomains.eq_poissonIntegral_unitDiscRadialLimit_of_hardyOne`,
  `PaperLib.SmirnovDomains.poissonDefect_le_zero_of_hardyOne`,
  `PaperLib.SmirnovDomains.eq_zero_of_bounded_harmonicOnNhd_ae_tendsto_radial_zero`: Poisson
  representation, Poisson defect nonpositivity, and bounded harmonic uniqueness.

## References

* P. L. Duren, *Theory of $H^p$ Spaces*, Academic Press (1970), Ch. 2.
* W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill (1987), Ch. 11 & 17.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace PaperLib.SmirnovDomains

open _root_.Complex

/-! ### Helper bridges between `[0, 2π]`, `unitCircleParam`, and `AddCircle 1` -/

section Bridges

private lemma scaledCircleCurve_eq_mul_exp (r θ : ℝ) :
    scaledCircleCurve r θ = (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
  rw [scaledCircleCurve_apply, mul_comm Complex.I (θ : ℂ)]

private lemma scaledCircleCurve_eq_mul_unitCircleParam (r θ : ℝ) :
    scaledCircleCurve r θ = (r : ℂ) * unitCircleParam θ := by
  rw [scaledCircleCurve_eq_mul_exp, unitCircleParam_def]

private lemma circleChar_div_two_pi (θ : ℝ) :
    PolydiscHardyCore.circleChar ((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) =
      Complex.exp (Complex.I * (θ : ℂ)) := by
  rw [PolydiscHardyCore.circleChar_coe_real]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero]

private lemma circleChar_div_two_pi_eq_unitCircleCurve (θ : ℝ) :
    PolydiscHardyCore.circleChar ((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) =
      unitCircleCurve θ := by
  rw [circleChar_div_two_pi, unitCircleCurve_apply, mul_comm]

private lemma unitDiscRadialLimit_periodic (F : ℂ → ℂ) :
    Function.Periodic (unitDiscRadialLimit F) (2 * Real.pi) := fun θ ↦ by
  simp only [unitDiscRadialLimit_def]
  congr 1
  funext r
  rw [scaledCircleCurve_apply,
    show ((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
      (θ : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, ← scaledCircleCurve_apply]

private lemma ae_volume_real_of_ae_unitCircleMeasure {P : AddCircle (1 : ℝ) → Prop}
    (hP : ∀ᵐ φ ∂PolydiscHardyCore.unitCircleMeasure, P φ) :
    ∀ᵐ θ : ℝ ∂volume, P ((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hvol : (volume : Measure (AddCircle (1 : ℝ))) = PolydiscHardyCore.unitCircleMeasure := by
    rw [PolydiscHardyCore.unitCircleMeasure_def]
    simp [AddCircle.volume_eq_smul_haarAddCircle]
  rw [← hvol, ae_iff] at hP
  have hmk : volume (((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' {φ | ¬ P φ}) = 0 :=
    AddCircle.volume_preimage_coe_eq_zero_iff.mpr hP
  rw [ae_iff]
  have hpre : {θ : ℝ | ¬ P ((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))} =
      (· * (2 * Real.pi)⁻¹) ⁻¹' (((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' {φ | ¬ P φ}) := by
    ext θ; simp [div_eq_mul_inv]
  rw [hpre, Real.volume_preimage_mul_right (inv_ne_zero Real.two_pi_pos.ne'), hmk, mul_zero]

private lemma poissonKernel_eq_root_poissonKernel (w : ℂ) (θ : ℝ) :
    poissonKernel w θ = _root_.poissonKernel 0 w (unitCircleParam θ) := by
  rw [poissonKernel_def, _root_.poissonKernel_def, sub_zero, sub_zero, norm_unitCircleParam,
    one_pow, unitCircleParam_def, mul_comm Complex.I (θ : ℂ)]

private lemma poissonKernel_div_eq_root (w : ℂ) {r : ℝ} (hr : r ≠ 0) (θ : ℝ) :
    poissonKernel (w / (r : ℂ)) θ = _root_.poissonKernel 0 w (circleMap 0 r θ) := by
  rw [poissonKernel_def, _root_.poissonKernel_def, sub_zero, sub_zero]
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hcm : circleMap 0 r θ = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    simp [circleMap]
  have hsub : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - w =
      (r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) - w / (r : ℂ)) := by
    field_simp [hrC]
  rw [hcm, hsub, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, mul_pow, sq_abs]
  field_simp [hr]

private lemma continuous_scaledCircleCurve_comp {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F unitDisc) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous (fun θ : ℝ ↦ F (scaledCircleCurve r θ)) :=
  hF_diff.continuousOn.comp_continuous
    (by
      rw [show scaledCircleCurve r = fun θ : ℝ ↦ (r : ℂ) * Complex.exp (θ * Complex.I) from
        funext (scaledCircleCurve_apply r)]
      fun_prop)
    fun θ ↦ scaledCircleCurve_mem_unitDisc hr0 hr1 θ

end Bridges

/-! ### Section 1: $H^1(\mathbb{D})$ Bounds, Radial Limits, and $L^1$ Convergence -/

section HardyOneRadial

/-- An analytic function on `unitDisc` with uniformly bounded $L^1$ circle means over
$r \in (0, 1)$ satisfies `DiskHardySpace.SatisfiesHardyBound 1 F`. -/
theorem satisfiesHardyBound_one_of_intervalIntegral_le {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F unitDisc)
    (hF_bd : ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F (scaledCircleCurve r θ)‖ ≤ C) :
    DiskHardySpace.SatisfiesHardyBound 1 F := by
  obtain ⟨C, hC⟩ := hF_bd
  rw [DiskHardySpace.satisfiesHardyBound_iff]
  refine ⟨(2 * Real.pi)⁻¹ * C, fun r hr ↦ ?_⟩
  have hball : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1) := unitDisc_eq_ball ▸ hF_diff
  have hmean_le : ∀ s ∈ Ioo (0 : ℝ) 1,
      DiskHardySpace.radialMean 1 F s ≤ (2 * Real.pi)⁻¹ * C := fun s hs ↦ by
    rw [DiskHardySpace.radialMean_eq_intervalIntegral]
    simp_rw [Real.rpow_one, ← scaledCircleCurve_eq_mul_exp]
    exact mul_le_mul_of_nonneg_left (hC s hs) (inv_nonneg.mpr Real.two_pi_pos.le)
  rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
  · exact (DiskHardySpace.radialMean_mono zero_lt_one hball le_rfl (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).trans (hmean_le (1 / 2) ⟨by norm_num, by norm_num⟩)
  · exact hmean_le r ⟨hr_pos, hr.2⟩

private noncomputable def toDiskHardyOne {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F unitDisc)
    (hF_bd : ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F (scaledCircleCurve r θ)‖ ≤ C) :
    DiskHardySpace 1 :=
  DiskHardySpace.mkOfDifferentiableOn F (unitDisc_eq_ball ▸ hF_diff)
    (satisfiesHardyBound_one_of_intervalIntegral_le hF_diff hF_bd)

private lemma toDiskHardyOne_apply_of_mem {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F unitDisc)
    (hF_bd : ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F (scaledCircleCurve r θ)‖ ≤ C)
    {z : ℂ} (hz : z ∈ unitDisc) :
    toDiskHardyOne hF_diff hF_bd z = F z :=
  DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ (unitDisc_eq_ball ▸ hz)

private lemma radialLimit_toDiskHardyOne_ae_eq {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F unitDisc)
    (hF_bd : ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F (scaledCircleCurve r θ)‖ ≤ C) :
    ∀ᵐ θ : ℝ ∂volume,
      DiskHardySpace.radialLimit (toDiskHardyOne hF_diff hF_bd)
        ((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) = unitDiscRadialLimit F θ ∧
      Tendsto (fun r : ℝ ↦ F (scaledCircleCurve r θ))
        (nhdsWithin (1 : ℝ) (Iio 1)) (𝓝 (unitDiscRadialLimit F θ)) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  set fH := toDiskHardyOne hF_diff hF_bd
  filter_upwards [DiskHardySpace.ae_tendsto_radialLimit_real fH] with θ hθ
  have hcongr : (fun r : ℝ ↦ fH ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) =ᶠ[𝓝[<] (1 : ℝ)]
      fun r : ℝ ↦ F (scaledCircleCurve r θ) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    rw [← scaledCircleCurve_eq_mul_exp]
    exact toDiskHardyOne_apply_of_mem hF_diff hF_bd (scaledCircleCurve_mem_unitDisc hr.1.le hr.2 θ)
  have hlimF : Tendsto (fun r : ℝ ↦ F (scaledCircleCurve r θ)) (𝓝[<] (1 : ℝ))
      (𝓝 (limUnder (𝓝[<] (1 : ℝ))
        (fun r : ℝ ↦ fH ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))) :=
    hθ.congr' hcongr
  have heq : unitDiscRadialLimit F θ = limUnder (𝓝[<] (1 : ℝ))
      (fun r : ℝ ↦ fH ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) :=
    unitDiscRadialLimit_eq_of_tendsto hlimF
  rw [DiskHardySpace.radialLimit_div_two_pi, ← heq]
  exact ⟨rfl, heq ▸ hlimF⟩

/-- Fatou's radial limit theorem for $H^1(\mathbb{D})$ functions on `unitDisc`: for Lebesgue
almost every $\theta \in \mathbb{R}$, $F(r e^{i\theta}) \to F^*(e^{i\theta})$ as $r \to 1^-$.
-/
theorem ae_tendsto_unitDiscRadialLimit_of_hardyOne {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F unitDisc)
    (hF_bd : ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F (scaledCircleCurve r θ)‖ ≤ C) :
    ∀ᵐ θ ∂volume,
      Tendsto (fun r : ℝ ↦ F (scaledCircleCurve r θ))
        (nhdsWithin (1 : ℝ) (Iio 1)) (𝓝 (unitDiscRadialLimit F θ)) :=
  (radialLimit_toDiskHardyOne_ae_eq hF_diff hF_bd).mono fun _ h ↦ h.2

/-- Restriction of `ae_tendsto_unitDiscRadialLimit_of_hardyOne` to $[0, 2\pi]$. -/
theorem ae_tendsto_unitDiscRadialLimit_of_hardyOne_Icc {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F unitDisc)
    (hF_bd : ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F (scaledCircleCurve r θ)‖ ≤ C) :
    ∀ᵐ θ ∂(volume.restrict (Icc (0 : ℝ) (2 * Real.pi))),
      Tendsto (fun r : ℝ ↦ F (scaledCircleCurve r θ))
        (nhdsWithin (1 : ℝ) (Iio 1)) (𝓝 (unitDiscRadialLimit F θ)) :=
  ae_restrict_of_ae (ae_tendsto_unitDiscRadialLimit_of_hardyOne hF_diff hF_bd)

/-- Interval integrability of $\theta \mapsto \|F^*(e^{i\theta})\|$ on $[0, 2\pi]$ for
$F \in H^1(\mathbb{D})$. -/
theorem intervalIntegrable_norm_unitDiscRadialLimit_of_hardyOne {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F unitDisc)
    (hF_bd : ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F (scaledCircleCurve r θ)‖ ≤ C) :
    IntervalIntegrable (fun θ ↦ ‖unitDiscRadialLimit F θ‖) volume 0 (2 * Real.pi) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  set fH := toDiskHardyOne hF_diff hF_bd
  have hi := DiskHardySpace.intervalIntegrable_norm_radialLimit_rpow fH
  refine hi.congr_ae (ae_restrict_of_ae (s := uIoc 0 (2 * Real.pi))
    ((radialLimit_toDiskHardyOne_ae_eq hF_diff hF_bd).mono fun θ h ↦ ?_))
  dsimp only
  rw [Real.rpow_one, ← DiskHardySpace.radialLimit_div_two_pi fH θ, h.1]

private lemma radialSeq_mem_Ioo_and_tendsto {r₀ : ℝ} (hr₀_lt : r₀ < 1) :
    (∀ n : ℕ, 1 - (1 - r₀) / ((n : ℝ) + 2) ∈ Ioo r₀ 1) ∧
      Tendsto (fun n : ℕ ↦ 1 - (1 - r₀) / ((n : ℝ) + 2)) atTop (nhdsWithin (1 : ℝ) (Iio 1)) := by
  have hmem : ∀ n : ℕ, 1 - (1 - r₀) / ((n : ℝ) + 2) ∈ Ioo r₀ 1 := fun n ↦
    ⟨by have hdiv : (1 - r₀) / ((n : ℝ) + 2) ≤ (1 - r₀) / 2 :=
          div_le_div_of_nonneg_left (sub_pos.mpr hr₀_lt).le zero_lt_two
            (by linarith [show (0 : ℝ) ≤ n by positivity])
        linarith,
      sub_lt_self 1 (div_pos (sub_pos.mpr hr₀_lt) (by positivity))⟩
  refine ⟨hmem, tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun n ↦ (hmem n).2⟩⟩
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
  simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hinv.const_mul (1 - r₀))

/-- Interval integrability of the radial boundary limit $\theta \mapsto F^*(e^{i\theta})$ on
$[0, 2\pi]$ for $F \in H^1(\mathbb{D})$. -/
theorem intervalIntegrable_unitDiscRadialLimit_of_hardyOne {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F unitDisc)
    (hF_bd : ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F (scaledCircleCurve r θ)‖ ≤ C) :
    IntervalIntegrable (fun θ ↦ unitDiscRadialLimit F θ) volume 0 (2 * Real.pi) := by
  have hnorm := (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
    (intervalIntegrable_norm_unitDiscRadialLimit_of_hardyOne hF_diff hF_bd)
  set rSeq : ℕ → ℝ := fun n ↦ 1 - (1 - 0) / ((n : ℝ) + 2)
  obtain ⟨hr_mem, hr_tend⟩ := radialSeq_mem_Ioo_and_tendsto (zero_lt_one : (0 : ℝ) < 1)
  have haesm : AEStronglyMeasurable (fun θ ↦ unitDiscRadialLimit F θ)
      (volume.restrict (Ioc 0 (2 * Real.pi))) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun n ↦ (continuous_scaledCircleCurve_comp hF_diff (hr_mem n).1.le
        (hr_mem n).2).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_of_ae (s := Ioc 0 (2 * Real.pi))
      (ae_tendsto_unitDiscRadialLimit_of_hardyOne hF_diff hF_bd)] with θ hθ
    exact hθ.comp hr_tend
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr
    ((integrable_norm_iff haesm).mp hnorm)

/-- Riesz $L^1$ radial convergence: for $F \in H^1(\mathbb{D})$,
$\int_0^{2\pi} \|F(r e^{i\theta}) - F^*(e^{i\theta})\|\,d\theta \to 0$ as $r \to 1^-$. -/
theorem tendsto_integral_norm_sub_unitDiscRadialLimit_of_hardyOne {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F unitDisc)
    (hF_bd : ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F (scaledCircleCurve r θ)‖ ≤ C) :
    Tendsto
      (fun r : ℝ ↦
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F (scaledCircleCurve r θ) - unitDiscRadialLimit F θ‖)
      (nhdsWithin (1 : ℝ) (Iio 1)) (𝓝 0) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  set fH := toDiskHardyOne hF_diff hF_bd
  have hlim := (DiskHardySpace.tendsto_integral_radialLimit_sub_rpow fH).const_mul (2 * Real.pi)
  rw [mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
  have hcircle :
      (2 * Real.pi) *
        ∫ φ, ‖fH ((r : ℂ) * PolydiscHardyCore.circleChar φ) -
          DiskHardySpace.radialLimit fH φ‖ ^ (1 : ℝ) ∂PolydiscHardyCore.unitCircleMeasure =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖fH ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
          DiskHardySpace.radialLimit fH ((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))‖ := by
    rw [PolydiscHardyCore.unitCircleMeasure_def, AddCircle.integral_haarAddCircle,
      ← AddCircle.intervalIntegral_preimage (T := (1 : ℝ)) 0, zero_add]
    simp only [inv_one, one_smul, Real.rpow_one]
    have hcomp : ∀ t : ℝ,
        ‖fH ((r : ℂ) * PolydiscHardyCore.circleChar (t : AddCircle (1 : ℝ))) -
          DiskHardySpace.radialLimit fH (t : AddCircle (1 : ℝ))‖ =
        ‖fH ((r : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ))) -
          DiskHardySpace.radialLimit fH
            (((2 * Real.pi * t) / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))‖ := fun t ↦ by
      rw [mul_div_cancel_left₀ _ Real.two_pi_pos.ne', PolydiscHardyCore.circleChar_coe_real,
        show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) =
          Complex.I * ((2 * Real.pi * t : ℝ) : ℂ) by push_cast; ring]
    simp_rw [hcomp]
    have hscale := intervalIntegral.integral_comp_mul_left
      (fun θ : ℝ ↦ ‖fH ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
        DiskHardySpace.radialLimit fH ((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))‖)
      (a := (0 : ℝ)) (b := (1 : ℝ)) (c := 2 * Real.pi) Real.two_pi_pos.ne'
    rw [mul_zero, mul_one, smul_eq_mul] at hscale
    rw [hscale, ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
  rw [hcircle]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [radialLimit_toDiskHardyOne_ae_eq hF_diff hF_bd] with θ hθ _
  rw [← scaledCircleCurve_eq_mul_exp,
    toDiskHardyOne_apply_of_mem hF_diff hF_bd (scaledCircleCurve_mem_unitDisc hr0.le hr1 θ), hθ.1]

end HardyOneRadial

/-! ### Section 2: Boundary Nonvanishing and Privalov Radial Uniqueness -/

section BoundaryUniqueness

private lemma ae_radialLimit_ne_zero_of_diskHardyTwo (u : DiskHardySpace 2)
    (hu : ∃ w₀ ∈ Metric.ball (0 : ℂ) 1, u w₀ ≠ 0) :
    ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure, DiskHardySpace.radialLimit u θ ≠ 0 := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let _ : Fact (0 < (2 : ℝ)) := ⟨two_pos⟩
  let c : ℕ → ℂ := fun n ↦ DiskHardySpace.taylorCoeffCLM 2 n u
  have hc_lp : Memℓp c 2 := memℓp_gen (by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
      (DiskHardySpace.parseval_diskHardySpace_two u).summable)
  let x : TauCeti.HardySpace := TauCeti.hardyBasis.repr.symm ⟨c, hc_lp⟩
  have hx_coeff : ∀ n : ℕ,
      fourierCoeff (x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) n = c n := fun n ↦ by
    rw [← TauCeti.hardyBasis_repr]
    exact congrFun
      (congrArg Subtype.val (TauCeti.hardyBasis.repr.apply_symm_apply ⟨c, hc_lp⟩)) n
  have hx_disk : ∀ z ∈ Metric.ball (0 : ℂ) 1, x.diskFunction z = u z := fun z hz ↦ by
    rw [TauCeti.HardySpace.diskFunction_def]
    simp_rw [hx_coeff]
    exact (DiskHardySpace.hasSum_taylorCoeffCLM_mul_pow u hz).tsum_eq
  obtain ⟨w₀, hw₀, huw₀⟩ := hu
  have hx_ne : x ≠ 0 := fun h0 ↦ by
    apply huw₀
    rw [← hx_disk w₀ hw₀, h0, TauCeti.HardySpace.diskFunction_zero]
  have hae_x : ∀ᵐ t ∂PolydiscHardyCore.unitCircleMeasure,
      (x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t ≠ 0 := by
    rw [PolydiscHardyCore.unitCircleMeasure_def]
    exact TauCeti.HardySpace.ae_ne_zero hx_ne
  set rk : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hrk_mem : ∀ k : ℕ, rk k ∈ Ioo (0 : ℝ) 1 := fun k ↦
    ⟨by have : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [show (0 : ℝ) ≤ k by positivity])
        linarith,
      sub_lt_self 1 (by positivity)⟩
  have hrk_tend : Tendsto rk atTop (nhdsWithin (1 : ℝ) (Iio 1)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun k ↦ (hrk_mem k).2⟩
    have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
    simpa [rk] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (p := (2 : ℝ≥0∞)) two_ne_zero
      (x.tendsto_eLpNorm_diskFunction_sub.comp hrk_tend)).exists_seq_tendsto_ae
  have hns_ae' : ∀ᵐ t ∂PolydiscHardyCore.unitCircleMeasure,
      Tendsto (fun j : ℕ ↦ x.diskFunction ((rk (ns j) : ℂ) * (AddCircle.toCircle t)))
        atTop (𝓝 ((x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t)) := by
    rw [PolydiscHardyCore.unitCircleMeasure_def]
    exact hns_ae
  filter_upwards [hae_x, hns_ae', DiskHardySpace.ae_tendsto_radialLimit u] with t htx ht_ns ht_rad
  have hcircle : PolydiscHardyCore.circleChar t = (AddCircle.toCircle t : ℂ) := by
    rw [PolydiscHardyCore.circleChar_def, fourier_apply, one_zsmul]
  have heq_t : ∀ j : ℕ,
      x.diskFunction ((rk (ns j) : ℂ) * (AddCircle.toCircle t)) =
        u ((rk (ns j) : ℂ) * PolydiscHardyCore.circleChar t) := fun j ↦ by
    rw [← hcircle]
    refine hx_disk _ ?_
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hrk_mem (ns j)).1.le, PolydiscHardyCore.norm_circleChar, mul_one]
    exact (hrk_mem (ns j)).2
  have ht_u : Tendsto (fun j : ℕ ↦ u ((rk (ns j) : ℂ) * PolydiscHardyCore.circleChar t))
      atTop (𝓝 ((x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t)) :=
    ht_ns.congr heq_t
  have ht_rad' : Tendsto (fun j : ℕ ↦ u ((rk (ns j) : ℂ) * PolydiscHardyCore.circleChar t))
      atTop (𝓝 (DiskHardySpace.radialLimit u t)) :=
    ht_rad.comp (hrk_tend.comp hns_mono.tendsto_atTop)
  rw [tendsto_nhds_unique ht_rad' ht_u]
  exact htx

/-- **Riesz–Hardy boundary nonvanishing theorem**: a nontrivial function in $H^1(\mathbb{D})$ has
nonzero radial boundary limit almost everywhere on $\mathbb{R}$. -/
theorem ae_unitDiscRadialLimit_ne_zero_of_hardyOne {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F unitDisc)
    (hF_bd : ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F (scaledCircleCurve r θ)‖ ≤ C)
    (hF_ne : ∃ w₀ ∈ unitDisc, F w₀ ≠ 0) :
    ∀ᵐ θ ∂volume, unitDiscRadialLimit F θ ≠ 0 := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let _ : Fact (0 < (2 : ℝ)) := ⟨two_pos⟩
  set fH := toDiskHardyOne hF_diff hF_bd
  obtain ⟨u₁, u₂, _, _, hprod⟩ := DiskHardySpace.exists_riesz_sqrt_factorization_pos one_pos fH
  obtain ⟨w₀, hw₀, hFw₀⟩ := hF_ne
  have hw₀' : w₀ ∈ Metric.ball (0 : ℂ) 1 := unitDisc_eq_ball ▸ hw₀
  have hprod_w₀ : u₁ w₀ * u₂ w₀ ≠ 0 := by
    rw [← hprod w₀ hw₀', toDiskHardyOne_apply_of_mem hF_diff hF_bd hw₀]
    exact hFw₀
  have h_ae_two : ∀ {q : ℝ} (_ : q = 2) (u : DiskHardySpace q),
      (∃ z ∈ Metric.ball (0 : ℂ) 1, u z ≠ 0) →
      ∀ᵐ φ ∂PolydiscHardyCore.unitCircleMeasure, DiskHardySpace.radialLimit u φ ≠ 0 := by
    rintro q rfl u hu
    exact ae_radialLimit_ne_zero_of_diskHardyTwo u hu
  have hu₁_ae := h_ae_two (mul_one 2) u₁ ⟨w₀, hw₀', left_ne_zero_of_mul hprod_w₀⟩
  have hu₂_ae := h_ae_two (mul_one 2) u₂ ⟨w₀, hw₀', right_ne_zero_of_mul hprod_w₀⟩
  have htwo1 : 0 < (2 : ℝ) * 1 := by norm_num
  let _ : Fact (0 < (2 : ℝ) * 1) := ⟨htwo1⟩
  have hprod_ae : ∀ᵐ φ ∂PolydiscHardyCore.unitCircleMeasure,
      DiskHardySpace.radialLimit fH φ ≠ 0 := by
    filter_upwards [hu₁_ae, hu₂_ae, DiskHardySpace.ae_tendsto_radialLimit fH,
      DiskHardySpace.ae_tendsto_radialLimit u₁,
      DiskHardySpace.ae_tendsto_radialLimit u₂] with φ h1 h2 hf hu1 hu2
    have hmul : Tendsto (fun r : ℝ ↦ fH ((r : ℂ) * PolydiscHardyCore.circleChar φ))
        (nhdsWithin (1 : ℝ) (Iio 1))
        (𝓝 (DiskHardySpace.radialLimit u₁ φ * DiskHardySpace.radialLimit u₂ φ)) := by
      refine (hu1.mul hu2).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      refine (hprod _ ?_).symm
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
        PolydiscHardyCore.norm_circleChar, mul_one]
      exact hr.2
    rw [tendsto_nhds_unique hf hmul]
    exact mul_ne_zero h1 h2
  filter_upwards [ae_volume_real_of_ae_unitCircleMeasure hprod_ae,
    radialLimit_toDiskHardyOne_ae_eq hF_diff hF_bd] with θ hne heq
  rwa [← heq.1]

/-- Restriction of `ae_unitDiscRadialLimit_ne_zero_of_hardyOne` to $[0, 2\pi]$. -/
theorem ae_unitDiscRadialLimit_ne_zero_of_hardyOne_Icc {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F unitDisc)
    (hF_bd : ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F (scaledCircleCurve r θ)‖ ≤ C)
    (hF_ne : ∃ w₀ ∈ unitDisc, F w₀ ≠ 0) :
    ∀ᵐ θ ∂(volume.restrict (Icc (0 : ℝ) (2 * Real.pi))), unitDiscRadialLimit F θ ≠ 0 :=
  ae_restrict_of_ae (ae_unitDiscRadialLimit_ne_zero_of_hardyOne hF_diff hF_bd hF_ne)

/-- **Privalov radial uniqueness theorem for $H^1(\mathbb{D})$**: if $F \in H^1(\mathbb{D})$
has radial limit $0$ on a set $E \subseteq \mathbb{R}$ with positive Lebesgue outer measure in
$[0, 2\pi]$, then $F \equiv 0$ on `unitDisc`. -/
theorem eqOn_zero_unitDisc_of_hardyOne_ae_radialLimit_zero {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F unitDisc)
    (hF_bd : ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F (scaledCircleCurve r θ)‖ ≤ C)
    {E : Set ℝ} (hE : 0 < volume (E ∩ Icc (0 : ℝ) (2 * Real.pi)))
    (hlim : ∀ θ ∈ E,
      Tendsto (fun r : ℝ ↦ F (scaledCircleCurve r θ))
        (nhdsWithin (1 : ℝ) (Iio 1)) (𝓝 0)) :
    ∀ w ∈ unitDisc, F w = 0 := by
  by_contra! hne
  have hae := ae_iff.mp (ae_unitDiscRadialLimit_ne_zero_of_hardyOne hF_diff hF_bd hne)
  have hsub : E ∩ Icc (0 : ℝ) (2 * Real.pi) ⊆ {θ : ℝ | ¬ (unitDiscRadialLimit F θ ≠ 0)} :=
    fun θ hθ ↦ by
      simp only [mem_ofPred_eq, not_not]
      exact unitDiscRadialLimit_eq_of_tendsto (hlim θ hθ.1)
  exact hE.ne' (measure_mono_null hsub hae)

end BoundaryUniqueness

/-! ### Section 3: Poisson Representation, Harmonicity, Poisson Defect, and Uniqueness -/

section PoissonAndDefect

/-- **Poisson integral representation of $H^1(\mathbb{D})$**: every $F \in H^1(\mathbb{D})$
equals the Poisson integral of its radial boundary trace on `unitDisc`. -/
theorem eq_poissonIntegral_unitDiscRadialLimit_of_hardyOne {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F unitDisc)
    (hF_bd : ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F (scaledCircleCurve r θ)‖ ≤ C)
    {w : ℂ} (hw : w ∈ unitDisc) :
    F w = ((2 * Real.pi)⁻¹ : ℂ) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (poissonKernel w θ : ℂ) * unitDiscRadialLimit F θ := by
  classical
  let F_ext : ℂ → ℂ := fun z ↦ if z ∈ unitDisc then F z else
    limUnder (nhdsWithin (1 : ℝ) (Iio 1)) (fun r : ℝ ↦ F ((r : ℂ) * z))
  have hF_ext_eq : ∀ {z : ℂ}, z ∈ unitDisc → F_ext z = F z := fun {z} hz ↦ by
    dsimp only [F_ext]
    split_ifs
    rfl
  have hF_ext_param : ∀ θ : ℝ, F_ext (unitCircleParam θ) = unitDiscRadialLimit F θ := fun θ ↦ by
    have hnot : unitCircleParam θ ∉ unitDisc := by
      rw [mem_unitDisc_iff, norm_unitCircleParam]
      exact lt_irrefl 1
    simp only [F_ext, hnot, ↓reduceIte, unitDiscRadialLimit_def]
    congr 1
    funext r
    rw [scaledCircleCurve_eq_mul_unitCircleParam]
  have hF_ext_diff : DifferentiableOn ℂ F_ext openUnitDisk :=
    (hF_diff.mono (by rw [openUnitDisk_def, unitDisc_eq_ball])).congr fun z hz ↦
      hF_ext_eq (by rw [unitDisc_eq_ball, ← openUnitDisk_def]; exact hz)
  have hF_ext_bd : ∃ M : ℝ, ∀ r : ℝ, 0 < r → r < 1 →
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F_ext ((r : ℂ) * unitCircleParam θ)‖) ≤ M := by
    obtain ⟨C, hC⟩ := hF_bd
    refine ⟨C, fun r hr0 hr1 ↦ ?_⟩
    have heq : ∀ θ : ℝ, ‖F_ext ((r : ℂ) * unitCircleParam θ)‖ = ‖F (scaledCircleCurve r θ)‖ :=
      fun θ ↦ by
        rw [← scaledCircleCurve_eq_mul_unitCircleParam,
          hF_ext_eq (scaledCircleCurve_mem_unitDisc hr0.le hr1 θ)]
    simp_rw [heq]
    exact hC r ⟨hr0, hr1⟩
  have hInt := (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
    (intervalIntegrable_unitDiscRadialLimit_of_hardyOne hF_diff hF_bd)
  have hNorm := (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
    (intervalIntegrable_norm_unitDiscRadialLimit_of_hardyOne hF_diff hF_bd)
  have hL1 : Tendsto (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖F_ext ((r : ℂ) * unitCircleParam θ) - F_ext (unitCircleParam θ)‖)
      (nhdsWithin (1 : ℝ) (Iio 1)) (𝓝 0) := by
    refine (tendsto_integral_norm_sub_unitDiscRadialLimit_of_hardyOne hF_diff hF_bd).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [← scaledCircleCurve_eq_mul_unitCircleParam,
      hF_ext_eq (scaledCircleCurve_mem_unitDisc hr0.le hr1 θ), hF_ext_param]
  have hH1 : IsInUnitDiskHardyOne F_ext :=
    ⟨hF_ext_diff, hF_ext_bd, by simpa only [hF_ext_param] using hInt.aestronglyMeasurable,
      by simpa only [hF_ext_param] using hNorm, hL1⟩
  have hrep := hH1.integral_poissonKernel_smul_unitCircleMeasure
    (by simpa [openUnitDisk_def, unitDisc_eq_ball] using hw)
  rw [hF_ext_eq hw, integral_unitCircleMeasure_eq, Complex.real_smul] at hrep
  rw [← hrep]
  push_cast
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [Complex.real_smul, poissonKernel_eq_root_poissonKernel, hF_ext_param]

private noncomputable def circlePeriodicExt (φ : ℝ → ℝ) (z : ℂ) : ℝ :=
  φ (if Complex.arg z ≤ 0 then Complex.arg z + 2 * Real.pi else Complex.arg z)

private lemma circlePeriodicExt_circleMap {φ : ℝ → ℝ} {θ : ℝ}
    (hθ : θ ∈ Ioc (0 : ℝ) (2 * Real.pi)) :
    circlePeriodicExt φ (circleMap 0 1 θ) = φ θ := by
  have harg : (if Complex.arg (circleMap 0 1 θ) ≤ 0 then
      Complex.arg (circleMap 0 1 θ) + 2 * Real.pi else Complex.arg (circleMap 0 1 θ)) = θ := by
    rcases le_or_gt θ Real.pi with hle | hgt
    · have ha : Complex.arg (circleMap 0 1 θ) = θ := by
        simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.arg_exp_mul_I]
        exact (toIocMod_eq_self Real.two_pi_pos).mpr
          ⟨by linarith [hθ.1, Real.pi_pos], by linarith⟩
      rw [ha]
      simp [not_le.mpr hθ.1]
    · have ha : Complex.arg (circleMap 0 1 θ) = θ - 2 * Real.pi := by
        simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
        rw [show (θ : ℂ) * Complex.I =
            ((θ - 2 * Real.pi : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, Complex.arg_exp_mul_I]
        exact (toIocMod_eq_self Real.two_pi_pos).mpr
          ⟨by linarith, by linarith [hθ.2]⟩
      rw [ha]
      simp [show θ - 2 * Real.pi ≤ 0 by linarith [hθ.2]]
  simp only [circlePeriodicExt, harg]

/-- For any interval-integrable real function $\varphi$ on $[0, 2\pi]$, its Poisson integral
is harmonic on `unitDisc`. -/
theorem harmonicOnNhd_poissonIntegral {φ : ℝ → ℝ}
    (hφ : IntervalIntegrable φ volume 0 (2 * Real.pi)) :
    HarmonicOnNhd
      (fun w : ℂ ↦
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), poissonKernel w θ * φ θ)
      unitDisc := by
  let g := circlePeriodicExt φ
  have hg_int : CircleIntegrable g 0 1 := by
    rw [CircleIntegrable, intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
    have hφ' := (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp hφ
    refine hφ'.congr_fun (fun θ hθ ↦ (circlePeriodicExt_circleMap hθ).symm) measurableSet_Ioc
  have hharm : HarmonicOnNhd (TauCeti.planarPoissonIntegral g 0 1) (sphere (0 : ℂ) |(1 : ℝ)|)ᶜ :=
    TauCeti.harmonicOnNhd_planarPoissonIntegral hg_int
  have hsub : unitDisc ⊆ (sphere (0 : ℂ) |(1 : ℝ)|)ᶜ := fun w hw hmem ↦ by
    rw [mem_sphere_zero_iff_norm, abs_one] at hmem
    linarith [mem_unitDisc_iff.mp hw]
  refine fun w hw ↦ (harmonicAt_congr_nhds ?_).mp (hharm w (hsub hw))
  filter_upwards [isOpen_unitDisc.mem_nhds hw] with z _
  rw [TauCeti.planarPoissonIntegral_def, Real.circleAverage_def, smul_eq_mul]
  congr 1
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
    intervalIntegral.integral_of_le Real.two_pi_pos.le]
  refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ ↦ ?_
  change _root_.poissonKernel 0 z (circleMap 0 1 θ) * g (circleMap 0 1 θ) =
    poissonKernel z θ * φ θ
  dsimp only [g]
  rw [circlePeriodicExt_circleMap hθ, ← poissonKernel_div_eq_root z one_ne_zero θ,
    Complex.ofReal_one, div_one]

/-- If $F$ is holomorphic and nonvanishing on `unitDisc` with $\log \|F^*\| \in L^1([0, 2\pi])$,
then `poissonDefect F` is harmonic on `unitDisc`. -/
theorem harmonicOnNhd_poissonDefect {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F unitDisc) (hF_nz : ∀ w ∈ unitDisc, F w ≠ 0)
    (hlog : IntervalIntegrable (fun θ ↦ Real.log ‖unitDiscRadialLimit F θ‖) volume 0 (2 * Real.pi))
      :
    HarmonicOnNhd (poissonDefect F) unitDisc := by
  have hlog_harm : HarmonicOnNhd (fun w ↦ Real.log ‖F w‖) unitDisc := fun w hw ↦
    (hF_diff.analyticAt (isOpen_unitDisc.mem_nhds hw)).harmonicAt_log_norm (hF_nz w hw)
  have hpois := harmonicOnNhd_poissonIntegral hlog
  refine fun w hw ↦ (harmonicAt_congr_nhds (Eventually.of_forall fun z ↦ ?_)).mp
    ((hlog_harm.sub hpois) w hw)
  simp only [Pi.sub_apply, poissonDefect_def]

private lemma abs_posLog_sub_posLog_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.posLog a - Real.posLog b| ≤ |a - b| := by
  rw [Real.posLog_eq_log_max_one ha, Real.posLog_eq_log_max_one hb]
  have hlog_le : ∀ {u v : ℝ}, 1 ≤ u → u ≤ v → Real.log v - Real.log u ≤ v - u :=
    fun {u v} hu huv ↦ by
    have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
    have hdiv : 0 < v / u := div_pos (lt_of_lt_of_le hu0 huv) hu0
    rw [← Real.log_div (lt_of_lt_of_le hu0 huv).ne' hu0.ne']
    calc Real.log (v / u) ≤ v / u - 1 := Real.log_le_sub_one_of_pos hdiv
      _ = (v - u) / u := by field_simp [hu0.ne']
      _ ≤ v - u := div_le_self (sub_nonneg.mpr huv) hu
  rcases le_total (max 1 a) (max 1 b) with hle | hle
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by positivity) hle))]
    exact (hlog_le (le_max_left 1 a) hle).trans (by
      rcases le_total a 1 with ha1 | ha1 <;> rcases le_total b 1 with hb1 | hb1 <;>
        simp [ha1, hb1] at hle ⊢ <;>
        cases abs_cases (a - b) <;> linarith)
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by positivity) hle))]
    exact (hlog_le (le_max_left 1 b) hle).trans (by
      rcases le_total a 1 with ha1 | ha1 <;> rcases le_total b 1 with hb1 | hb1 <;>
        simp [ha1, hb1] at hle ⊢ <;>
        cases abs_cases (a - b) <;> linarith)

private lemma intervalIntegrable_posLog_unitDiscRadialLimit {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F unitDisc)
    (hF_bd : ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F (scaledCircleCurve r θ)‖ ≤ C) :
    IntervalIntegrable (fun θ ↦ Real.posLog ‖unitDiscRadialLimit F θ‖) volume 0 (2 * Real.pi) := by
  have hInt := (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
    (intervalIntegrable_unitDiscRadialLimit_of_hardyOne hF_diff hF_bd)
  have hNorm := (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
    (intervalIntegrable_norm_unitDiscRadialLimit_of_hardyOne hF_diff hF_bd)
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr ?_
  refine hNorm.mono'
    (Real.continuous_posLog.comp_aestronglyMeasurable hInt.norm.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun θ ↦ ?_)
  calc
    ‖Real.posLog ‖unitDiscRadialLimit F θ‖‖ = Real.posLog ‖unitDiscRadialLimit F θ‖ :=
      Real.norm_of_nonneg Real.posLog_nonneg
    _ ≤ |‖unitDiscRadialLimit F θ‖| := Real.posLog_le_abs _
    _ = ‖unitDiscRadialLimit F θ‖ := abs_of_nonneg (norm_nonneg _)

private lemma continuousOn_poissonKernel_div {w : ℂ} {r₀ : ℝ}
    (hr₀_gt : ‖w‖ < r₀) (hr₀_pos : 0 < r₀) :
    ContinuousOn (fun p : ℝ × ℝ ↦ poissonKernel (w / (p.1 : ℂ)) p.2)
      (Icc r₀ 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
  have hden : ∀ p ∈ Icc r₀ 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi),
      ‖Complex.exp (p.2 * Complex.I) - w / (p.1 : ℂ)‖ ^ 2 ≠ 0 := by
    rintro ⟨r, θ⟩ ⟨⟨hrr₀, _⟩, _⟩
    have hrpos : 0 < r := hr₀_pos.trans_le hrr₀
    have hlt : ‖w / (r : ℂ)‖ < 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hrpos.le, div_lt_one hrpos]
      exact hr₀_gt.trans_le hrr₀
    refine pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦ ?_))
    have hnorm : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = ‖w / (r : ℂ)‖ := congrArg norm h
    rw [Complex.norm_exp_ofReal_mul_I] at hnorm
    linarith
  have hcast : ∀ p ∈ Icc r₀ 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi), (p.1 : ℂ) ≠ 0 :=
    fun _ hp ↦ Complex.ofReal_ne_zero.mpr (hr₀_pos.trans_le hp.1.1).ne'
  have hdiv : ContinuousOn (fun p : ℝ × ℝ ↦ w / (p.1 : ℂ))
      (Icc r₀ 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    continuousOn_const.div (Complex.continuous_ofReal.comp continuous_fst).continuousOn hcast
  have hexp : Continuous (fun p : ℝ × ℝ ↦ Complex.exp ((p.2 : ℂ) * Complex.I)) := by fun_prop
  have hnum : ContinuousOn (fun p : ℝ × ℝ ↦ 1 - ‖w / (p.1 : ℂ)‖ ^ 2)
      (Icc r₀ 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    continuousOn_const.sub (hdiv.norm.pow 2)
  have hbot : ContinuousOn (fun p : ℝ × ℝ ↦
      ‖Complex.exp ((p.2 : ℂ) * Complex.I) - w / (p.1 : ℂ)‖ ^ 2)
      (Icc r₀ 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    ((hexp.continuousOn.sub hdiv).norm).pow 2
  exact (hnum.div hbot hden).congr fun p _ ↦ by simp [poissonKernel_def]

private lemma intervalIntegrable_posLog_inv_unitDiscRadialLimit {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F unitDisc)
    (hF_bd : ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F (scaledCircleCurve r θ)‖ ≤ C)
    (hF_nz : ∀ w ∈ unitDisc, F w ≠ 0) :
    IntervalIntegrable (fun θ ↦ Real.posLog ‖unitDiscRadialLimit F θ‖⁻¹) volume 0 (2 * Real.pi)
      := by
  obtain ⟨C, hC⟩ := hF_bd
  have hlog_harm : HarmonicOnNhd (fun z ↦ Real.log ‖F z‖) unitDisc := fun z hz ↦
    (hF_diff.analyticAt (isOpen_unitDisc.mem_nhds hz)).harmonicAt_log_norm (hF_nz z hz)
  have hF_aesm : AEStronglyMeasurable (fun θ ↦ unitDiscRadialLimit F θ)
      (volume.restrict (Ioc 0 (2 * Real.pi))) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
      (intervalIntegrable_unitDiscRadialLimit_of_hardyOne hF_diff ⟨C, hC⟩)).aestronglyMeasurable
  have hnegLog_aesm : AEStronglyMeasurable (fun θ ↦ Real.posLog ‖unitDiscRadialLimit F θ‖⁻¹)
      (volume.restrict (Ioc 0 (2 * Real.pi))) :=
    (Real.continuous_posLog.measurable.comp measurable_inv).comp_aemeasurable
      hF_aesm.norm.aemeasurable |>.aestronglyMeasurable
  have hae_lim := ae_restrict_of_ae (s := Ioc 0 (2 * Real.pi))
    (ae_tendsto_unitDiscRadialLimit_of_hardyOne hF_diff ⟨C, hC⟩)
  have hae_nz := ae_restrict_of_ae (s := Ioc 0 (2 * Real.pi))
    (ae_unitDiscRadialLimit_ne_zero_of_hardyOne hF_diff ⟨C, hC⟩ ⟨0, zero_mem_unitDisc,
      hF_nz 0 zero_mem_unitDisc⟩)
  have hcont_pos : ∀ {r : ℝ}, 0 ≤ r → r < 1 →
      Continuous (fun θ : ℝ ↦ Real.posLog ‖F (scaledCircleCurve r θ)‖) := fun hr0 hr1 ↦
    Real.continuous_posLog.comp (continuous_scaledCircleCurve_comp hF_diff hr0 hr1).norm
  have hcont_neg : ∀ {r : ℝ}, 0 ≤ r → r < 1 →
      Continuous (fun θ : ℝ ↦ Real.posLog ‖F (scaledCircleCurve r θ)‖⁻¹) := fun hr0 hr1 ↦ by
    refine Real.continuous_posLog.comp
      ((continuous_scaledCircleCurve_comp hF_diff hr0 hr1).norm.inv₀ fun θ ↦ ?_)
    exact norm_ne_zero_iff.mpr (hF_nz _ (scaledCircleCurve_mem_unitDisc hr0 hr1 θ))
  let rSeq : ℕ → ℝ := fun n ↦ 1 - (1 - 0) / ((n : ℝ) + 2)
  obtain ⟨hr_mem, hr_tend⟩ := radialSeq_mem_Ioo_and_tendsto (zero_lt_one : (0 : ℝ) < 1)
  set B0 : ℝ := C - 2 * Real.pi * Real.log ‖F 0‖
  have hstep_bd : ∀ n : ℕ,
      ∫⁻ θ in Ioc 0 (2 * Real.pi),
        ENNReal.ofReal (Real.posLog ‖F (scaledCircleCurve (rSeq n) θ)‖⁻¹) ≤
        ENNReal.ofReal B0 := fun n ↦ by
    set r := rSeq n
    have hr := hr_mem n
    have hsub : closedBall (0 : ℂ) r ⊆ unitDisc :=
      unitDisc_eq_ball.symm ▸ closedBall_subset_ball hr.2
    have havg := (hlog_harm.mono hsub).circleAverage_poissonKernel_smul (mem_ball_self hr.1)
    have h2pi_log : 2 * Real.pi * Real.log ‖F 0‖ =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log ‖F (scaledCircleCurve r θ)‖ := by
      rw [← havg, Real.circleAverage_def, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      change _root_.poissonKernel 0 0 (circleMap 0 r θ) * Real.log ‖F (circleMap 0 r θ)‖ =
        Real.log ‖F (scaledCircleCurve r θ)‖
      have hkr1 : _root_.poissonKernel 0 (0 : ℂ) (circleMap 0 r θ) = 1 := by
        simp only [_root_.poissonKernel_def, sub_zero, norm_zero, zero_pow two_ne_zero]
        exact div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr (circleMap_ne_center hr.1.ne')))
      rw [hkr1, one_mul,
        show circleMap 0 r θ = scaledCircleCurve r θ by simp [circleMap, scaledCircleCurve_apply]]
    have hsplit : (fun θ : ℝ ↦ Real.log ‖F (scaledCircleCurve r θ)‖) =
        (fun θ ↦ Real.posLog ‖F (scaledCircleCurve r θ)‖) -
        (fun θ ↦ Real.posLog ‖F (scaledCircleCurve r θ)‖⁻¹) :=
      funext fun θ ↦ (Real.posLog_sub_posLog_inv).symm
    have hp_int := (hcont_pos hr.1.le hr.2).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
    have hn_int := (hcont_neg hr.1.le hr.2).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
    have hsub_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log ‖F (scaledCircleCurve r θ)‖ =
        (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.posLog ‖F (scaledCircleCurve r θ)‖) -
          ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.posLog ‖F (scaledCircleCurve r θ)‖⁻¹ := by
      rw [hsplit]; exact intervalIntegral.integral_sub hp_int hn_int
    have hpos_le : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.posLog ‖F (scaledCircleCurve r θ)‖ ≤ C :=
      (intervalIntegral.integral_mono_on Real.two_pi_pos.le hp_int
        ((continuous_scaledCircleCurve_comp hF_diff hr.1.le hr.2).norm.intervalIntegrable
          0 (2 * Real.pi))
        fun θ _ ↦ (Real.posLog_le_abs _).trans_eq (abs_of_nonneg (norm_nonneg _))).trans (hC r hr)
    have hneg_le : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.posLog ‖F (scaledCircleCurve r θ)‖⁻¹ ≤
      B0 := by
      linarith
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp hn_int)
      (Filter.Eventually.of_forall fun _ ↦ Real.posLog_nonneg),
      ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
    exact ENNReal.ofReal_le_ofReal hneg_le
  have hae_le : ∀ᵐ θ ∂(volume.restrict (Ioc 0 (2 * Real.pi))),
      ENNReal.ofReal (Real.posLog ‖unitDiscRadialLimit F θ‖⁻¹) ≤
        liminf (fun n : ℕ ↦
          ENNReal.ofReal (Real.posLog ‖F (scaledCircleCurve (rSeq n) θ)‖⁻¹)) atTop := by
    filter_upwards [hae_lim, hae_nz] with θ hθ_lim hθ_nz
    have hnorm_pos : ‖unitDiscRadialLimit F θ‖ ≠ 0 := norm_ne_zero_iff.mpr hθ_nz
    have hcont_at : ContinuousAt (fun z : ℂ ↦ ENNReal.ofReal (Real.posLog ‖z‖⁻¹))
        (unitDiscRadialLimit F θ) :=
      ENNReal.continuous_ofReal.continuousAt.comp
        (Real.continuous_posLog.continuousAt.comp (continuous_norm.continuousAt.inv₀ hnorm_pos))
    exact (hcont_at.tendsto.comp (hθ_lim.comp hr_tend)).liminf_eq.ge
  have hfatou : ∫⁻ θ in Ioc 0 (2 * Real.pi),
      ENNReal.ofReal (Real.posLog ‖unitDiscRadialLimit F θ‖⁻¹) ≤ ENNReal.ofReal B0 :=
    (lintegral_mono_ae hae_le).trans <| (lintegral_liminf_le fun n ↦
      (ENNReal.continuous_ofReal.comp (hcont_neg (hr_mem n).1.le (hr_mem n).2)).measurable
      ).trans (liminf_le_of_frequently_le' (Filter.Eventually.of_forall hstep_bd).frequently)
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr ⟨hnegLog_aesm, ?_⟩
  rw [hasFiniteIntegral_def]
  refine (lintegral_congr fun θ ↦ ?_).trans_lt (lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top)
  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg Real.posLog_nonneg]

private lemma continuous_poissonKernel {w : ℂ} (hw : w ∈ unitDisc) :
    Continuous (poissonKernel w) := by
  rw [mem_unitDisc_iff] at hw
  have hden : ∀ θ : ℝ, ‖Complex.exp ((θ : ℂ) * Complex.I) - w‖ ^ 2 ≠ 0 := fun θ ↦
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦ by
      have hn := congrArg norm h
      rw [Complex.norm_exp_ofReal_mul_I] at hn
      linarith))
  have heq : poissonKernel w =
      fun θ : ℝ ↦ (1 - ‖w‖ ^ 2) / ‖Complex.exp ((θ : ℂ) * Complex.I) - w‖ ^ 2 :=
    funext fun θ ↦ poissonKernel_def w θ
  rw [heq]
  exact continuous_const.div
    (((by fun_prop : Continuous fun θ : ℝ ↦
      Complex.exp ((θ : ℂ) * Complex.I) - w).norm).pow 2) hden

private lemma tendsto_integral_poissonKernel_div_mul_posLog {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F unitDisc)
    (hF_bd : ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F (scaledCircleCurve r θ)‖ ≤ C)
    (hposLog_int : IntervalIntegrable (fun θ ↦ Real.posLog ‖unitDiscRadialLimit F θ‖)
      volume 0 (2 * Real.pi))
    {w : ℂ} (hw : w ∈ unitDisc) {r₀ : ℝ} (hr₀_gt : ‖w‖ < r₀) (hr₀_lt : r₀ < 1)
    {rSeq : ℕ → ℝ} (hr_mem : ∀ n : ℕ, rSeq n ∈ Ioo r₀ 1)
    (hr_tend : Tendsto rSeq atTop (nhdsWithin (1 : ℝ) (Iio 1))) :
    Tendsto
      (fun n : ℕ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        poissonKernel (w / (rSeq n : ℂ)) θ * Real.posLog ‖F (scaledCircleCurve (rSeq n) θ)‖)
      atTop
      (𝓝 (∫ θ in (0 : ℝ)..(2 * Real.pi),
        poissonKernel w θ * Real.posLog ‖unitDiscRadialLimit F θ‖)) := by
  have hr₀_pos : 0 < r₀ := (norm_nonneg w).trans_lt hr₀_gt
  have hr_tend1 : Tendsto rSeq atTop (𝓝 1) := (tendsto_nhdsWithin_iff.mp hr_tend).1
  have hK_cont : ContinuousOn (fun p : ℝ × ℝ ↦ poissonKernel (w / (p.1 : ℂ)) p.2)
      (Icc r₀ 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    continuousOn_poissonKernel_div hr₀_gt hr₀_pos
  obtain ⟨MK, hMK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hK_cont
  have hwr_mem : ∀ {r : ℝ}, r ∈ Ioo r₀ 1 → w / (r : ℂ) ∈ unitDisc := fun {r} hr ↦ by
    rw [mem_unitDisc_iff, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (hr₀_pos.trans hr.1).le, div_lt_one (hr₀_pos.trans hr.1)]
    exact hr₀_gt.trans hr.1
  have hK_nn : ∀ {r : ℝ}, r ∈ Ioo r₀ 1 → ∀ θ, 0 ≤ poissonKernel (w / (r : ℂ)) θ :=
    fun hr θ ↦ poissonKernel_nonneg (hwr_mem hr) θ
  have hK_bd : ∀ {r : ℝ}, r ∈ Ioo r₀ 1 → ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      poissonKernel (w / (r : ℂ)) θ ≤ MK :=
    fun {r} hr θ hθ ↦ (le_abs_self _).trans (hMK (r, θ) ⟨⟨hr.1.le, hr.2.le⟩, hθ⟩)
  have hK1_cont : ContinuousOn (poissonKernel w) (Icc 0 (2 * Real.pi)) :=
    (continuous_poissonKernel hw).continuousOn
  have hK1_int : IntervalIntegrable
      (fun θ ↦ poissonKernel w θ * Real.posLog ‖unitDiscRadialLimit F θ‖)
      volume 0 (2 * Real.pi) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr <|
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
        hposLog_int).bdd_mul
        ((hK1_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
        ((ae_restrict_mem measurableSet_Ioc).mono fun θ hθ ↦ by
          simpa using hMK (1, θ) ⟨⟨hr₀_lt.le, le_rfl⟩, Ioc_subset_Icc_self hθ⟩)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set I_pos : ℝ := ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.posLog ‖unitDiscRadialLimit F θ‖
  have hI_pos_nn : 0 ≤ I_pos :=
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ Real.posLog_nonneg
  set MK₁ : ℝ := max MK 1
  have hMK₁_pos : 0 < MK₁ := zero_lt_one.trans_le (le_max_right _ _)
  have hL1_seq : Tendsto (fun n : ℕ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖F (scaledCircleCurve (rSeq n) θ) - unitDiscRadialLimit F θ‖) atTop (𝓝 0) :=
    (tendsto_integral_norm_sub_unitDiscRadialLimit_of_hardyOne hF_diff hF_bd).comp hr_tend
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hL1_seq) (ε / (2 * MK₁)) (by positivity)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hK_cont)
    (ε / (2 * (I_pos + 1))) (by positivity)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hr_tend1) δ hδ_pos
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hr := hr_mem n
  have hK_unif : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      |poissonKernel (w / (rSeq n : ℂ)) θ - poissonKernel w θ| ≤
        ε / (2 * (I_pos + 1)) :=
    fun θ hθ ↦ by
      have hdist := hδ (rSeq n, θ) ⟨⟨hr.1.le, hr.2.le⟩, hθ⟩ (1, θ) ⟨⟨hr₀_lt.le, le_rfl⟩, hθ⟩
        (by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
          exact hN₂ n (le_trans (le_max_right _ _) hn))
      simpa [Real.dist_eq] using hdist.le
  have hKn_cont : ContinuousOn (fun θ ↦ poissonKernel (w / (rSeq n : ℂ)) θ)
      (Icc 0 (2 * Real.pi)) :=
    (continuous_poissonKernel (hwr_mem hr)).continuousOn
  have hcont_pos : Continuous (fun θ : ℝ ↦ Real.posLog ‖F (scaledCircleCurve (rSeq n) θ)‖) :=
    Real.continuous_posLog.comp
      (continuous_scaledCircleCurve_comp hF_diff (hr₀_pos.trans hr.1).le hr.2).norm
  have hKn_pos_int : IntervalIntegrable
      (fun θ ↦ poissonKernel (w / (rSeq n : ℂ)) θ *
        Real.posLog ‖F (scaledCircleCurve (rSeq n) θ)‖)
      volume 0 (2 * Real.pi) :=
    (hKn_cont.mul hcont_pos.continuousOn).intervalIntegrable_of_Icc Real.two_pi_pos.le
  have hsub_int : IntervalIntegrable
      (fun θ ↦ ‖F (scaledCircleCurve (rSeq n) θ) - unitDiscRadialLimit F θ‖)
      volume 0 (2 * Real.pi) :=
    (((continuous_scaledCircleCurve_comp hF_diff (hr₀_pos.trans hr.1).le
      hr.2).intervalIntegrable 0 (2 * Real.pi)).sub
      (intervalIntegrable_unitDiscRadialLimit_of_hardyOne hF_diff hF_bd)).norm
  have hdiff_int : IntervalIntegrable (fun θ ↦
      MK₁ * ‖F (scaledCircleCurve (rSeq n) θ) - unitDiscRadialLimit F θ‖ +
      (ε / (2 * (I_pos + 1))) * Real.posLog ‖unitDiscRadialLimit F θ‖) volume 0 (2 * Real.pi) :=
    (hsub_int.const_mul MK₁).add (hposLog_int.const_mul _)
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hKn_pos_int hK1_int]
  have hpt_bd : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      |poissonKernel (w / (rSeq n : ℂ)) θ * Real.posLog ‖F (scaledCircleCurve (rSeq n) θ)‖ -
        poissonKernel w θ * Real.posLog ‖unitDiscRadialLimit F θ‖| ≤
      MK₁ * ‖F (scaledCircleCurve (rSeq n) θ) - unitDiscRadialLimit F θ‖ +
        (ε / (2 * (I_pos + 1))) * Real.posLog ‖unitDiscRadialLimit F θ‖ := fun θ hθ ↦ by
    have hsplit :
        poissonKernel (w / (rSeq n : ℂ)) θ *
          Real.posLog ‖F (scaledCircleCurve (rSeq n) θ)‖ -
          poissonKernel w θ * Real.posLog ‖unitDiscRadialLimit F θ‖ =
        poissonKernel (w / (rSeq n : ℂ)) θ *
          (Real.posLog ‖F (scaledCircleCurve (rSeq n) θ)‖ -
            Real.posLog ‖unitDiscRadialLimit F θ‖) +
        (poissonKernel (w / (rSeq n : ℂ)) θ - poissonKernel w θ) *
          Real.posLog ‖unitDiscRadialLimit F θ‖ := by ring
    have h1 : |poissonKernel (w / (rSeq n : ℂ)) θ *
        (Real.posLog ‖F (scaledCircleCurve (rSeq n) θ)‖ -
          Real.posLog ‖unitDiscRadialLimit F θ‖)| ≤
        MK₁ * ‖F (scaledCircleCurve (rSeq n) θ) - unitDiscRadialLimit F θ‖ := by
      rw [abs_mul, abs_of_nonneg (hK_nn hr θ)]
      have hpos_diff :=
        (abs_posLog_sub_posLog_le (norm_nonneg (F (scaledCircleCurve (rSeq n) θ)))
          (norm_nonneg (unitDiscRadialLimit F θ))).trans
        (abs_norm_sub_norm_le (F (scaledCircleCurve (rSeq n) θ)) (unitDiscRadialLimit F θ))
      exact mul_le_mul ((hK_bd hr θ hθ).trans (le_max_left _ _)) hpos_diff (abs_nonneg _)
        hMK₁_pos.le
    have h2 : |(poissonKernel (w / (rSeq n : ℂ)) θ - poissonKernel w θ) *
        Real.posLog ‖unitDiscRadialLimit F θ‖| ≤
        (ε / (2 * (I_pos + 1))) * Real.posLog ‖unitDiscRadialLimit F θ‖ := by
      rw [abs_mul, abs_of_nonneg Real.posLog_nonneg]
      exact mul_le_mul_of_nonneg_right (hK_unif θ hθ) Real.posLog_nonneg
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hnorm_le :
      ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
        (poissonKernel (w / (rSeq n : ℂ)) θ *
          Real.posLog ‖F (scaledCircleCurve (rSeq n) θ)‖ -
          poissonKernel w θ * Real.posLog ‖unitDiscRadialLimit F θ‖)‖ ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (MK₁ * ‖F (scaledCircleCurve (rSeq n) θ) - unitDiscRadialLimit F θ‖ +
          (ε / (2 * (I_pos + 1))) * Real.posLog ‖unitDiscRadialLimit F θ‖) :=
    intervalIntegral.norm_integral_le_of_norm_le Real.two_pi_pos.le
      (Eventually.of_forall fun θ hθ ↦
        (Real.norm_eq_abs _).trans_le (hpt_bd θ (Ioc_subset_Icc_self hθ)))
      hdiff_int
  have hint_sub :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (MK₁ * ‖F (scaledCircleCurve (rSeq n) θ) - unitDiscRadialLimit F θ‖ +
          (ε / (2 * (I_pos + 1))) * Real.posLog ‖unitDiscRadialLimit F θ‖)) =
      MK₁ * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖F (scaledCircleCurve (rSeq n) θ) - unitDiscRadialLimit F θ‖) +
        (ε / (2 * (I_pos + 1))) * I_pos := by
    rw [intervalIntegral.integral_add (hsub_int.const_mul MK₁) (hposLog_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hN1' := hN₁ n (le_trans (le_max_left _ _) hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (intervalIntegral.integral_nonneg Real.two_pi_pos.le
    fun _ _ ↦ norm_nonneg _)] at hN1'
  have hterm1 : MK₁ * (∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖F (scaledCircleCurve (rSeq n) θ) - unitDiscRadialLimit F θ‖) < ε / 2 := by
    calc MK₁ * (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖F (scaledCircleCurve (rSeq n) θ) - unitDiscRadialLimit F θ‖)
        < MK₁ * (ε / (2 * MK₁)) := mul_lt_mul_of_pos_left hN1' hMK₁_pos
      _ = ε / 2 := by field_simp [hMK₁_pos.ne']
  have hterm2 : (ε / (2 * (I_pos + 1))) * I_pos < ε / 2 := by
    calc (ε / (2 * (I_pos + 1))) * I_pos
        < (ε / (2 * (I_pos + 1))) * (I_pos + 1) :=
          mul_lt_mul_of_pos_left (lt_add_one I_pos) (by positivity)
      _ = ε / 2 := by field_simp [(by linarith : 0 < I_pos + 1).ne']
  rw [← Real.norm_eq_abs]
  exact (hnorm_le.trans_eq hint_sub).trans_lt ((add_lt_add hterm1 hterm2).trans_eq (add_halves ε))

private lemma poissonDefect_le_zero_at {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F unitDisc)
    (hF_bd : ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F (scaledCircleCurve r θ)‖ ≤ C)
    (hF_nz : ∀ w ∈ unitDisc, F w ≠ 0)
    (hposLog_int : IntervalIntegrable (fun θ ↦ Real.posLog ‖unitDiscRadialLimit F θ‖)
      volume 0 (2 * Real.pi))
    (hnegLog_int : IntervalIntegrable (fun θ ↦ Real.posLog ‖unitDiscRadialLimit F θ‖⁻¹)
      volume 0 (2 * Real.pi))
    {w : ℂ} (hw : w ∈ unitDisc) :
    poissonDefect F w ≤ 0 := by
  have hlog_harm : HarmonicOnNhd (fun z ↦ Real.log ‖F z‖) unitDisc := fun z hz ↦
    (hF_diff.analyticAt (isOpen_unitDisc.mem_nhds hz)).harmonicAt_log_norm (hF_nz z hz)
  have hae_lim := ae_restrict_of_ae (s := Ioc 0 (2 * Real.pi))
    (ae_tendsto_unitDiscRadialLimit_of_hardyOne hF_diff hF_bd)
  have hae_nz := ae_restrict_of_ae (s := Ioc 0 (2 * Real.pi))
    (ae_unitDiscRadialLimit_ne_zero_of_hardyOne hF_diff hF_bd ⟨0, zero_mem_unitDisc,
      hF_nz 0 zero_mem_unitDisc⟩)
  have hcont_pos : ∀ {r : ℝ}, 0 ≤ r → r < 1 →
      Continuous (fun θ : ℝ ↦ Real.posLog ‖F (scaledCircleCurve r θ)‖) := fun hr0 hr1 ↦
    Real.continuous_posLog.comp (continuous_scaledCircleCurve_comp hF_diff hr0 hr1).norm
  have hcont_neg : ∀ {r : ℝ}, 0 ≤ r → r < 1 →
      Continuous (fun θ : ℝ ↦ Real.posLog ‖F (scaledCircleCurve r θ)‖⁻¹) := fun hr0 hr1 ↦ by
    refine Real.continuous_posLog.comp
      ((continuous_scaledCircleCurve_comp hF_diff hr0 hr1).norm.inv₀ fun θ ↦ ?_)
    exact norm_ne_zero_iff.mpr (hF_nz _ (scaledCircleCurve_mem_unitDisc hr0 hr1 θ))
  rw [poissonDefect_def, sub_nonpos]
  have hw1 : ‖w‖ < 1 := mem_unitDisc_iff.mp hw
  set r₀ : ℝ := (1 + ‖w‖) / 2
  have hr₀_gt : ‖w‖ < r₀ := by dsimp [r₀]; linarith
  have hr₀_lt : r₀ < 1 := by dsimp [r₀]; linarith
  have hr₀_pos : 0 < r₀ := (norm_nonneg w).trans_lt hr₀_gt
  set rSeq : ℕ → ℝ := fun n ↦ 1 - (1 - r₀) / ((n : ℝ) + 2)
  obtain ⟨hr_mem, hr_tend⟩ := radialSeq_mem_Ioo_and_tendsto hr₀_lt
  have hr_tend1 : Tendsto rSeq atTop (𝓝 1) := (tendsto_nhdsWithin_iff.mp hr_tend).1
  have hwr_mem : ∀ {r : ℝ}, r ∈ Ioo r₀ 1 → w / (r : ℂ) ∈ unitDisc := fun {r} hr ↦ by
    rw [mem_unitDisc_iff, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (hr₀_pos.trans hr.1).le, div_lt_one (hr₀_pos.trans hr.1)]
    exact hr₀_gt.trans hr.1
  have hK_cont : ContinuousOn (fun p : ℝ × ℝ ↦ poissonKernel (w / (p.1 : ℂ)) p.2)
      (Icc r₀ 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    continuousOn_poissonKernel_div hr₀_gt hr₀_pos
  obtain ⟨MK, hMK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hK_cont
  have hK1_cont : ContinuousOn (poissonKernel w) (Icc 0 (2 * Real.pi)) :=
    (continuous_poissonKernel hw).continuousOn
  have hK1_int : IntervalIntegrable
      (fun θ ↦ poissonKernel w θ * Real.posLog ‖unitDiscRadialLimit F θ‖)
      volume 0 (2 * Real.pi) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr <|
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
        hposLog_int).bdd_mul
        ((hK1_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
        ((ae_restrict_mem measurableSet_Ioc).mono fun θ hθ ↦ by
          simpa using hMK (1, θ) ⟨⟨hr₀_lt.le, le_rfl⟩, Ioc_subset_Icc_self hθ⟩)
  have hKu_int : IntervalIntegrable
      (fun θ ↦ poissonKernel w θ * Real.posLog ‖unitDiscRadialLimit F θ‖⁻¹)
      volume 0 (2 * Real.pi) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr <|
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
        hnegLog_int).bdd_mul
        ((hK1_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
        ((ae_restrict_mem measurableSet_Ioc).mono fun θ hθ ↦ by
          simpa using hMK (1, θ) ⟨⟨hr₀_lt.le, le_rfl⟩, Ioc_subset_Icc_self hθ⟩)
  have hpos_lim := tendsto_integral_poissonKernel_div_mul_posLog
    hF_diff hF_bd hposLog_int hw hr₀_gt hr₀_lt hr_mem hr_tend
  let un : ℕ → ℝ → ℝ := fun n θ ↦
    poissonKernel (w / (rSeq n : ℂ)) θ * Real.posLog ‖F (scaledCircleCurve (rSeq n) θ)‖⁻¹
  let u : ℝ → ℝ := fun θ ↦ poissonKernel w θ * Real.posLog ‖unitDiscRadialLimit F θ‖⁻¹
  have hun_eq : ∀ n : ℕ,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), un n θ =
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          poissonKernel (w / (rSeq n : ℂ)) θ *
            Real.posLog ‖F (scaledCircleCurve (rSeq n) θ)‖) -
          2 * Real.pi * Real.log ‖F w‖ := fun n ↦ by
    have hr := hr_mem n
    have hrpos : 0 < rSeq n := hr₀_pos.trans hr.1
    have hsub : closedBall (0 : ℂ) (rSeq n) ⊆ unitDisc :=
      unitDisc_eq_ball.symm ▸ closedBall_subset_ball hr.2
    have havg := (hlog_harm.mono hsub).circleAverage_poissonKernel_smul
      (mem_ball_zero_iff.mpr (hr₀_gt.trans hr.1))
    have h2pi_log : 2 * Real.pi * Real.log ‖F w‖ =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          poissonKernel (w / (rSeq n : ℂ)) θ *
            Real.log ‖F (scaledCircleCurve (rSeq n) θ)‖ := by
      rw [← havg, Real.circleAverage_def, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      change _root_.poissonKernel 0 w (circleMap 0 (rSeq n) θ) *
          Real.log ‖F (circleMap 0 (rSeq n) θ)‖ =
        poissonKernel (w / (rSeq n : ℂ)) θ * Real.log ‖F (scaledCircleCurve (rSeq n) θ)‖
      rw [poissonKernel_div_eq_root w hrpos.ne' θ,
        show circleMap 0 (rSeq n) θ = scaledCircleCurve (rSeq n) θ by
          simp [circleMap, scaledCircleCurve_apply]]
    have hKn_cont : ContinuousOn (fun θ ↦ poissonKernel (w / (rSeq n : ℂ)) θ)
        (Icc 0 (2 * Real.pi)) := (continuous_poissonKernel (hwr_mem hr)).continuousOn
    have hKn_pos_int : IntervalIntegrable
        (fun θ ↦ poissonKernel (w / (rSeq n : ℂ)) θ *
          Real.posLog ‖F (scaledCircleCurve (rSeq n) θ)‖)
        volume 0 (2 * Real.pi) :=
      (hKn_cont.mul (hcont_pos hrpos.le hr.2).continuousOn).intervalIntegrable_of_Icc
        Real.two_pi_pos.le
    have hKn_neg_int : IntervalIntegrable (un n) volume 0 (2 * Real.pi) :=
      (hKn_cont.mul (hcont_neg hrpos.le hr.2).continuousOn).intervalIntegrable_of_Icc
        Real.two_pi_pos.le
    have hsplit_fn : ∀ θ, poissonKernel (w / (rSeq n : ℂ)) θ *
          Real.log ‖F (scaledCircleCurve (rSeq n) θ)‖ =
        poissonKernel (w / (rSeq n : ℂ)) θ *
          Real.posLog ‖F (scaledCircleCurve (rSeq n) θ)‖ - un n θ := fun θ ↦ by
      dsimp [un]; rw [← mul_sub, Real.posLog_sub_posLog_inv]
    simp_rw [hsplit_fn] at h2pi_log
    rw [h2pi_log, intervalIntegral.integral_sub hKn_pos_int hKn_neg_int]
    ring
  have hun_lim : Tendsto (fun n : ℕ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), un n θ) atTop
      (𝓝 ((∫ θ in (0 : ℝ)..(2 * Real.pi),
        poissonKernel w θ * Real.posLog ‖unitDiscRadialLimit F θ‖) -
        2 * Real.pi * Real.log ‖F w‖)) := by
    simp_rw [hun_eq]
    exact hpos_lim.sub_const _
  have hun_nn : ∀ n θ, 0 ≤ un n θ := fun n θ ↦
    mul_nonneg (poissonKernel_nonneg (hwr_mem (hr_mem n)) θ) Real.posLog_nonneg
  have hu_nn : ∀ θ, 0 ≤ u θ := fun θ ↦
    mul_nonneg (poissonKernel_nonneg hw θ) Real.posLog_nonneg
  have hlim_rhs_nn : 0 ≤ (∫ θ in (0 : ℝ)..(2 * Real.pi),
      poissonKernel w θ * Real.posLog ‖unitDiscRadialLimit F θ‖) -
      2 * Real.pi * Real.log ‖F w‖ :=
    ge_of_tendsto hun_lim (Eventually.of_forall fun n ↦
      intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ ↦ hun_nn n θ)
  have hae_u : ∀ᵐ θ ∂(volume.restrict (Ioc 0 (2 * Real.pi))),
      ENNReal.ofReal (u θ) ≤ liminf (fun n : ℕ ↦ ENNReal.ofReal (un n θ)) atTop := by
    filter_upwards [hae_lim, hae_nz] with θ hθ_lim hθ_nz
    have hK_tend : Tendsto (fun n : ℕ ↦ poissonKernel (w / (rSeq n : ℂ)) θ) atTop
        (𝓝 (poissonKernel w θ)) := by
      have hdiv' : Tendsto (fun n : ℕ ↦ w / (rSeq n : ℂ)) atTop (𝓝 (w / ((1 : ℝ) : ℂ))) :=
        (tendsto_const_nhds (x := w)).div
          (Complex.continuous_ofReal.tendsto 1 |>.comp hr_tend1)
          (Complex.ofReal_ne_zero.mpr one_ne_zero)
      have hdiv : Tendsto (fun n : ℕ ↦ w / (rSeq n : ℂ)) atTop (𝓝 w) := by
        simpa only [Complex.ofReal_one, div_one] using hdiv'
      have hne : Complex.exp ((θ : ℂ) * Complex.I) - w ≠ 0 := sub_ne_zero.mpr fun h ↦ by
        have hn := congrArg norm h
        rw [Complex.norm_exp_ofReal_mul_I] at hn
        linarith
      simp_rw [poissonKernel_def]
      exact (tendsto_const_nhds.sub (hdiv.norm.pow 2)).div
        (((tendsto_const_nhds.sub hdiv).norm).pow 2) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))
    have hnorm_pos : ‖unitDiscRadialLimit F θ‖ ≠ 0 := norm_ne_zero_iff.mpr hθ_nz
    have hposlog_tend : Tendsto (fun n : ℕ ↦ Real.posLog ‖F (scaledCircleCurve (rSeq n) θ)‖⁻¹)
        atTop (𝓝 (Real.posLog ‖unitDiscRadialLimit F θ‖⁻¹)) :=
      (Real.continuous_posLog.continuousAt.comp
        (continuous_norm.continuousAt.inv₀ hnorm_pos)).tendsto.comp (hθ_lim.comp hr_tend)
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (hK_tend.mul hposlog_tend)).liminf_eq.ge
  have hfatou_u :
      ∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal (u θ) ≤
        ENNReal.ofReal ((∫ θ in (0 : ℝ)..(2 * Real.pi),
          poissonKernel w θ * Real.posLog ‖unitDiscRadialLimit F θ‖) -
          2 * Real.pi * Real.log ‖F w‖) := by
    refine (lintegral_mono_ae hae_u).trans ((lintegral_liminf_le fun n ↦ ?_).trans ?_)
    · have hr := hr_mem n
      exact ENNReal.continuous_ofReal.measurable.comp
        ((continuous_poissonKernel (hwr_mem hr)).mul
          (hcont_neg (hr₀_pos.trans hr.1).le hr.2)).measurable
    · have htend_lint :
          Tendsto (fun n : ℕ ↦ ∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal (un n θ)) atTop
            (𝓝 (ENNReal.ofReal ((∫ θ in (0 : ℝ)..(2 * Real.pi),
              poissonKernel w θ * Real.posLog ‖unitDiscRadialLimit F θ‖) -
              2 * Real.pi * Real.log ‖F w‖))) := by
        have heq_n : ∀ n : ℕ,
            (∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal (un n θ)) =
              ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * Real.pi), un n θ) := fun n ↦ by
          have hr := hr_mem n
          have hKn_neg_int : IntegrableOn (un n) (Ioc 0 (2 * Real.pi)) volume :=
            (((continuous_poissonKernel (hwr_mem hr)).continuousOn.mul
              (hcont_neg (hr₀_pos.trans hr.1).le hr.2).continuousOn).integrableOn_Icc
              ).mono_set Ioc_subset_Icc_self
          rw [← ofReal_integral_eq_lintegral_ofReal hKn_neg_int
            (Eventually.of_forall (hun_nn n)), ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
        simp_rw [heq_n]
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hun_lim
      exact htend_lint.liminf_eq.le
  have hu_le :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), u θ ≤
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          poissonKernel w θ * Real.posLog ‖unitDiscRadialLimit F θ‖) -
          2 * Real.pi * Real.log ‖F w‖ := by
    rw [← ENNReal.ofReal_le_ofReal_iff hlim_rhs_nn,
      intervalIntegral.integral_of_le Real.two_pi_pos.le,
      ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp hKu_int)
        (Eventually.of_forall hu_nn)]
    exact hfatou_u
  have hsplit_u : ∀ θ,
      poissonKernel w θ * Real.log ‖unitDiscRadialLimit F θ‖ =
        poissonKernel w θ * Real.posLog ‖unitDiscRadialLimit F θ‖ - u θ := fun θ ↦ by
    dsimp [u]; rw [← mul_sub, Real.posLog_sub_posLog_inv]
  have h2pi_le :
      2 * Real.pi * Real.log ‖F w‖ ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          poissonKernel w θ * Real.log ‖unitDiscRadialLimit F θ‖ := by
    simp_rw [hsplit_u]
    rw [intervalIntegral.integral_sub hK1_int hKu_int]
    linarith
  exact (le_div_iff₀' Real.two_pi_pos).mpr h2pi_le |>.trans_eq (by ring)

/-- **Jensen/Fatou nonpositivity of the Poisson defect**: for any nonvanishing
$F \in H^1(\mathbb{D})$, $\log \|F^*\| \in L^1([0, 2\pi])$ and `poissonDefect F w ≤ 0` everywhere on
`unitDisc`. -/
theorem poissonDefect_le_zero_of_hardyOne {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F unitDisc)
    (hF_bd : ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F (scaledCircleCurve r θ)‖ ≤ C)
    (hF_nz : ∀ w ∈ unitDisc, F w ≠ 0) :
    IntervalIntegrable (fun θ ↦ Real.log ‖unitDiscRadialLimit F θ‖) volume 0 (2 * Real.pi) ∧
      ∀ w ∈ unitDisc, poissonDefect F w ≤ 0 := by
  have hposLog_int := intervalIntegrable_posLog_unitDiscRadialLimit hF_diff hF_bd
  have hnegLog_int := intervalIntegrable_posLog_inv_unitDiscRadialLimit hF_diff hF_bd hF_nz
  have hlog_int : IntervalIntegrable (fun θ ↦ Real.log ‖unitDiscRadialLimit F θ‖)
      volume 0 (2 * Real.pi) := by
    have heq : (fun θ : ℝ ↦ Real.log ‖unitDiscRadialLimit F θ‖) =
        (fun θ ↦ Real.posLog ‖unitDiscRadialLimit F θ‖) -
        (fun θ ↦ Real.posLog ‖unitDiscRadialLimit F θ‖⁻¹) :=
      funext fun θ ↦ (Real.posLog_sub_posLog_inv).symm
    rw [heq]
    exact hposLog_int.sub hnegLog_int
  refine ⟨hlog_int, fun w hw ↦
    poissonDefect_le_zero_at hF_diff hF_bd hF_nz hposLog_int hnegLog_int hw⟩

/-- **Bounded harmonic uniqueness on `unitDisc`**: if $u$ is harmonic and bounded on `unitDisc`
with $u(r e^{i\theta}) \to 0$ as $r \to 1^-$ for a.e. $\theta \in [0, 2\pi]$, then $u \equiv 0$ on
`unitDisc`. -/
theorem eq_zero_of_bounded_harmonicOnNhd_ae_tendsto_radial_zero {u : ℂ → ℝ}
    (hu : HarmonicOnNhd u unitDisc)
    (hu_bd : ∃ B : ℝ, ∀ w ∈ unitDisc, |u w| ≤ B)
    (hlim : ∀ᵐ θ ∂(volume.restrict (Icc (0 : ℝ) (2 * Real.pi))),
      Tendsto (fun r : ℝ ↦ u (scaledCircleCurve r θ))
        (nhdsWithin (1 : ℝ) (Iio 1)) (𝓝 0)) :
    ∀ w ∈ unitDisc, u w = 0 := by
  obtain ⟨B, hB⟩ := hu_bd
  have hB_nn : 0 ≤ B := (abs_nonneg _).trans (hB 0 zero_mem_unitDisc)
  intro w hw
  have hw1 : ‖w‖ < 1 := mem_unitDisc_iff.mp hw
  let r₀ : ℝ := (1 + ‖w‖) / 2
  have hr₀_gt : ‖w‖ < r₀ := by dsimp [r₀]; linarith
  have hr₀_lt : r₀ < 1 := by dsimp [r₀]; linarith
  have hr₀_pos : 0 < r₀ := (norm_nonneg w).trans_lt hr₀_gt
  let rSeq : ℕ → ℝ := fun n ↦ 1 - (1 - r₀) / ((n : ℝ) + 2)
  obtain ⟨hr_mem, hr_tend⟩ := radialSeq_mem_Ioo_and_tendsto hr₀_lt
  change ∀ n : ℕ, rSeq n ∈ Ioo r₀ 1 at hr_mem
  change Tendsto rSeq atTop (nhdsWithin (1 : ℝ) (Iio 1)) at hr_tend
  have hconst : ∀ n : ℕ,
      ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
        poissonKernel (w / (rSeq n : ℂ)) θ * u (scaledCircleCurve (rSeq n) θ) =
      2 * Real.pi * u w := fun n ↦ by
    have hr := hr_mem n
    have hrpos : 0 < rSeq n := hr₀_pos.trans hr.1
    have hsub : closedBall (0 : ℂ) (rSeq n) ⊆ unitDisc :=
      unitDisc_eq_ball.symm ▸ closedBall_subset_ball hr.2
    have havg := (hu.mono hsub).circleAverage_poissonKernel_smul
      (mem_ball_zero_iff.mpr (hr₀_gt.trans hr.1))
    rw [Real.circleAverage_def, smul_eq_mul,
      intervalIntegral.integral_of_le Real.two_pi_pos.le] at havg
    have hcongr : ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
        (_root_.poissonKernel 0 w • u) (circleMap 0 (rSeq n) θ) =
        ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
          poissonKernel (w / (rSeq n : ℂ)) θ * u (scaledCircleCurve (rSeq n) θ) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
      change _root_.poissonKernel 0 w (circleMap 0 (rSeq n) θ) * u (circleMap 0 (rSeq n) θ) =
        poissonKernel (w / (rSeq n : ℂ)) θ * u (scaledCircleCurve (rSeq n) θ)
      rw [poissonKernel_div_eq_root w hrpos.ne' θ,
        show circleMap 0 (rSeq n) θ = scaledCircleCurve (rSeq n) θ by
          simp [circleMap, scaledCircleCurve_apply]]
    rw [hcongr] at havg
    rw [← havg, ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
  let K_bound : ℝ := (1 - ‖w‖ / r₀)⁻¹ ^ 2
  have hK_bound : ∀ n : ℕ, ∀ θ : ℝ,
      |poissonKernel (w / (rSeq n : ℂ)) θ| ≤ K_bound := fun n θ ↦ by
    have hr := hr_mem n
    have hrpos : 0 < rSeq n := hr₀_pos.trans hr.1
    have hw_r : ‖w / (rSeq n : ℂ)‖ ≤ ‖w‖ / r₀ := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hrpos.le]
      exact div_le_div_of_nonneg_left (norm_nonneg w) hr₀_pos hr.1.le
    have hw_lt : ‖w / (rSeq n : ℂ)‖ < 1 :=
      hw_r.trans_lt ((div_lt_one hr₀_pos).mpr hr₀_gt)
    have hnn : 0 ≤ poissonKernel (w / (rSeq n : ℂ)) θ :=
      poissonKernel_nonneg (mem_unitDisc_iff.mpr hw_lt) θ
    rw [abs_of_nonneg hnn, poissonKernel_def]
    have hden : 1 - ‖w‖ / r₀ ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) - w / (rSeq n : ℂ)‖ := by
      calc 1 - ‖w‖ / r₀ ≤ 1 - ‖w / (rSeq n : ℂ)‖ := sub_le_sub_left hw_r 1
        _ = ‖Complex.exp ((θ : ℂ) * Complex.I)‖ - ‖w / (rSeq n : ℂ)‖ := by
          rw [Complex.norm_exp_ofReal_mul_I]
        _ ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) - w / (rSeq n : ℂ)‖ := norm_sub_norm_le _ _
    have hpos_den : 0 < 1 - ‖w‖ / r₀ := sub_pos.mpr ((div_lt_one hr₀_pos).mpr hr₀_gt)
    have hsq_den : (1 - ‖w‖ / r₀) ^ 2 ≤
        ‖Complex.exp ((θ : ℂ) * Complex.I) - w / (rSeq n : ℂ)‖ ^ 2 :=
      pow_le_pow_left₀ hpos_den.le hden 2
    calc (1 - ‖w / (rSeq n : ℂ)‖ ^ 2) /
          ‖Complex.exp ((θ : ℂ) * Complex.I) - w / (rSeq n : ℂ)‖ ^ 2
        ≤ 1 / (1 - ‖w‖ / r₀) ^ 2 :=
          div_le_div₀ zero_le_one (by linarith [sq_nonneg ‖w / (rSeq n : ℂ)‖])
            (sq_pos_of_pos hpos_den) hsq_den
      _ = K_bound := by rw [one_div, ← inv_pow]
  have hdct : Tendsto
      (fun n : ℕ ↦ ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
        poissonKernel (w / (rSeq n : ℂ)) θ * u (scaledCircleCurve (rSeq n) θ))
      atTop (𝓝 (∫ _θ in Ioc (0 : ℝ) (2 * Real.pi), (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ K_bound * B) ?_
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) ?_ ?_
    · intro n
      have hr := hr_mem n
      have hcont_u : Continuous (fun θ : ℝ ↦ u (scaledCircleCurve (rSeq n) θ)) :=
        hu.continuousOn.comp_continuous
          (by
            rw [show scaledCircleCurve (rSeq n) =
                fun θ : ℝ ↦ (rSeq n : ℂ) * Complex.exp (θ * Complex.I) from
              funext (scaledCircleCurve_apply (rSeq n))]
            fun_prop)
          fun θ ↦ scaledCircleCurve_mem_unitDisc (hr₀_pos.trans hr.1).le hr.2 θ
      have hcont_k : Continuous (fun θ : ℝ ↦ poissonKernel (w / (rSeq n : ℂ)) θ) := by
        have hw_lt : ‖w / (rSeq n : ℂ)‖ < 1 := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hr₀_pos.trans hr.1).le,
            div_lt_one (hr₀_pos.trans hr.1)]
          exact hr₀_gt.trans hr.1
        simp_rw [poissonKernel_def]
        refine (continuous_const).div (((by fun_prop : Continuous fun θ : ℝ ↦
            Complex.exp ((θ : ℂ) * Complex.I) - w / (rSeq n : ℂ)).norm).pow 2) fun θ ↦ ?_
        refine pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦ ?_))
        have hnorm := congrArg norm h
        rw [Complex.norm_exp_ofReal_mul_I] at hnorm
        linarith
      exact (hcont_k.mul hcont_u).aestronglyMeasurable
    · intro n
      have hr := hr_mem n
      filter_upwards with θ
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hK_bound n θ)
        (by
          rw [← Real.norm_eq_abs]
          exact hB _ (scaledCircleCurve_mem_unitDisc (hr₀_pos.trans hr.1).le hr.2 θ))
        (abs_nonneg _) (by positivity)
    · have hlim_ioc : ∀ᵐ θ ∂(volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))),
          Tendsto (fun r : ℝ ↦ u (scaledCircleCurve r θ))
            (nhdsWithin (1 : ℝ) (Iio 1)) (𝓝 0) :=
        ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) hlim
      filter_upwards [hlim_ioc] with θ hθ
      have hK_tend : Tendsto (fun n : ℕ ↦ poissonKernel (w / (rSeq n : ℂ)) θ) atTop
          (𝓝 (poissonKernel w θ)) := by
        have hr_tend1 : Tendsto rSeq atTop (𝓝 1) := (tendsto_nhdsWithin_iff.mp hr_tend).1
        have hdiv : Tendsto (fun n : ℕ ↦ w / (rSeq n : ℂ)) atTop (𝓝 w) := by
          have hdiv' : Tendsto (fun n : ℕ ↦ w / (rSeq n : ℂ)) atTop (𝓝 (w / ((1 : ℝ) : ℂ))) :=
            (tendsto_const_nhds (x := w)).div
              (Complex.continuous_ofReal.tendsto 1 |>.comp hr_tend1)
              (Complex.ofReal_ne_zero.mpr one_ne_zero)
          simpa only [Complex.ofReal_one, div_one] using hdiv'
        have hne : Complex.exp ((θ : ℂ) * Complex.I) - w ≠ 0 := sub_ne_zero.mpr fun h ↦ by
          have hn := congrArg norm h
          rw [Complex.norm_exp_ofReal_mul_I] at hn
          linarith
        simp_rw [poissonKernel_def]
        exact (tendsto_const_nhds.sub (hdiv.norm.pow 2)).div
          (((tendsto_const_nhds.sub hdiv).norm).pow 2) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))
      simpa using hK_tend.mul (hθ.comp hr_tend)
  rw [integral_zero] at hdct
  have h2pi : 2 * Real.pi * u w = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (hconst n).symm) hdct
  exact (mul_eq_zero.mp h2pi).resolve_left Real.two_pi_pos.ne'

end PoissonAndDefect

end PaperLib.SmirnovDomains
