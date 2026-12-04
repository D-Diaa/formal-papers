/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.ExponentialFamily.LogPartitionConvexity

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Exponential-Family Bregman Divergence and Kullback–Leibler Duality

This module defines canonical Euclidean exponential-family probability measures `euclidExpMeasure`
and the log-partition Bregman divergence `euclidLogPartitionBregman`, establishing nonnegativity,
definiteness for non-degenerate families, identification with single-parameter KL divergences,
and exact equality with Mathlib's `InformationTheory.klDiv`:

1. **Exponential-family probability measures**: `euclidExpMeasure`,
   `isProbabilityMeasure_euclidExpMeasure`, and `euclidExpMeasure_oneDim_eq_spefMeasure`.
2. **Log-partition Bregman divergence**: `euclidLogPartitionBregman`,
   `euclidLogPartitionBregman_self`, 1D comparisons with `spefKLParam` and `spefKL`,
   `euclidLogPartitionBregman_nonneg`, `euclidLogPartitionBregman_pos_iff`, and
   `euclidLogPartitionBregman_eq_zero_iff`.
3. **Bregman–KL duality**: `integral_euclidExpPDF_log_ratio_eq_neg_bregman`,
   `logPartition_bregman_eq_klDivergence`, `klDiv_euclidExpMeasure_eq_zero_iff`, and the 1D
   Gaussian location examples (`euclidLogPartitionBregman_gaussianLoc`,
   `klDiv_gaussianReal_one_eq_bregman`, `gaussianLoc_bregman_eq_klDivergence`).

## Main definitions

* `PaperLib.Statistics.ExponentialFamily.euclidExpMeasure`: canonical Euclidean exponential-family
  probability measure `ν.withDensity (fun y ↦ ENNReal.ofReal (euclidExpPDF ν h S ζ y))`.
* `PaperLib.Statistics.ExponentialFamily.euclidLogPartitionBregman`: Bregman divergence
  `A(ζ₁) - A(ζ₂) - ⟪μ(ζ₂), ζ₁ - ζ₂⟫` of the Euclidean log-partition function.

## Main results

* `PaperLib.Statistics.ExponentialFamily.euclidExpMeasure_def`,
  `PaperLib.Statistics.ExponentialFamily.isProbabilityMeasure_euclidExpMeasure`,
  `PaperLib.Statistics.ExponentialFamily.euclidExpMeasure_oneDim_eq_spefMeasure`.
* `PaperLib.Statistics.ExponentialFamily.euclidLogPartitionBregman_def`,
  `PaperLib.Statistics.ExponentialFamily.euclidLogPartitionBregman_apply`,
  `PaperLib.Statistics.ExponentialFamily.euclidLogPartitionBregman_self`,
  `PaperLib.Statistics.ExponentialFamily.euclidLogPartitionBregman_oneDim_eq_spefKLParam`,
  `PaperLib.Statistics.ExponentialFamily.euclidLogPartitionBregman_oneDim_eq_spefKL`,
  `PaperLib.Statistics.ExponentialFamily.euclidLogPartitionBregman_oneDim_spefMean_eq_spefKL`,
  `PaperLib.Statistics.ExponentialFamily.euclidLogPartitionBregman_nonneg`,
  `PaperLib.Statistics.ExponentialFamily.euclidLogPartitionBregman_pos_iff`,
  `PaperLib.Statistics.ExponentialFamily.euclidLogPartitionBregman_eq_zero_iff`.
* `PaperLib.Statistics.ExponentialFamily.integral_euclidExpPDF_log_ratio_eq_neg_bregman`,
  `PaperLib.Statistics.ExponentialFamily.logPartition_bregman_eq_klDivergence`,
  `PaperLib.Statistics.ExponentialFamily.klDiv_euclidExpMeasure_eq_zero_iff`,
  `PaperLib.Statistics.ExponentialFamily.euclidLogPartitionBregman_gaussianLoc`,
  `PaperLib.Statistics.ExponentialFamily.klDiv_gaussianReal_one_eq_bregman`,
  `PaperLib.Statistics.ExponentialFamily.gaussianLoc_bregman_eq_klDivergence`.

## References

* A. Banerjee, S. Merugu, I. S. Dhillon, and J. Ghosh, *Clustering with Bregman divergences*,
  J. Mach. Learn. Res. **6** (2005), 1705–1749.
* M. J. Wainwright and M. I. Jordan, *Graphical Models, Exponential Families, and Variational
  Inference*, Found. Trends Mach. Learn. **1** (2008), 1–305, doi:10.1561/2200000001.
* S.-i. Amari, *$\alpha$-Divergence Is Unique, Belonging to Both $f$-Divergence and Bregman
  Divergence Classes*, IEEE Trans. Inform. Theory **55** (2009), 4925–4931,
  doi:10.1109/TIT.2009.2030485.

## Tags

exponential family, Bregman divergence, Kullback-Leibler divergence, log-partition function,
information geometry
-/

public section

open MeasureTheory Filter Metric Set ProbabilityTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal

namespace PaperLib.Statistics.ExponentialFamily

/-! ### 1. Euclidean Exponential-Family Measure, Bregman Divergence, and KL Identity -/

section BregmanAndKL

variable {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Canonical Euclidean exponential-family probability measure `ν.withDensity (fun y ↦
ENNReal.ofReal (euclidExpPDF ν h S ζ y))`. -/
noncomputable def euclidExpMeasure (ν : Measure Y) (h : Y → ℝ) (S : Y → E) (ζ : E) : Measure Y :=
  ν.withDensity (fun y ↦ ENNReal.ofReal (euclidExpPDF ν h S ζ y))

/-- Definitional expansion of `euclidExpMeasure`. -/
theorem euclidExpMeasure_def (ν : Measure Y) (h : Y → ℝ) (S : Y → E) (ζ : E) :
    euclidExpMeasure ν h S ζ =
      ν.withDensity (fun y ↦ ENNReal.ofReal (euclidExpPDF ν h S ζ y)) := by rfl

/-- `euclidExpMeasure ν h S ζ` is a probability measure whenever `0 ≤ h` and
`ζ ∈ euclidNatDomain ν h S`. -/
theorem isProbabilityMeasure_euclidExpMeasure {ν : Measure Y} {h : Y → ℝ}
    (hh_nn : ∀ y, 0 ≤ h y) {S : Y → E} {ζ : E} (hζ : ζ ∈ euclidNatDomain ν h S) :
    IsProbabilityMeasure (euclidExpMeasure ν h S ζ) := by
  refine ⟨?_⟩
  rw [euclidExpMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_euclidExpPDF hζ)
      (ae_of_all _ fun y ↦ euclidExpPDF_nonneg ν S ζ (hh_nn y)),
    integral_euclidExpPDF_eq_one hζ, ENNReal.ofReal_one]

/-- Equality of 1D Euclidean exponential-family measure and `spefMeasure`. -/
theorem euclidExpMeasure_oneDim_eq_spefMeasure (ν : Measure ℝ) (a : ℝ → ℝ) (θ : ℝ) :
    euclidExpMeasure ν a (id : ℝ → ℝ) θ = spefMeasure ν a θ := by
  rw [euclidExpMeasure_def, spefMeasure_apply, expFamilyMeasure_def]
  simp_rw [euclidExpPDF_oneDim_eq]

/-- Bregman divergence of the Euclidean log-partition function:
`A(ζ₁) - A(ζ₂) - ⟪μ(ζ₂), ζ₁ - ζ₂⟫`. -/
noncomputable def euclidLogPartitionBregman (ν : Measure Y) (h : Y → ℝ) (S : Y → E)
    (ζ₁ ζ₂ : E) : ℝ :=
  euclidLogPartition ν h S ζ₁ - euclidLogPartition ν h S ζ₂ -
    ⟪euclidExpMean ν h S ζ₂, ζ₁ - ζ₂⟫

/-- Definitional expansion of `euclidLogPartitionBregman`. -/
theorem euclidLogPartitionBregman_def (ν : Measure Y) (h : Y → ℝ) (S : Y → E) :
    euclidLogPartitionBregman ν h S = fun ζ₁ ζ₂ ↦
      euclidLogPartition ν h S ζ₁ - euclidLogPartition ν h S ζ₂ -
        ⟪euclidExpMean ν h S ζ₂, ζ₁ - ζ₂⟫ := by rfl

/-- Pointwise evaluation of `euclidLogPartitionBregman`. -/
@[grind =]
theorem euclidLogPartitionBregman_apply (ν : Measure Y) (h : Y → ℝ) (S : Y → E) (ζ₁ ζ₂ : E) :
    euclidLogPartitionBregman ν h S ζ₁ ζ₂ =
      euclidLogPartition ν h S ζ₁ - euclidLogPartition ν h S ζ₂ -
        ⟪euclidExpMean ν h S ζ₂, ζ₁ - ζ₂⟫ := by rfl

/-- Zero self-divergence `euclidLogPartitionBregman ν h S ζ ζ = 0`. -/
@[simp]
theorem euclidLogPartitionBregman_self (ν : Measure Y) (h : Y → ℝ) (S : Y → E) (ζ : E) :
    euclidLogPartitionBregman ν h S ζ ζ = 0 := by
  simp only [euclidLogPartitionBregman_apply, sub_self, inner_zero_right]

/-- One-dimensional equality relating `euclidLogPartitionBregman` and `spefKLParam`. -/
theorem euclidLogPartitionBregman_oneDim_eq_spefKLParam (ν : Measure ℝ) {a : ℝ → ℝ}
    (ha_meas : Measurable a) (ha_nn : ∀ x, 0 ≤ a x) (θ₁ θ₂ : ℝ) :
    euclidLogPartitionBregman ν a (id : ℝ → ℝ) θ₂ θ₁ = spefKLParam ν a θ₁ θ₂ := by
  rw [euclidLogPartitionBregman_apply, spefKLParam_apply,
    euclidLogPartition_oneDim_eq_spefLogPartition, euclidLogPartition_oneDim_eq_spefLogPartition,
    euclidExpMean_oneDim_eq_spefMean ν ha_meas ha_nn θ₁]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- One-dimensional equality relating `euclidLogPartitionBregman` (at inverse mean parameters) and
`spefKL`. -/
theorem euclidLogPartitionBregman_oneDim_eq_spefKL (ν : Measure ℝ) {a : ℝ → ℝ}
    (ha_meas : Measurable a) (ha_nn : ∀ x, 0 ≤ a x) (Θ : Set ℝ) (μ₁ μ₂ : ℝ) :
    euclidLogPartitionBregman ν a (id : ℝ → ℝ)
        (spefThetaOfMean ν a Θ μ₂) (spefThetaOfMean ν a Θ μ₁) =
      spefKL ν a Θ μ₁ μ₂ := by
  rw [spefKL_apply, euclidLogPartitionBregman_oneDim_eq_spefKLParam ν ha_meas ha_nn]

/-- One-dimensional equality relating `euclidLogPartitionBregman` at natural parameters
`θ₁, θ₂ ∈ Θ` and `spefKL` evaluated at the corresponding mean parameters. -/
theorem euclidLogPartitionBregman_oneDim_spefMean_eq_spefKL {ν : Measure ℝ} {a : ℝ → ℝ}
    (ha_meas : Measurable a) (ha_nn : ∀ x, 0 ≤ a x) {Θ : Set ℝ} (hΘ_open : IsOpen Θ)
    (hΘ_sub : Θ ⊆ spefNaturalDomain ν a) (hmin : IsMinimalSPEF ν a Θ)
    {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ) :
    euclidLogPartitionBregman ν a (id : ℝ → ℝ) θ₂ θ₁ =
      spefKL ν a Θ (spefMean ν a θ₁) (spefMean ν a θ₂) := by
  rw [spefKL_apply, spefThetaOfMean_spefMean ha_meas ha_nn hΘ_open hΘ_sub hmin hθ₁,
    spefThetaOfMean_spefMean ha_meas ha_nn hΘ_open hΘ_sub hmin hθ₂,
    euclidLogPartitionBregman_oneDim_eq_spefKLParam ν ha_meas ha_nn]

private lemma euclidExpMeasure_eq_withDensity [MeasurableSpace E] [BorelSpace E]
    {ν : Measure Y} {h : Y → ℝ} (hh_meas : Measurable h) (hh_nn : ∀ y, 0 ≤ h y)
    {S : Y → E} (hS : Measurable S) (ζ₁ ζ₂ : E) :
    euclidExpMeasure ν h S ζ₁ = (euclidExpMeasure ν h S ζ₂).withDensity
      (fun y ↦ ENNReal.ofReal (Real.exp (⟪ζ₁ - ζ₂, S y⟫ -
        (euclidLogPartition ν h S ζ₁ - euclidLogPartition ν h S ζ₂)))) := by
  have hm₂ : Measurable fun y ↦ ENNReal.ofReal (euclidExpPDF ν h S ζ₂ y) :=
    ENNReal.measurable_ofReal.comp (measurable_euclidExpPDF ν hh_meas hS ζ₂)
  have hmg : Measurable fun y ↦ ENNReal.ofReal (Real.exp (⟪ζ₁ - ζ₂, S y⟫ -
      (euclidLogPartition ν h S ζ₁ - euclidLogPartition ν h S ζ₂))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (((continuous_const.inner continuous_id).measurable.comp hS).sub measurable_const))
  rw [euclidExpMeasure_def, euclidExpMeasure_def, ← withDensity_mul ν hm₂ hmg]
  congr 1
  ext y
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (euclidExpPDF_nonneg ν S ζ₂ (hh_nn y))]
  congr 1
  simp only [euclidExpPDF_apply, mul_assoc, ← Real.exp_add, inner_sub_left]
  congr 2
  ring

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- Nonnegativity of `euclidLogPartitionBregman` on the interior of `euclidNatDomain ν h S`. -/
theorem euclidLogPartitionBregman_nonneg {ν : Measure Y} {h : Y → ℝ} (hh_meas : Measurable h)
    (hh_nn : ∀ y, 0 ≤ h y) {S : Y → E} (hS : Measurable S) {ζ₁ ζ₂ : E}
    (hζ₁ : ζ₁ ∈ interior (euclidNatDomain ν h S))
    (hζ₂ : ζ₂ ∈ interior (euclidNatDomain ν h S)) :
    0 ≤ euclidLogPartitionBregman ν h S ζ₁ ζ₂ := by
  rw [euclidLogPartitionBregman_apply, sub_nonneg]
  exact euclidLogPartition_sub_ge_inner hh_meas hh_nn hS hζ₁ hζ₂

/-- Strict positivity characterization of `euclidLogPartitionBregman` for non-degenerate
exponential families. -/
theorem euclidLogPartitionBregman_pos_iff {ν : Measure Y} {h : Y → ℝ} {S : Y → E}
    (hnd : IsNonDegenerateExpFamily ν h S) {ζ₁ ζ₂ : E}
    (hζ₁ : ζ₁ ∈ interior (euclidNatDomain ν h S))
    (hζ₂ : ζ₂ ∈ interior (euclidNatDomain ν h S)) :
    0 < euclidLogPartitionBregman ν h S ζ₁ ζ₂ ↔ ζ₁ ≠ ζ₂ := by
  constructor
  · intro hpos heq
    subst heq
    rw [euclidLogPartitionBregman_self] at hpos
    exact lt_irrefl 0 hpos
  · intro hne
    rw [euclidLogPartitionBregman_apply, sub_pos]
    exact euclidLogPartition_sub_gt_inner hnd hζ₁ hζ₂ hne

/-- Definiteness characterization `euclidLogPartitionBregman ν h S ζ₁ ζ₂ = 0 ↔ ζ₁ = ζ₂` for
non-degenerate exponential families. -/
theorem euclidLogPartitionBregman_eq_zero_iff {ν : Measure Y} {h : Y → ℝ} {S : Y → E}
    (hnd : IsNonDegenerateExpFamily ν h S) {ζ₁ ζ₂ : E}
    (hζ₁ : ζ₁ ∈ interior (euclidNatDomain ν h S))
    (hζ₂ : ζ₂ ∈ interior (euclidNatDomain ν h S)) :
    euclidLogPartitionBregman ν h S ζ₁ ζ₂ = 0 ↔ ζ₁ = ζ₂ := by
  constructor
  · intro h0
    by_contra hne
    exact ((euclidLogPartitionBregman_pos_iff hnd hζ₁ hζ₂).mpr hne).ne' h0
  · rintro rfl
    exact euclidLogPartitionBregman_self ν h S ζ₁

/-- Integrated log-ratio formula for canonical Euclidean exponential families, requiring only
`∀ y, 0 ≤ h y`. -/
theorem integral_euclidExpPDF_log_ratio_eq_neg_bregman {ν : Measure Y} {h : Y → ℝ}
    (hh_meas : Measurable h) (hh_nn : ∀ y, 0 ≤ h y) {S : Y → E} (hS : Measurable S)
    {ζ ζ' : E} (hζ : ζ ∈ interior (euclidNatDomain ν h S))
    (hζ' : ζ' ∈ euclidNatDomain ν h S) :
    ∫ y, Real.log (euclidExpPDF ν h S ζ' y / euclidExpPDF ν h S ζ y) *
        euclidExpPDF ν h S ζ y ∂ν =
      -euclidLogPartitionBregman ν h S ζ' ζ := by
  have hint_vec := integrable_euclidExpPDF_smul_stat hh_meas hh_nn hS hζ
  have hint_pdf := integrable_euclidExpPDF (interior_subset hζ)
  have hint_inner : Integrable (fun y ↦ ⟪euclidExpPDF ν h S ζ y • S y, ζ' - ζ⟫) ν :=
    ((innerSL ℝ (ζ' - ζ)).integrable_comp hint_vec).congr
      (ae_of_all _ fun y ↦ by simp only [innerSL_apply_apply, real_inner_comm])
  have hZ' : 0 < euclidPartitionFn ν h S ζ' := (mem_euclidNatDomain_iff ν h S ζ').mp hζ' |>.2
  have hZ : 0 < euclidPartitionFn ν h S ζ :=
    (mem_euclidNatDomain_iff ν h S ζ).mp (interior_subset hζ) |>.2
  have hrewrite :
      (fun y ↦ Real.log (euclidExpPDF ν h S ζ' y / euclidExpPDF ν h S ζ y) *
        euclidExpPDF ν h S ζ y) =
      fun y ↦ ⟪euclidExpPDF ν h S ζ y • S y, ζ' - ζ⟫ -
        (euclidLogPartition ν h S ζ' - euclidLogPartition ν h S ζ) *
          euclidExpPDF ν h S ζ y := by
    ext y
    rcases eq_or_lt_of_le (hh_nn y) with hy0 | hy_pos
    · simp [euclidExpPDF_apply, ← hy0]
    · have hratio :
          euclidExpPDF ν h S ζ' y / euclidExpPDF ν h S ζ y =
            (Real.exp ⟪ζ', S y⟫ * euclidPartitionFn ν h S ζ) /
              (Real.exp ⟪ζ, S y⟫ * euclidPartitionFn ν h S ζ') := by
        rw [euclidExpPDF_apply, euclidExpPDF_apply, euclidLogPartition_apply,
          euclidLogPartition_apply, Real.exp_sub, Real.exp_sub, Real.exp_log hZ', Real.exp_log hZ]
        field_simp [hy_pos.ne', hZ.ne', hZ'.ne']
      rw [hratio,
        Real.log_div (mul_pos (Real.exp_pos _) hZ).ne' (mul_pos (Real.exp_pos _) hZ').ne',
        Real.log_mul (Real.exp_pos _).ne' hZ.ne', Real.log_mul (Real.exp_pos _).ne' hZ'.ne',
        Real.log_exp, Real.log_exp, ← euclidLogPartition_apply, ← euclidLogPartition_apply,
        inner_smul_left, RCLike.conj_to_real, inner_sub_right, real_inner_comm (S y) ζ',
        real_inner_comm (S y) ζ]
      ring
  rw [hrewrite, integral_sub hint_inner (hint_pdf.const_mul _), integral_const_mul,
    integral_euclidExpPDF_eq_one (interior_subset hζ), mul_one]
  have hmean_inner :
      ∫ y, ⟪euclidExpPDF ν h S ζ y • S y, ζ' - ζ⟫ ∂ν = ⟪euclidExpMean ν h S ζ, ζ' - ζ⟫ := by
    simpa only [innerSL_apply_apply, real_inner_comm (ζ' - ζ), euclidExpMean_apply] using
      (innerSL ℝ (ζ' - ζ)).integral_comp_comm hint_vec
  rw [hmean_inner, euclidLogPartitionBregman_apply]
  ring

/-- Exact equivalence between Mathlib's Kullback–Leibler divergence on `euclidExpMeasure` and
the log-partition Bregman divergence on `interior (euclidNatDomain ν h S)`, requiring only
nonnegativity `∀ y, 0 ≤ h y`. -/
theorem logPartition_bregman_eq_klDivergence {ν : Measure Y} {h : Y → ℝ} (hh_meas : Measurable h)
    (hh_nn : ∀ y, 0 ≤ h y) {S : Y → E} (hS : Measurable S) {ζ₁ ζ₂ : E}
    (hζ₁ : ζ₁ ∈ interior (euclidNatDomain ν h S))
    (hζ₂ : ζ₂ ∈ interior (euclidNatDomain ν h S)) :
    InformationTheory.klDiv (euclidExpMeasure ν h S ζ₁) (euclidExpMeasure ν h S ζ₂) =
      ENNReal.ofReal (euclidLogPartitionBregman ν h S ζ₂ ζ₁) := by
  set P₁ := euclidExpMeasure ν h S ζ₁
  set P₂ := euclidExpMeasure ν h S ζ₂
  have hprob₁ : IsProbabilityMeasure P₁ :=
    isProbabilityMeasure_euclidExpMeasure hh_nn (interior_subset hζ₁)
  have hprob₂ : IsProbabilityMeasure P₂ :=
    isProbabilityMeasure_euclidExpMeasure hh_nn (interior_subset hζ₂)
  let f : Y → ℝ := fun y ↦
    ⟪ζ₁ - ζ₂, S y⟫ - (euclidLogPartition ν h S ζ₁ - euclidLogPartition ν h S ζ₂)
  let g : Y → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (Real.exp (f y))
  have hP_eq : P₁ = P₂.withDensity g :=
    euclidExpMeasure_eq_withDensity hh_meas hh_nn hS ζ₁ ζ₂
  have h_ac : P₁ ≪ P₂ := by
    rw [hP_eq]
    exact withDensity_absolutelyContinuous P₂ g
  have hg_meas : Measurable g := ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.measurable.comp
      (((continuous_const.inner continuous_id).measurable.comp hS).sub measurable_const))
  have h_rn₂ : P₁.rnDeriv P₂ =ᵐ[P₂] g := by
    rw [hP_eq]
    exact Measure.rnDeriv_withDensity P₂ hg_meas
  have h_llr : llr P₁ P₂ =ᵐ[P₁] f := (h_ac.ae_eq h_rn₂).mono fun y hy ↦ by
    simp only [llr_def, hy, g, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  have hint_vec := integrable_euclidExpPDF_smul_stat hh_meas hh_nn hS hζ₁
  have hint_inner_ν : Integrable (fun y ↦ euclidExpPDF ν h S ζ₁ y * ⟪ζ₁ - ζ₂, S y⟫) ν := by
    have h1 := (innerSL ℝ (ζ₁ - ζ₂)).integrable_comp hint_vec
    refine h1.congr (ae_of_all _ fun y ↦ ?_)
    simp only [innerSL_apply_apply, inner_smul_right]
  have hm₁ : Measurable fun y ↦ ENNReal.ofReal (euclidExpPDF ν h S ζ₁ y) :=
    ENNReal.measurable_ofReal.comp (measurable_euclidExpPDF ν hh_meas hS ζ₁)
  have hint_inner_P₁ : Integrable (fun y ↦ ⟪ζ₁ - ζ₂, S y⟫) P₁ := by
    dsimp only [P₁]
    rw [euclidExpMeasure_def,
      integrable_withDensity_iff hm₁ (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine hint_inner_ν.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (euclidExpPDF_nonneg ν S ζ₁ (hh_nn y)), mul_comm]
  have hf_int : Integrable f P₁ := hint_inner_P₁.sub (integrable_const _)
  have h_llr_int : Integrable (llr P₁ P₂) P₁ := hf_int.congr h_llr.symm
  rw [InformationTheory.klDiv_of_ac_of_integrable h_ac h_llr_int, integral_congr_ae h_llr]
  have hint_f : ∫ y, f y ∂P₁ = euclidLogPartitionBregman ν h S ζ₂ ζ₁ := by
    dsimp only [f]
    rw [integral_sub hint_inner_P₁ (integrable_const _), integral_const]
    have hint_P₁_eq : ∫ y, ⟪ζ₁ - ζ₂, S y⟫ ∂P₁ = ⟪euclidExpMean ν h S ζ₁, ζ₁ - ζ₂⟫ := by
      dsimp only [P₁]
      rw [euclidExpMeasure_def,
        integral_withDensity_eq_integral_toReal_smul hm₁
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      have heq : (∫ x, (ENNReal.ofReal (euclidExpPDF ν h S ζ₁ x)).toReal • ⟪ζ₁ - ζ₂, S x⟫ ∂ν) =
          ∫ x, ⟪ζ₁ - ζ₂, euclidExpPDF ν h S ζ₁ x • S x⟫ ∂ν :=
        integral_congr_ae (ae_of_all _ fun y ↦ by
          dsimp only
          rw [ENNReal.toReal_ofReal (euclidExpPDF_nonneg ν S ζ₁ (hh_nn y)), smul_eq_mul,
            inner_smul_right])
      have hcomm := (innerSL ℝ (ζ₁ - ζ₂)).integral_comp_comm hint_vec
      simp only [innerSL_apply_apply] at hcomm
      rw [heq, hcomm, ← euclidExpMean_apply, real_inner_comm]
    rw [hint_P₁_eq]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    have hneg : ⟪euclidExpMean ν h S ζ₁, ζ₁ - ζ₂⟫ =
        -⟪euclidExpMean ν h S ζ₁, ζ₂ - ζ₁⟫ := by
      rw [← inner_neg_right, neg_sub]
    rw [hneg, euclidLogPartitionBregman_apply]
    ring
  rw [hint_f]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, add_sub_cancel_right]

/-- Definiteness of `InformationTheory.klDiv` on `euclidExpMeasure` for non-degenerate
exponential families. -/
theorem klDiv_euclidExpMeasure_eq_zero_iff {ν : Measure Y} {h : Y → ℝ} {S : Y → E}
    (hnd : IsNonDegenerateExpFamily ν h S) {ζ₁ ζ₂ : E}
    (hζ₁ : ζ₁ ∈ interior (euclidNatDomain ν h S))
    (hζ₂ : ζ₂ ∈ interior (euclidNatDomain ν h S)) :
    InformationTheory.klDiv (euclidExpMeasure ν h S ζ₁) (euclidExpMeasure ν h S ζ₂) = 0 ↔
      ζ₁ = ζ₂ := by
  rw [isNonDegenerateExpFamily_iff] at hnd
  have hh_meas := hnd.2.1
  have hh_nn : ∀ y, 0 ≤ h y := fun y ↦ (hnd.2.2.1 y).le
  have hS := hnd.2.2.2.1
  have hnd' : IsNonDegenerateExpFamily ν h S := by
    rw [isNonDegenerateExpFamily_iff]
    exact hnd
  rw [logPartition_bregman_eq_klDivergence hh_meas hh_nn hS hζ₁ hζ₂, ENNReal.ofReal_eq_zero]
  have hnn := euclidLogPartitionBregman_nonneg hh_meas hh_nn hS hζ₂ hζ₁
  constructor
  · intro hle
    have h0 : euclidLogPartitionBregman ν h S ζ₂ ζ₁ = 0 := le_antisymm hle hnn
    by_contra hne
    have hpos := (euclidLogPartitionBregman_pos_iff hnd' hζ₂ hζ₁).mpr (Ne.symm hne)
    exact hpos.ne' h0
  · rintro rfl
    rw [euclidLogPartitionBregman_self]

end BregmanAndKL

/-! ### 2. Gaussian Location Bregman–KL Examples -/

section GaussianLocation

/-- Closed-form Bregman divergence of the 1D Gaussian location log-partition function. -/
theorem euclidLogPartitionBregman_gaussianLoc (ζ₁ ζ₂ : ℝ) :
    euclidLogPartitionBregman volume gaussianLocCarrier (id : ℝ → ℝ) ζ₂ ζ₁ =
      (ζ₁ - ζ₂) ^ 2 / 2 := by
  rw [euclidLogPartitionBregman_apply, euclidLogPartition_gaussianLoc,
    euclidLogPartition_gaussianLoc, euclidExpMean_gaussianLoc, id_eq]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- Exact Bregman–KL equality for unit-variance 1D Gaussians `gaussianReal ζ₁ 1` and
`gaussianReal ζ₂ 1`. -/
theorem klDiv_gaussianReal_one_eq_bregman (ζ₁ ζ₂ : ℝ) :
    InformationTheory.klDiv (gaussianReal ζ₁ 1) (gaussianReal ζ₂ 1) =
      ENNReal.ofReal
        (euclidLogPartitionBregman volume gaussianLocCarrier (id : ℝ → ℝ) ζ₂ ζ₁) := by
  have hh_meas : Measurable gaussianLocCarrier := by
    rw [gaussianLocCarrier_def]
    exact measurable_const.mul (Real.continuous_exp.measurable.comp (by fun_prop))
  have hh_nn : ∀ y, 0 ≤ gaussianLocCarrier y := fun y ↦ by
    rw [gaussianLocCarrier_apply]; positivity
  have hζ₁ : ζ₁ ∈ interior (euclidNatDomain volume gaussianLocCarrier (id : ℝ → ℝ)) := by
    rw [euclidNatDomain_gaussianLoc, interior_univ]; exact Set.mem_univ _
  have hζ₂ : ζ₂ ∈ interior (euclidNatDomain volume gaussianLocCarrier (id : ℝ → ℝ)) := by
    rw [euclidNatDomain_gaussianLoc, interior_univ]; exact Set.mem_univ _
  rw [← spefMeasure_gaussianLoc ζ₁, ← spefMeasure_gaussianLoc ζ₂,
    ← euclidExpMeasure_oneDim_eq_spefMeasure, ← euclidExpMeasure_oneDim_eq_spefMeasure]
  exact logPartition_bregman_eq_klDivergence hh_meas hh_nn measurable_id hζ₁ hζ₂

/-- Non-vacuity witness on the 1D Gaussian location family unifying `euclidLogPartitionBregman`,
`spefKL`, and Mathlib's `InformationTheory.klDiv` on `gaussianReal`. -/
theorem gaussianLoc_bregman_eq_klDivergence (ζ₁ ζ₂ : ℝ) :
    euclidLogPartitionBregman volume gaussianLocCarrier (id : ℝ → ℝ) ζ₂ ζ₁ =
      (ζ₁ - ζ₂) ^ 2 / 2 ∧
    euclidLogPartitionBregman volume gaussianLocCarrier (id : ℝ → ℝ) ζ₂ ζ₁ =
      spefKL volume gaussianLocCarrier Set.univ ζ₁ ζ₂ ∧
    InformationTheory.klDiv (gaussianReal ζ₁ 1) (gaussianReal ζ₂ 1) =
      ENNReal.ofReal (euclidLogPartitionBregman volume gaussianLocCarrier (id : ℝ → ℝ) ζ₂ ζ₁) ∧
    InformationTheory.klDiv (gaussianReal ζ₁ 1) (gaussianReal ζ₂ 1) =
      ENNReal.ofReal (spefKL volume gaussianLocCarrier Set.univ ζ₁ ζ₂) := by
  have hbreg := euclidLogPartitionBregman_gaussianLoc ζ₁ ζ₂
  have hspef := spefKL_gaussianLoc ζ₁ ζ₂
  have hkl := klDiv_gaussianReal_one_eq_bregman ζ₁ ζ₂
  refine ⟨hbreg, hbreg.trans hspef.symm, hkl, ?_⟩
  rw [hkl, hbreg, hspef]

end GaussianLocation

end PaperLib.Statistics.ExponentialFamily
