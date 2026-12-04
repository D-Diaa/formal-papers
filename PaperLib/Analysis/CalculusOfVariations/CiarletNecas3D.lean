/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CalculusOfVariations.NullLagrangian3D
public import TauCeti.Analysis.Sobolev.W1p.Morrey

import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure
import TauCeti.Analysis.Sobolev.Morrey.Basic
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.HolderEmbedding

/-!
# Supercritical Lusin (N) Property and Ciarlet–Nečas Sequential Closure in 3D

This module establishes the supercritical Marcus–Mizel Lusin (N) null-set preservation property
and the weak sequential closure of the Ciarlet–Nečas global non-interpenetration inequality for
three-dimensional vector-valued Sobolev deformations `y : W1pVec3 Ω p` (`p > 3`) on bounded
Lipschitz domains `Ω ⊆ E3`:

1. **Zero-enlargement ball Morrey oscillation (`morreyRepresentative_oscillation_ball`)**:
   By smooth density in `W^{1,p}(E3)` and the local ball Morrey estimate without radius doubling,
   the oscillation of `W1p.morreyRepresentative` between any two points of `ball z r` is bounded
   by `C_M * r ^ (1 - 3 / p)` times the `L^p(ball z r)` norm of the weak gradient.
2. **Marcus–Mizel Lusin (N) property (`volume_image_morreyRepresentative_eq_zero`,
   `PaperLib.CalculusOfVariations.W1pVec3.volume_image_morreyContRep_eq_zero`)**:
   Combining the zero-enlargement ball Morrey oscillation, Euclidean Haar ball scaling, weighted
   arithmetic–geometric mean splitting, and the `5^d`-multiplicity Besicovitch covering theorem
   proves that supercritical `W^{1,p}` Morrey representatives (`p > 3`) map Lebesgue-null sets to
   Lebesgue-null sets both on `E3` and (via global Sobolev extension) on `closure Ω`.
3. **Null Lebesgue measure of Lipschitz frontiers and boundary images
   (`volume_frontier_eq_zero_of_isLipschitzDomainWith`,
   `PaperLib.CalculusOfVariations.W1pVec3.volume_image_morreyContRep_frontier_eq_zero`,
   `PaperLib.CalculusOfVariations.W1pVec3.volume_image_morreyContRep_closure_eq_interior`)**:
   Lipschitz boundary charts have finite `2`-dimensional Hausdorff measure and hence zero
   `3`-dimensional Lebesgue volume; Lindelöf exhaustion gives `volume (frontier Ω) = 0`, and
   Lusin (N) yields equality of `volume (range (morreyContRep y))` and the deformed interior
   measure `volume (morreyContRep y '' {z : closure Ω | z.1 ∈ Ω})`.
4. **Sequential closure of the Ciarlet–Nečas inequality (`W1pVec3.deformedImage`,
   `W1pVec3.ciarletNecas_of_tendstoUniformly`, `W1pVec3.ciarletNecas_of_tendsto_toWeakSpace`)**:
   Uniform convergence of Morrey representatives on `closure Ω` together with convergence of
   integrated Jacobian determinants preserves the Ciarlet–Nečas non-interpenetration inequality
   `∫ x in Ω, det (∇y(x)) ≤ (volume (deformedImage y)).toReal`.

## Main declarations

* `PaperLib.CalculusOfVariations.morreyBallConst`,
  `PaperLib.CalculusOfVariations.morreyBallConst_def`,
  `PaperLib.CalculusOfVariations.morreyBallConst_nonneg`,
  `PaperLib.CalculusOfVariations.morreyRepresentative_oscillation_ball`
* `PaperLib.CalculusOfVariations.volume_image_morreyRepresentative_eq_zero`,
  `PaperLib.CalculusOfVariations.W1pVec3.volume_image_morreyContRep_eq_zero`
* `PaperLib.CalculusOfVariations.volume_frontier_eq_zero_of_isLipschitzDomainWith`,
  `PaperLib.CalculusOfVariations.W1pVec3.volume_image_morreyContRep_frontier_eq_zero`,
  `PaperLib.CalculusOfVariations.W1pVec3.volume_image_morreyContRep_closure_eq_interior`
* `PaperLib.CalculusOfVariations.W1pVec3.deformedImage`,
  `PaperLib.CalculusOfVariations.W1pVec3.deformedImage_def`,
  `PaperLib.CalculusOfVariations.W1pVec3.mem_deformedImage_iff`,
  `PaperLib.CalculusOfVariations.W1pVec3.volume_range_morreyContRep_eq_deformedImage`,
  `PaperLib.CalculusOfVariations.W1pVec3.volume_deformedImage_lt_top`,
  `PaperLib.CalculusOfVariations.W1pVec3.ciarletNecas_of_tendstoUniformly`,
  `PaperLib.CalculusOfVariations.W1pVec3.ciarletNecas_of_tendsto_toWeakSpace`
-/

public section

noncomputable section

open Bornology CalculusOfVariations CalculusOfVariations.W1pVec3 Filter MeasureTheory Metric Module
  Set TauCeti TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Matrix NNReal Topology

namespace PaperLib.CalculusOfVariations

/-! ### Section 1: Zero-Enlargement Ball Morrey Oscillation -/

/-- Explicit Morrey ball oscillation constant on a real normed space `Y` of dimension
`n = finrank ℝ Y` equipped with a measure `μ` at supercritical exponent `p`. -/
def morreyBallConst (Y : Type*) [MeasurableSpace Y] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (μ : Measure Y) (p : ℝ≥0) : ℝ :=
  2 ^ (finrank ℝ Y + 1) / (finrank ℝ Y * μ.real (ball (0 : Y) 1)) *
    (finrank ℝ Y * μ.real (ball (0 : Y) 1) * (p - 1) / (p - finrank ℝ Y)) ^
      (1 - 1 / (p : ℝ)) *
    2 ^ (1 - finrank ℝ Y / (p : ℝ))

/-- Definitional formula for `PaperLib.CalculusOfVariations.morreyBallConst`. -/
theorem morreyBallConst_def (Y : Type*) [MeasurableSpace Y] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (μ : Measure Y) (p : ℝ≥0) :
    morreyBallConst Y μ p =
      2 ^ (finrank ℝ Y + 1) / (finrank ℝ Y * μ.real (ball (0 : Y) 1)) *
        (finrank ℝ Y * μ.real (ball (0 : Y) 1) * (p - 1) / (p - finrank ℝ Y)) ^
          (1 - 1 / (p : ℝ)) *
        2 ^ (1 - finrank ℝ Y / (p : ℝ)) := by
  rfl

/-- `PaperLib.CalculusOfVariations.morreyBallConst` is nonnegative in the supercritical range
`finrank ℝ Y < p` with `1 ≤ p`. -/
theorem morreyBallConst_nonneg (Y : Type*) [MeasurableSpace Y] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (μ : Measure Y) {p : ℝ≥0} (hp₁ : 1 ≤ (p : ℝ))
    (hp : (finrank ℝ Y : ℝ≥0) < p) :
    0 ≤ morreyBallConst Y μ p := by
  have hpn : (finrank ℝ Y : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hω : 0 ≤ μ.real (ball (0 : Y) 1) := measureReal_nonneg
  have hK : 0 ≤ (finrank ℝ Y : ℝ) * μ.real (ball (0 : Y) 1) * ((p : ℝ) - 1) /
      ((p : ℝ) - finrank ℝ Y) :=
    div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hω) (by linarith)) (by linarith)
  rw [morreyBallConst_def]
  exact mul_nonneg
    (mul_nonneg (div_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) hω))
      (Real.rpow_nonneg hK _))
    (Real.rpow_nonneg zero_le_two _)

private lemma morreyRepresentative_ofTestFunction_eq {Y : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [BorelSpace Y]
    {μ : Measure Y} [μ.IsAddHaarMeasure] {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : (finrank ℝ Y : ℝ≥0) < p) (φ : 𝓓((⊤ : Opens Y), ℝ)) :
    W1p.morreyRepresentative (W1p.ofTestFunctionₗ μ ⊤ (p : ℝ≥0∞) φ) hp = φ := by
  apply (Continuous.ae_eq_iff_eq μ
    (W1p.continuous_morreyRepresentative _ hp) φ.continuous).mp
  refine (W1p.value_ae_eq_morreyRepresentative _ hp).symm.trans ?_
  rw [W1p.value_ofTestFunctionₗ]
  have htop : μ.restrict ((⊤ : Opens Y) : Set Y) = μ := by
    simp only [Opens.coe_top, Measure.restrict_univ]
  exact (testFunctionLp_apply_ae (mu := μ) (p : ℝ≥0∞) φ).filter_mono (ae_mono htop.ge)

private lemma eLpNorm_fderiv_testFunction_restrict_eq {Y : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [BorelSpace Y]
    {μ : Measure Y} [μ.IsAddHaarMeasure] {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (φ : 𝓓((⊤ : Opens Y), ℝ)) (s : Set Y) :
    eLpNorm (fderiv ℝ (φ : Y → ℝ)) (p : ℝ≥0∞) (μ.restrict s) =
      eLpNorm (W1p.gradient (W1p.ofTestFunctionₗ μ ⊤ (p : ℝ≥0∞) φ)) (p : ℝ≥0∞)
        (μ.restrict s) := by
  have htop : μ.restrict ((⊤ : Opens Y) : Set Y) = μ := by
    simp only [Opens.coe_top, Measure.restrict_univ]
  have hae_top : (W1p.gradient (W1p.ofTestFunctionₗ μ ⊤ (p : ℝ≥0∞) φ) : Y → Y) =ᵐ[μ]
      ∇ (φ : Y → ℝ) := by
    rw [W1p.gradient_ofTestFunctionₗ]
    exact (gradientTestFunctionLp_apply_ae (mu := μ) (p : ℝ≥0∞) φ).filter_mono (ae_mono htop.ge)
  refine Eq.trans ?_ (eLpNorm_congr_ae (hae_top.filter_mono ae_restrict_le).symm)
  have hfderiv : AEStronglyMeasurable (fderiv ℝ (φ : Y → ℝ)) (μ.restrict s) :=
    ((φ.contDiff.continuous_fderiv (by simp)).stronglyMeasurable_of_hasCompactSupport
      (φ.hasCompactSupport.fderiv ℝ)).aestronglyMeasurable
  have hgrad : AEStronglyMeasurable (∇ (φ : Y → ℝ)) (μ.restrict s) :=
    ((continuous_gradient_testFunction φ).stronglyMeasurable_of_hasCompactSupport
      φ.hasCompactSupport.gradient).aestronglyMeasurable
  exact eLpNorm_congr_norm_ae hfderiv hgrad
    (.of_forall fun w ↦ (norm_gradient_eq_norm_fderiv _ w).symm)

private lemma tendsto_eLpNorm_gradient_restrict {Y : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [BorelSpace Y]
    {μ : Measure Y} [μ.IsAddHaarMeasure] {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (s : Set Y) {u_seq : ℕ → W1p μ ⊤ (p : ℝ≥0∞)} {u : W1p μ ⊤ (p : ℝ≥0∞)}
    (hlim : Tendsto u_seq atTop (𝓝 u)) :
    Tendsto (fun k ↦ eLpNorm (W1p.gradient (u_seq k)) (p : ℝ≥0∞) (μ.restrict s)) atTop
      (𝓝 (eLpNorm (W1p.gradient u) (p : ℝ≥0∞) (μ.restrict s))) := by
  have hle : μ.restrict s ≤ (1 : ℝ≥0∞) • μ.restrict ((⊤ : Opens Y) : Set Y) := by
    rw [one_smul, Opens.coe_top, Measure.restrict_univ]
    exact Measure.restrict_le_self
  let R : Lp Y (p : ℝ≥0∞) (μ.restrict ((⊤ : Opens Y) : Set Y)) →L[ℝ]
      Lp Y (p : ℝ≥0∞) (μ.restrict s) :=
    Lp.LpToLpOfMeasureLeSMul (by simp) hle
  have hnorm_eq : ∀ v : W1p μ ⊤ (p : ℝ≥0∞),
      ‖R (W1p.gradient v)‖ₑ = eLpNorm (W1p.gradient v) (p : ℝ≥0∞) (μ.restrict s) := fun v ↦ by
    rw [Lp.eNorm_def]
    exact eLpNorm_congr_ae (Lp.coeFn_LpToLpOfMeasureLeSMul (by simp) hle (W1p.gradient v))
  have hcont : Continuous fun v : W1p μ ⊤ (p : ℝ≥0∞) ↦ ‖R (W1p.gradientL v)‖ₑ :=
    continuous_eNorm.comp (R.continuous.comp W1p.gradientL.continuous)
  simpa only [Function.comp_def, W1p.gradientL_apply, hnorm_eq] using
    (hcont.tendsto u).comp hlim

private lemma morreyRepresentative_oscillation_ball_aux {Y : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [BorelSpace Y]
    {μ : Measure Y} [μ.IsAddHaarMeasure] {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (u : W1p μ ⊤ (p : ℝ≥0∞)) (hp : (finrank ℝ Y : ℝ≥0) < p)
    {z : Y} {r : ℝ} (hr : 0 < r) {x y : Y} (hx : x ∈ ball z r) (hy : y ∈ ball z r) :
    ‖W1p.morreyRepresentative u hp x - W1p.morreyRepresentative u hp y‖ₑ ≤
      ENNReal.ofReal (morreyBallConst Y μ p) *
        ENNReal.ofReal (r ^ (1 - finrank ℝ Y / (p : ℝ))) *
        eLpNorm (W1p.gradient u) (p : ℝ≥0∞) (μ.restrict (ball z r)) := by
  have hp₁ : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : (1 : ℝ≥0∞) ≤ (p : ℝ≥0∞))
  have hC_nonneg : 0 ≤ morreyBallConst Y μ p := morreyBallConst_nonneg Y μ hp₁ hp
  have hr_rpow : (2 * r) ^ (1 - finrank ℝ Y / (p : ℝ)) =
      2 ^ (1 - finrank ℝ Y / (p : ℝ)) * r ^ (1 - finrank ℝ Y / (p : ℝ)) :=
    Real.mul_rpow zero_le_two hr.le
  have htest : ∀ φ : 𝓓((⊤ : Opens Y), ℝ),
      ‖φ x - φ y‖ₑ ≤
        ENNReal.ofReal (morreyBallConst Y μ p) *
          ENNReal.ofReal (r ^ (1 - finrank ℝ Y / (p : ℝ))) *
          eLpNorm (W1p.gradient (W1p.ofTestFunctionₗ μ ⊤ (p : ℝ≥0∞) φ)) (p : ℝ≥0∞)
            (μ.restrict (ball z r)) := fun φ ↦ by
    have hcd : ContDiffOn ℝ 1 (φ : Y → ℝ) (ball z r) :=
      (φ.contDiff.of_le (by simp)).contDiffOn
    have h := TauCeti.enorm_sub_le_of_mem_ball_of_finrank_lt (μ := μ) hcd hx hy hp
    rw [eLpNorm_fderiv_testFunction_restrict_eq, hr_rpow, ← mul_assoc, ← morreyBallConst_def,
      ENNReal.ofReal_mul hC_nonneg] at h
    exact h
  obtain ⟨v, hvmem, hvlim⟩ := mem_closure_iff_seq_limit.mp
    (W1p.denseRange_ofTestFunctionₗ_top (mu := μ) (p := (p : ℝ≥0∞)) ENNReal.coe_ne_top u)
  choose φ hφ using hvmem
  have hlim : Tendsto (fun k ↦ W1p.ofTestFunctionₗ μ ⊤ (p : ℝ≥0∞) (φ k)) atTop (𝓝 u) :=
    hvlim.congr fun k ↦ (hφ k).symm
  have heval : ∀ w : Y, Tendsto (fun k ↦ φ k w) atTop (𝓝 (W1p.morreyRepresentative u hp w)) :=
    fun w ↦ by
      let ev : W1p μ ⊤ (p : ℝ≥0∞) →L[ℝ] ℝ :=
        (HolderSpace.evalCLM w).comp (W1p.morreyEmbedding (mu := μ) hp)
      have hev_eq : ∀ q : W1p μ ⊤ (p : ℝ≥0∞), ev q = W1p.morreyRepresentative q hp w :=
        fun q ↦ by
          simp only [ev, ContinuousLinearMap.comp_apply, HolderSpace.evalCLM_apply,
            W1p.morreyEmbedding_apply_apply]
      have h_ev := (ev.continuous.tendsto u).comp hlim
      simpa only [Function.comp_def, hev_eq, morreyRepresentative_ofTestFunction_eq] using h_ev
  have hlhs : Tendsto (fun k ↦ ‖φ k x - φ k y‖ₑ) atTop
      (𝓝 ‖W1p.morreyRepresentative u hp x - W1p.morreyRepresentative u hp y‖ₑ) :=
    (continuous_eNorm.tendsto _).comp ((heval x).sub (heval y))
  set C₀ : ℝ≥0∞ :=
    ENNReal.ofReal (morreyBallConst Y μ p) * ENNReal.ofReal (r ^ (1 - finrank ℝ Y / (p : ℝ)))
  have hC₀_ne_top : C₀ ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hrhs : Tendsto
      (fun k ↦ C₀ * eLpNorm (W1p.gradient (W1p.ofTestFunctionₗ μ ⊤ (p : ℝ≥0∞) (φ k)))
        (p : ℝ≥0∞) (μ.restrict (ball z r)))
      atTop (𝓝 (C₀ * eLpNorm (W1p.gradient u) (p : ℝ≥0∞) (μ.restrict (ball z r)))) :=
    ENNReal.Tendsto.const_mul (tendsto_eLpNorm_gradient_restrict (ball z r) hlim)
      (Or.inr hC₀_ne_top)
  exact le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall fun k ↦ htest (φ k))

/-- **Zero-enlargement ball Morrey oscillation in 3D**: for any supercritical whole-space Sobolev
function `u : W1p volume (⊤ : Opens E3) (p : ℝ≥0∞)` (`finrank ℝ E3 < p`), ball `ball z r` (`r > 0`),
and points `x, y ∈ ball z r`, the oscillation of `W1p.morreyRepresentative u hp` between `x` and
`y` is controlled by the `L^p` norm of `W1p.gradient u` restricted to `ball z r` itself (with no
enlargement of the ball). -/
theorem morreyRepresentative_oscillation_ball {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (u : W1p volume (⊤ : Opens E3) (p : ℝ≥0∞)) (hp : (finrank ℝ E3 : ℝ≥0) < p)
    {z : E3} {r : ℝ} (hr : 0 < r) {x y : E3} (hx : x ∈ ball z r) (hy : y ∈ ball z r) :
    ‖W1p.morreyRepresentative u hp x - W1p.morreyRepresentative u hp y‖ₑ ≤
      ENNReal.ofReal (morreyBallConst E3 volume p) *
        ENNReal.ofReal (r ^ (1 - 3 / (p : ℝ))) *
        eLpNorm (W1p.gradient u) (p : ℝ≥0∞) (volume.restrict (ball z r)) := by
  simpa only [finrank_E3, Nat.cast_ofNat] using
    morreyRepresentative_oscillation_ball_aux u hp hr hx hy

/-! ### Section 2: Marcus–Mizel Supercritical Lusin (N) Property -/

private lemma lintegral_gradient_rpow_lt_top {Y : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [BorelSpace Y]
    {μ : Measure Y} [μ.IsAddHaarMeasure] {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    {ι : Type*} [Fintype ι] (u : ι → W1p μ ⊤ (p : ℝ≥0∞)) :
    (∫⁻ w, ∑ i : ι, ‖W1p.gradient (u i) w‖ₑ ^ (p : ℝ) ∂μ) < ∞ := by
  have hp₀ : (p : ℝ≥0∞) ≠ 0 :=
    ne_of_gt ( zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ (p : ℝ≥0∞)) )
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    exact_mod_cast (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ (p : ℝ≥0∞)))
  have htop : μ.restrict ((⊤ : Opens Y) : Set Y) = μ := by
    simp only [Opens.coe_top, Measure.restrict_univ]
  have hmem : ∀ i : ι, MemLp (W1p.gradient (u i)) (p : ℝ≥0∞) μ := fun i ↦
    (Lp.memLp (W1p.gradient (u i))).mono_measure htop.ge
  have hae_meas : ∀ i : ι, AEMeasurable (fun w ↦ ‖W1p.gradient (u i) w‖ₑ ^ (p : ℝ)) μ :=
    fun i ↦ (hmem i).aestronglyMeasurable.eNorm.pow_const (p : ℝ)
  rw [lintegral_finsetSum' _ fun i _ ↦ hae_meas i]
  refine ENNReal.sum_lt_top.mpr fun i _ ↦ ?_
  have hnorm : eLpNorm (W1p.gradient (u i)) (p : ℝ≥0∞) μ < ∞ := (hmem i).eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ ENNReal.coe_ne_top (hmem i).aestronglyMeasurable,
    ENNReal.coe_toReal] at hnorm
  by_contra h_eq_top
  rw [eq_top_iff.mpr (le_of_not_gt h_eq_top),
    ENNReal.top_rpow_of_pos (one_div_pos.mpr hp_pos)] at hnorm
  exact lt_irrefl ∞ hnorm

private lemma weighted_rpow_split {θ δ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hδ : 0 < δ)
    (A B : ℝ≥0∞) :
    A ^ (1 - θ) * B ^ θ ≤
      ENNReal.ofReal (δ ^ (-(θ / (1 - θ)))) * A + ENNReal.ofReal δ * B := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ₁
  set a := ENNReal.ofReal (δ ^ (-(θ / (1 - θ)))) * A
  set b := ENNReal.ofReal δ * B
  have hprod : (ENNReal.ofReal (δ ^ (-(θ / (1 - θ))))) ^ (1 - θ) *
      (ENNReal.ofReal δ) ^ θ = 1 := by
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hδ _),
      ENNReal.ofReal_rpow_of_pos hδ,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.rpow_nonneg hδ.le _) _),
      ← Real.rpow_mul hδ.le,
      show -(θ / (1 - θ)) * (1 - θ) = -θ by field_simp,
      ← Real.rpow_add hδ, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
  have lhs_eq : A ^ (1 - θ) * B ^ θ = a ^ (1 - θ) * b ^ θ := by
    simp only [a, b]
    rw [ENNReal.mul_rpow_of_nonneg _ _ h1θ.le, ENNReal.mul_rpow_of_nonneg _ _ hθ₀.le]
    calc A ^ (1 - θ) * B ^ θ
        = 1 * (A ^ (1 - θ) * B ^ θ) := (one_mul _).symm
      _ = ((ENNReal.ofReal (δ ^ (-(θ / (1 - θ))))) ^ (1 - θ) * (ENNReal.ofReal δ) ^ θ) *
            (A ^ (1 - θ) * B ^ θ) := by rw [hprod]
      _ = _ := by ring
  rw [lhs_eq]
  refine (ENNReal.geom_mean_le_arith_mean2_weighted_ofReal hθ₀.le hθ₁.le a b).trans ?_
  have hw₁ : ENNReal.ofReal (1 - θ) ≤ 1 := ENNReal.ofReal_le_one.mpr (by linarith)
  have hw₂ : ENNReal.ofReal θ ≤ 1 := ENNReal.ofReal_le_one.mpr hθ₁.le
  calc ENNReal.ofReal (1 - θ) * a + ENNReal.ofReal θ * b
      ≤ 1 * a + 1 * b := add_le_add (mul_le_mul_left hw₁ a) (mul_le_mul_left hw₂ b)
    _ = a + b := by rw [one_mul, one_mul]

private lemma measure_image_ball_le_morrey_rpow {Y : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [BorelSpace Y]
    [Nontrivial Y] {μ : Measure Y} [μ.IsAddHaarMeasure]
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : (finrank ℝ Y : ℝ≥0) < p)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ Y) (u : ι → W1p μ ⊤ (p : ℝ≥0∞)) :
    ∃ K₀ : ℝ≥0∞, K₀ ≠ ∞ ∧ ∀ (z : Y) {r : ℝ}, 0 < r →
      μ ((fun x ↦ ∑ i : ι, W1p.morreyRepresentative (u i) hp x • b i) '' ball z r) ≤
        K₀ * (μ (ball z r)) ^ (1 - (finrank ℝ Y : ℝ) / (p : ℝ)) *
          (∫⁻ w in ball z r, ∑ i : ι, ‖W1p.gradient (u i) w‖ₑ ^ (p : ℝ) ∂μ) ^
            ((finrank ℝ Y : ℝ) / (p : ℝ)) := by
  set d : ℕ := finrank ℝ Y
  have hd_pos : 0 < d := finrank_pos
  have hd_lt_p : (d : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_trans (Nat.cast_pos.mpr hd_pos) hd_lt_p
  have hp₀ : (p : ℝ≥0∞) ≠ 0 :=
    ne_of_gt (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ (p : ℝ≥0∞)))
  have hθ₁ : 0 ≤ 1 - (d : ℝ) / (p : ℝ) :=
    sub_nonneg.mpr ((div_le_one hp_pos).mpr hd_lt_p.le)
  set ω : ℝ := μ.real (ball (0 : Y) 1)
  have hω_pos : 0 < ω := Metric.measureReal_ball_pos μ 0 one_pos
  set A₀ : ℝ≥0∞ := (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (morreyBallConst Y μ p)
  set K₀ : ℝ≥0∞ :=
    A₀ ^ (d : ℝ) * (ENNReal.ofReal ω⁻¹) ^ (1 - (d : ℝ) / (p : ℝ)) *
      μ (closedBall (0 : Y) 1)
  have hA₀_ne : A₀ ≠ ∞ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have hK₀_ne : K₀ ≠ ∞ :=
    ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (Nat.cast_nonneg d) hA₀_ne)
        (ENNReal.rpow_ne_top_of_nonneg hθ₁ ENNReal.ofReal_ne_top))
      measure_closedBall_lt_top.ne
  refine ⟨K₀, hK₀_ne, fun z {r} hr ↦ ?_⟩
  set F : Y → Y := fun x ↦ ∑ i : ι, W1p.morreyRepresentative (u i) hp x • b i
  set G : Y → ℝ≥0∞ := fun w ↦ ∑ i : ι, ‖W1p.gradient (u i) w‖ₑ ^ (p : ℝ)
  set I : ℝ≥0∞ := ∫⁻ w in ball z r, G w ∂μ
  have hI_lt : I < ∞ :=
    lt_of_le_of_lt (setLIntegral_le_lintegral _ _) (lintegral_gradient_rpow_lt_top u)
  set R_e : ℝ≥0∞ := A₀ * ENNReal.ofReal (r ^ (1 - (d : ℝ) / (p : ℝ))) * I ^ (1 / (p : ℝ))
  have hRe_ne : R_e ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hA₀_ne ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hI_lt.ne)
  have hsub : F '' ball z r ⊆ closedBall (F z) R_e.toReal := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall, dist_eq_norm, ← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hRe_ne, ofReal_norm]
    have hdiff : F x - F z = ∑ i : ι,
        (W1p.morreyRepresentative (u i) hp x - W1p.morreyRepresentative (u i) hp z) • b i := by
      simp only [F, ← Finset.sum_sub_distrib, sub_smul]
    rw [hdiff]
    refine (eNorm_sum_le Finset.univ _).trans ?_
    have hcoord : ∀ i : ι,
        ‖(W1p.morreyRepresentative (u i) hp x - W1p.morreyRepresentative (u i) hp z) • b i‖ₑ ≤
          ENNReal.ofReal (morreyBallConst Y μ p) *
            ENNReal.ofReal (r ^ (1 - (d : ℝ) / (p : ℝ))) * I ^ (1 / (p : ℝ)) := fun i ↦ by
      have hbi : ‖(W1p.morreyRepresentative (u i) hp x -
            W1p.morreyRepresentative (u i) hp z) • b i‖ₑ =
          ‖W1p.morreyRepresentative (u i) hp x - W1p.morreyRepresentative (u i) hp z‖ₑ := by
        rw [eNorm_smul, ← ofReal_norm (b i), b.norm_eq_one i, ENNReal.ofReal_one, mul_one]
      rw [hbi]
      refine (morreyRepresentative_oscillation_ball_aux (u i) hp hr hx (mem_ball_self hr)).trans ?_
      gcongr
      have h_asm : AEStronglyMeasurable (W1p.gradient (u i)) (μ.restrict (ball z r)) :=
        (Lp.aestronglyMeasurable (W1p.gradient (u i))).mono_measure
          (Measure.restrict_mono (subset_univ _) le_rfl)
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ ENNReal.coe_ne_top h_asm, ENNReal.coe_toReal]
      refine ENNReal.rpow_le_rpow (lintegral_mono fun w ↦ ?_) (by positivity)
      exact Finset.single_le_sum (f := fun j : ι ↦ ‖W1p.gradient (u j) w‖ₑ ^ (p : ℝ))
        (fun _ _ ↦ zero_le) (Finset.mem_univ i)
    calc ∑ i : ι, ‖(W1p.morreyRepresentative (u i) hp x -
            W1p.morreyRepresentative (u i) hp z) • b i‖ₑ
        ≤ ∑ _i : ι, (ENNReal.ofReal (morreyBallConst Y μ p) *
            ENNReal.ofReal (r ^ (1 - (d : ℝ) / (p : ℝ))) * I ^ (1 / (p : ℝ))) :=
          Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = R_e := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, R_e, A₀, mul_assoc]
  have hvol_ball : ENNReal.ofReal (r ^ d) = ENNReal.ofReal ω⁻¹ * μ (ball z r) := by
    rw [Measure.addHaar_ball_of_pos μ z hr, ← ofReal_measureReal measure_ball_lt_top.ne]
    change ENNReal.ofReal (r ^ d) = ENNReal.ofReal ω⁻¹ *
      (ENNReal.ofReal (r ^ d) * ENNReal.ofReal ω)
    rw [← ENNReal.ofReal_mul (pow_nonneg hr.le d), ← ENNReal.ofReal_mul (inv_nonneg.mpr hω_pos.le)]
    congr 1
    field_simp
  have hpow_r : (ENNReal.ofReal (r ^ (1 - (d : ℝ) / (p : ℝ)))) ^ (d : ℝ) =
      (ENNReal.ofReal ω⁻¹) ^ (1 - (d : ℝ) / (p : ℝ)) *
        (μ (ball z r)) ^ (1 - (d : ℝ) / (p : ℝ)) := by
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr _),
      ← Real.rpow_mul hr.le, mul_comm _ (d : ℝ), Real.rpow_mul hr.le, Real.rpow_natCast,
      ← ENNReal.ofReal_rpow_of_pos (pow_pos hr d), hvol_ball,
      ENNReal.mul_rpow_of_nonneg _ _ hθ₁]
  have hpow_I : (I ^ (1 / (p : ℝ))) ^ (d : ℝ) = I ^ ((d : ℝ) / (p : ℝ)) := by
    rw [← ENNReal.rpow_mul, one_div_mul_eq_div]
  calc μ (F '' ball z r)
      ≤ μ (closedBall (F z) R_e.toReal) := measure_mono hsub
    _ = ENNReal.ofReal (R_e.toReal ^ d) * μ (closedBall (0 : Y) 1) :=
        Measure.addHaar_closedBall' μ (F z) ENNReal.toReal_nonneg
    _ = R_e ^ (d : ℝ) * μ (closedBall (0 : Y) 1) := by
        rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hRe_ne,
          ← ENNReal.rpow_natCast]
    _ = K₀ * (μ (ball z r)) ^ (1 - (d : ℝ) / (p : ℝ)) * I ^ ((d : ℝ) / (p : ℝ)) := by
        simp only [R_e, K₀]
        rw [ENNReal.mul_rpow_of_nonneg _ _ (Nat.cast_nonneg d),
          ENNReal.mul_rpow_of_nonneg _ _ (Nat.cast_nonneg d), hpow_r, hpow_I]
        ring

private lemma addHaar_image_morreyRepresentative_eq_zero_aux {Y : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [BorelSpace Y]
    {μ : Measure Y} [μ.IsAddHaarMeasure] {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : (finrank ℝ Y : ℝ≥0) < p) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ Y)
    (u : ι → W1p μ ⊤ (p : ℝ≥0∞)) {S : Set Y} (hS : μ S = 0) :
    μ ((fun x ↦ ∑ i : ι, W1p.morreyRepresentative (u i) hp x • b i) '' S) = 0 := by
  set F : Y → Y := fun x ↦ ∑ i : ι, W1p.morreyRepresentative (u i) hp x • b i
  rcases subsingleton_or_nontrivial Y with hsub | hnt
  · rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp
    · have hSU : S = univ := eq_univ_of_forall fun x ↦ Subsingleton.elim x₀ x ▸ hx₀
      rw [hSU] at hS
      exact (isOpen_univ.measure_pos μ ⟨x₀, trivial⟩).ne' hS |>.elim
  obtain ⟨K₀, hK₀_ne, hball_est⟩ := measure_image_ball_le_morrey_rpow hp b u
  set d : ℕ := finrank ℝ Y
  have hd_pos : 0 < d := finrank_pos
  have hd_lt_p : (d : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_trans (Nat.cast_pos.mpr hd_pos) hd_lt_p
  set θ : ℝ := (d : ℝ) / (p : ℝ)
  have hθ₀ : 0 < θ := div_pos (Nat.cast_pos.mpr hd_pos) hp_pos
  have hθ₁ : θ < 1 := (div_lt_one hp_pos).mpr hd_lt_p
  set G : Y → ℝ≥0∞ := fun w ↦ ∑ i : ι, ‖W1p.gradient (u i) w‖ₑ ^ (p : ℝ)
  have hG_lt : (∫⁻ w, G w ∂μ) < ∞ := lintegral_gradient_rpow_lt_top u
  set N : ℕ := Besicovitch.multiplicity Y
  have hτ : 1 < Besicovitch.goodτ Y := Besicovitch.one_lt_goodτ Y
  have hEmpty : IsEmpty (Besicovitch.SatelliteConfig Y N (Besicovitch.goodτ Y)) :=
    Besicovitch.isEmpty_satelliteConfig_multiplicity Y
  refine nonpos_iff_eq_zero.mp (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
  rw [zero_add]
  have hε2 : (0 : ℝ) < (ε : ℝ) / 2 := by positivity
  set M_G : ℝ := (K₀ * (N : ℝ≥0∞) * ∫⁻ w, G w ∂μ).toReal + 1
  have hMG_pos : 0 < M_G := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  set δ : ℝ := ((ε : ℝ) / 2) / M_G
  have hδ_pos : 0 < δ := div_pos hε2 hMG_pos
  have hMG_ne_top : K₀ * (N : ℝ≥0∞) * (∫⁻ w, G w ∂μ) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hK₀_ne (ENNReal.natCast_ne_top N)) hG_lt.ne
  have hterm₂ : K₀ * (N : ℝ≥0∞) * ENNReal.ofReal δ * (∫⁻ w, G w ∂μ) ≤ (ε : ℝ≥0∞) / 2 := by
    have h₁ : K₀ * (N : ℝ≥0∞) * (∫⁻ w, G w ∂μ) ≤ ENNReal.ofReal M_G := by
      rw [← ENNReal.ofReal_toReal hMG_ne_top]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    calc K₀ * (N : ℝ≥0∞) * ENNReal.ofReal δ * (∫⁻ w, G w ∂μ)
        = (K₀ * (N : ℝ≥0∞) * ∫⁻ w, G w ∂μ) * ENNReal.ofReal δ := by ring
      _ ≤ ENNReal.ofReal M_G * ENNReal.ofReal δ := mul_le_mul_left h₁ _
      _ = ENNReal.ofReal (M_G * δ) := (ENNReal.ofReal_mul hMG_pos.le).symm
      _ = ENNReal.ofReal ((ε : ℝ) / 2) := by
          congr 1; simp only [δ]; exact mul_div_cancel₀ _ hMG_pos.ne'
      _ = (ε : ℝ≥0∞) / 2 := by
          rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_ofNat]
  set M_U : ℝ := (K₀ * (N : ℝ≥0∞) * ENNReal.ofReal (δ ^ (-(θ / (1 - θ))))).toReal + 1
  have hMU_pos : 0 < M_U := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  have hMU_ne_top : K₀ * (N : ℝ≥0∞) * ENNReal.ofReal (δ ^ (-(θ / (1 - θ)))) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hK₀_ne (ENNReal.natCast_ne_top N))
      ENNReal.ofReal_ne_top
  set η_U : ℝ≥0∞ := ENNReal.ofReal (((ε : ℝ) / 2) / M_U)
  have hηU_pos : 0 < η_U := ENNReal.ofReal_pos.mpr (div_pos hε2 hMU_pos)
  obtain ⟨U, hSU, hUo, hμU⟩ := Set.exists_isOpen_lt_of_lt S η_U (by rwa [hS])
  have hrad : ∀ z : S, ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ball z.1 ρ ⊆ U := fun z ↦ by
    obtain ⟨ρ₀, hρ₀, hsubU⟩ := Metric.isOpen_iff.mp hUo z.1 (hSU z.2)
    exact ⟨min ρ₀ 1, lt_min hρ₀ zero_lt_one, min_le_right _ _,
      (ball_subset_ball (min_le_left _ _)).trans hsubU⟩
  choose r hr_pos hr_le hr_sub using hrad
  let pkg : Besicovitch.BallPackage S Y :=
    { c := Subtype.val
      r := r
      rpos := hr_pos
      r_bound := 1
      r_le := hr_le }
  obtain ⟨fam, hdisj_closed, hcov⟩ := Besicovitch.exist_disjoint_covering_families hτ hEmpty pkg
  have hFS_sub : F '' S ⊆ ⋃ k : Fin N, ⋃ z ∈ fam k, F '' ball z.1 (r z) := by
    rintro _ ⟨x, hxS, rfl⟩
    have hx_range : x ∈ range pkg.c := ⟨⟨x, hxS⟩, rfl⟩
    obtain ⟨k, hxk⟩ := mem_iUnion.mp (hcov hx_range)
    obtain ⟨z, hz_fam, hxz⟩ := mem_iUnion₂.mp hxk
    exact mem_iUnion.mpr ⟨k, mem_biUnion hz_fam ⟨x, hxz, rfl⟩⟩
  have hfam_bound : ∀ k : Fin N,
      μ (⋃ z ∈ fam k, F '' ball z.1 (r z)) ≤
        K₀ * ENNReal.ofReal (δ ^ (-(θ / (1 - θ)))) * μ U +
          K₀ * ENNReal.ofReal δ * ∫⁻ w, G w ∂μ := fun k ↦ by
    have hdisj_open : (fam k).PairwiseDisjoint (fun z : S ↦ ball z.1 (r z)) :=
      (hdisj_closed k).mono fun z ↦ ball_subset_closedBall
    have hcount : (fam k).Countable :=
      hdisj_open.countable_of_isOpen (fun _ _ ↦ isOpen_ball)
        (fun z _ ↦ ⟨z.1, mem_ball_self (hr_pos z)⟩)
    have : Countable (fam k) := hcount.to_subtype
    have hsub_U : (⋃ z ∈ fam k, ball z.1 (r z)) ⊆ U := iUnion₂_subset fun z _ ↦ hr_sub z
    have hsum_vol : (∑' z : fam k, μ (ball z.1.1 (r z.1))) ≤ μ U := by
      rw [← measure_biUnion hcount hdisj_open (fun _ _ ↦ measurableSet_ball)]
      exact measure_mono hsub_U
    have hsum_G : (∑' z : fam k, ∫⁻ w in ball z.1.1 (r z.1), G w ∂μ) ≤ ∫⁻ w, G w ∂μ := by
      rw [← lintegral_biUnion hcount (fun _ _ ↦ measurableSet_ball) hdisj_open G]
      exact setLIntegral_le_lintegral _ _
    calc μ (⋃ z ∈ fam k, F '' ball z.1 (r z))
        ≤ ∑' z : fam k, μ (F '' ball z.1.1 (r z.1)) := measure_biUnion_le μ hcount _
      _ ≤ ∑' z : fam k,
            (K₀ * ENNReal.ofReal (δ ^ (-(θ / (1 - θ)))) * μ (ball z.1.1 (r z.1)) +
              K₀ * ENNReal.ofReal δ * ∫⁻ w in ball z.1.1 (r z.1), G w ∂μ) := by
          refine tsum_le_tsum fun z ↦ ?_
          refine (hball_est z.1.1 (hr_pos z.1)).trans ?_
          rw [mul_assoc]
          refine (mul_le_mul_right (weighted_rpow_split hθ₀ hθ₁ hδ_pos _ _) K₀).trans_eq ?_
          ring
      _ = K₀ * ENNReal.ofReal (δ ^ (-(θ / (1 - θ)))) *
            (∑' z : fam k, μ (ball z.1.1 (r z.1))) +
          K₀ * ENNReal.ofReal δ *
            (∑' z : fam k, ∫⁻ w in ball z.1.1 (r z.1), G w ∂μ) := by
          rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      _ ≤ K₀ * ENNReal.ofReal (δ ^ (-(θ / (1 - θ)))) * μ U +
            K₀ * ENNReal.ofReal δ * ∫⁻ w, G w ∂μ := by
          gcongr
  have hterm₁ : K₀ * (N : ℝ≥0∞) * ENNReal.ofReal (δ ^ (-(θ / (1 - θ)))) * μ U ≤
      (ε : ℝ≥0∞) / 2 := by
    have h₁ : K₀ * (N : ℝ≥0∞) * ENNReal.ofReal (δ ^ (-(θ / (1 - θ)))) ≤ ENNReal.ofReal M_U := by
      rw [← ENNReal.ofReal_toReal hMU_ne_top]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    calc K₀ * (N : ℝ≥0∞) * ENNReal.ofReal (δ ^ (-(θ / (1 - θ)))) * μ U
        ≤ ENNReal.ofReal M_U * η_U := mul_le_mul h₁ hμU.le zero_le zero_le
      _ = ENNReal.ofReal (M_U * (((ε : ℝ) / 2) / M_U)) :=
          (ENNReal.ofReal_mul hMU_pos.le).symm
      _ = ENNReal.ofReal ((ε : ℝ) / 2) := by
          congr 1; exact mul_div_cancel₀ _ hMU_pos.ne'
      _ = (ε : ℝ≥0∞) / 2 := by
          rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_ofNat]
  calc μ (F '' S)
      ≤ μ (⋃ k : Fin N, ⋃ z ∈ fam k, F '' ball z.1 (r z)) := measure_mono hFS_sub
    _ ≤ ∑ k : Fin N, μ (⋃ z ∈ fam k, F '' ball z.1 (r z)) := measure_iUnion_fintype_le μ _
    _ ≤ ∑ _k : Fin N,
          (K₀ * ENNReal.ofReal (δ ^ (-(θ / (1 - θ)))) * μ U +
            K₀ * ENNReal.ofReal δ * ∫⁻ w, G w ∂μ) :=
        Finset.sum_le_sum fun k _ ↦ hfam_bound k
    _ = K₀ * (N : ℝ≥0∞) * ENNReal.ofReal (δ ^ (-(θ / (1 - θ)))) * μ U +
          K₀ * (N : ℝ≥0∞) * ENNReal.ofReal δ * ∫⁻ w, G w ∂μ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ (ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2 := add_le_add hterm₁ hterm₂
    _ = (ε : ℝ≥0∞) := ENNReal.add_halves _

/-- **Marcus–Mizel supercritical Lusin (N) property on `E3` (`3 < p`)**: for any triple
`Y : Fin 3 → W1p volume (⊤ : Opens E3) (p : ℝ≥0∞)` with `finrank ℝ E3 < p`, the continuous vector
map `x ↦ ∑ i : Fin 3, W1p.morreyRepresentative (Y i) hp x • e3Basis i` sends every Lebesgue-null
subset `S ⊆ E3` to a Lebesgue-null subset of `E3`. -/
theorem volume_image_morreyRepresentative_eq_zero {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : (finrank ℝ E3 : ℝ≥0) < p) (Y : Fin 3 → W1p volume (⊤ : Opens E3) (p : ℝ≥0∞))
    {S : Set E3} (hS : volume S = 0) :
    volume ((fun x : E3 ↦ ∑ i : Fin 3, W1p.morreyRepresentative (Y i) hp x • e3Basis i) '' S) =
      0 :=
  addHaar_image_morreyRepresentative_eq_zero_aux hp e3Basis Y hS

private lemma exists_extension_morreyRepresentative_ae_aux {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {Ω : Opens (WithLp 2 (ℝ × E))} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    {L : ℝ≥0} (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hp : (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0) < p)
    (b : OrthonormalBasis (Fin 3) ℝ (WithLp 2 (ℝ × E)))
    (y : Fin 3 → W1p volume Ω (p : ℝ≥0∞)) :
    ∃ Y : Fin 3 → W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) (p : ℝ≥0∞),
      Continuous (fun x ↦ ∑ i : Fin 3, W1p.morreyRepresentative (Y i) hp x • b i) ∧
      ∀ᵐ x ∂volume, ∀ _ : x ∈ Ω,
        (∑ i : Fin 3, W1p.morreyRepresentative (Y i) hp x • b i) =
          b.toBasis.equivFun.symm fun i ↦ W1p.value (y i) x := by
  obtain ⟨Ext, hExt⟩ := W1p.exists_extensionL_of_isLipschitzDomainWith (p := (p : ℝ≥0∞)) hΩ hb
  refine ⟨fun i ↦ Ext (y i),
    continuous_finsetSum Finset.univ fun i _ ↦
      (W1p.continuous_morreyRepresentative (Ext (y i)) hp).smul continuous_const, ?_⟩
  have h_ae_coord : ∀ i : Fin 3,
      ∀ᵐ x ∂volume, ∀ _ : x ∈ Ω, W1p.morreyRepresentative (Ext (y i)) hp x = W1p.value (y i) x :=
    fun i ↦ by
      have hrest : W1p.restrictL (le_top : Ω ≤ ⊤) (Ext (y i)) = y i := by
        have h := DFunLike.congr_fun hExt.1 (y i)
        rwa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h
      have hval := (ae_restrict_iff' Ω.isOpen.measurableSet).mp
        (W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) (Ext (y i)))
      filter_upwards [hval, W1p.value_ae_eq_morreyRepresentative (Ext (y i)) hp]
        with x hx₁ hx₂ hxΩ
      rw [← hx₂, ← hx₁ hxΩ, hrest]
  filter_upwards [ae_all_iff.mpr h_ae_coord] with x hx hxΩ
  rw [b.toBasis.equivFun_symm_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [b.coe_toBasis, hx i hxΩ]

namespace W1pVec3

/-- **Marcus–Mizel supercritical Lusin (N) property on bounded Lipschitz domains (`3 < p`)**:
for any bounded Lipschitz domain `Ω ⊆ E3`, `y : W1pVec3 Ω p` (`3 < p`), and subset
`S ⊆ closure Ω` whose ambient projection `Subtype.val '' S ⊆ E3` has Lebesgue measure zero,
`volume (W1pVec3.morreyContRep hΩ hb hp y '' S) = 0`. -/
theorem volume_image_morreyContRep_eq_zero {Ω : Opens E3} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    {L : ℝ≥0} (hΩ : (Ω : Set E3).IsLipschitzDomainWith L) (hb : IsBounded (Ω : Set E3))
    (hp : 3 < p) (y : W1pVec3 Ω p) {S : Set (closure (Ω : Set E3))}
    (hS : volume (Subtype.val '' S) = 0) :
    volume (morreyContRep hΩ hb hp y '' S) = 0 := by
  have hp' : (finrank ℝ E3 : ℝ≥0) < p := by
    rw [finrank_E3]
    exact_mod_cast hp
  obtain ⟨Y, hF_cont, hF_ae⟩ :=
    exists_extension_morreyRepresentative_ae_aux (E := EuclideanSpace ℝ (Fin 2))
      hΩ hb hp' e3Basis y
  have hrep_eq : morreyContRep hΩ hb hp y =
      (fun x ↦ ∑ i : Fin 3, W1p.morreyRepresentative (Y i) hp' x • e3Basis i) ∘ Subtype.val :=
    morreyContRep_eq_of_ae_eq hΩ hb hp y (hF_cont.comp continuous_subtype_val) hF_ae
  rw [hrep_eq, image_comp]
  exact volume_image_morreyRepresentative_eq_zero hp' Y hS

end W1pVec3

/-! ### Section 3: Null Measure of Lipschitz Frontiers and Boundary Deformed Images -/

private lemma addHaar_frontier_eq_zero_of_isLipschitzDomainWith_aux {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure (WithLp 2 (ℝ × E))} [μ.IsAddHaarMeasure]
    {s : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0} (hs : s.IsLipschitzDomainWith L) :
    μ (frontier s) = 0 := by
  have hdim : finrank ℝ E < finrank ℝ (WithLp 2 (ℝ × E)) := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × E)).finrank_eq, Module.finrank_prod, Module.finrank_self]
    omega
  have hpatch : ∀ {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ},
      s.IsLipschitzChartWith L e φ a b →
      μ (frontier s ∩ e ⁻¹' TauCeti.normalCylinder a b) = 0 := by
    intro e φ a b hc
    have hpre_sub : TauCeti.normalGraphEmbedding φ ⁻¹' TauCeti.normalCylinder a b ⊆
        ball (0 : E) b := fun y hy ↦ by
      rw [mem_preimage, TauCeti.mem_normalCylinder, TauCeti.normalGraphEmbedding_snd] at hy
      exact mem_ball_zero_iff.mpr hy.2.2
    have hvol_lt : volume (TauCeti.normalGraphEmbedding φ ⁻¹' TauCeti.normalCylinder a b) < ∞ :=
      (measure_mono hpre_sub).trans_lt measure_ball_lt_top
    have hH_lt : μHE[finrank ℝ E] (frontier s ∩ e ⁻¹' TauCeti.normalCylinder a b) < ∞ :=
      hc.euclideanHausdorffMeasure_frontier_inter_le.trans_lt
        (lt_top_iff_ne_top.mpr
          (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hvol_lt.ne))
    have hH_top : μHE[finrank ℝ (WithLp 2 (ℝ × E))]
        (frontier s ∩ e ⁻¹' TauCeti.normalCylinder a b) = 0 :=
      (Measure.euclideanHausdorffMeasure_zero_or_top hdim _).resolve_right hH_lt.ne
    exact Measure.absolutelyContinuous_isAddHaarMeasure μ
      (μHE[finrank ℝ (WithLp 2 (ℝ × E))]) hH_top
  have hfront : ∀ x : frontier s, ∃ (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E))
      (φ : E → ℝ) (a b : ℝ), e x.1 = 0 ∧ s.IsLipschitzChartWith L e φ a b := fun x ↦
    (Set.isLipschitzDomainAtWith_iff s L x.1).mp
      (((Set.isLipschitzDomainWith_iff s L).mp hs).2 x.1 x.2)
  choose e φ a b hex hchart using hfront
  let V : frontier s → Set (WithLp 2 (ℝ × E)) :=
    fun x ↦ (e x) ⁻¹' TauCeti.normalCylinder (a x) (b x)
  have hVo : ∀ x : frontier s, IsOpen (V x) := fun x ↦
    (TauCeti.isOpen_normalCylinder (a x) (b x)).preimage (e x).continuous
  obtain ⟨T, -, hTc, hT_union⟩ :=
    TopologicalSpace.isOpen_biUnion_countable (univ : Set (frontier s)) V fun x _ ↦ hVo x
  have hcov : frontier s ⊆ ⋃ x ∈ T, frontier s ∩ V x := by
    intro y hy
    have hy_mem : y ∈ ⋃ x ∈ (univ : Set (frontier s)), V x := by
      refine mem_biUnion (mem_univ (⟨y, hy⟩ : frontier s)) ?_
      change e ⟨y, hy⟩ y ∈ TauCeti.normalCylinder (a ⟨y, hy⟩) (b ⟨y, hy⟩)
      rw [hex ⟨y, hy⟩]
      exact TauCeti.zero_mem_normalCylinder (hchart ⟨y, hy⟩).toIsLipschitzChart.height_pos
        (hchart ⟨y, hy⟩).toIsLipschitzChart.radius_pos
    rw [← hT_union] at hy_mem
    obtain ⟨x, hxT, hyV⟩ := mem_iUnion₂.mp hy_mem
    exact mem_biUnion hxT ⟨hy, hyV⟩
  refine measure_mono_null hcov ((measure_biUnion_null_iff hTc).mpr fun x _ ↦ ?_)
  exact hpatch (hchart x)

/-- **Lebesgue volume of the frontier of a Lipschitz domain in `E3` vanishes**: if `s ⊆ E3`
satisfies `s.IsLipschitzDomainWith L`, then `volume (frontier s) = 0`. -/
theorem volume_frontier_eq_zero_of_isLipschitzDomainWith {s : Set E3} {L : ℝ≥0}
    (hs : s.IsLipschitzDomainWith L) :
    volume (frontier s) = 0 :=
  addHaar_frontier_eq_zero_of_isLipschitzDomainWith_aux (E := EuclideanSpace ℝ (Fin 2)) hs

namespace W1pVec3

/-- **Deformed boundary nullity for supercritical `W1pVec3` (`3 < p`)**: on a bounded Lipschitz
domain `Ω ⊆ E3`, the image of the boundary `{z : closure Ω | z.1 ∈ frontier Ω}` under
`W1pVec3.morreyContRep hΩ hb hp y` has three-dimensional Lebesgue measure zero. -/
theorem volume_image_morreyContRep_frontier_eq_zero {Ω : Opens E3} {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] {L : ℝ≥0} (hΩ : (Ω : Set E3).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set E3)) (hp : 3 < p) (y : W1pVec3 Ω p) :
    volume (morreyContRep hΩ hb hp y '' {z : closure (Ω : Set E3) | z.1 ∈ frontier (Ω : Set E3)}) =
      0 := by
  refine volume_image_morreyContRep_eq_zero hΩ hb hp y ?_
  refine measure_mono_null ?_ (volume_frontier_eq_zero_of_isLipschitzDomainWith hΩ)
  rintro _ ⟨z, hz, rfl⟩
  exact hz

/-- **Equality of deformed closure and deformed interior volumes (`3 < p`)**: on a bounded
Lipschitz domain `Ω ⊆ E3`, the Lebesgue volume of `range (W1pVec3.morreyContRep hΩ hb hp y)`
equals the Lebesgue volume of the deformed open interior
`W1pVec3.morreyContRep hΩ hb hp y '' {z : closure Ω | z.1 ∈ Ω}`. -/
theorem volume_image_morreyContRep_closure_eq_interior {Ω : Opens E3} {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] {L : ℝ≥0} (hΩ : (Ω : Set E3).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set E3)) (hp : 3 < p) (y : W1pVec3 Ω p) :
    volume (range (morreyContRep hΩ hb hp y)) =
      volume (morreyContRep hΩ hb hp y '' {z : closure (Ω : Set E3) | z.1 ∈ (Ω : Set E3)}) := by
  have huniv : (univ : Set (closure (Ω : Set E3))) =
      {z : closure (Ω : Set E3) | z.1 ∈ (Ω : Set E3)} ∪
        {z : closure (Ω : Set E3) | z.1 ∈ frontier (Ω : Set E3)} := by
    ext z
    exact ⟨fun _ ↦ (Set.ext_iff.mp (closure_eq_self_union_frontier (Ω : Set E3)) z.1).mp z.2,
      fun _ ↦ trivial⟩
  have hnull := volume_image_morreyContRep_frontier_eq_zero hΩ hb hp y
  rw [← image_univ, huniv, image_union]
  exact le_antisymm ((measure_union_le _ _).trans_eq (by rw [hnull, add_zero]))
    (measure_mono subset_union_left)

/-! ### Section 4: Deformed Interior Image and Ciarlet–Nečas Sequential Closure -/

/-- Deformed interior image `ỹ(Ω) ⊆ E3` of a supercritical Sobolev deformation `y : W1pVec3 Ω p`
(`3 < p`) on a bounded Lipschitz domain `Ω ⊆ E3`, defined as the image of
`{z : closure Ω | z.1 ∈ Ω}` under the canonical Morrey continuous representative. -/
def deformedImage {Ω : Opens E3} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] {L : ℝ≥0}
    (hΩ : (Ω : Set E3).IsLipschitzDomainWith L) (hb : IsBounded (Ω : Set E3)) (hp : 3 < p)
    (y : W1pVec3 Ω p) : Set E3 :=
  morreyContRep hΩ hb hp y '' {z : closure (Ω : Set E3) | z.1 ∈ (Ω : Set E3)}

/-- Definitional unfolding of `PaperLib.CalculusOfVariations.W1pVec3.deformedImage`. -/
theorem deformedImage_def {Ω : Opens E3} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] {L : ℝ≥0}
    (hΩ : (Ω : Set E3).IsLipschitzDomainWith L) (hb : IsBounded (Ω : Set E3)) (hp : 3 < p)
    (y : W1pVec3 Ω p) :
    deformedImage hΩ hb hp y =
      morreyContRep hΩ hb hp y '' {z : closure (Ω : Set E3) | z.1 ∈ (Ω : Set E3)} := by
  rfl

/-- Membership characterization for `PaperLib.CalculusOfVariations.W1pVec3.deformedImage`. -/
@[grind =]
theorem mem_deformedImage_iff {Ω : Opens E3} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] {L : ℝ≥0}
    (hΩ : (Ω : Set E3).IsLipschitzDomainWith L) (hb : IsBounded (Ω : Set E3)) (hp : 3 < p)
    (y : W1pVec3 Ω p) {w : E3} :
    w ∈ deformedImage hΩ hb hp y ↔
      ∃ z : closure (Ω : Set E3), z.1 ∈ (Ω : Set E3) ∧ morreyContRep hΩ hb hp y z = w := by
  rw [deformedImage_def]
  simp

/-- The Lebesgue volume of `range (CalculusOfVariations.W1pVec3.morreyContRep hΩ hb hp y)`
coincides with `volume (PaperLib.CalculusOfVariations.W1pVec3.deformedImage hΩ hb hp y)`. -/
theorem volume_range_morreyContRep_eq_deformedImage {Ω : Opens E3} {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] {L : ℝ≥0} (hΩ : (Ω : Set E3).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set E3)) (hp : 3 < p) (y : W1pVec3 Ω p) :
    volume (range (morreyContRep hΩ hb hp y)) = volume (deformedImage hΩ hb hp y) :=
  volume_image_morreyContRep_closure_eq_interior hΩ hb hp y

/-- The deformed interior image `PaperLib.CalculusOfVariations.W1pVec3.deformedImage hΩ hb hp y`
has finite Lebesgue measure. -/
theorem volume_deformedImage_lt_top {Ω : Opens E3} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] {L : ℝ≥0}
    (hΩ : (Ω : Set E3).IsLipschitzDomainWith L) (hb : IsBounded (Ω : Set E3)) (hp : 3 < p)
    (y : W1pVec3 Ω p) :
    volume (deformedImage hΩ hb hp y) < ∞ := by
  have : CompactSpace (closure (Ω : Set E3)) :=
    isCompact_iff_compactSpace.mp hb.isCompact_closure
  have hK : IsCompact (range (morreyContRep hΩ hb hp y)) :=
    isCompact_range (continuous_morreyContRep hΩ hb hp y)
  exact (measure_mono (image_subset_range _ _)).trans_lt hK.isBounded.measure_lt_top

/-- **Sequential closure of the Ciarlet–Nečas non-interpenetration inequality under uniform
convergence**: if `morreyContRep hΩ hb hp (y n)` converges uniformly on `closure Ω` to
`morreyContRep hΩ hb hp y₀`, the integrated Jacobian determinants converge, and each `y n`
satisfies the Ciarlet–Nečas inequality, then `y₀` also satisfies the Ciarlet–Nečas inequality. -/
theorem ciarletNecas_of_tendstoUniformly {Ω : Opens E3} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    {L : ℝ≥0} (hΩ : (Ω : Set E3).IsLipschitzDomainWith L) (hb : IsBounded (Ω : Set E3))
    (hp : 3 < p) {y : ℕ → W1pVec3 Ω p} {y₀ : W1pVec3 Ω p}
    (hunif : TendstoUniformly (fun n ↦ morreyContRep hΩ hb hp (y n))
      (morreyContRep hΩ hb hp y₀) atTop)
    (hdet : Tendsto (fun n ↦ ∫ x in (Ω : Set E3), (deformationGradMat (y n) x).det) atTop
      (𝓝 (∫ x in (Ω : Set E3), (deformationGradMat y₀ x).det)))
    (hcn : ∀ n, ∫ x in (Ω : Set E3), (deformationGradMat (y n) x).det ≤
      (volume (deformedImage hΩ hb hp (y n))).toReal) :
    ∫ x in (Ω : Set E3), (deformationGradMat y₀ x).det ≤
      (volume (deformedImage hΩ hb hp y₀)).toReal := by
  have : CompactSpace (closure (Ω : Set E3)) :=
    isCompact_iff_compactSpace.mp hb.isCompact_closure
  set K : Set E3 := range (morreyContRep hΩ hb hp y₀)
  have hK : IsCompact K := isCompact_range (continuous_morreyContRep hΩ hb hp y₀)
  have hK_lt : volume K < ∞ := hK.isBounded.measure_lt_top
  rw [← volume_range_morreyContRep_eq_deformedImage hΩ hb hp y₀]
  have h_eps : ∀ ε : ℝ, 0 < ε →
      ∫ x in (Ω : Set E3), (deformationGradMat y₀ x).det ≤ (volume K).toReal + ε := by
    intro ε hε
    have hlt : volume K < volume K + ENNReal.ofReal ε :=
      ENNReal.lt_add_right hK_lt.ne (ENNReal.ofReal_pos.mpr hε).ne'
    obtain ⟨V, hKV, hVo, hV_lt⟩ := Set.exists_isOpen_lt_of_lt K (volume K + ENNReal.ofReal ε) hlt
    obtain ⟨δ, hδ, hthick⟩ := hK.exists_thickening_subset_open hVo hKV
    have hev : ∀ᶠ n in atTop,
        ∫ x in (Ω : Set E3), (deformationGradMat (y n) x).det ≤ (volume K).toReal + ε := by
      filter_upwards [(Metric.tendstoUniformly_iff.mp hunif) δ hδ] with n hn
      have hsub : deformedImage hΩ hb hp (y n) ⊆ V := by
        rintro _ ⟨z, _, rfl⟩
        apply hthick
        rw [Metric.mem_thickening_iff]
        refine ⟨morreyContRep hΩ hb hp y₀ z, mem_range_self z, ?_⟩
        rw [dist_comm]
        exact hn z
      have hvol_le : (volume (deformedImage hΩ hb hp (y n))).toReal ≤ (volume K).toReal + ε := by
        have hsum_ne : volume K + ENNReal.ofReal ε ≠ ∞ :=
          ENNReal.add_ne_top.mpr ⟨hK_lt.ne, ENNReal.ofReal_ne_top⟩
        calc (volume (deformedImage hΩ hb hp (y n))).toReal
            ≤ (volume (K) + ENNReal.ofReal ε).toReal :=
              ENNReal.toReal_mono hsum_ne ((measure_mono hsub).trans hV_lt.le)
          _ = (volume K).toReal + ε := by
              rw [ENNReal.toReal_add hK_lt.ne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le]
      exact (hcn n).trans hvol_le
    exact le_of_tendsto hdet hev
  by_contra! hgt
  set d := ∫ x in (Ω : Set E3), (deformationGradMat y₀ x).det
  have hmid := h_eps ((d - (volume K).toReal) / 2) (by linarith)
  linarith

/-- **Weak sequential closure of the Ciarlet–Nečas non-interpenetration inequality (`3 < p`)**:
if `y n ⇀ y₀` weakly in `W1pVec3 Ω p` on a bounded Lipschitz domain `Ω ⊆ E3` (`3 < p`), the
integrated Jacobian determinants converge, and each `y n` satisfies the Ciarlet–Nečas inequality,
then `y₀` satisfies the Ciarlet–Nečas inequality. -/
theorem ciarletNecas_of_tendsto_toWeakSpace {Ω : Opens E3} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    {L : ℝ≥0} (hΩ : (Ω : Set E3).IsLipschitzDomainWith L) (hb : IsBounded (Ω : Set E3))
    (hp : 3 < p) {y : ℕ → W1pVec3 Ω p} {y₀ : W1pVec3 Ω p}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (W1pVec3 Ω p) (y n)) atTop
      (𝓝 (toWeakSpace ℝ (W1pVec3 Ω p) y₀)))
    (hdet : Tendsto (fun n ↦ ∫ x in (Ω : Set E3), (deformationGradMat (y n) x).det) atTop
      (𝓝 (∫ x in (Ω : Set E3), (deformationGradMat y₀ x).det)))
    (hcn : ∀ n, ∫ x in (Ω : Set E3), (deformationGradMat (y n) x).det ≤
      (volume (deformedImage hΩ hb hp (y n))).toReal) :
    ∫ x in (Ω : Set E3), (deformationGradMat y₀ x).det ≤
      (volume (deformedImage hΩ hb hp y₀)).toReal :=
  ciarletNecas_of_tendstoUniformly hΩ hb hp
    (tendstoUniformly_morreyContRep_of_tendsto_toWeakSpace hΩ hb hp hweak) hdet hcn

end W1pVec3

end PaperLib.CalculusOfVariations
