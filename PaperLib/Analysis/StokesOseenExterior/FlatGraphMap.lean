/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesOseenExterior.StokesWeak
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import TauCeti.Analysis.PDE.EnergyForm.ChangeOfVariables
public import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Flattened Graph Diffeomorphisms, Bounded `C¹` Multipliers, and Flat Box Geometry

This module provides general Sobolev multiplication operators, boundary graph-flattening shear
diffeomorphisms, and upper half-space / cylindrical flat-box geometry:

1. **Bounded `C¹` multipliers on `W^{1,p}` and `W^{1,p}_0`**: `w1pC1SMul`, `w1pC1SMulL`,
   `w1pC1SMulW1p0L`, `mulBoundedLpL`, and zero-integral lemmas
   `integral_mul_inner_gradient_eq_zero_of_inner_gradient_zero` and
   `integral_mul_w1pPartialDerivL_eq_zero_of_deriv_zero` for products with directionally invariant
   `C¹` factors on bounded open sets.
2. **Graph-flattening shear diffeomorphisms**: `IsFlatGraphProfile`, `tangentialCoordCLM`,
   `flattenPhi`, `flattenPsi`, the graph slopes `flatSlope`, Jacobian matrix `flattenJacMatrix`
   (`det = 1`), `Wkp.IsChangeOfVariables 2`, the pulled-back principal matrix `flatPrincipal`,
   its bilinear form, uniform ellipticity, global Lipschitz continuity, and vertical translation
   invariance, stated under minimal regularity and derivative bounds together with dot-notation
   convenience lemmas on `IsFlatGraphProfile`.
3. **Upper half-space and flat box geometry**: `upperHalfSpace3`, `flatBox`, `flatBoxOpen`,
   convexity, `isStarShapedBall_flatBox`, positivity of volume, and tangential translation
   invariance of `upperHalfSpace3`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

noncomputable section

namespace PaperLib.Analysis.StokesOseenExterior

open TauCeti TauCeti.PDE
open Filter Function _root_.MeasureTheory Metric Set Real TopologicalSpace Matrix
open scoped ContDiff Distributions ENNReal NNReal Gradient InnerProductSpace Topology

attribute [local instance] W1p0.instNormedAddCommGroup

/-! ### Section 1: Bounded `C¹` Multiplication on `W^{1,p}` and `W^{1,p}_0` -/

section C1Multiplication

private lemma memLp_c1SMul_value {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {g : E → ℝ} (hg : ContDiff ℝ 1 g)
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hgM₀ : ∀ x ∈ Ω, |g x| ≤ M₀) (u : W1p μ Ω p) :
    MemLp (fun x ↦ g x • W1p.value u x) p (μ.restrict (Ω : Set E)) := by
  refine MemLp.of_le ((Lp.memLp (W1p.value u)).const_mul M₀)
    (hg.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable (W1p.value u))) ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  rw [smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hM₀]
  exact mul_le_mul_of_nonneg_right (hgM₀ x hx) (abs_nonneg _)

private lemma memLp_c1SMul_gradient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {g : E → ℝ}
    (hg : ContDiff ℝ 1 g) {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hgM₀ : ∀ x ∈ Ω, |g x| ≤ M₀) (hgM₁ : ∀ x ∈ Ω, ‖∇ g x‖ ≤ M₁) (u : W1p μ Ω p) :
    MemLp (fun x ↦ g x • W1p.gradient u x + W1p.value u x • ∇ g x) p
      (μ.restrict (Ω : Set E)) := by
  refine MemLp.add ?_ ?_
  · refine MemLp.of_le ((Lp.memLp (W1p.gradient u)).const_smul M₀)
      (hg.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable (W1p.gradient u))) ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [norm_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hM₀]
    exact mul_le_mul_of_nonneg_right (hgM₀ x hx) (norm_nonneg _)
  · have hsm : AEStronglyMeasurable (fun x ↦ W1p.value u x • ∇ g x)
        (μ.restrict (Ω : Set E)) :=
      (Lp.aestronglyMeasurable (W1p.value u)).smul
        (ContDiff.continuous_gradient hg one_ne_zero).aestronglyMeasurable
    refine MemLp.of_le ((Lp.memLp (W1p.value u)).const_mul M₁) hsm ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM₁, mul_comm M₁]
    exact mul_le_mul_of_nonneg_left (hgM₁ x hx) (abs_nonneg _)

/-- Multiplication of `u ∈ W^{1,p}(Ω)` by a `C¹` function `g` bounded on `Ω` with bounded
gradient on `Ω`. -/
public def w1pC1SMul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (g : E → ℝ) (hg : ContDiff ℝ 1 g) {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hgM₀ : ∀ x ∈ Ω, |g x| ≤ M₀) (hgM₁ : ∀ x ∈ Ω, ‖∇ g x‖ ≤ M₁) (u : W1p μ Ω p) :
    W1p μ Ω p :=
  W1p.mk ((memLp_c1SMul_value hg hM₀ hgM₀ u).toLp _)
    ((memLp_c1SMul_gradient hg hM₀ hM₁ hgM₀ hgM₁ u).toLp _)
    (by
      have hv := (memLp_c1SMul_value hg hM₀ hgM₀ u).coeFn_toLp
      have hgr := (memLp_c1SMul_gradient hg hM₀ hM₁ hgM₀ hgM₁ u).coeFn_toLp
      have hweak := (W1p.hasWeakFDerivOn u).contDiffOn_smul_of_ne_zero hg.contDiffOn one_ne_zero
      refine (hweak.congr_ae hv.symm).congr_ae_deriv (hgr.mono fun x hx ↦ ?_)
      ext v
      dsimp only
      rw [hx, innerSL_apply_apply, add_apply, smul_apply,
        innerSL_apply_apply, ContinuousLinearMap.smulRight_apply, inner_add_left,
        real_inner_smul_left, real_inner_smul_left, inner_gradient_left, smul_eq_mul, smul_eq_mul,
        mul_comm (W1p.value u x)])

/-- Almost-everywhere pointwise value of `w1pC1SMul`. -/
public theorem value_w1pC1SMul_ae {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {g : E → ℝ} (hg : ContDiff ℝ 1 g) {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hgM₀ : ∀ x ∈ Ω, |g x| ≤ M₀) (hgM₁ : ∀ x ∈ Ω, ‖∇ g x‖ ≤ M₁) (u : W1p μ Ω p) :
    W1p.value (w1pC1SMul g hg hM₀ hM₁ hgM₀ hgM₁ u) =ᵐ[μ.restrict (Ω : Set E)]
      fun x ↦ g x • W1p.value u x := by
  rw [w1pC1SMul, W1p.value_mk]; exact MemLp.coeFn_toLp _

/-- Almost-everywhere product-rule gradient of `w1pC1SMul`. -/
public theorem gradient_w1pC1SMul_ae {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {g : E → ℝ} (hg : ContDiff ℝ 1 g) {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hgM₀ : ∀ x ∈ Ω, |g x| ≤ M₀) (hgM₁ : ∀ x ∈ Ω, ‖∇ g x‖ ≤ M₁) (u : W1p μ Ω p) :
    W1p.gradient (w1pC1SMul g hg hM₀ hM₁ hgM₀ hgM₁ u) =ᵐ[μ.restrict (Ω : Set E)]
      fun x ↦ g x • W1p.gradient u x + W1p.value u x • ∇ g x := by
  rw [w1pC1SMul, W1p.gradient_mk]; exact MemLp.coeFn_toLp _

private lemma w1pC1SMul_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {g : E → ℝ} (hg : ContDiff ℝ 1 g) {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hgM₀ : ∀ x ∈ Ω, |g x| ≤ M₀) (hgM₁ : ∀ x ∈ Ω, ‖∇ g x‖ ≤ M₁) (u v : W1p μ Ω p) :
    w1pC1SMul g hg hM₀ hM₁ hgM₀ hgM₁ (u + v) =
      w1pC1SMul g hg hM₀ hM₁ hgM₀ hgM₁ u + w1pC1SMul g hg hM₀ hM₁ hgM₀ hgM₁ v := by
  have hval : ∀ a b : W1p μ Ω p, W1p.value (a + b) = W1p.value a + W1p.value b := fun a b ↦ by
    rw [← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply]
  refine W1p.ext_value (Lp.ext ?_)
  rw [hval]
  filter_upwards [value_w1pC1SMul_ae hg hM₀ hM₁ hgM₀ hgM₁ (u + v),
    value_w1pC1SMul_ae hg hM₀ hM₁ hgM₀ hgM₁ u, value_w1pC1SMul_ae hg hM₀ hM₁ hgM₀ hgM₁ v,
    Lp.coeFn_add (W1p.value (w1pC1SMul g hg hM₀ hM₁ hgM₀ hgM₁ u))
      (W1p.value (w1pC1SMul g hg hM₀ hM₁ hgM₀ hgM₁ v)),
    Lp.coeFn_add (W1p.value u) (W1p.value v)] with x h h1 h2 ha1 ha2
  simp only [h, h1, h2, ha1, ha2, hval u v, Pi.add_apply, smul_eq_mul]; ring

private lemma w1pC1SMul_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {g : E → ℝ} (hg : ContDiff ℝ 1 g) {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hgM₀ : ∀ x ∈ Ω, |g x| ≤ M₀) (hgM₁ : ∀ x ∈ Ω, ‖∇ g x‖ ≤ M₁) (c : ℝ) (u : W1p μ Ω p) :
    w1pC1SMul g hg hM₀ hM₁ hgM₀ hgM₁ (c • u) = c • w1pC1SMul g hg hM₀ hM₁ hgM₀ hgM₁ u := by
  have hval : ∀ (a : ℝ) (w : W1p μ Ω p), W1p.value (a • w) = a • W1p.value w := fun a w ↦ by
    rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]
  refine W1p.ext_value (Lp.ext ?_)
  rw [hval]
  filter_upwards [value_w1pC1SMul_ae hg hM₀ hM₁ hgM₀ hgM₁ (c • u),
    value_w1pC1SMul_ae hg hM₀ hM₁ hgM₀ hgM₁ u,
    Lp.coeFn_smul c (W1p.value (w1pC1SMul g hg hM₀ hM₁ hgM₀ hgM₁ u)),
    Lp.coeFn_smul c (W1p.value u)] with x h h1 hs1 hs2
  simp only [h, h1, hs1, hs2, hval c u, Pi.smul_apply, smul_eq_mul]; ring

/-- Sharp linear `W^{1,p}` norm bound `‖g • u‖ ≤ (M₀ + M₁) * ‖u‖` for `w1pC1SMul`. -/
public theorem norm_w1pC1SMul_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {g : E → ℝ} (hg : ContDiff ℝ 1 g) {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hgM₀ : ∀ x ∈ Ω, |g x| ≤ M₀) (hgM₁ : ∀ x ∈ Ω, ‖∇ g x‖ ≤ M₁) (u : W1p μ Ω p) :
    ‖w1pC1SMul g hg hM₀ hM₁ hgM₀ hgM₁ u‖ ≤ (M₀ + M₁) * ‖u‖ := by
  have hle : ‖(w1pC1SMul g hg hM₀ hM₁ hgM₀ hgM₁ u : Sobolev1JetLp μ Ω p)‖ ≤
      ‖(M₀ + M₁) • (u : Sobolev1JetLp μ Ω p)‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,
      W1p.norm_apply_sq_ae (w1pC1SMul g hg hM₀ hM₁ hgM₀ hgM₁ u), W1p.norm_apply_sq_ae u,
      value_w1pC1SMul_ae hg hM₀ hM₁ hgM₀ hgM₁ u, gradient_w1pC1SMul_ae hg hM₀ hM₁ hgM₀ hgM₁ u,
      Lp.coeFn_smul (M₀ + M₁) (u : Sobolev1JetLp μ Ω p)] with x hx hsq hsq' hv hgr hsm
    have ha : 0 ≤ ‖W1p.value u x‖ := norm_nonneg _
    have hb : 0 ≤ ‖W1p.gradient u x‖ := norm_nonneg _
    have h1 : ‖g x • W1p.value u x‖ ≤ M₀ * ‖W1p.value u x‖ := by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hgM₀ x hx) ha
    have h2 : ‖g x • W1p.gradient u x + W1p.value u x • ∇ g x‖ ≤
        M₀ * ‖W1p.gradient u x‖ + M₁ * ‖W1p.value u x‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hgM₀ x hx) hb
      · rw [norm_smul, mul_comm M₁]; exact mul_le_mul_of_nonneg_left (hgM₁ x hx) ha
    have hsqle : ‖(w1pC1SMul g hg hM₀ hM₁ hgM₀ hgM₁ u : Sobolev1JetLp μ Ω p) x‖ ^ 2 ≤
        ((M₀ + M₁) * ‖(u : Sobolev1JetLp μ Ω p) x‖) ^ 2 := by
      rw [hsq, hv, hgr, mul_pow, hsq']
      have hs1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hs2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      nlinarith [sq_nonneg (‖W1p.value u x‖ - ‖W1p.gradient u x‖),
        mul_nonneg (mul_nonneg hM₀ hM₁) (sq_nonneg (‖W1p.value u x‖ - ‖W1p.gradient u x‖)),
        mul_nonneg (mul_nonneg hM₀ hM₁) (mul_nonneg ha hb),
        sq_nonneg (M₁ * ‖W1p.gradient u x‖)]
    have hfin := Real.sqrt_le_sqrt hsqle
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hfin
    rw [hsm, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hfin
  calc ‖w1pC1SMul g hg hM₀ hM₁ hgM₀ hgM₁ u‖
      ≤ ‖(M₀ + M₁) • (u : Sobolev1JetLp μ Ω p)‖ := hle
    _ = (M₀ + M₁) * ‖u‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ M₀ + M₁)]; rfl

/-- Bounded `C¹` multiplication as a continuous linear map on `W^{1,p}(Ω)`. -/
public def w1pC1SMulL {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (g : E → ℝ) (hg : ContDiff ℝ 1 g) {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hgM₀ : ∀ x ∈ Ω, |g x| ≤ M₀) (hgM₁ : ∀ x ∈ Ω, ‖∇ g x‖ ≤ M₁) :
    W1p μ Ω p →L[ℝ] W1p μ Ω p :=
  LinearMap.mkContinuous
    { toFun := w1pC1SMul g hg hM₀ hM₁ hgM₀ hgM₁
      map_add' := w1pC1SMul_add hg hM₀ hM₁ hgM₀ hgM₁
      map_smul' := w1pC1SMul_smul hg hM₀ hM₁ hgM₀ hgM₁ }
    (M₀ + M₁) (norm_w1pC1SMul_le hg hM₀ hM₁ hgM₀ hgM₁)

/-- Application of `w1pC1SMulL` agrees with `w1pC1SMul`. -/
@[simp]
public theorem w1pC1SMulL_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {g : E → ℝ} (hg : ContDiff ℝ 1 g) {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hgM₀ : ∀ x ∈ Ω, |g x| ≤ M₀) (hgM₁ : ∀ x ∈ Ω, ‖∇ g x‖ ≤ M₁) (u : W1p μ Ω p) :
    w1pC1SMulL g hg hM₀ hM₁ hgM₀ hgM₁ u = w1pC1SMul g hg hM₀ hM₁ hgM₀ hgM₁ u := by
  rfl

/-- Bounded `C¹` multiplication preserves `W^{1,p}_0(Ω)` for `p ≠ ∞`. -/
public theorem w1pC1SMul_mem_w1p0Submodule {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {g : E → ℝ} (hg : ContDiff ℝ 1 g) {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hgM₀ : ∀ x ∈ Ω, |g x| ≤ M₀) (hgM₁ : ∀ x ∈ Ω, ‖∇ g x‖ ≤ M₁)
    {u : W1p μ Ω p} (hu : u ∈ w1p0Submodule μ Ω p) :
    w1pC1SMul g hg hM₀ hM₁ hgM₀ hgM₁ u ∈ w1p0Submodule μ Ω p := by
  have hcl : IsClosed (w1pC1SMulL g hg hM₀ hM₁ hgM₀ hgM₁ ⁻¹'
      (w1p0Submodule μ Ω p : Set (W1p μ Ω p))) :=
    (w1p0Submodule μ Ω p).isClosed.preimage (w1pC1SMulL g hg hM₀ hM₁ hgM₀ hgM₁).continuous
  refine w1p0Submodule_subset_of_isClosed hcl (fun φ ↦ ?_) hu
  refine W1p.mem_w1p0Submodule_of_isCompact hp φ.hasCompactSupport φ.tsupport_subset ?_
  filter_upwards [value_w1pC1SMul_ae hg hM₀ hM₁ hgM₀ hgM₁ (W1p.ofTestFunctionₗ μ Ω p φ),
    W1p.value_ofTestFunctionₗ_ae (mu := μ) (p := p) φ] with x h1 h2 hx
  rw [w1pC1SMulL_apply, h1, h2, image_eq_zero_of_notMem_tsupport hx, smul_zero]

/-- Bounded `C¹` multiplication on `W^{1,p}_0(Ω)` (`p ≠ ∞`) as a continuous linear operator. -/
public def w1pC1SMulW1p0L {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (g : E → ℝ) (hg : ContDiff ℝ 1 g) {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hgM₀ : ∀ x ∈ Ω, |g x| ≤ M₀) (hgM₁ : ∀ x ∈ Ω, ‖∇ g x‖ ≤ M₁) :
    W1p0 μ Ω p →L[ℝ] W1p0 μ Ω p :=
  ContinuousLinearMap.codRestrict
    ((w1pC1SMulL g hg hM₀ hM₁ hgM₀ hgM₁).comp (w1p0Submodule μ Ω p).toSubmodule.subtypeL)
    (w1p0Submodule μ Ω p).toSubmodule
    (fun u ↦ w1pC1SMul_mem_w1p0Submodule hp hg hM₀ hM₁ hgM₀ hgM₁ u.2)

/-- Coercion of `w1pC1SMulW1p0L` to `W1p μ Ω p`. -/
@[simp]
public theorem coe_w1pC1SMulW1p0L {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {g : E → ℝ} (hg : ContDiff ℝ 1 g) {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hgM₀ : ∀ x ∈ Ω, |g x| ≤ M₀) (hgM₁ : ∀ x ∈ Ω, ‖∇ g x‖ ≤ M₁) (u : W1p0 μ Ω p) :
    (w1pC1SMulW1p0L hp g hg hM₀ hM₁ hgM₀ hgM₁ u : W1p μ Ω p) =
      w1pC1SMul g hg hM₀ hM₁ hgM₀ hgM₁ (u : W1p μ Ω p) := by
  rfl

/-- Sharp linear `W^{1,p}_0` norm bound `‖g • u‖ ≤ (M₀ + M₁) * ‖u‖` for `w1pC1SMulW1p0L`. -/
public theorem norm_w1pC1SMulW1p0L_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {g : E → ℝ} (hg : ContDiff ℝ 1 g) {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hgM₀ : ∀ x ∈ Ω, |g x| ≤ M₀) (hgM₁ : ∀ x ∈ Ω, ‖∇ g x‖ ≤ M₁) (u : W1p0 μ Ω p) :
    ‖w1pC1SMulW1p0L hp g hg hM₀ hM₁ hgM₀ hgM₁ u‖ ≤ (M₀ + M₁) * ‖u‖ :=
  norm_w1pC1SMul_le hg hM₀ hM₁ hgM₀ hgM₁ (u : W1p μ Ω p)

private lemma memLp_mulBounded {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {μ : Measure E} {Ω : Opens E} {p : ℝ≥0∞} {g : E → ℝ}
    (hg : Continuous g) {M : ℝ} (hgM : ∀ x ∈ Ω, |g x| ≤ M)
    (f : Lp ℝ p (μ.restrict (Ω : Set E))) :
    MemLp (fun x ↦ g x * (f : E → ℝ) x) p (μ.restrict (Ω : Set E)) := by
  refine (Lp.memLp f).of_le_mul (c := M)
    (hg.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hgM x hx) (norm_nonneg _)

/-- Multiplication of an `L^p(Ω)` function by a continuous function `g` bounded on `Ω`, as a
continuous linear operator. -/
public def mulBoundedLpL {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {μ : Measure E} {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (g : E → ℝ) (hg : Continuous g) {M : ℝ} (hM : 0 ≤ M) (hgM : ∀ x ∈ Ω, |g x| ≤ M) :
    Lp ℝ p (μ.restrict (Ω : Set E)) →L[ℝ] Lp ℝ p (μ.restrict (Ω : Set E)) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_mulBounded hg hgM f).toLp _
      map_add' := fun f₁ f₂ ↦ by
        apply Lp.ext
        filter_upwards [(memLp_mulBounded hg hgM (f₁ + f₂)).coeFn_toLp,
          (memLp_mulBounded hg hgM f₁).coeFn_toLp, (memLp_mulBounded hg hgM f₂).coeFn_toLp,
          Lp.coeFn_add f₁ f₂,
          Lp.coeFn_add ((memLp_mulBounded hg hgM f₁).toLp _)
            ((memLp_mulBounded hg hgM f₂).toLp _)] with x h h1 h2 ha1 ha2
        rw [h, ha1, Pi.add_apply, ha2, Pi.add_apply, h1, h2]; ring
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [(memLp_mulBounded hg hgM (c • f)).coeFn_toLp,
          (memLp_mulBounded hg hgM f).coeFn_toLp, Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((memLp_mulBounded hg hgM f).toLp _)] with x h h1 hs1 hs2
        rw [RingHom.id_apply, h, hs1, Pi.smul_apply, hs2, Pi.smul_apply, h1, smul_eq_mul,
          smul_eq_mul]; ring }
    M fun f ↦ by
      have hle : ‖(memLp_mulBounded hg hgM f).toLp _‖ ≤ ‖M • f‖ := by
        refine Lp.norm_le_norm_of_ae_le ?_
        filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,
          (memLp_mulBounded hg hgM f).coeFn_toLp, Lp.coeFn_smul M f] with x hx h1 h2
        simp only [h1, h2, Pi.smul_apply, norm_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hM]
        exact mul_le_mul_of_nonneg_right (hgM x hx) (abs_nonneg _)
      exact hle.trans_eq (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hM])

/-- Almost-everywhere pointwise action of `mulBoundedLpL`. -/
public theorem mulBoundedLpL_apply_ae {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {μ : Measure E} {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {g : E → ℝ} (hg : Continuous g) {M : ℝ} (hM : 0 ≤ M) (hgM : ∀ x ∈ Ω, |g x| ≤ M)
    (f : Lp ℝ p (μ.restrict (Ω : Set E))) :
    (mulBoundedLpL g hg hM hgM f : E → ℝ) =ᵐ[μ.restrict (Ω : Set E)]
      fun x ↦ g x * (f : E → ℝ) x :=
  (memLp_mulBounded hg hgM f).coeFn_toLp

/-- `L^p` norm bound `‖mulBoundedLpL g ... f‖ ≤ M * ‖f‖`. -/
public theorem norm_mulBoundedLpL_apply_le {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {μ : Measure E} {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {g : E → ℝ} (hg : Continuous g) {M : ℝ} (hM : 0 ≤ M) (hgM : ∀ x ∈ Ω, |g x| ≤ M)
    (f : Lp ℝ p (μ.restrict (Ω : Set E))) :
    ‖mulBoundedLpL g hg hM hgM f‖ ≤ M * ‖f‖ :=
  (mulBoundedLpL g hg hM hgM).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ hM _) f

/-- If `g` is `C¹` and bounded with bounded gradient on a bounded open set `Ω`, and its directional
derivative along `e` vanishes on `Ω`, then `∫ x in Ω, g x * ⟪∇ w x, e⟫ ∂μ = 0` for every
`w ∈ W^{1,p}_0(Ω)` (`p ≠ ∞`). -/
public theorem integral_mul_inner_gradient_eq_zero_of_inner_gradient_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set E)) {g : E → ℝ} (hg : ContDiff ℝ 1 g)
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hgM₀ : ∀ x ∈ Ω, |g x| ≤ M₀) (hgM₁ : ∀ x ∈ Ω, ‖∇ g x‖ ≤ M₁)
    (e : E) (hge : ∀ x ∈ Ω, ⟪∇ g x, e⟫_ℝ = 0) (w : W1p0 μ Ω p) :
    ∫ x in (Ω : Set E), g x * ⟪W1p.gradient (w : W1p μ Ω p) x, e⟫_ℝ ∂μ = 0 := by
  let gw : W1p0 μ Ω p := w1pC1SMulW1p0L hp g hg hM₀ hM₁ hgM₀ hgM₁ w
  have hgw : (gw : W1p μ Ω p) = w1pC1SMul g hg hM₀ hM₁ hgM₀ hgM₁ (w : W1p μ Ω p) :=
    coe_w1pC1SMulW1p0L hp hg hM₀ hM₁ hgM₀ hgM₁ w
  have hgr_ae : W1p.gradient (gw : W1p μ Ω p) =ᵐ[μ.restrict (Ω : Set E)]
      fun x ↦ g x • W1p.gradient (w : W1p μ Ω p) x +
        W1p.value (w : W1p μ Ω p) x • ∇ g x := by
    rw [hgw]; exact gradient_w1pC1SMul_ae hg hM₀ hM₁ hgM₀ hgM₁ (w : W1p μ Ω p)
  have hae : (fun x ↦ g x * ⟪W1p.gradient (w : W1p μ Ω p) x, e⟫_ℝ)
      =ᵐ[μ.restrict (Ω : Set E)]
      fun x ↦ ⟪W1p.gradient (gw : W1p μ Ω p) x, e⟫_ℝ := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, hgr_ae] with x hx h2
    rw [h2, inner_add_left, real_inner_smul_left, real_inner_smul_left, hge x hx]
    ring
  rw [integral_congr_ae hae]
  exact W1p0.setIntegral_inner_gradient_eq_zero hΩ_bdd gw e

/-- If `g` is `C¹` and bounded with bounded gradient on a bounded open set `Ω ⊆ ℝⁿ`, and
`∂_j g = 0` on `Ω`, then for any `w ∈ W^{1,2}_0(Ω)` the product `g · ∂_j w` has integral zero on
`Ω`. -/
public theorem integral_mul_w1pPartialDerivL_eq_zero_of_deriv_zero {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 1 g) {M₀ M₁ : ℝ}
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hgM₀ : ∀ x ∈ Ω, |g x| ≤ M₀)
    (hgM₁ : ∀ x ∈ Ω, ‖∇ g x‖ ≤ M₁) (j : Fin n)
    (hgj : ∀ x ∈ Ω, ⟪∇ g x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = 0)
    (w : W1p0 volume Ω 2) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      g x * (w1pPartialDerivL (Ω := Ω) j (w : W1p volume Ω 2) :
        EuclideanSpace ℝ (Fin n) → ℝ) x = 0 := by
  have hae :
      (fun x ↦ g x * (w1pPartialDerivL (Ω := Ω) j (w : W1p volume Ω 2) :
        EuclideanSpace ℝ (Fin n) → ℝ) x)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ g x * ⟪W1p.gradient (w : W1p volume Ω 2) x,
        EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
    filter_upwards [w1pPartialDerivL_apply_ae (Ω := Ω) j (w : W1p volume Ω 2)] with x hx
    rw [hx]
  rw [integral_congr_ae hae]
  exact integral_mul_inner_gradient_eq_zero_of_inner_gradient_zero
    (by norm_num) hΩ_bdd hg hM₀ hM₁ hgM₀ hgM₁ (EuclideanSpace.single j (1 : ℝ)) hgj w

end C1Multiplication

/-! ### Section 2: Flattened Graph Diffeomorphism and Pullback Principal Matrix -/

section FlattenedDiffeo

/-- A `C^k` boundary graph profile `ψ : ℝ² → ℝ` whose derivatives through order `k` are globally
bounded by `M > 0`. -/
@[expose] public def IsFlatGraphProfile (k : ℕ) (M : ℝ)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  0 < M ∧ ContDiff ℝ k ψ ∧
    ∀ m ≤ k, ∀ y' : EuclideanSpace ℝ (Fin 2), ‖iteratedFDeriv ℝ m ψ y'‖ ≤ M

/-- The derivative bound constant `M` of a flat graph profile is strictly positive. -/
public theorem IsFlatGraphProfile.pos {k : ℕ} {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile k M ψ) : 0 < M := hψ.1

/-- A `C^k` flat graph profile is `ContDiff ℝ k`. -/
public theorem IsFlatGraphProfile.contDiff {k : ℕ} {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile k M ψ) : ContDiff ℝ k ψ := hψ.2.1

/-- Global uniform bound on the `m`-th iterated Fréchet derivative for `m ≤ k`. -/
public theorem IsFlatGraphProfile.deriv_le {k : ℕ} {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile k M ψ) (m : ℕ) (hm : m ≤ k) (y' : EuclideanSpace ℝ (Fin 2)) :
    ‖iteratedFDeriv ℝ m ψ y'‖ ≤ M := hψ.2.2 m hm y'

/-- Negation preserves `IsFlatGraphProfile k M`. -/
public theorem IsFlatGraphProfile.neg {k : ℕ} {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile k M ψ) : IsFlatGraphProfile k M (-ψ) :=
  ⟨hψ.pos, hψ.contDiff.neg, fun m hm y' ↦ by
    rw [iteratedFDeriv_neg, Pi.neg_apply, norm_neg]; exact hψ.deriv_le m hm y'⟩

/-- Downward monotonicity of `IsFlatGraphProfile` in the regularity order `k`. -/
public theorem IsFlatGraphProfile.of_le {k₁ k₂ : ℕ} {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hk : k₁ ≤ k₂) (hψ : IsFlatGraphProfile k₂ M ψ) : IsFlatGraphProfile k₁ M ψ :=
  ⟨hψ.pos, hψ.contDiff.of_le (by exact_mod_cast hk),
    fun m hm y' ↦ hψ.deriv_le m (hm.trans hk) y'⟩

/-- Tangential coordinate projection `ℝ³ →L[ℝ] ℝ²` as a continuous linear map of norm `≤ 1`. -/
public def tangentialCoordCLM : Euclid3 →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := tangentialCoord
      map_add' := fun x y ↦ tangentialCoord_add x y
      map_smul' := fun c x ↦ by ext i; simp [tangentialCoord_apply] }
    1 fun x ↦ by rw [one_mul]; exact norm_tangentialCoord_le x

/-- Pointwise evaluation of `tangentialCoordCLM`. -/
@[simp]
public theorem tangentialCoordCLM_apply (x : Euclid3) :
    tangentialCoordCLM x = tangentialCoord x := by
  rfl

/-- Operator norm bound `‖tangentialCoordCLM‖ ≤ 1`. -/
public theorem norm_tangentialCoordCLM_le : ‖tangentialCoordCLM‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The tangential projection kills vertical vectors `t • e₂`. -/
public theorem tangentialCoord_single_two (t : ℝ) :
    tangentialCoord (t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0 := by
  ext i
  have hi : (⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le 3 1)⟩ : Fin 3) ≠ 2 := by
    intro h; have := i.isLt; have := congrArg Fin.val h; dsimp at this; omega
  simp [tangentialCoord_apply, hi]

/-- The shear diffeomorphism `Φ_ψ(y) = y + ψ(y') e₂` mapping flattened coordinates in `{y₂ > 0}`
onto the epigraph `{x₂ > ψ(x')}`. -/
public def flattenPhi (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (y : Euclid3) : Euclid3 :=
  y + ψ (tangentialCoord y) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

/-- The inverse shear diffeomorphism `Ψ_ψ(x) = x - ψ(x') e₂` mapping the epigraph `{x₂ > ψ(x')}`
onto flattened coordinates in `{y₂ > 0}`. -/
public def flattenPsi (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : Euclid3) : Euclid3 :=
  x - ψ (tangentialCoord x) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

/-- `flattenPsi ψ` equals `flattenPhi (-ψ)`. -/
public theorem flattenPsi_eq_flattenPhi_neg (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    flattenPsi ψ = flattenPhi (-ψ) := by
  funext x; simp [flattenPsi, flattenPhi, sub_eq_add_neg]

/-- `flattenPhi ψ` preserves tangential coordinates. -/
@[simp]
public theorem tangentialCoord_flattenPhi (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (y : Euclid3) :
    tangentialCoord (flattenPhi ψ y) = tangentialCoord y := by
  rw [flattenPhi, tangentialCoord_add, tangentialCoord_single_two, add_zero]

/-- `flattenPsi ψ` preserves tangential coordinates. -/
@[simp]
public theorem tangentialCoord_flattenPsi (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : Euclid3) :
    tangentialCoord (flattenPsi ψ x) = tangentialCoord x := by
  rw [flattenPsi_eq_flattenPhi_neg, tangentialCoord_flattenPhi]

/-- Vertical coordinate of `flattenPhi ψ y`. -/
@[simp]
public theorem flattenPhi_apply_two (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (y : Euclid3) :
    flattenPhi ψ y 2 = y 2 + ψ (tangentialCoord y) := by
  simp [flattenPhi]

/-- Vertical coordinate of `flattenPsi ψ x`. -/
@[simp]
public theorem flattenPsi_apply_two (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : Euclid3) :
    flattenPsi ψ x 2 = x 2 - ψ (tangentialCoord x) := by
  simp [flattenPsi]

/-- `flattenPsi ψ` is a left inverse to `flattenPhi ψ`. -/
@[simp]
public theorem flattenPsi_flattenPhi (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (y : Euclid3) :
    flattenPsi ψ (flattenPhi ψ y) = y := by
  simp [flattenPsi, flattenPhi, tangentialCoord_add, tangentialCoord_single_two]

/-- `flattenPhi ψ` is a left inverse to `flattenPsi ψ`. -/
@[simp]
public theorem flattenPhi_flattenPsi (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : Euclid3) :
    flattenPhi ψ (flattenPsi ψ x) = x := by
  rw [flattenPhi, tangentialCoord_flattenPsi, flattenPsi, sub_add_cancel]

/-- Injectivity of `flattenPhi ψ`. -/
public theorem flattenPhi_injective (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    Function.Injective (flattenPhi ψ) :=
  Function.LeftInverse.injective (flattenPsi_flattenPhi ψ)

/-- Injectivity of `flattenPsi ψ`. -/
public theorem flattenPsi_injective (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    Function.Injective (flattenPsi ψ) :=
  Function.LeftInverse.injective (flattenPhi_flattenPsi ψ)

/-- The `j`-th slope `g_j(y) = ∂_j ψ(y')` (`j = 0, 1`) lifted to `ℝ³` (independent of `y₂`). -/
@[expose] public def flatSlope (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (j : Fin 2) (y : Euclid3) : ℝ :=
  fderiv ℝ ψ (tangentialCoord y) (EuclideanSpace.basisFun (Fin 2) ℝ j)

/-- A `C^{k+1}` profile `ψ` has `C^k` lifted slopes `flatSlope ψ j`. -/
public theorem contDiff_flatSlope {k : ℕ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : ContDiff ℝ (k + 1 : ℕ) ψ) (j : Fin 2) : ContDiff ℝ k (flatSlope ψ j) := by
  have h1 : ContDiff ℝ k (fderiv ℝ ψ) :=
    hψ.fderiv_right (m := k) (by push_cast; rfl)
  have h2 : ContDiff ℝ k (fun y : Euclid3 ↦ fderiv ℝ ψ (tangentialCoordCLM y)) :=
    h1.comp tangentialCoordCLM.contDiff
  exact h2.clm_apply contDiff_const

/-- Uniform pointwise bound on `flatSlope ψ j` from a bound on `‖fderiv ℝ ψ‖`. -/
public theorem abs_flatSlope_le {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hbd : ∀ y', ‖fderiv ℝ ψ y'‖ ≤ M) (j : Fin 2) (y : Euclid3) : |flatSlope ψ j y| ≤ M := by
  rw [flatSlope, ← Real.norm_eq_abs]
  calc ‖fderiv ℝ ψ (tangentialCoord y) (EuclideanSpace.basisFun (Fin 2) ℝ j)‖
      ≤ ‖fderiv ℝ ψ (tangentialCoord y)‖ * ‖EuclideanSpace.basisFun (Fin 2) ℝ j‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ ψ (tangentialCoord y)‖ := by
        rw [(EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 j, mul_one]
    _ ≤ M := hbd (tangentialCoord y)

/-- Fréchet derivative of `flatSlope ψ j` for a `C²` profile `ψ`. -/
public theorem fderiv_flatSlope_apply {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (j : Fin 2) (y v : Euclid3) :
    fderiv ℝ (flatSlope ψ j) y v =
      fderiv ℝ (fderiv ℝ ψ) (tangentialCoord y) (tangentialCoord v)
        (EuclideanSpace.basisFun (Fin 2) ℝ j) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ ψ) (tangentialCoordCLM y) :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) _
  let ev : (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 2) ℝ j)
  have heq : flatSlope ψ j = ev ∘ (fderiv ℝ ψ ∘ tangentialCoordCLM) := rfl
  rw [heq, fderiv_comp y ev.differentiableAt (hd.comp y tangentialCoordCLM.differentiableAt),
    ev.fderiv, fderiv_comp y hd tangentialCoordCLM.differentiableAt, tangentialCoordCLM.fderiv]
  rfl

/-- Gradient bound on `flatSlope ψ j` from a uniform `C²` Hessian bound on `ψ`. -/
public theorem norm_gradient_flatSlope_le {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : ContDiff ℝ 2 ψ) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ y', ‖iteratedFDeriv ℝ 2 ψ y'‖ ≤ M) (j : Fin 2) (y : Euclid3) :
    ‖∇ (flatSlope ψ j) y‖ ≤ M := by
  have h1 : ‖∇ (flatSlope ψ j) y‖ = ‖fderiv ℝ (flatSlope ψ j) y‖ := by
    rw [gradient, LinearIsometryEquiv.norm_map]
  rw [h1]
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun v ↦ ?_
  rw [fderiv_flatSlope_apply hψ j y v]
  calc ‖fderiv ℝ (fderiv ℝ ψ) (tangentialCoord y) (tangentialCoord v)
          (EuclideanSpace.basisFun (Fin 2) ℝ j)‖
      ≤ ‖fderiv ℝ (fderiv ℝ ψ) (tangentialCoord y) (tangentialCoord v)‖ *
          ‖EuclideanSpace.basisFun (Fin 2) ℝ j‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ (fderiv ℝ ψ) (tangentialCoord y) (tangentialCoord v)‖ := by
        rw [(EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 j, mul_one]
    _ ≤ ‖fderiv ℝ (fderiv ℝ ψ) (tangentialCoord y)‖ * ‖tangentialCoord v‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ M * ‖v‖ := by
        have h2 : ‖fderiv ℝ (fderiv ℝ ψ) (tangentialCoord y)‖ =
            ‖iteratedFDeriv ℝ 2 ψ (tangentialCoord y)‖ := by
          rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
        rw [h2]
        exact mul_le_mul (hbd _) (norm_tangentialCoord_le v) (norm_nonneg _) hM

/-- Global Lipschitz continuity of `flatSlope ψ j` from a uniform `C²` Hessian bound on `ψ`. -/
public theorem lipschitzWith_flatSlope {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : ContDiff ℝ 2 ψ) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ y', ‖iteratedFDeriv ℝ 2 ψ y'‖ ≤ M) (j : Fin 2) :
    LipschitzWith (⟨M, hM⟩ : ℝ≥0) (flatSlope ψ j) := by
  refine lipschitzWith_of_nnNorm_fderiv_le
    ((contDiff_flatSlope (k := 1) hψ j).differentiable one_ne_zero) fun y ↦ ?_
  have h1 : ‖fderiv ℝ (flatSlope ψ j) y‖ = ‖∇ (flatSlope ψ j) y‖ := by
    rw [gradient, LinearIsometryEquiv.norm_map]
  change (‖fderiv ℝ (flatSlope ψ j) y‖₊ : ℝ) ≤ M
  rw [coe_nnNorm, h1]
  exact norm_gradient_flatSlope_le hψ hM hbd j y

/-- `flatSlope ψ j` is invariant under vertical translations. -/
public theorem flatSlope_add_single_two (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (j : Fin 2)
    (y : Euclid3) (t : ℝ) :
    flatSlope ψ j (y + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = flatSlope ψ j y := by
  simp [flatSlope, tangentialCoord_add, tangentialCoord_single_two]

/-- The vertical derivative `∂₂ (flatSlope ψ j)` vanishes identically for `C²` profiles `ψ`. -/
public theorem gradient_flatSlope_inner_single_two {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (j : Fin 2) (y : Euclid3) :
    ⟪∇ (flatSlope ψ j) y, EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟫_ℝ = 0 := by
  rw [inner_gradient_left, fderiv_flatSlope_apply hψ j y]
  have h0 : tangentialCoord (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0 := by
    simpa using tangentialCoord_single_two 1
  rw [h0, map_zero, zero_apply]

/-- `flattenPhi ψ` inherits `ContDiff ℝ k` regularity from `ψ`. -/
public theorem contDiff_flattenPhi {k : WithTop ℕ∞} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : ContDiff ℝ k ψ) : ContDiff ℝ k (flattenPhi ψ) :=
  contDiff_id.add ((hψ.comp tangentialCoordCLM.contDiff).smul contDiff_const)

/-- `flattenPsi ψ` inherits `ContDiff ℝ k` regularity from `ψ`. -/
public theorem contDiff_flattenPsi {k : WithTop ℕ∞} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : ContDiff ℝ k ψ) : ContDiff ℝ k (flattenPsi ψ) := by
  rw [flattenPsi_eq_flattenPhi_neg]; exact contDiff_flattenPhi hψ.neg

/-- `flattenPhi ψ` is a proper map whenever `ψ` is continuous. -/
public theorem isProperMap_flattenPhi {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : Continuous ψ) : IsProperMap (flattenPhi ψ) := by
  let e : Euclid3 ≃ₜ Euclid3 :=
    { toFun := flattenPhi ψ
      invFun := flattenPsi ψ
      left_inv := flattenPsi_flattenPhi ψ
      right_inv := flattenPhi_flattenPsi ψ
      continuous_toFun :=
        continuous_id.add ((hψ.comp tangentialCoordCLM.continuous).smul continuous_const)
      continuous_invFun :=
        continuous_id.sub ((hψ.comp tangentialCoordCLM.continuous).smul continuous_const) }
  exact e.isProperMap

/-- `flattenPsi ψ` is a proper map whenever `ψ` is continuous. -/
public theorem isProperMap_flattenPsi {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : Continuous ψ) : IsProperMap (flattenPsi ψ) := by
  rw [flattenPsi_eq_flattenPhi_neg]; exact isProperMap_flattenPhi hψ.neg

/-- The shear Jacobian matrix `M(y) = [[1, 0, 0], [0, 1, 0], [g₀(y), g₁(y), 1]]` of
`flattenPhi ψ`. -/
@[expose] public def flattenJacMatrix (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (y : Euclid3) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1
    else if i = 2 ∧ j = 0 then flatSlope ψ 0 y
    else if i = 2 ∧ j = 1 then flatSlope ψ 1 y
    else 0

/-- Matrix representation of `fderiv ℝ (flattenPhi ψ) y` for a differentiable profile `ψ`. -/
public theorem fderiv_flattenPhi_eq_toEuclideanCLM {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : Differentiable ℝ ψ) (y : Euclid3) :
    fderiv ℝ (flattenPhi ψ) y = toEuclideanCLM (𝕜 := ℝ) (flattenJacMatrix ψ y) := by
  have hψd : DifferentiableAt ℝ ψ (tangentialCoord y) := hψ _
  have hcomp : HasFDerivAt (fun z : Euclid3 ↦ ψ (tangentialCoordCLM z))
      ((fderiv ℝ ψ (tangentialCoord y)).comp tangentialCoordCLM) y :=
    hψd.hasFDerivAt.comp y tangentialCoordCLM.hasFDerivAt
  have hsm : HasFDerivAt
      (fun z : Euclid3 ↦ ψ (tangentialCoordCLM z) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      (((fderiv ℝ ψ (tangentialCoord y)).comp tangentialCoordCLM).smulRight
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) y :=
    hcomp.smul_const _
  have hfd : fderiv ℝ (flattenPhi ψ) y =
      ContinuousLinearMap.id ℝ Euclid3 +
        ((fderiv ℝ ψ (tangentialCoord y)).comp tangentialCoordCLM).smulRight
          (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) :=
    ((hasFDerivAt_id y).add hsm).fderiv
  rw [hfd]
  ext v i
  have htv : tangentialCoord v =
      v 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0 + v 1 • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext k; fin_cases k <;> simp [tangentialCoord_apply, EuclideanSpace.basisFun_apply]
  rw [toEuclideanCLM_apply_apply, Fin.sum_univ_three]
  fin_cases i
  · simp [flattenJacMatrix]
  · simp [flattenJacMatrix]
  · change (ContinuousLinearMap.id ℝ Euclid3 v +
        ((fderiv ℝ ψ (tangentialCoord y)).comp tangentialCoordCLM) v •
          EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 =
      flattenJacMatrix ψ y 2 0 * v 0 + flattenJacMatrix ψ y 2 1 * v 1 +
        flattenJacMatrix ψ y 2 2 * v 2
    simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
      tangentialCoordCLM_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
      ↓reduceIte, smul_eq_mul, mul_one, flattenJacMatrix, Matrix.of_apply,
      Fin.reduceEq, and_true, and_false]
    rw [htv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp only [flatSlope]; ring

/-- `flattenPhi ψ` is volume-preserving: `det DΦ_ψ(y) = 1`. -/
public theorem det_fderiv_flattenPhi {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : Differentiable ℝ ψ) (y : Euclid3) :
    (fderiv ℝ (flattenPhi ψ) y).det = 1 := by
  rw [fderiv_flattenPhi_eq_toEuclideanCLM hψ y, det_toEuclideanCLM, Matrix.det_fin_three]
  simp [flattenJacMatrix]

/-- `flattenPsi ψ` is volume-preserving: `det DΨ_ψ(x) = 1`. -/
public theorem det_fderiv_flattenPsi {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : Differentiable ℝ ψ) (x : Euclid3) :
    (fderiv ℝ (flattenPsi ψ) x).det = 1 := by
  rw [flattenPsi_eq_flattenPhi_neg]; exact det_fderiv_flattenPhi hψ.neg x

/-- Operator norm bound `‖DΦ_ψ(y)‖ ≤ 1 + M` from a uniform bound on `‖Dψ‖`. -/
public theorem norm_fderiv_flattenPhi_le {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : Differentiable ℝ ψ) {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ y', ‖fderiv ℝ ψ y'‖ ≤ M)
    (y : Euclid3) :
    ‖fderiv ℝ (flattenPhi ψ) y‖ ≤ 1 + M := by
  have hψd : DifferentiableAt ℝ ψ (tangentialCoord y) := hψ _
  have hfd : fderiv ℝ (flattenPhi ψ) y =
      ContinuousLinearMap.id ℝ Euclid3 +
        ((fderiv ℝ ψ (tangentialCoord y)).comp tangentialCoordCLM).smulRight
          (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) :=
    ((hasFDerivAt_id y).add
      ((hψd.hasFDerivAt.comp y tangentialCoordCLM.hasFDerivAt).smul_const _)).fderiv
  rw [hfd]
  refine (norm_add_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le ?_)
  rw [ContinuousLinearMap.norm_smulRight_apply]
  have he2 : ‖EuclideanSpace.single (2 : Fin 3) (1 : ℝ)‖ = 1 := by
    rw [PiLp.norm_single, norm_one]
  rw [he2, mul_one]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  calc ‖fderiv ℝ ψ (tangentialCoord y)‖ * ‖tangentialCoordCLM‖
      ≤ M * 1 := mul_le_mul (hbd _) norm_tangentialCoordCLM_le (norm_nonneg _) hM
    _ = M := mul_one M

/-- Operator norm bound `‖DΨ_ψ(x)‖ ≤ 1 + M` from a uniform bound on `‖Dψ‖`. -/
public theorem norm_fderiv_flattenPsi_le {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : Differentiable ℝ ψ) {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ y', ‖fderiv ℝ ψ y'‖ ≤ M)
    (x : Euclid3) :
    ‖fderiv ℝ (flattenPsi ψ) x‖ ≤ 1 + M := by
  rw [flattenPsi_eq_flattenPhi_neg]
  exact norm_fderiv_flattenPhi_le hψ.neg hM
    (fun y' ↦ by rw [fderiv_neg, norm_neg]; exact hbd y') x

/-- Second-derivative norm bound `‖D²Φ_ψ(y)‖ ≤ M` from a uniform bound on `‖D²ψ‖`. -/
public theorem norm_iteratedFDeriv_two_flattenPhi_le {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : ContDiff ℝ 2 ψ) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ y', ‖iteratedFDeriv ℝ 2 ψ y'‖ ≤ M) (y : Euclid3) :
    ‖iteratedFDeriv ℝ 2 (flattenPhi ψ) y‖ ≤ M := by
  have hsub : flattenPhi ψ = id +
      fun z : Euclid3 ↦ (ContinuousLinearMap.toSpanSingleton ℝ
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) (ψ (tangentialCoordCLM z)) := by
    funext z; simp [flattenPhi]
  rw [hsub]
  have hcd2 : ContDiff ℝ 2 (fun z : Euclid3 ↦ (ContinuousLinearMap.toSpanSingleton ℝ
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) (ψ (tangentialCoordCLM z))) :=
    (ContinuousLinearMap.toSpanSingleton ℝ _).contDiff.comp
      (hψ.comp tangentialCoordCLM.contDiff)
  rw [iteratedFDeriv_add_apply (contDiff_id.contDiffAt) hcd2.contDiffAt]
  have hid2 : iteratedFDeriv ℝ 2 (id : Euclid3 → Euclid3) y = 0 := by
    rw [← norm_eq_zero, ← norm_iteratedFDeriv_fderiv]
    have hf : fderiv ℝ (id : Euclid3 → Euclid3) = fun _ ↦ ContinuousLinearMap.id ℝ Euclid3 :=
      funext fun _ ↦ fderiv_fun_id
    rw [hf, iteratedFDeriv_const_of_ne one_ne_zero, Pi.zero_apply, norm_zero]
  rw [hid2, zero_add]
  let L : ℝ →L[ℝ] Euclid3 :=
    ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  have hLnorm : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t ↦ ?_
    simp [L, norm_smul, PiLp.norm_single]
  have h1 : iteratedFDeriv ℝ 2 (fun z ↦ L (ψ (tangentialCoordCLM z))) y =
      L.compContinuousMultilinearMap
        ((iteratedFDeriv ℝ 2 ψ (tangentialCoordCLM y)).compContinuousLinearMap
          (fun _ ↦ tangentialCoordCLM)) := by
    have hcomp1 : iteratedFDeriv ℝ 2 (L ∘ (fun z ↦ ψ (tangentialCoordCLM z))) y =
        L.compContinuousMultilinearMap
          (iteratedFDeriv ℝ 2 (fun z ↦ ψ (tangentialCoordCLM z)) y) :=
      L.iteratedFDeriv_comp_left (hψ.comp tangentialCoordCLM.contDiff).contDiffAt le_rfl
    have hcomp2 : iteratedFDeriv ℝ 2 (ψ ∘ tangentialCoordCLM) y =
        (iteratedFDeriv ℝ 2 ψ (tangentialCoordCLM y)).compContinuousLinearMap
          (fun _ ↦ tangentialCoordCLM) :=
      tangentialCoordCLM.iteratedFDeriv_comp_right hψ y le_rfl
    exact hcomp1.trans (congrArg L.compContinuousMultilinearMap hcomp2)
  rw [h1]
  refine (L.norm_compContinuousMultilinearMap_le _).trans ?_
  refine (mul_le_mul_of_nonneg_left
    ((iteratedFDeriv ℝ 2 ψ (tangentialCoordCLM y)).norm_compContinuousLinearMap_le _)
    (norm_nonneg _)).trans ?_
  have hprod : ∏ _i : Fin 2, ‖tangentialCoordCLM‖ ≤ 1 := by
    simp only [Fin.prod_univ_two]
    nlinarith [norm_tangentialCoordCLM_le, norm_nonneg tangentialCoordCLM]
  calc ‖L‖ * (‖iteratedFDeriv ℝ 2 ψ (tangentialCoordCLM y)‖ * ∏ _i : Fin 2, ‖tangentialCoordCLM‖)
      ≤ 1 * (M * 1) := by
        refine mul_le_mul hLnorm
          (mul_le_mul (hbd _) hprod (by positivity) hM)
          (by positivity) zero_le_one
    _ = M := by ring

/-- `flattenPhi ψ` is a `W^{2,p}` change of variables with constants `(1 + M, 1)` on any mapped
pair of open sets `U → V`. -/
public theorem isChangeOfVariables_two_flattenPhi {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : ContDiff ℝ 2 ψ) {M : ℝ} (hM : 0 ≤ M)
    (hbd1 : ∀ y', ‖fderiv ℝ ψ y'‖ ≤ M) (hbd2 : ∀ y', ‖iteratedFDeriv ℝ 2 ψ y'‖ ≤ M)
    {U V : Opens Euclid3} (hmaps : MapsTo (flattenPhi ψ) U V) :
    Wkp.IsChangeOfVariables 2 U V (flattenPhi ψ) (1 + M) 1 where
  contDiffOn := (contDiff_flattenPhi hψ).contDiffOn
  differentiableOn := ((contDiff_flattenPhi hψ).differentiable (by norm_num)).differentiableOn
  injOn := (flattenPhi_injective ψ).injOn
  mapsTo := hmaps
  norm_iteratedFDeriv_le i hi1 hi2 y _ := by
    have : i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl
    · rw [norm_iteratedFDeriv_one]
      exact norm_fderiv_flattenPhi_le (hψ.differentiable (by norm_num)) hM hbd1 y
    · exact (norm_iteratedFDeriv_two_flattenPhi_le hψ hM hbd2 y).trans (by linarith)
  pos := one_pos
  le_abs_det y _ := by
    rw [det_fderiv_flattenPhi (hψ.differentiable (by norm_num)) y, abs_one]

/-- `flattenPsi ψ` is a `W^{2,p}` change of variables with constants `(1 + M, 1)` on any mapped
pair of open sets `V → U`. -/
public theorem isChangeOfVariables_two_flattenPsi {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : ContDiff ℝ 2 ψ) {M : ℝ} (hM : 0 ≤ M)
    (hbd1 : ∀ y', ‖fderiv ℝ ψ y'‖ ≤ M) (hbd2 : ∀ y', ‖iteratedFDeriv ℝ 2 ψ y'‖ ≤ M)
    {V U : Opens Euclid3} (hmaps : MapsTo (flattenPsi ψ) V U) :
    Wkp.IsChangeOfVariables 2 V U (flattenPsi ψ) (1 + M) 1 := by
  rw [flattenPsi_eq_flattenPhi_neg] at hmaps ⊢
  exact isChangeOfVariables_two_flattenPhi (ψ := -ψ) hψ.neg hM
    (fun y' ↦ by rw [fderiv_neg, norm_neg]; exact hbd1 y')
    (fun y' ↦ by rw [iteratedFDeriv_neg, Pi.neg_apply, norm_neg]; exact hbd2 y') hmaps

/-- The pulled-back principal matrix `a_ψ(y) = pullbackPrincipal (flattenPhi ψ) 1 y`. -/
public def flatPrincipal (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (y : Euclid3) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  pullbackPrincipal (flattenPhi ψ) (fun _ ↦ 1) y

private lemma flattenJacMatrix_mul_neg (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (y : Euclid3) :
    flattenJacMatrix ψ y * flattenJacMatrix (-ψ) y = 1 := by
  have hneg : ∀ j : Fin 2, flatSlope (-ψ) j y = -flatSlope ψ j y := fun j ↦ by
    simp [flatSlope, fderiv_neg]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [flattenJacMatrix, hneg]

private lemma flattenJacMatrix_inv (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (y : Euclid3) :
    (flattenJacMatrix ψ y)⁻¹ = flattenJacMatrix (-ψ) y :=
  Matrix.inv_eq_right_inv (flattenJacMatrix_mul_neg ψ y)

/-- Explicit matrix factorization `flatPrincipal ψ y = M(-ψ, y) M(-ψ, y)ᵀ`. -/
public theorem flatPrincipal_apply {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : Differentiable ℝ ψ) (y : Euclid3) :
    flatPrincipal ψ y =
      flattenJacMatrix (-ψ) y * (flattenJacMatrix (-ψ) y)ᵀ := by
  rw [flatPrincipal, pullbackPrincipal_apply, det_fderiv_flattenPhi hψ y, abs_one, one_smul,
    fderiv_flattenPhi_eq_toEuclideanCLM hψ y, StarAlgEquiv.symm_apply_apply,
    flattenJacMatrix_inv, Matrix.mul_one]

/-- Explicit bilinear form formula for `flatPrincipal ψ y`. -/
public theorem matrixBilinearForm_flatPrincipal {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : Differentiable ℝ ψ) (y η ξ : Euclid3) :
    matrixBilinearForm (flatPrincipal ψ y) η ξ =
      (η 0 - flatSlope ψ 0 y * η 2) * (ξ 0 - flatSlope ψ 0 y * ξ 2) +
      (η 1 - flatSlope ψ 1 y * η 2) * (ξ 1 - flatSlope ψ 1 y * ξ 2) +
      η 2 * ξ 2 := by
  have hneg : ∀ j : Fin 2, flatSlope (-ψ) j y = -flatSlope ψ j y := fun j ↦ by
    simp [flatSlope, fderiv_neg]
  rw [matrixBilinearForm_apply, flatPrincipal_apply hψ y]
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_three, flattenJacMatrix, Matrix.of_apply, hneg, Fin.isValue, Fin.reduceEq,
    and_true, and_false, ↓reduceIte]
  ring

/-- Symmetry of the bilinear form induced by `flatPrincipal ψ y`. -/
public theorem flatPrincipal_symm {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : Differentiable ℝ ψ) (y η ξ : Euclid3) :
    matrixBilinearForm (flatPrincipal ψ y) η ξ = matrixBilinearForm (flatPrincipal ψ y) ξ η := by
  rw [matrixBilinearForm_flatPrincipal hψ, matrixBilinearForm_flatPrincipal hψ]; ring

/-- Vertical translation invariance of `flatPrincipal ψ`. -/
public theorem flatPrincipal_add_single_two {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : Differentiable ℝ ψ) (y : Euclid3) (t : ℝ) :
    flatPrincipal ψ (y + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = flatPrincipal ψ y := by
  rw [flatPrincipal_apply hψ, flatPrincipal_apply hψ]
  congr 1 <;> [skip; congr 1] <;>
  · ext i j; simp [flattenJacMatrix, flatSlope_add_single_two]

/-- The `(0, 0)` entry of `flatPrincipal ψ y` is `1`. -/
public theorem flatPrincipal_entry_00 {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : Differentiable ℝ ψ) (y : Euclid3) : flatPrincipal ψ y 0 0 = 1 := by
  rw [flatPrincipal_apply hψ]; simp [Matrix.mul_apply, flattenJacMatrix]

/-- The `(0, 1)` entry of `flatPrincipal ψ y` is `0`. -/
public theorem flatPrincipal_entry_01 {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : Differentiable ℝ ψ) (y : Euclid3) : flatPrincipal ψ y 0 1 = 0 := by
  rw [flatPrincipal_apply hψ]; simp [Matrix.mul_apply, flattenJacMatrix]

/-- The `(0, 2)` entry of `flatPrincipal ψ y` is `-flatSlope ψ 0 y`. -/
public theorem flatPrincipal_entry_02 {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : Differentiable ℝ ψ) (y : Euclid3) :
    flatPrincipal ψ y 0 2 = -flatSlope ψ 0 y := by
  rw [flatPrincipal_apply hψ]
  simp [Matrix.mul_apply, Fin.sum_univ_three, flattenJacMatrix, flatSlope, fderiv_neg]

/-- The `(1, 0)` entry of `flatPrincipal ψ y` is `0`. -/
public theorem flatPrincipal_entry_10 {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : Differentiable ℝ ψ) (y : Euclid3) : flatPrincipal ψ y 1 0 = 0 := by
  rw [flatPrincipal_apply hψ]; simp [Matrix.mul_apply, flattenJacMatrix]

/-- The `(1, 1)` entry of `flatPrincipal ψ y` is `1`. -/
public theorem flatPrincipal_entry_11 {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : Differentiable ℝ ψ) (y : Euclid3) : flatPrincipal ψ y 1 1 = 1 := by
  rw [flatPrincipal_apply hψ]; simp [Matrix.mul_apply, flattenJacMatrix]

/-- The `(1, 2)` entry of `flatPrincipal ψ y` is `-flatSlope ψ 1 y`. -/
public theorem flatPrincipal_entry_12 {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : Differentiable ℝ ψ) (y : Euclid3) :
    flatPrincipal ψ y 1 2 = -flatSlope ψ 1 y := by
  rw [flatPrincipal_apply hψ]
  simp [Matrix.mul_apply, Fin.sum_univ_three, flattenJacMatrix, flatSlope, fderiv_neg]

/-- The `(2, 0)` entry of `flatPrincipal ψ y` is `-flatSlope ψ 0 y`. -/
public theorem flatPrincipal_entry_20 {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : Differentiable ℝ ψ) (y : Euclid3) :
    flatPrincipal ψ y 2 0 = -flatSlope ψ 0 y := by
  rw [flatPrincipal_apply hψ]
  simp [Matrix.mul_apply, flattenJacMatrix, flatSlope, fderiv_neg]

/-- The `(2, 1)` entry of `flatPrincipal ψ y` is `-flatSlope ψ 1 y`. -/
public theorem flatPrincipal_entry_21 {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : Differentiable ℝ ψ) (y : Euclid3) :
    flatPrincipal ψ y 2 1 = -flatSlope ψ 1 y := by
  rw [flatPrincipal_apply hψ]
  simp [Matrix.mul_apply, flattenJacMatrix, flatSlope, fderiv_neg]

/-- The `(2, 2)` entry of `flatPrincipal ψ y` is `1 + g₀(y)² + g₁(y)²`. -/
public theorem flatPrincipal_entry_22 {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : Differentiable ℝ ψ) (y : Euclid3) :
    flatPrincipal ψ y 2 2 = 1 + flatSlope ψ 0 y ^ 2 + flatSlope ψ 1 y ^ 2 := by
  rw [flatPrincipal_apply hψ]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, flattenJacMatrix,
    Matrix.of_apply, flatSlope, fderiv_neg, neg_apply, Fin.isValue, Fin.reduceEq, and_true,
    and_false, ↓reduceIte]
  ring

/-- Global uniform ellipticity of `flatPrincipal ψ` on all of `ℝ³`. -/
public theorem uniformlyEllipticOn_flatPrincipal {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : Differentiable ℝ ψ) {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ y', ‖fderiv ℝ ψ y'‖ ≤ M) :
    UniformlyEllipticOn univ (flatPrincipal ψ) (1 / (1 + M) ^ 2) ((1 + M) ^ 5) := by
  have hdiff_phi : Differentiable ℝ (flattenPhi ψ) :=
    differentiable_id.add ((hψ.comp tangentialCoordCLM.differentiable).smul_const _)
  have hdiff_psi : Differentiable ℝ (flattenPsi ψ) := by
    rw [flattenPsi_eq_flattenPhi_neg]
    exact differentiable_id.add ((hψ.neg.comp tangentialCoordCLM.differentiable).smul_const _)
  have h1 := (uniformlyEllipticOn_const_one_one (n := Fin 3) univ).pullbackPrincipal
    (Φ := flattenPhi ψ) (L := 1 + M) (L' := 1 + M) (c := 1)
    (mapsTo_univ _ _) univ_nonempty
    (fun y _ ↦ norm_fderiv_flattenPhi_le hψ hM hbd y)
    (fun y _ v ↦ by
      have hinv : fderiv ℝ (flattenPsi ψ) (flattenPhi ψ y) (fderiv ℝ (flattenPhi ψ) y v) = v := by
        have hcomp := fderiv_comp y (hdiff_psi (flattenPhi ψ y)) (hdiff_phi y)
        have hid : flattenPsi ψ ∘ flattenPhi ψ = fun z ↦ z := funext (flattenPsi_flattenPhi ψ)
        rw [hid, fderiv_fun_id] at hcomp
        have := congrArg (fun T : Euclid3 →L[ℝ] Euclid3 ↦ T v) hcomp.symm
        simpa [ContinuousLinearMap.comp_apply] using this
      calc ‖v‖ = ‖fderiv ℝ (flattenPsi ψ) (flattenPhi ψ y) (fderiv ℝ (flattenPhi ψ) y v)‖ := by
            rw [hinv]
        _ ≤ ‖fderiv ℝ (flattenPsi ψ) (flattenPhi ψ y)‖ * ‖fderiv ℝ (flattenPhi ψ) y v‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (1 + M) * ‖fderiv ℝ (flattenPhi ψ) y v‖ :=
            mul_le_mul_of_nonneg_right (norm_fderiv_flattenPsi_le hψ hM hbd _) (norm_nonneg _))
    one_pos (fun y _ ↦ by rw [det_fderiv_flattenPhi hψ y, abs_one])
  have hc1 : (1 : ℝ) * 1 / (1 + M) ^ 2 = 1 / (1 + M) ^ 2 := by ring
  have hc2 : (1 + M) ^ Fintype.card (Fin 3) * (1 + M) ^ 2 * 1 = (1 + M) ^ 5 := by
    simp only [Fintype.card_fin]; ring
  rw [hc1, hc2] at h1
  exact h1

/-- Global Lipschitz constant `4M + 4M²` for `y ↦ matrixBilinearForm (flatPrincipal ψ y)`. -/
@[expose] public def flatPrincipalLipConst (M : ℝ) (hM : 0 ≤ M) : ℝ≥0 :=
  ⟨4 * M + 4 * M ^ 2, by positivity⟩

/-- Global Lipschitz continuity of `y ↦ matrixBilinearForm (flatPrincipal ψ y)`. -/
public theorem lipschitzWith_matrixBilinearForm_flatPrincipal {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : ContDiff ℝ 2 ψ) {M : ℝ} (hM : 0 ≤ M)
    (hbd1 : ∀ y', ‖fderiv ℝ ψ y'‖ ≤ M) (hbd2 : ∀ y', ‖iteratedFDeriv ℝ 2 ψ y'‖ ≤ M) :
    LipschitzWith (flatPrincipalLipConst M hM)
      (fun y ↦ matrixBilinearForm (flatPrincipal ψ y)) := by
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hKnn : (0 : ℝ) ≤ (flatPrincipalLipConst M hM : ℝ) := (flatPrincipalLipConst M hM).2
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ ↦ ?_
  simp only [sub_apply, Real.norm_eq_abs]
  have hdj : ∀ j : Fin 2, |flatSlope ψ j x - flatSlope ψ j y| ≤ M * ‖x - y‖ := fun j ↦ by
    have h := (lipschitzWith_flatSlope hψ hM hbd2 j).dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs] at h
    exact h
  have hg0 : |flatSlope ψ 0 x - flatSlope ψ 0 y| ≤ M * ‖x - y‖ := hdj 0
  have hg1 : |flatSlope ψ 1 x - flatSlope ψ 1 y| ≤ M * ‖x - y‖ := hdj 1
  have hsq : ∀ j : Fin 2, |flatSlope ψ j x ^ 2 - flatSlope ψ j y ^ 2| ≤ 2 * M ^ 2 * ‖x - y‖ := by
    intro j
    have hdiff : flatSlope ψ j x ^ 2 - flatSlope ψ j y ^ 2 =
        (flatSlope ψ j x - flatSlope ψ j y) * (flatSlope ψ j x + flatSlope ψ j y) := by ring
    rw [hdiff, abs_mul]
    have hsum : |flatSlope ψ j x + flatSlope ψ j y| ≤ 2 * M :=
      (abs_add_le _ _).trans (by linarith [abs_flatSlope_le hbd1 j x, abs_flatSlope_le hbd1 j y])
    calc |flatSlope ψ j x - flatSlope ψ j y| * |flatSlope ψ j x + flatSlope ψ j y|
        ≤ (M * ‖x - y‖) * (2 * M) :=
          mul_le_mul (hdj j) hsum (abs_nonneg _) (mul_nonneg hM (norm_nonneg _))
      _ = 2 * M ^ 2 * ‖x - y‖ := by ring
  have hdiff : matrixBilinearForm (flatPrincipal ψ x) η ξ -
      matrixBilinearForm (flatPrincipal ψ y) η ξ =
      -(flatSlope ψ 0 x - flatSlope ψ 0 y) * (η 0 * ξ 2 + η 2 * ξ 0) -
      (flatSlope ψ 1 x - flatSlope ψ 1 y) * (η 1 * ξ 2 + η 2 * ξ 1) +
      ((flatSlope ψ 0 x ^ 2 - flatSlope ψ 0 y ^ 2) +
        (flatSlope ψ 1 x ^ 2 - flatSlope ψ 1 y ^ 2)) * (η 2 * ξ 2) := by
    rw [matrixBilinearForm_flatPrincipal hψd, matrixBilinearForm_flatPrincipal hψd]; ring
  rw [hdiff]
  have hη : ∀ i : Fin 3, |η i| ≤ ‖η‖ := fun i ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le η i
  have hξ : ∀ i : Fin 3, |ξ i| ≤ ‖ξ‖ := fun i ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i
  have hpair : ∀ i j : Fin 3, |η i * ξ j| ≤ ‖η‖ * ‖ξ‖ := fun i j ↦ by
    rw [abs_mul]; exact mul_le_mul (hη i) (hξ j) (abs_nonneg _) (norm_nonneg _)
  have hsum2 : ∀ i : Fin 3, |η i * ξ 2 + η 2 * ξ i| ≤ 2 * (‖η‖ * ‖ξ‖) := fun i ↦
    (abs_add_le _ _).trans (by linarith [hpair i 2, hpair 2 i])
  have h1 : |-(flatSlope ψ 0 x - flatSlope ψ 0 y) * (η 0 * ξ 2 + η 2 * ξ 0)| ≤
      2 * M * ‖x - y‖ * ‖η‖ * ‖ξ‖ := by
    rw [abs_mul, abs_neg]
    calc |flatSlope ψ 0 x - flatSlope ψ 0 y| * |η 0 * ξ 2 + η 2 * ξ 0|
        ≤ (M * ‖x - y‖) * (2 * (‖η‖ * ‖ξ‖)) :=
          mul_le_mul hg0 (hsum2 0) (abs_nonneg _) (mul_nonneg hM (norm_nonneg _))
      _ = 2 * M * ‖x - y‖ * ‖η‖ * ‖ξ‖ := by ring
  have h2 : |(flatSlope ψ 1 x - flatSlope ψ 1 y) * (η 1 * ξ 2 + η 2 * ξ 1)| ≤
      2 * M * ‖x - y‖ * ‖η‖ * ‖ξ‖ := by
    rw [abs_mul]
    calc |flatSlope ψ 1 x - flatSlope ψ 1 y| * |η 1 * ξ 2 + η 2 * ξ 1|
        ≤ (M * ‖x - y‖) * (2 * (‖η‖ * ‖ξ‖)) :=
          mul_le_mul hg1 (hsum2 1) (abs_nonneg _) (mul_nonneg hM (norm_nonneg _))
      _ = 2 * M * ‖x - y‖ * ‖η‖ * ‖ξ‖ := by ring
  have h3 : |((flatSlope ψ 0 x ^ 2 - flatSlope ψ 0 y ^ 2) +
      (flatSlope ψ 1 x ^ 2 - flatSlope ψ 1 y ^ 2)) * (η 2 * ξ 2)| ≤
      4 * M ^ 2 * ‖x - y‖ * ‖η‖ * ‖ξ‖ := by
    rw [abs_mul]
    have hadd : |(flatSlope ψ 0 x ^ 2 - flatSlope ψ 0 y ^ 2) +
        (flatSlope ψ 1 x ^ 2 - flatSlope ψ 1 y ^ 2)| ≤ 4 * M ^ 2 * ‖x - y‖ :=
      (abs_add_le _ _).trans (by linarith [hsq 0, hsq 1])
    calc |(flatSlope ψ 0 x ^ 2 - flatSlope ψ 0 y ^ 2) +
            (flatSlope ψ 1 x ^ 2 - flatSlope ψ 1 y ^ 2)| * |η 2 * ξ 2|
        ≤ (4 * M ^ 2 * ‖x - y‖) * (‖η‖ * ‖ξ‖) :=
          mul_le_mul hadd (hpair 2 2) (abs_nonneg _) (by positivity)
      _ = 4 * M ^ 2 * ‖x - y‖ * ‖η‖ * ‖ξ‖ := by ring
  have htri : |-(flatSlope ψ 0 x - flatSlope ψ 0 y) * (η 0 * ξ 2 + η 2 * ξ 0) -
      (flatSlope ψ 1 x - flatSlope ψ 1 y) * (η 1 * ξ 2 + η 2 * ξ 1) +
      ((flatSlope ψ 0 x ^ 2 - flatSlope ψ 0 y ^ 2) +
        (flatSlope ψ 1 x ^ 2 - flatSlope ψ 1 y ^ 2)) * (η 2 * ξ 2)| ≤
      |-(flatSlope ψ 0 x - flatSlope ψ 0 y) * (η 0 * ξ 2 + η 2 * ξ 0)| +
      |(flatSlope ψ 1 x - flatSlope ψ 1 y) * (η 1 * ξ 2 + η 2 * ξ 1)| +
      |((flatSlope ψ 0 x ^ 2 - flatSlope ψ 0 y ^ 2) +
        (flatSlope ψ 1 x ^ 2 - flatSlope ψ 1 y ^ 2)) * (η 2 * ξ 2)| :=
    (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  have hKval : (flatPrincipalLipConst M hM : ℝ) = 4 * M + 4 * M ^ 2 := rfl
  rw [hKval]
  linarith [htri, h1, h2, h3]

/-- Uniform operator-norm bound `‖matrixBilinearForm (flatPrincipal ψ y)‖ ≤ (1 + M) ^ 5`. -/
public theorem norm_matrixBilinearForm_flatPrincipal_le {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : Differentiable ℝ ψ) {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ y', ‖fderiv ℝ ψ y'‖ ≤ M)
    (y : Euclid3) :
    ‖matrixBilinearForm (flatPrincipal ψ y)‖ ≤ (1 + M) ^ 5 := by
  have hE := uniformlyEllipticOn_flatPrincipal hψ hM hbd
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ ↦ ?_
  rw [Real.norm_eq_abs, matrixBilinearForm_apply]
  exact hE.upper_bound (mem_univ y) η ξ

/-- The energy integrand induced by `flatPrincipal ψ` belongs to `L^∞(Ω)`. -/
public theorem memLp_energyIntegrand_flatPrincipal {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : ContDiff ℝ 2 ψ) {M : ℝ} (hM : 0 ≤ M)
    (hbd1 : ∀ y', ‖fderiv ℝ ψ y'‖ ≤ M) (hbd2 : ∀ y', ‖iteratedFDeriv ℝ 2 ψ y'‖ ≤ M)
    (Ω : Opens Euclid3) :
    MemLp (fun x ↦ energyIntegrand (flatPrincipal ψ x) 0 0) ⊤
      (volume.restrict (Ω : Set Euclid3)) := by
  have hE := uniformlyEllipticOn_flatPrincipal (hψ.differentiable (by norm_num)) hM hbd1
  have hK := lipschitzWith_matrixBilinearForm_flatPrincipal hψ hM hbd1 hbd2
  let : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin 3) (Fin 3) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin 3 → Fin 3 → ℝ))
  have hmeas : AEStronglyMeasurable (flatPrincipal ψ) (volume.restrict (Ω : Set Euclid3)) :=
    (continuous_of_continuous_matrixBilinearForm hK.continuous).aestronglyMeasurable
  exact memLp_energyIntegrand_of_bounds (beta := 0) (gamma := 0) hE.upper_nonneg hmeas
    aestronglyMeasurable_const aestronglyMeasurable_const
    (fun x _ ↦ hE.upper_bound (mem_univ x)) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

/-! #### Dot-notation convenience lemmas on `IsFlatGraphProfile` -/

private lemma IsFlatGraphProfile.fderiv_le {k : ℕ} {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile k M ψ) (hk : 1 ≤ k) (y' : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ ψ y'‖ ≤ M := by
  rw [← norm_iteratedFDeriv_one]; exact hψ.deriv_le 1 hk y'

private lemma IsFlatGraphProfile.differentiable {k : ℕ} {M : ℝ}
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : IsFlatGraphProfile k M ψ) (hk : 1 ≤ k) :
    Differentiable ℝ ψ :=
  (hψ.contDiff.of_le (by exact_mod_cast hk)).differentiable one_ne_zero

/-- Dot-notation wrapper for `contDiff_flatSlope` on `IsFlatGraphProfile k M ψ` (`1 ≤ k`). -/
public theorem IsFlatGraphProfile.contDiff_flatSlope {k : ℕ} {M : ℝ}
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : IsFlatGraphProfile k M ψ) (hk : 1 ≤ k)
    (j : Fin 2) : ContDiff ℝ (k - 1 : ℕ) (flatSlope ψ j) :=
  StokesOseenExterior.contDiff_flatSlope
    (by have h : k - 1 + 1 = k := Nat.sub_add_cancel hk; rw [h]; exact hψ.contDiff) j

/-- Dot-notation wrapper for `abs_flatSlope_le` on `IsFlatGraphProfile k M ψ` (`1 ≤ k`). -/
public theorem IsFlatGraphProfile.abs_flatSlope_le {k : ℕ} {M : ℝ}
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : IsFlatGraphProfile k M ψ) (hk : 1 ≤ k)
    (j : Fin 2) (y : Euclid3) : |flatSlope ψ j y| ≤ M :=
  StokesOseenExterior.abs_flatSlope_le (hψ.fderiv_le hk) j y

/-- Dot-notation wrapper for `norm_gradient_flatSlope_le` on `IsFlatGraphProfile k M ψ`
(`2 ≤ k`). -/
public theorem IsFlatGraphProfile.norm_gradient_flatSlope_le {k : ℕ} {M : ℝ}
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : IsFlatGraphProfile k M ψ) (hk : 2 ≤ k)
    (j : Fin 2) (y : Euclid3) : ‖∇ (flatSlope ψ j) y‖ ≤ M :=
  StokesOseenExterior.norm_gradient_flatSlope_le
    (hψ.contDiff.of_le (by exact_mod_cast hk)) hψ.pos.le (hψ.deriv_le 2 hk) j y

/-- Dot-notation wrapper for `lipschitzWith_flatSlope` on `IsFlatGraphProfile k M ψ`
(`2 ≤ k`). -/
public theorem IsFlatGraphProfile.lipschitzWith_flatSlope {k : ℕ} {M : ℝ}
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : IsFlatGraphProfile k M ψ) (hk : 2 ≤ k)
    (j : Fin 2) : LipschitzWith (⟨M, hψ.pos.le⟩ : ℝ≥0) (flatSlope ψ j) :=
  StokesOseenExterior.lipschitzWith_flatSlope
    (hψ.contDiff.of_le (by exact_mod_cast hk)) hψ.pos.le (hψ.deriv_le 2 hk) j

/-- Dot-notation wrapper for `isChangeOfVariables_two_flattenPhi` on `IsFlatGraphProfile k M ψ`
(`2 ≤ k`). -/
public theorem IsFlatGraphProfile.isChangeOfVariables_two_flattenPhi {k : ℕ} {M : ℝ}
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : IsFlatGraphProfile k M ψ) (hk : 2 ≤ k)
    {U V : Opens Euclid3} (hmaps : MapsTo (flattenPhi ψ) U V) :
    Wkp.IsChangeOfVariables 2 U V (flattenPhi ψ) (1 + M) 1 :=
  StokesOseenExterior.isChangeOfVariables_two_flattenPhi
    (hψ.contDiff.of_le (by exact_mod_cast hk)) hψ.pos.le
    (hψ.fderiv_le (by omega)) (hψ.deriv_le 2 hk) hmaps

/-- Dot-notation wrapper for `isChangeOfVariables_two_flattenPsi` on `IsFlatGraphProfile k M ψ`
(`2 ≤ k`). -/
public theorem IsFlatGraphProfile.isChangeOfVariables_two_flattenPsi {k : ℕ} {M : ℝ}
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : IsFlatGraphProfile k M ψ) (hk : 2 ≤ k)
    {V U : Opens Euclid3} (hmaps : MapsTo (flattenPsi ψ) V U) :
    Wkp.IsChangeOfVariables 2 V U (flattenPsi ψ) (1 + M) 1 :=
  StokesOseenExterior.isChangeOfVariables_two_flattenPsi
    (hψ.contDiff.of_le (by exact_mod_cast hk)) hψ.pos.le
    (hψ.fderiv_le (by omega)) (hψ.deriv_le 2 hk) hmaps

/-- Dot-notation wrapper for `uniformlyEllipticOn_flatPrincipal` on `IsFlatGraphProfile k M ψ`
(`1 ≤ k`). -/
public theorem IsFlatGraphProfile.uniformlyEllipticOn_flatPrincipal {k : ℕ} {M : ℝ}
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : IsFlatGraphProfile k M ψ) (hk : 1 ≤ k) :
    UniformlyEllipticOn univ (flatPrincipal ψ) (1 / (1 + M) ^ 2) ((1 + M) ^ 5) :=
  StokesOseenExterior.uniformlyEllipticOn_flatPrincipal
    (hψ.differentiable hk) hψ.pos.le (hψ.fderiv_le hk)

/-- Dot-notation wrapper for `lipschitzWith_matrixBilinearForm_flatPrincipal` on
`IsFlatGraphProfile k M ψ` (`2 ≤ k`). -/
public theorem IsFlatGraphProfile.lipschitzWith_matrixBilinearForm_flatPrincipal {k : ℕ} {M : ℝ}
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : IsFlatGraphProfile k M ψ) (hk : 2 ≤ k) :
    LipschitzWith (flatPrincipalLipConst M hψ.pos.le)
      (fun y ↦ matrixBilinearForm (flatPrincipal ψ y)) :=
  StokesOseenExterior.lipschitzWith_matrixBilinearForm_flatPrincipal
    (hψ.contDiff.of_le (by exact_mod_cast hk)) hψ.pos.le
    (hψ.fderiv_le (by omega)) (hψ.deriv_le 2 hk)

/-- Dot-notation wrapper for `norm_matrixBilinearForm_flatPrincipal_le` on
`IsFlatGraphProfile k M ψ` (`1 ≤ k`). -/
public theorem IsFlatGraphProfile.norm_matrixBilinearForm_flatPrincipal_le {k : ℕ} {M : ℝ}
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : IsFlatGraphProfile k M ψ) (hk : 1 ≤ k)
    (y : Euclid3) :
    ‖matrixBilinearForm (flatPrincipal ψ y)‖ ≤ (1 + M) ^ 5 :=
  StokesOseenExterior.norm_matrixBilinearForm_flatPrincipal_le
    (hψ.differentiable hk) hψ.pos.le (hψ.fderiv_le hk) y

/-- Dot-notation wrapper for `memLp_energyIntegrand_flatPrincipal` on `IsFlatGraphProfile k M ψ`
(`2 ≤ k`). -/
public theorem IsFlatGraphProfile.memLp_energyIntegrand_flatPrincipal {k : ℕ} {M : ℝ}
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : IsFlatGraphProfile k M ψ) (hk : 2 ≤ k)
    (Ω : Opens Euclid3) :
    MemLp (fun x ↦ energyIntegrand (flatPrincipal ψ x) 0 0) ⊤
      (volume.restrict (Ω : Set Euclid3)) :=
  StokesOseenExterior.memLp_energyIntegrand_flatPrincipal
    (hψ.contDiff.of_le (by exact_mod_cast hk)) hψ.pos.le
    (hψ.fderiv_le (by omega)) (hψ.deriv_le 2 hk) Ω

end FlattenedDiffeo

/-! ### Section 3: Upper Half-Space and Flat Box Geometry -/

section FlatBoxGeometry

/-- The open upper half-space `{y ∈ ℝ³ | 0 < y 2}`. -/
@[expose] public def upperHalfSpace3 : Opens Euclid3 :=
  ⟨{y : Euclid3 | 0 < y 2}, isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3)).continuous⟩

/-- Membership characterization for `upperHalfSpace3`. -/
@[simp]
public theorem mem_upperHalfSpace3 {y : Euclid3} : y ∈ upperHalfSpace3 ↔ 0 < y 2 := by
  rfl

/-- `upperHalfSpace3` coincides as a set with `euclideanUpperHalfSpace 3`. -/
public theorem coe_upperHalfSpace3_eq_euclideanUpperHalfSpace :
    (upperHalfSpace3 : Set Euclid3) = euclideanUpperHalfSpace 3 := by
  ext y
  rw [SetLike.mem_coe, mem_upperHalfSpace3, mem_euclideanUpperHalfSpace,
    verticalCoord_apply_of_pos (by omega)]
  rfl

/-- The open cylindrical half-box `Q(r) = {y ∈ ℝ³ | ‖y'‖ < r ∧ 0 < y₂ < r}`. -/
@[expose] public def flatBox (r : ℝ) : Set Euclid3 :=
  {y : Euclid3 | ‖tangentialCoord y‖ < r ∧ 0 < y 2 ∧ y 2 < r}

/-- Membership characterization for `flatBox r`. -/
@[simp]
public theorem mem_flatBox {r : ℝ} {y : Euclid3} :
    y ∈ flatBox r ↔ ‖tangentialCoord y‖ < r ∧ 0 < y 2 ∧ y 2 < r := by
  rfl

/-- Every cylindrical half-box `flatBox r` is open. -/
public theorem isOpen_flatBox (r : ℝ) : IsOpen (flatBox r) :=
  (isOpen_lt tangentialCoordCLM.continuous.norm continuous_const).inter
    ((isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3)).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (2 : Fin 3)).continuous continuous_const))

/-- `flatBox r` as an `Opens Euclid3`. -/
@[expose] public def flatBoxOpen (r : ℝ) : Opens Euclid3 := ⟨flatBox r, isOpen_flatBox r⟩

/-- Coercion of `flatBoxOpen r` to `Set Euclid3`. -/
@[simp]
public theorem coe_flatBoxOpen (r : ℝ) : (flatBoxOpen r : Set Euclid3) = flatBox r := by
  rfl

/-- `flatBox r` is contained in `upperHalfSpace3`. -/
public theorem flatBox_subset_upperHalfSpace3 (r : ℝ) :
    flatBox r ⊆ (upperHalfSpace3 : Set Euclid3) :=
  fun _ hy ↦ hy.2.1

/-- `flatBoxOpen r` is an open subset of `upperHalfSpace3`. -/
public theorem flatBoxOpen_le_upperHalfSpace3 (r : ℝ) : flatBoxOpen r ≤ upperHalfSpace3 :=
  flatBox_subset_upperHalfSpace3 r

/-- Monotonicity of `flatBox` in the radius `r`. -/
public theorem flatBox_mono {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) : flatBox r₁ ⊆ flatBox r₂ :=
  fun _ hy ↦ ⟨hy.1.trans_le h, hy.2.1, hy.2.2.trans_le h⟩

/-- Monotonicity of `flatBoxOpen` in the radius `r`. -/
public theorem flatBoxOpen_mono {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) : flatBoxOpen r₁ ≤ flatBoxOpen r₂ :=
  flatBox_mono h

/-- `flatBox r` is contained in the open ball `B(0, 2r)` for `r > 0`. -/
public theorem flatBox_subset_ball {r : ℝ} (hr : 0 < r) : flatBox r ⊆ ball 0 (2 * r) := by
  intro y hy
  rw [mem_ball_zero_iff]
  have hsq : ‖y‖ ^ 2 = ‖tangentialCoord y‖ ^ 2 + (y 2) ^ 2 := by
    have h := norm_sq_euclideanSplitJoin (n := 3) (by omega) (tangentialCoord y) (verticalCoord y)
    rwa [euclideanSplitJoin_tangentialCoord_verticalCoord,
      verticalCoord_apply_of_pos (by omega)] at h
  have h1 : ‖tangentialCoord y‖ ^ 2 < r ^ 2 :=
    sq_lt_sq' (by linarith [norm_nonneg (tangentialCoord y)]) hy.1
  have h2 : (y 2) ^ 2 < r ^ 2 := sq_lt_sq' (by linarith [hy.2.1]) hy.2.2
  have hlt : ‖y‖ ^ 2 < (2 * r) ^ 2 := by nlinarith
  nlinarith [norm_nonneg y]

/-- Every cylindrical half-box `flatBox r` is bounded. -/
public theorem isBounded_flatBox (r : ℝ) : Bornology.IsBounded (flatBox r) := by
  by_cases hr : 0 < r
  · exact isBounded_ball.subset (flatBox_subset_ball hr)
  · have hem : flatBox r = ∅ := by
      ext y; simp only [mem_flatBox, mem_empty_iff_false, iff_false]
      intro h; linarith [h.2.1, h.2.2]
    rw [hem]; exact Bornology.isBounded_empty

/-- Every cylindrical half-box `flatBox r` is convex. -/
public theorem convex_flatBox (r : ℝ) : Convex ℝ (flatBox r) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_, ?_⟩
  · have ht : tangentialCoord (a • x + b • y) = a • tangentialCoord x + b • tangentialCoord y := by
      simpa only [tangentialCoordCLM_apply] using
        (map_add tangentialCoordCLM (a • x) (b • y)).trans (by simp [map_smul])
    rw [ht]
    calc ‖a • tangentialCoord x + b • tangentialCoord y‖
        ≤ ‖a • tangentialCoord x‖ + ‖b • tangentialCoord y‖ := norm_add_le _ _
      _ = a * ‖tangentialCoord x‖ + b * ‖tangentialCoord y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ < a * r + b * r := by
          rcases eq_or_lt_of_le ha with rfl | ha'
          · have hb1 : b = 1 := by linarith
            subst hb1; simp [hy.1]
          · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx.1 ha')
              (mul_le_mul_of_nonneg_left hy.1.le hb)
      _ = r := by rw [← add_mul, hab, one_mul]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hy.2.1
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx.2.1) (mul_nonneg hb hy.2.1.le)
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hy.2.2
    · calc a * x 2 + b * y 2 < a * r + b * r :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx.2.2 ha')
              (mul_le_mul_of_nonneg_left hy.2.2.le hb)
        _ = r := by rw [← add_mul, hab, one_mul]

/-- Every flat box `flatBox r` (`r > 0`) is star-shaped with respect to an inner ball. -/
public theorem isStarShapedBall_flatBox {r : ℝ} (hr : 0 < r) :
    IsStarShapedBall (flatBox r) ((r / 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      (r / 4) (2 * r) := by
  let x₀ : Euclid3 := (r / 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  refine isStarShapedBall_of_convex (isOpen_flatBox r) (convex_flatBox r) (by positivity)
    (by linarith) ?_ ?_
  · intro y hy
    rw [mem_ball, dist_eq_norm] at hy
    have htan : ‖tangentialCoord y‖ < r := by
      have h1 : tangentialCoord (y - x₀) = tangentialCoord y := by
        rw [sub_eq_add_neg, tangentialCoord_add]
        have hneg : tangentialCoord (-x₀) = 0 := by
          simpa [x₀, neg_smul] using tangentialCoord_single_two (-(r / 2))
        rw [hneg, add_zero]
      rw [← h1]
      exact (norm_tangentialCoord_le (y - x₀)).trans_lt (hy.trans (by linarith))
    have hv : |y 2 - r / 2| < r / 4 := by
      have h1 : (y - x₀) 2 = y 2 - r / 2 := by simp [x₀]
      rw [← h1]
      have hle : |(y - x₀) 2| ≤ ‖y - x₀‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - x₀) 2
      exact hle.trans_lt hy
    rw [abs_lt] at hv
    exact ⟨htan, by linarith, by linarith⟩
  · intro y hy
    rw [mem_ball, dist_eq_norm]
    have hsq : ‖y - x₀‖ ^ 2 = ‖tangentialCoord y‖ ^ 2 + (y 2 - r / 2) ^ 2 := by
      have h := norm_sq_euclideanSplitJoin (n := 3) (by omega) (tangentialCoord (y - x₀))
        (verticalCoord (y - x₀))
      rw [euclideanSplitJoin_tangentialCoord_verticalCoord,
        verticalCoord_apply_of_pos (by omega)] at h
      have htan : tangentialCoord (y - x₀) = tangentialCoord y := by
        rw [sub_eq_add_neg, tangentialCoord_add]
        have hneg : tangentialCoord (-x₀) = 0 := by
          simpa [x₀, neg_smul] using tangentialCoord_single_two (-(r / 2))
        rw [hneg, add_zero]
      have hv : (y - x₀) ⟨3 - 1, by omega⟩ = y 2 - r / 2 := by
        change (y - x₀) 2 = y 2 - r / 2; simp [x₀]
      rw [htan, hv] at h; exact h
    have h1 : ‖tangentialCoord y‖ ^ 2 < r ^ 2 :=
      sq_lt_sq' (by linarith [norm_nonneg (tangentialCoord y)]) hy.1
    have h2 : (y 2 - r / 2) ^ 2 < (r / 2) ^ 2 := by
      nlinarith [hy.2.1, hy.2.2]
    have hlt : ‖y - x₀‖ ^ 2 < (2 * r) ^ 2 := by nlinarith
    nlinarith [norm_nonneg (y - x₀)]

/-- Every cylindrical half-box `flatBox r` (`r > 0`) has strictly positive Lebesgue volume. -/
public theorem volume_flatBox_pos {r : ℝ} (hr : 0 < r) : 0 < volume (flatBox r) := by
  have hsub : ball ((r / 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (r / 4) ⊆ flatBox r :=
    (isStarShapedBall_iff.mp (isStarShapedBall_flatBox hr)).2.2.2.1
  exact (measure_ball_pos volume _ (by positivity)).trans_le (measure_mono hsub)

/-- Tangential translations `(· + t • e_k)` (`k = 0, 1`) map `upperHalfSpace3` into itself. -/
public theorem mapsTo_add_smul_upperHalfSpace3 (k : Fin 2) (t : ℝ) :
    MapsTo (· + t • EuclideanSpace.basisFun (Fin 3) ℝ ⟨k.1, by omega⟩)
      (upperHalfSpace3 : Set Euclid3) (upperHalfSpace3 : Set Euclid3) := by
  intro y hy
  have hklt := k.isLt
  have hk2 : (2 : Fin 3) ≠ ⟨k.1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  rw [SetLike.mem_coe, mem_upperHalfSpace3] at hy
  change 0 < (y + t • EuclideanSpace.basisFun (Fin 3) ℝ ⟨k.1, by omega⟩) 2
  simpa [EuclideanSpace.basisFun_apply, hk2] using hy

end FlatBoxGeometry

end PaperLib.Analysis.StokesOseenExterior
