/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Wave.CubicForwardMap
public import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.Sobolev.W1p.IntegrationByParts
import TauCeti.Analysis.Sobolev.Wkp.Density

/-!
# Global and Localized `W^{2,2} × W^{1,2}` Laplacian–Gradient Integration by Parts

This module proves whole-space `W^{2,2} × W^{1,2}` integration by parts for the weak Laplacian
`TauCeti.Wkp.weakLaplacianL` against test-function density on `TauCeti.Wkp mu ⊤ 2 2`:

1. **`L²` Bounded-Continuous Multiplication Helpers (`bcfSmulL2`, `bcfOfHasCompactSupport`)**:
   packages pointwise multiplication by a bounded continuous function `g : E →ᵇ ℝ` as a
   continuous bilinear action `(E →ᵇ ℝ) →L[ℝ] Lp F 2 (mu.restrict ⊤) →L[ℝ] Lp F 2 (mu.restrict ⊤)`
   and upgrades compactly supported continuous functions to `E →ᵇ F`.
2. **Global and Cutoff Laplacian–Gradient Integration by Parts
   (`integral_weakLaplacianL_value_eq_neg_integral_inner_gradient`,
   `integral_weakLaplacianL_mul_cutoff_eq`)**:
   pairs `Wkp.weakLaplacianL u` (`u ∈ W^{2,2}(E)`) against `W1p.value v` (`v ∈ W^{1,2}(E)`) with
   and without a compactly supported `C¹` cutoff `g`, reducing to directional `W^{1,2}` integration
   by parts on smooth test functions in `W^{2,2}(E)`.

## Main declarations

* `HyperbolicWave.bcfSmulL2`
* `HyperbolicWave.bcfSmulL2_ae`
* `HyperbolicWave.inner_bcfSmulL2_eq_integral`
* `HyperbolicWave.bcfOfHasCompactSupport`
* `HyperbolicWave.integral_weakLaplacianL_value_eq_neg_integral_inner_gradient`
* `HyperbolicWave.integral_weakLaplacianL_mul_cutoff_eq`

## Source correspondence

* L. C. Evans, *Partial Differential Equations*, 2nd ed. (AMS, 2010), §5.2–5.3.
-/

public section

noncomputable section

open Filter Function InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace Topology
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal Gradient NNReal
  RealInnerProductSpace

namespace HyperbolicWave

private lemma ae_of_ae_restrict_top {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {mu : Measure E} {P : E → Prop}
    (h : ∀ᵐ x ∂mu.restrict ((⊤ : Opens E) : Set E), P x) : ∀ᵐ x ∂mu, P x := by
  simpa only [Opens.coe_top, Measure.restrict_univ] using h

private lemma integral_restrict_top_eq {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {mu : Measure E} (f : E → ℝ) :
    ∫ x, f x ∂(mu.restrict ((⊤ : Opens E) : Set E)) = ∫ x, f x ∂mu := by
  simp only [Opens.coe_top, Measure.restrict_univ]

private lemma integrable_of_integrable_restrict_top {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] {mu : Measure E} {f : E → ℝ}
    (h : Integrable f (mu.restrict ((⊤ : Opens E) : Set E))) : Integrable f mu := by
  simpa only [Opens.coe_top, Measure.restrict_univ] using h

/-- Continuous bilinear multiplication of an `Lp F 2` field on `⊤ : Opens E` by a scalar bounded
continuous function `g : E →ᵇ ℝ`. -/
def bcfSmulL2 {E F : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (mu : Measure E) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [SecondCountableTopologyEither E ℝ] :
    (E →ᵇ ℝ) →L[ℝ] Lp F 2 (mu.restrict ((⊤ : Opens E) : Set E)) →L[ℝ]
      Lp F 2 (mu.restrict ((⊤ : Opens E) : Set E)) :=
  ((ContinuousLinearMap.holderL
      (mu.restrict ((⊤ : Opens E) : Set E)) ∞ 2 2
      (ContinuousLinearMap.lsmul ℝ ℝ (E := F))).comp
    (BoundedContinuousFunction.toLpTop (mu.restrict ((⊤ : Opens E) : Set E)) ℝ))

/-- Definitional unfolding of `HyperbolicWave.bcfSmulL2`. -/
theorem bcfSmulL2_def {E F : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (mu : Measure E) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [SecondCountableTopologyEither E ℝ] :
    bcfSmulL2 (F := F) mu =
      ((ContinuousLinearMap.holderL
          (mu.restrict ((⊤ : Opens E) : Set E)) ∞ 2 2
          (ContinuousLinearMap.lsmul ℝ ℝ (E := F))).comp
        (BoundedContinuousFunction.toLpTop (mu.restrict ((⊤ : Opens E) : Set E)) ℝ)) := (rfl)

/-- Almost-everywhere evaluation of `bcfSmulL2 mu g u` as pointwise scalar multiplication
`g x • u x`. -/
theorem bcfSmulL2_ae {E F : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (mu : Measure E) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [SecondCountableTopologyEither E ℝ] (g : E →ᵇ ℝ)
    (u : Lp F 2 (mu.restrict ((⊤ : Opens E) : Set E))) :
    ((bcfSmulL2 mu g u : Lp F 2 (mu.restrict ((⊤ : Opens E) : Set E))) : E → F) =ᵐ[mu]
      fun x ↦ g x • u x := by
  let μ0 := mu.restrict ((⊤ : Opens E) : Set E)
  have h1 := ae_of_ae_restrict_top <|
    (ContinuousLinearMap.lsmul ℝ ℝ (E := F)).coeFn_holder (r := (2 : ℝ≥0∞))
      (BoundedContinuousFunction.toLpTop μ0 ℝ g) u
  have h2 := ae_of_ae_restrict_top <| BoundedContinuousFunction.coeFn_toLpTop μ0 (𝕜 := ℝ) g
  filter_upwards [h1, h2] with x hx1 hx2
  change ((ContinuousLinearMap.lsmul ℝ ℝ (E := F)).holderL μ0 ∞ 2 2
      (BoundedContinuousFunction.toLpTop μ0 ℝ g) u : E → F) x = g x • u x
  rw [ContinuousLinearMap.holderL_apply_apply, hx1, hx2]
  rfl

/-- `L²` inner product identity `⟪bcfSmulL2 mu g u, v⟫ = ∫ g x * ⟪u x, v x⟫ ∂mu`. -/
theorem inner_bcfSmulL2_eq_integral {E F : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] (mu : Measure E) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [SecondCountableTopologyEither E ℝ] (g : E →ᵇ ℝ)
    (u v : Lp F 2 (mu.restrict ((⊤ : Opens E) : Set E))) :
    ⟪bcfSmulL2 mu g u, v⟫_ℝ = ∫ x, g x * ⟪u x, v x⟫_ℝ ∂mu := by
  rw [L2.inner_def, integral_restrict_top_eq]
  refine integral_congr_ae ?_
  filter_upwards [bcfSmulL2_ae mu g u] with x hx
  rw [hx, real_inner_smul_left]

/-- Integrability of `x ↦ g x * ⟪u x, v x⟫` for a bounded continuous weight `g : E →ᵇ ℝ` and
`u, v ∈ L²`. -/
theorem integrable_bcf_mul_inner {E F : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] (mu : Measure E) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [SecondCountableTopologyEither E ℝ] (g : E →ᵇ ℝ)
    (u v : Lp F 2 (mu.restrict ((⊤ : Opens E) : Set E))) :
    Integrable (fun x ↦ g x * ⟪u x, v x⟫_ℝ) mu := by
  have hi : Integrable (fun x ↦ ⟪(bcfSmulL2 mu g u : Lp F 2 _) x, v x⟫_ℝ) mu :=
    integrable_of_integrable_restrict_top (L2.integrable_inner (𝕜 := ℝ) (bcfSmulL2 mu g u) v)
  refine hi.congr ?_
  filter_upwards [bcfSmulL2_ae mu g u] with x hx
  rw [hx, real_inner_smul_left]

/-- Package a compactly supported continuous function `g : E → F` as a bounded continuous function
`E →ᵇ F`. -/
def bcfOfHasCompactSupport {E F : Type*} [TopologicalSpace E] [NormedAddCommGroup F]
    (g : E → F) (hg : Continuous g) (hgc : HasCompactSupport g) : E →ᵇ F where
  toFun := g
  continuous_toFun := hg
  map_bounded' := by
    obtain ⟨C, hC⟩ := hg.norm.bounded_above_of_compact_support hgc.norm
    refine ⟨2 * max 0 C, fun x y ↦ ?_⟩
    have hCx : ‖g x‖ ≤ max 0 C := by
      simpa only [norm_norm] using (hC x).trans (le_max_right 0 C)
    have hCy : ‖g y‖ ≤ max 0 C := by
      simpa only [norm_norm] using (hC y).trans (le_max_right 0 C)
    calc dist (g x) (g y) ≤ ‖g x‖ + ‖g y‖ := dist_le_norm_add_norm (g x) (g y)
      _ ≤ max 0 C + max 0 C := add_le_add hCx hCy
      _ = 2 * max 0 C := by ring

/-- Pointwise evaluation of `HyperbolicWave.bcfOfHasCompactSupport`. -/
@[simp]
theorem bcfOfHasCompactSupport_apply {E F : Type*} [TopologicalSpace E]
    [NormedAddCommGroup F] (g : E → F) (hg : Continuous g) (hgc : HasCompactSupport g) (x : E) :
    bcfOfHasCompactSupport g hg hgc x = g x := (rfl)

private lemma lipschitzWith_of_contDiff_hasCompactSupport {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    ∃ L : ℝ≥0, LipschitzWith L f := by
  obtain ⟨C, hC⟩ := (hf.continuous_fderiv one_ne_zero).norm.bounded_above_of_compact_support
    (hfc.fderiv ℝ).norm
  refine ⟨Real.toNNReal C, lipschitzWith_of_nnNorm_fderiv_le
    (hf.differentiable one_ne_zero) fun x ↦ ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
  have hCx := hC x
  simp only [norm_norm] at hCx
  exact hCx.trans (le_max_left C 0)

private lemma gradient_firstOrder_ofTestFunctionₗ_ae_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] (φ : 𝓓((⊤ : Opens E), ℝ)) :
    (TauCeti.W1p.gradient
      (TauCeti.Wkp.firstOrder 1
        (TauCeti.Wkp.ofTestFunctionₗ (mu := mu) (p := 2) 2 φ)) : E → E) =ᵐ[mu]
      ∇ (φ : E → ℝ) := by
  rw [TauCeti.Wkp.gradient_firstOrder_one, TauCeti.Wkp.lowerOrder_ofTestFunctionₗ,
    TauCeti.Wkp.iteratedGradient_ofTestFunctionₗ]
  have h := TauCeti.iteratedGradientTestFunctionLp_apply_ae (mu := mu)
    (Omega := (⊤ : Opens E)) 2 0 φ
  simp only [Opens.coe_top, Measure.restrict_univ] at h
  filter_upwards [h] with x hx
  rw [hx, TauCeti.iteratedGradientTestFunction_def, TauCeti.iteratedGradientChain_zero]

private lemma weakLaplacianL_ofTestFunctionₗ_ae {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] (φ : 𝓓((⊤ : Opens E), ℝ)) :
    (TauCeti.Wkp.weakLaplacianL
      (TauCeti.Wkp.ofTestFunctionₗ (mu := mu) (p := 2) 2 φ) : E → ℝ) =ᵐ[mu]
      Δ (φ : E → ℝ) :=
  ae_of_ae_restrict_top (TauCeti.Wkp.weakLaplacianL_ofTestFunctionₗ_ae_eq (mu := mu) (p := 2) φ)

private lemma hasCompactSupport_fderiv_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} (hf : HasCompactSupport f) (v : E) :
    HasCompactSupport (fun y ↦ fderiv ℝ f y v) := by
  have h : (fun y ↦ fderiv ℝ f y v) = (fun L : E →L[ℝ] ℝ ↦ L v) ∘ fderiv ℝ f := rfl
  rw [h]
  exact (hf.fderiv ℝ).comp_left rfl

private lemma laplacian_testFunction_eq_sum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (φ : 𝓓((⊤ : Opens E), ℝ))
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) (x : E) :
    Δ (φ : E → ℝ) x = ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ (φ : E → ℝ) y (b i)) x (b i) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (φ : E → ℝ) b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← bilinearIteratedFDerivTwo_eq_iteratedFDeriv, bilinearIteratedFDerivTwo]
  simp only [ContinuousLinearMap.toLinearMap₁₂_apply]
  have hf1 : ContDiff ℝ 1 (fderiv ℝ (φ : E → ℝ)) := φ.contDiff.fderiv_right (m := 1) (by simp)
  have hd : HasFDerivAt (fun y ↦ fderiv ℝ (φ : E → ℝ) y (b i))
      ((ContinuousLinearMap.apply ℝ ℝ (b i)).comp (fderiv ℝ (fderiv ℝ (φ : E → ℝ)) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ (b i)).hasFDerivAt.comp x
      (hf1.differentiable one_ne_zero x).hasFDerivAt
  rw [hd.fderiv]
  rfl

/-- **Global `W^{2,2} × W^{1,2}` Laplacian–gradient integration by parts**: for every
`u ∈ W^{2,2}(E)` and `v ∈ W^{1,2}(E)` on the whole space `E`,
`∫ (Δ u) v dμ = -∫ ⟪∇u, ∇v⟫ dμ`. -/
theorem integral_weakLaplacianL_value_eq_neg_integral_inner_gradient
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    (u : TauCeti.Wkp mu (⊤ : Opens E) 2 2) (v : TauCeti.W1p mu (⊤ : Opens E) 2) :
    ∫ x, (TauCeti.Wkp.weakLaplacianL u : E → ℝ) x * (TauCeti.W1p.value v : E → ℝ) x ∂mu =
      -∫ x, ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x,
        TauCeti.W1p.gradient v x⟫_ℝ ∂mu := by
  let grad1L : TauCeti.Wkp mu (⊤ : Opens E) 2 2 →L[ℝ]
      Lp E 2 (mu.restrict ((⊤ : Opens E) : Set E)) :=
    TauCeti.W1p.gradientL.comp (TauCeti.Wkp.firstOrderL (mu := mu) (Omega := ⊤) (p := 2) 1)
  let Λ : TauCeti.Wkp mu (⊤ : Opens E) 2 2 →L[ℝ] ℝ :=
    ((innerSL ℝ (TauCeti.W1p.value v)).comp TauCeti.Wkp.weakLaplacianL) +
      ((innerSL ℝ (TauCeti.W1p.gradient v)).comp grad1L)
  have hΛ : ∀ w : TauCeti.Wkp mu (⊤ : Opens E) 2 2,
      Λ w = ∫ x, (TauCeti.Wkp.weakLaplacianL w : E → ℝ) x *
          (TauCeti.W1p.value v : E → ℝ) x ∂mu +
        ∫ x, ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) x,
          TauCeti.W1p.gradient v x⟫_ℝ ∂mu := fun w ↦ by
    have hgrad_w : grad1L w = TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) := by
      dsimp only [grad1L]
      rw [ContinuousLinearMap.comp_apply, TauCeti.Wkp.firstOrderL_apply,
        TauCeti.W1p.gradientL_apply]
    have h1 : ⟪TauCeti.W1p.value v, TauCeti.Wkp.weakLaplacianL w⟫_ℝ =
        ∫ x, (TauCeti.Wkp.weakLaplacianL w : E → ℝ) x *
          (TauCeti.W1p.value v : E → ℝ) x ∂mu := by
      rw [L2.inner_def, integral_restrict_top_eq]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [real_inner_comm, RCLike.inner_apply, conj_trivial, mul_comm]
    have h2 : ⟪TauCeti.W1p.gradient v, grad1L w⟫_ℝ =
        ∫ x, ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) x,
          TauCeti.W1p.gradient v x⟫_ℝ ∂mu := by
      rw [hgrad_w, L2.inner_def, integral_restrict_top_eq]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [real_inner_comm]
    simp only [Λ, add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    rw [h1, h2]
  have htest : ∀ φ : 𝓓((⊤ : Opens E), ℝ),
      Λ (TauCeti.Wkp.ofTestFunctionₗ (mu := mu) (p := 2) 2 φ) = 0 := by
    intro φ
    rw [hΛ]
    let b := stdOrthonormalBasis ℝ E
    have h1 : ∫ x, (TauCeti.Wkp.weakLaplacianL
          (TauCeti.Wkp.ofTestFunctionₗ (mu := mu) (p := 2) 2 φ) : E → ℝ) x *
          (TauCeti.W1p.value v : E → ℝ) x ∂mu =
        ∫ x, Δ (φ : E → ℝ) x * (TauCeti.W1p.value v : E → ℝ) x ∂mu :=
      integral_congr_ae ((weakLaplacianL_ofTestFunctionₗ_ae φ).mono fun x hx ↦
        congrArg (fun r : ℝ ↦ r * (TauCeti.W1p.value v : E → ℝ) x) hx)
    have h2 : ∫ x, ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1
          (TauCeti.Wkp.ofTestFunctionₗ (mu := mu) (p := 2) 2 φ)) x,
          TauCeti.W1p.gradient v x⟫_ℝ ∂mu =
        ∫ x, ⟪∇ (φ : E → ℝ) x, TauCeti.W1p.gradient v x⟫_ℝ ∂mu :=
      integral_congr_ae ((gradient_firstOrder_ofTestFunctionₗ_ae_eq φ).mono fun x hx ↦
        congrArg (fun z : E ↦ ⟪z, TauCeti.W1p.gradient v x⟫_ℝ) hx)
    have hdir : ∀ i,
        ∫ x, fderiv ℝ (fun y ↦ fderiv ℝ (φ : E → ℝ) y (b i)) x (b i) *
            (TauCeti.W1p.value v : E → ℝ) x ∂mu =
          -∫ x, fderiv ℝ (φ : E → ℝ) x (b i) * ⟪TauCeti.W1p.gradient v x, b i⟫_ℝ ∂mu := by
      intro i
      let gi : E → ℝ := fun y ↦ fderiv ℝ (φ : E → ℝ) y (b i)
      have hgi_cd : ContDiff ℝ ∞ gi :=
        ((φ.contDiff.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
      have hgi_supp : HasCompactSupport gi :=
        hasCompactSupport_fderiv_apply φ.hasCompactSupport (b i)
      let ψi : 𝓓((⊤ : Opens E), ℝ) := ⟨gi, hgi_cd, hgi_supp, subset_univ _⟩
      have hweak := (TauCeti.W1p.hasWeakFDerivOn v).hasWeakLineDerivOn (b i)
      have hibp := hweak.integral_lineDeriv_smul_eq_neg_integral_smul ψi
      have heq_l : (fun x ↦ lineDeriv ℝ (ψi : E → ℝ) x (b i) • (TauCeti.W1p.value v : E → ℝ) x) =
          fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ (φ : E → ℝ) y (b i)) x (b i) *
            (TauCeti.W1p.value v : E → ℝ) x := funext fun x ↦ by
        change lineDeriv ℝ gi x (b i) * (TauCeti.W1p.value v : E → ℝ) x = _
        rw [(hgi_cd.differentiable (by simp) x).lineDeriv_eq_fderiv]
      have heq_r : (fun x ↦ (ψi : E → ℝ) x • innerSL ℝ (TauCeti.W1p.gradient v x) (b i)) =
          fun x ↦ fderiv ℝ (φ : E → ℝ) x (b i) * ⟪TauCeti.W1p.gradient v x, b i⟫_ℝ :=
        funext fun x ↦ by rw [smul_eq_mul, innerSL_apply_apply]; rfl
      rw [heq_l, heq_r] at hibp
      exact hibp
    have hint1 : ∀ i, Integrable
        (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ (φ : E → ℝ) y (b i)) x (b i) *
          (TauCeti.W1p.value v : E → ℝ) x) mu := fun i ↦ by
      have hgi_cd : ContDiff ℝ ∞ (fun y ↦ fderiv ℝ (φ : E → ℝ) y (b i)) :=
        (φ.contDiff.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
      have hgi2 : ContDiff ℝ ∞ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (φ : E → ℝ) z (b i)) y (b i)) :=
        (hgi_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
      have hgi2_supp :
          HasCompactSupport (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (φ : E → ℝ) z (b i)) y (b i)) :=
        hasCompactSupport_fderiv_apply
          (hasCompactSupport_fderiv_apply φ.hasCompactSupport (b i)) (b i)
      exact (hgi2.continuous.memLp_of_hasCompactSupport (p := 2) hgi2_supp).integrable_mul
        (by simpa only [Opens.coe_top, Measure.restrict_univ] using
          Lp.memLp (TauCeti.W1p.value v))
    have hint2 : ∀ i, Integrable
        (fun x ↦ fderiv ℝ (φ : E → ℝ) x (b i) * ⟪TauCeti.W1p.gradient v x, b i⟫_ℝ) mu :=
      fun i ↦ by
        have hgi_cd : ContDiff ℝ ∞ (fun y ↦ fderiv ℝ (φ : E → ℝ) y (b i)) :=
          (φ.contDiff.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
        have hgi_supp : HasCompactSupport (fun y ↦ fderiv ℝ (φ : E → ℝ) y (b i)) :=
          hasCompactSupport_fderiv_apply φ.hasCompactSupport (b i)
        have hmem_v : MemLp (fun x ↦ ⟪TauCeti.W1p.gradient v x, b i⟫_ℝ) 2 mu := by
          simpa only [Opens.coe_top, Measure.restrict_univ] using
            (Lp.memLp (TauCeti.W1p.gradient v)).inner_const (b i)
        exact (hgi_cd.continuous.memLp_of_hasCompactSupport (p := 2) hgi_supp).integrable_mul hmem_v
    have hsum1 : ∫ x, Δ (φ : E → ℝ) x * (TauCeti.W1p.value v : E → ℝ) x ∂mu =
        ∑ i, ∫ x, fderiv ℝ (fun y ↦ fderiv ℝ (φ : E → ℝ) y (b i)) x (b i) *
          (TauCeti.W1p.value v : E → ℝ) x ∂mu := by
      simp_rw [laplacian_testFunction_eq_sum φ b, Finset.sum_mul]
      exact integral_finsetSum _ fun i _ ↦ hint1 i
    have hsum2 : ∫ x, ⟪∇ (φ : E → ℝ) x, TauCeti.W1p.gradient v x⟫_ℝ ∂mu =
        ∑ i, ∫ x, fderiv ℝ (φ : E → ℝ) x (b i) * ⟪TauCeti.W1p.gradient v x, b i⟫_ℝ ∂mu := by
      have heq_in : (fun x ↦ ⟪∇ (φ : E → ℝ) x, TauCeti.W1p.gradient v x⟫_ℝ) =
          fun x ↦ ∑ i, fderiv ℝ (φ : E → ℝ) x (b i) * ⟪TauCeti.W1p.gradient v x, b i⟫_ℝ :=
        funext fun x ↦ by
          rw [← b.sum_inner_mul_inner (∇ (φ : E → ℝ) x) (TauCeti.W1p.gradient v x)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← toDual_gradient (f := (φ : E → ℝ)) (x := x), toDual_apply_apply,
            real_inner_comm (TauCeti.W1p.gradient v x) (b i)]
      rw [heq_in]
      exact integral_finsetSum _ fun i _ ↦ hint2 i
    rw [h1, h2, hsum1, hsum2]
    simp_rw [hdir, Finset.sum_neg_distrib, neg_add_cancel]
  have hker :=
    closure_minimal (by rintro _ ⟨φ, rfl⟩; exact htest φ)
      (ContinuousLinearMap.isClosed_ker Λ)
      (TauCeti.Wkp.denseRange_ofTestFunctionₗ_top (mu := mu) (p := 2) ENNReal.ofNat_ne_top 2 u)
  have h0 : Λ u = 0 := hker
  rw [hΛ u] at h0
  linarith

/-- **Localized `W^{2,2} × W^{1,2}` Laplacian–gradient integration by parts against a compactly
supported `C¹` cutoff**:
`∫ g · (Δ u) · v dμ = -∫ g · ⟪∇u, ∇v⟫ dμ - ∫ ⟪∇g, ∇u⟫ · v dμ`. -/
theorem integral_weakLaplacianL_mul_cutoff_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    (u : TauCeti.Wkp mu (⊤ : Opens E) 2 2) (v : TauCeti.W1p mu (⊤ : Opens E) 2)
    {g : E → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    ∫ x, g x * (TauCeti.Wkp.weakLaplacianL u : E → ℝ) x * (TauCeti.W1p.value v : E → ℝ) x ∂mu =
      -(∫ x, g x * ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x,
          TauCeti.W1p.gradient v x⟫_ℝ ∂mu) -
        ∫ x, ⟪∇ g x, TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x⟫_ℝ *
          (TauCeti.W1p.value v : E → ℝ) x ∂mu := by
  let gBcf : E →ᵇ ℝ := bcfOfHasCompactSupport g hg.continuous hgc
  let gradg : E → E := ∇ g
  have hgradg_cont : Continuous gradg :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hg.continuous_fderiv one_ne_zero)
  have hgradg_supp : HasCompactSupport gradg := by
    change HasCompactSupport (fun x ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ g x))
    exact (hgc.fderiv ℝ).comp_left (map_zero _)
  let gradgBcf : E →ᵇ E := bcfOfHasCompactSupport gradg hgradg_cont hgradg_supp
  let μ0 := mu.restrict ((⊤ : Opens E) : Set E)
  let grad1L : TauCeti.Wkp mu (⊤ : Opens E) 2 2 →L[ℝ] Lp E 2 μ0 :=
    TauCeti.W1p.gradientL.comp (TauCeti.Wkp.firstOrderL (mu := mu) (Omega := ⊤) (p := 2) 1)
  let gvLp : Lp ℝ 2 μ0 := bcfSmulL2 mu gBcf (TauCeti.W1p.value v)
  let ggradvLp : Lp E 2 μ0 := bcfSmulL2 mu gBcf (TauCeti.W1p.gradient v)
  let vgradgLp : Lp E 2 μ0 :=
    ((ContinuousLinearMap.lsmul ℝ ℝ (E := E)).flip.holderL μ0 ∞ 2 2)
      (BoundedContinuousFunction.toLpTop μ0 ℝ gradgBcf) (TauCeti.W1p.value v)
  have hvgradg_ae : (vgradgLp : E → E) =ᵐ[mu]
      fun x ↦ (TauCeti.W1p.value v : E → ℝ) x • ∇ g x := by
    have h1 := ae_of_ae_restrict_top <|
      ((ContinuousLinearMap.lsmul ℝ ℝ (E := E)).flip).coeFn_holder (r := (2 : ℝ≥0∞))
        (BoundedContinuousFunction.toLpTop μ0 ℝ gradgBcf) (TauCeti.W1p.value v)
    have h2 := ae_of_ae_restrict_top <|
      BoundedContinuousFunction.coeFn_toLpTop μ0 (𝕜 := ℝ) gradgBcf
    filter_upwards [h1, h2] with x hx1 hx2
    change (((ContinuousLinearMap.lsmul ℝ ℝ (E := E)).flip.holderL μ0 ∞ 2 2)
        (BoundedContinuousFunction.toLpTop μ0 ℝ gradgBcf) (TauCeti.W1p.value v) : E → E) x =
      (TauCeti.W1p.value v : E → ℝ) x • ∇ g x
    rw [ContinuousLinearMap.holderL_apply_apply, hx1, hx2]
    rfl
  let Λ : TauCeti.Wkp mu (⊤ : Opens E) 2 2 →L[ℝ] ℝ :=
    ((innerSL ℝ gvLp).comp TauCeti.Wkp.weakLaplacianL) +
      ((innerSL ℝ ggradvLp).comp grad1L) +
      ((innerSL ℝ vgradgLp).comp grad1L)
  have hΛ : ∀ w : TauCeti.Wkp mu (⊤ : Opens E) 2 2,
      Λ w = ∫ x, g x * (TauCeti.Wkp.weakLaplacianL w : E → ℝ) x *
          (TauCeti.W1p.value v : E → ℝ) x ∂mu +
        ∫ x, g x * ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) x,
          TauCeti.W1p.gradient v x⟫_ℝ ∂mu +
        ∫ x, ⟪∇ g x, TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) x⟫_ℝ *
          (TauCeti.W1p.value v : E → ℝ) x ∂mu := fun w ↦ by
    have hgrad_w : grad1L w = TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) := by
      dsimp only [grad1L]
      rw [ContinuousLinearMap.comp_apply, TauCeti.Wkp.firstOrderL_apply,
        TauCeti.W1p.gradientL_apply]
    have h1 : ⟪gvLp, TauCeti.Wkp.weakLaplacianL w⟫_ℝ =
        ∫ x, g x * (TauCeti.Wkp.weakLaplacianL w : E → ℝ) x *
          (TauCeti.W1p.value v : E → ℝ) x ∂mu := by
      rw [inner_bcfSmulL2_eq_integral mu gBcf (TauCeti.W1p.value v) (TauCeti.Wkp.weakLaplacianL w)]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [gBcf]
      rw [bcfOfHasCompactSupport_apply, real_inner_comm, RCLike.inner_apply, conj_trivial]
      ring
    have h2 : ⟪ggradvLp, grad1L w⟫_ℝ =
        ∫ x, g x * ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) x,
          TauCeti.W1p.gradient v x⟫_ℝ ∂mu := by
      rw [hgrad_w, inner_bcfSmulL2_eq_integral mu gBcf (TauCeti.W1p.gradient v)]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [gBcf]
      rw [bcfOfHasCompactSupport_apply, real_inner_comm]
    have h3 : ⟪vgradgLp, grad1L w⟫_ℝ =
        ∫ x, ⟪∇ g x, TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) x⟫_ℝ *
          (TauCeti.W1p.value v : E → ℝ) x ∂mu := by
      rw [hgrad_w, L2.inner_def, integral_restrict_top_eq]
      refine integral_congr_ae (hvgradg_ae.mono fun x hx ↦ ?_)
      dsimp only
      rw [hx, real_inner_smul_left, mul_comm]
    simp only [Λ, add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    rw [h1, h2, h3]
  have htest : ∀ φ : 𝓓((⊤ : Opens E), ℝ),
      Λ (TauCeti.Wkp.ofTestFunctionₗ (mu := mu) (p := 2) 2 φ) = 0 := by
    intro φ
    rw [hΛ]
    let b := stdOrthonormalBasis ℝ E
    have h1 : ∫ x, g x * (TauCeti.Wkp.weakLaplacianL
          (TauCeti.Wkp.ofTestFunctionₗ (mu := mu) (p := 2) 2 φ) : E → ℝ) x *
          (TauCeti.W1p.value v : E → ℝ) x ∂mu =
        ∫ x, g x * Δ (φ : E → ℝ) x * (TauCeti.W1p.value v : E → ℝ) x ∂mu :=
      integral_congr_ae ((weakLaplacianL_ofTestFunctionₗ_ae φ).mono fun x hx ↦
        congrArg (fun r : ℝ ↦ g x * r * (TauCeti.W1p.value v : E → ℝ) x) hx)
    have h2 : ∫ x, g x * ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1
          (TauCeti.Wkp.ofTestFunctionₗ (mu := mu) (p := 2) 2 φ)) x,
          TauCeti.W1p.gradient v x⟫_ℝ ∂mu =
        ∫ x, g x * ⟪∇ (φ : E → ℝ) x, TauCeti.W1p.gradient v x⟫_ℝ ∂mu :=
      integral_congr_ae ((gradient_firstOrder_ofTestFunctionₗ_ae_eq φ).mono fun x hx ↦
        congrArg (fun z : E ↦ g x * ⟪z, TauCeti.W1p.gradient v x⟫_ℝ) hx)
    have h3 : ∫ x, ⟪∇ g x, TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1
          (TauCeti.Wkp.ofTestFunctionₗ (mu := mu) (p := 2) 2 φ)) x⟫_ℝ *
          (TauCeti.W1p.value v : E → ℝ) x ∂mu =
        ∫ x, ⟪∇ g x, ∇ (φ : E → ℝ) x⟫_ℝ * (TauCeti.W1p.value v : E → ℝ) x ∂mu :=
      integral_congr_ae ((gradient_firstOrder_ofTestFunctionₗ_ae_eq φ).mono fun x hx ↦
        congrArg (fun z : E ↦ ⟪∇ g x, z⟫_ℝ * (TauCeti.W1p.value v : E → ℝ) x) hx)
    have hdir : ∀ i,
        ∫ x, (fderiv ℝ g x (b i) * fderiv ℝ (φ : E → ℝ) x (b i) +
            g x * fderiv ℝ (fun y ↦ fderiv ℝ (φ : E → ℝ) y (b i)) x (b i)) *
            (TauCeti.W1p.value v : E → ℝ) x ∂mu =
          -∫ x, (g x * fderiv ℝ (φ : E → ℝ) x (b i)) *
            ⟪TauCeti.W1p.gradient v x, b i⟫_ℝ ∂mu := by
      intro i
      let hi_fun : E → ℝ := fun y ↦ g y * fderiv ℝ (φ : E → ℝ) y (b i)
      have hφi_cd : ContDiff ℝ ∞ (fun y ↦ fderiv ℝ (φ : E → ℝ) y (b i)) :=
        (φ.contDiff.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
      have hhi_cd : ContDiff ℝ 1 hi_fun := hg.mul (hφi_cd.of_le (by simp))
      have hhi_supp : HasCompactSupport hi_fun := hgc.mul_right
      obtain ⟨_, hLip⟩ := lipschitzWith_of_contDiff_hasCompactSupport hhi_cd hhi_supp
      have hibp := TauCeti.W1p.setIntegral_lineDeriv_mul_value_eq_neg (mu := mu)
        (Omega := (⊤ : Opens E)) (p := 2) ENNReal.ofNat_ne_top v hLip hhi_supp
        (subset_univ _) (b i)
      simp only [Opens.coe_top, Measure.restrict_univ] at hibp
      have hderiv_hi : ∀ x : E, lineDeriv ℝ hi_fun x (b i) =
          fderiv ℝ g x (b i) * fderiv ℝ (φ : E → ℝ) x (b i) +
            g x * fderiv ℝ (fun y ↦ fderiv ℝ (φ : E → ℝ) y (b i)) x (b i) := fun x ↦ by
        rw [(hhi_cd.differentiable one_ne_zero x).lineDeriv_eq_fderiv]
        change fderiv ℝ (fun y ↦ g y * fderiv ℝ (φ : E → ℝ) y (b i)) x (b i) = _
        rw [fderiv_fun_mul (hg.differentiable one_ne_zero x) (hφi_cd.differentiable (by simp) x)]
        simp only [add_apply, smul_apply, smul_eq_mul]
        ring
      simpa only [hderiv_hi] using hibp
    have hint1a : ∀ i, Integrable
        (fun x ↦ fderiv ℝ g x (b i) * fderiv ℝ (φ : E → ℝ) x (b i) *
          (TauCeti.W1p.value v : E → ℝ) x) mu := fun i ↦ by
      have hcd1 : Continuous (fun y ↦ fderiv ℝ g y (b i) * fderiv ℝ (φ : E → ℝ) y (b i)) :=
        ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
          ((φ.contDiff.fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const)
      have hsupp1 : HasCompactSupport
          (fun y ↦ fderiv ℝ g y (b i) * fderiv ℝ (φ : E → ℝ) y (b i)) :=
        (hasCompactSupport_fderiv_apply hgc (b i)).mul_right
      exact (hcd1.memLp_of_hasCompactSupport (p := 2) hsupp1).integrable_mul
        (by simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (TauCeti.W1p.value v))
    have hint1b : ∀ i, Integrable
        (fun x ↦ g x * fderiv ℝ (fun y ↦ fderiv ℝ (φ : E → ℝ) y (b i)) x (b i) *
          (TauCeti.W1p.value v : E → ℝ) x) mu := fun i ↦ by
      have hφi_cd : ContDiff ℝ ∞ (fun y ↦ fderiv ℝ (φ : E → ℝ) y (b i)) :=
        (φ.contDiff.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
      have hcd2 : Continuous (fun y ↦ g y *
          fderiv ℝ (fun z ↦ fderiv ℝ (φ : E → ℝ) z (b i)) y (b i)) :=
        hg.continuous.mul ((hφi_cd.continuous_fderiv (by simp)).clm_apply continuous_const)
      have hsupp2 : HasCompactSupport
          (fun y ↦ g y * fderiv ℝ (fun z ↦ fderiv ℝ (φ : E → ℝ) z (b i)) y (b i)) :=
        hgc.mul_right
      exact (hcd2.memLp_of_hasCompactSupport (p := 2) hsupp2).integrable_mul
        (by simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (TauCeti.W1p.value v))
    have hint2 : ∀ i, Integrable
        (fun x ↦ (g x * fderiv ℝ (φ : E → ℝ) x (b i)) *
          ⟪TauCeti.W1p.gradient v x, b i⟫_ℝ) mu := fun i ↦ by
      have hcd : Continuous (fun y ↦ g y * fderiv ℝ (φ : E → ℝ) y (b i)) :=
        hg.continuous.mul
          ((φ.contDiff.fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const)
      have hsupp : HasCompactSupport (fun y ↦ g y * fderiv ℝ (φ : E → ℝ) y (b i)) :=
        hgc.mul_right
      have hmem_v : MemLp (fun x ↦ ⟪TauCeti.W1p.gradient v x, b i⟫_ℝ) 2 mu := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using
          (Lp.memLp (TauCeti.W1p.gradient v)).inner_const (b i)
      exact (hcd.memLp_of_hasCompactSupport (p := 2) hsupp).integrable_mul hmem_v
    have hsum1a : ∫ x, ⟪∇ g x, ∇ (φ : E → ℝ) x⟫_ℝ * (TauCeti.W1p.value v : E → ℝ) x ∂mu =
        ∑ i, ∫ x, fderiv ℝ g x (b i) * fderiv ℝ (φ : E → ℝ) x (b i) *
          (TauCeti.W1p.value v : E → ℝ) x ∂mu := by
      have heq : (fun x ↦ ⟪∇ g x, ∇ (φ : E → ℝ) x⟫_ℝ * (TauCeti.W1p.value v : E → ℝ) x) =
          fun x ↦ ∑ i, fderiv ℝ g x (b i) * fderiv ℝ (φ : E → ℝ) x (b i) *
            (TauCeti.W1p.value v : E → ℝ) x := funext fun x ↦ by
        rw [← Finset.sum_mul, ← b.sum_inner_mul_inner (∇ g x) (∇ (φ : E → ℝ) x)]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← toDual_gradient (f := g) (x := x), toDual_apply_apply,
          ← toDual_gradient (f := (φ : E → ℝ)) (x := x), toDual_apply_apply,
          real_inner_comm (∇ (φ : E → ℝ) x) (b i)]
      rw [heq]
      exact integral_finsetSum _ fun i _ ↦ hint1a i
    have hsum1b : ∫ x, g x * Δ (φ : E → ℝ) x * (TauCeti.W1p.value v : E → ℝ) x ∂mu =
        ∑ i, ∫ x, g x * fderiv ℝ (fun y ↦ fderiv ℝ (φ : E → ℝ) y (b i)) x (b i) *
          (TauCeti.W1p.value v : E → ℝ) x ∂mu := by
      have heq : (fun x ↦ g x * Δ (φ : E → ℝ) x * (TauCeti.W1p.value v : E → ℝ) x) =
          fun x ↦ ∑ i, g x * fderiv ℝ (fun y ↦ fderiv ℝ (φ : E → ℝ) y (b i)) x (b i) *
            (TauCeti.W1p.value v : E → ℝ) x := funext fun x ↦ by
        rw [laplacian_testFunction_eq_sum φ b x, Finset.mul_sum, Finset.sum_mul]
      rw [heq]
      exact integral_finsetSum _ fun i _ ↦ hint1b i
    have hsum2 : ∫ x, g x * ⟪∇ (φ : E → ℝ) x, TauCeti.W1p.gradient v x⟫_ℝ ∂mu =
        ∑ i, ∫ x, (g x * fderiv ℝ (φ : E → ℝ) x (b i)) *
          ⟪TauCeti.W1p.gradient v x, b i⟫_ℝ ∂mu := by
      have heq : (fun x ↦ g x * ⟪∇ (φ : E → ℝ) x, TauCeti.W1p.gradient v x⟫_ℝ) =
          fun x ↦ ∑ i, (g x * fderiv ℝ (φ : E → ℝ) x (b i)) *
            ⟪TauCeti.W1p.gradient v x, b i⟫_ℝ := funext fun x ↦ by
        rw [← b.sum_inner_mul_inner (∇ (φ : E → ℝ) x) (TauCeti.W1p.gradient v x),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← toDual_gradient (f := (φ : E → ℝ)) (x := x), toDual_apply_apply,
          real_inner_comm (TauCeti.W1p.gradient v x) (b i), mul_assoc]
      rw [heq]
      exact integral_finsetSum _ fun i _ ↦ hint2 i
    have hcomb : ∀ i,
        ∫ x, fderiv ℝ g x (b i) * fderiv ℝ (φ : E → ℝ) x (b i) *
            (TauCeti.W1p.value v : E → ℝ) x ∂mu +
          ∫ x, g x * fderiv ℝ (fun y ↦ fderiv ℝ (φ : E → ℝ) y (b i)) x (b i) *
            (TauCeti.W1p.value v : E → ℝ) x ∂mu =
          -∫ x, (g x * fderiv ℝ (φ : E → ℝ) x (b i)) *
            ⟪TauCeti.W1p.gradient v x, b i⟫_ℝ ∂mu := fun i ↦ by
      rw [← integral_add (hint1a i) (hint1b i)]
      simpa only [add_mul] using hdir i
    rw [h1, h2, h3, hsum1b, hsum1a, hsum2]
    calc
      (∑ i, ∫ x, g x * fderiv ℝ (fun y ↦ fderiv ℝ (φ : E → ℝ) y (b i)) x (b i) *
            (TauCeti.W1p.value v : E → ℝ) x ∂mu) +
          (∑ i, ∫ x, (g x * fderiv ℝ (φ : E → ℝ) x (b i)) *
            ⟪TauCeti.W1p.gradient v x, b i⟫_ℝ ∂mu) +
          (∑ i, ∫ x, fderiv ℝ g x (b i) * fderiv ℝ (φ : E → ℝ) x (b i) *
            (TauCeti.W1p.value v : E → ℝ) x ∂mu)
        = (∑ i, (∫ x, fderiv ℝ g x (b i) * fderiv ℝ (φ : E → ℝ) x (b i) *
            (TauCeti.W1p.value v : E → ℝ) x ∂mu +
            ∫ x, g x * fderiv ℝ (fun y ↦ fderiv ℝ (φ : E → ℝ) y (b i)) x (b i) *
              (TauCeti.W1p.value v : E → ℝ) x ∂mu)) +
          ∑ i, ∫ x, (g x * fderiv ℝ (φ : E → ℝ) x (b i)) *
            ⟪TauCeti.W1p.gradient v x, b i⟫_ℝ ∂mu := by
          rw [Finset.sum_add_distrib]; abel
      _ = 0 := by
          simp_rw [hcomb, Finset.sum_neg_distrib, neg_add_cancel]
  have hker :=
    closure_minimal (by rintro _ ⟨φ, rfl⟩; exact htest φ)
      (ContinuousLinearMap.isClosed_ker Λ)
      (TauCeti.Wkp.denseRange_ofTestFunctionₗ_top (mu := mu) (p := 2) ENNReal.ofNat_ne_top 2 u)
  have h0 : Λ u = 0 := hker
  rw [hΛ u] at h0
  linarith

end HyperbolicWave

end
