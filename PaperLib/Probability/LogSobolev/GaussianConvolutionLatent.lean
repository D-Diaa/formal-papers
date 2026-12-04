/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.LogSobolev.GaussianConvolutionDisintegration
public import PaperLib.Probability.RandomMatrixUniversality.BGG.BakryEmeryLSI
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Tilted

import PaperLib.Probability.LogSobolev.CovarianceEntropy
import PaperLib.Probability.LogSobolev.Entropy
import PaperLib.Probability.LogSobolev.OttoReznikoffCore
import PaperLib.Probability.LogSobolev.Tensorization
import PaperLib.Probability.LogSobolev.UnivariateTilt
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Linearly Tilted Product Measures, Conditional Tilts, and Latent Gradient Bounds

This module develops integrability, probability normalization, tensorized logarithmic Sobolev
inequalities, differentiability under the integral sign, and Ledoux covariance–entropy gradient
bounds for exponentially tilted product measures on finite-dimensional Euclidean spaces under
standard Lean axioms:

1. **Integrability and normalization for quadratic plus tail-tilted Gibbs weights**:
   `PaperLib.ProbabilityTheory.integrable_exp_quadForm_add_tailTilt` and
   `PaperLib.ProbabilityTheory.isProbabilityMeasure_tilted_quadForm_add_tailTilt` (requiring
   only `A.PosSemidef` and `γ < c₀`), together with the spectral-gap implication
   `PaperLib.ProbabilityTheory.tauSq_inv_lt_half_c0_of_spectral_gap`.
2. **General linearly tilted product measures (`linearTiltedProduct`)**:
   `PaperLib.ProbabilityTheory.linearTiltedProduct1D`,
   `PaperLib.ProbabilityTheory.linearTiltedProduct`,
   `PaperLib.ProbabilityTheory.isProbabilityMeasure_linearTiltedProduct`,
   `PaperLib.ProbabilityTheory.entropy_sq_linearTiltedProduct_le`,
   `PaperLib.ProbabilityTheory.contDiff1_and_fderiv_linearTiltedProduct_integral`, and
   `PaperLib.ProbabilityTheory.sqGradNorm_linearTiltedProduct_sq_integral_le` establish
   tensorized `C¹` LSI from an abstract coordinate LSI constant `C_LSI`, parametric `C¹`
   differentiability with covariance derivatives, and the pointwise Ledoux squared-gradient bound.
3. **Gaussian-convolution conditional product specializations**:
   `PaperLib.ProbabilityTheory.gaussianConvolutionCond1D`,
   `PaperLib.ProbabilityTheory.gaussianConvolutionCondProduct`,
   `PaperLib.ProbabilityTheory.gaussianConvolutionTailConst`,
   `PaperLib.ProbabilityTheory.isProbabilityMeasure_gaussianConvolutionCondProduct`,
   `PaperLib.ProbabilityTheory.entropy_sq_gaussianConvolutionCondProduct_le`,
   `PaperLib.ProbabilityTheory.contDiff1_and_fderiv_gaussianConvolutionCondProduct_integral`, and
   `PaperLib.ProbabilityTheory.sqGradNorm_gaussianConvolutionCondProduct_sq_integral_le` obtain
   the Bauerschmidt–Bodineau conditional product bounds as corollaries of the general theory.

## Main declarations

* `PaperLib.ProbabilityTheory.integrable_exp_quadForm_add_tailTilt`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_tilted_quadForm_add_tailTilt`,
  `PaperLib.ProbabilityTheory.tauSq_inv_lt_half_c0_of_spectral_gap`.
* `PaperLib.ProbabilityTheory.linearTiltedProduct1D` (`_def`, `_apply`),
  `PaperLib.ProbabilityTheory.linearTiltedProduct` (`_def`, `_apply`),
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_linearTiltedProduct`,
  `PaperLib.ProbabilityTheory.entropy_sq_linearTiltedProduct_le`,
  `PaperLib.ProbabilityTheory.contDiff1_and_fderiv_linearTiltedProduct_integral`,
  `PaperLib.ProbabilityTheory.sqGradNorm_linearTiltedProduct_sq_integral_le`.
* `PaperLib.ProbabilityTheory.gaussianConvolutionCond1D` (`_def`, `_apply`),
  `PaperLib.ProbabilityTheory.gaussianConvolutionCondProduct` (`_def`, `_apply`),
  `PaperLib.ProbabilityTheory.gaussianConvolutionTailConst` (`_def`, `_apply`),
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_gaussianConvolutionCondProduct`,
  `PaperLib.ProbabilityTheory.entropy_sq_gaussianConvolutionCondProduct_le`,
  `PaperLib.ProbabilityTheory.contDiff1_and_fderiv_gaussianConvolutionCondProduct_integral`,
  `PaperLib.ProbabilityTheory.sqGradNorm_gaussianConvolutionCondProduct_sq_integral_le`.

## References

* R. Bauerschmidt and T. Bodineau, *A very simple proof of the LSI for high temperature spin
  systems*, Journal of Functional Analysis **276** (2019), 2582–2588,
  DOI `10.1016/j.jfa.2019.01.007`.
* M. Ledoux, *The Concentration of Measure Phenomenon*, Mathematical Surveys and Monographs
  **89**, AMS, 2005, DOI `10.1090/surv/089`.
* D. Bakry and M. Émery, *Diffusions hypercontractives*, Séminaire de Probabilités XIX (1985),
  DOI `10.1007/bfb0075847`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix MatrixOrder NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Part 1: Integrability and probability normalization -/

section IntegrabilityAndNormalization

private lemma integrable_exp_add_quad_tail {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ 2 ℓ)
    {c₀ r₀ C γ : ℝ} (hc₀ : 0 < c₀) (hr₀ : 0 ≤ r₀) (hC : 0 ≤ C) (hγ : γ < c₀) (b : ℝ)
    (hbound : ∀ x : ℝ, |iteratedDeriv 2 ℓ x| ≤ C)
    (htail : ∀ x : ℝ, r₀ ≤ |x| → c₀ ≤ -iteratedDeriv 2 ℓ x) :
    Integrable (fun x : ℝ ↦ Real.exp (ℓ x + (γ / 2) * x ^ 2 + b * x)) volume := by
  obtain ⟨V₁, V₂, hV₁_sc, hV₂_lip, heq⟩ :=
    MeasureTheory.Measure.exists_strongConvexOn_add_lipschitz_quadratic_tilt
      hℓ hc₀ hr₀ hC (-γ) b hbound htail
  refine (MeasureTheory.Measure.integrable_exp_neg_of_strongConvexOn_add_lipschitz
    (by linarith) hV₁_sc hV₂_lip).congr
    (.of_forall fun x ↦ congrArg Real.exp (by linarith [heq x]))

/-- **Integrability of quadratic plus tail-tilted Gibbs weights**: if `A` is positive semidefinite
and each coordinate potential `u j` satisfies a second-derivative tail bound with tail curvature
`c₀ > 0` and quadratic shift `γ < c₀`, then
`exp (-(1 / 2) * θᵀ A θ + ∑ j, (u j (θ j) + (γ / 2) * (θ j) ^ 2 + b j * θ j))` is integrable
against Lebesgue measure on `EuclideanSpace ℝ (Fin d)`. -/
theorem integrable_exp_quadForm_add_tailTilt {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA_psd : A.PosSemidef)
    {u : Fin d → ℝ → ℝ} (hu : ∀ j, ContDiff ℝ 2 (u j))
    {c₀ r₀ C : ℝ} (hc₀ : 0 < c₀) (hr₀ : 0 ≤ r₀) (hC : 0 ≤ C)
    (hbound : ∀ j x, |iteratedDeriv 2 (u j) x| ≤ C)
    (htail : ∀ j x, r₀ ≤ |x| → c₀ ≤ -iteratedDeriv 2 (u j) x)
    {γ : ℝ} (hγ : γ < c₀) (b : Fin d → ℝ) :
    Integrable (fun θ : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-(1 / 2) * (θ.ofLp ⬝ᵥ A *ᵥ θ.ofLp) +
        ∑ j : Fin d, (u j (θ.ofLp j) + (γ / 2) * (θ.ofLp j) ^ 2 + b j * θ.ofLp j))) volume := by
  let g : Fin d → ℝ → ℝ := fun j x ↦ Real.exp (u j x + (γ / 2) * x ^ 2 + b j * x)
  have hg_int (j : Fin d) : Integrable (g j) volume :=
    integrable_exp_add_quad_tail (hu j) hc₀ hr₀ hC hγ (b j) (hbound j) (htail j)
  have hprod_pi : Integrable (fun x : Fin d → ℝ ↦ ∏ j : Fin d, g j (x j)) volume := by
    rw [MeasureTheory.volume_pi]; exact Integrable.fintype_prod hg_int
  have hprod_eucl :
      Integrable (fun θ : EuclideanSpace ℝ (Fin d) ↦ ∏ j : Fin d, g j (θ.ofLp j)) volume := by
    have hmp := (PiLp.volume_preserving_toLp (Fin d)).symm (MeasurableEquiv.toLp 2 (Fin d → ℝ))
    exact hmp.integrable_comp_of_integrable hprod_pi |>.congr (.of_forall fun _ ↦ rfl)
  have hmeas : AEStronglyMeasurable
      (fun θ : EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-(1 / 2) * (θ.ofLp ⬝ᵥ A *ᵥ θ.ofLp) +
          ∑ j : Fin d, (u j (θ.ofLp j) + (γ / 2) * (θ.ofLp j) ^ 2 + b j * θ.ofLp j))) volume := by
    refine Real.continuous_exp.comp_aestronglyMeasurable ?_
    have hof : Continuous fun θ : EuclideanSpace ℝ (Fin d) ↦ θ.ofLp :=
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d ↦ ℝ).continuous
    have h1 : Continuous fun θ : EuclideanSpace ℝ (Fin d) ↦
        -(1 / 2) * (θ.ofLp ⬝ᵥ A *ᵥ θ.ofLp) :=
      (continuous_const (y := -(1 / 2 : ℝ))).mul
        (hof.dotProduct (continuous_const.matrix_mulVec hof))
    have h2 : Continuous fun θ : EuclideanSpace ℝ (Fin d) ↦
        ∑ j : Fin d, (u j (θ.ofLp j) + (γ / 2) * (θ.ofLp j) ^ 2 + b j * θ.ofLp j) := by
      refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
      have hj : Continuous fun θ : EuclideanSpace ℝ (Fin d) ↦ θ.ofLp j :=
        PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j
      have huj : Continuous (u j) := (hu j).continuous
      fun_prop
    exact (h1.add h2).aestronglyMeasurable
  refine hprod_eucl.mono' hmeas (.of_forall fun θ ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  have hqf : 0 ≤ θ.ofLp ⬝ᵥ A *ᵥ θ.ofLp := by
    simpa only [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA_psd).2 θ.ofLp
  linarith

/-- **Probability normalization for quadratic plus tail-tilted Gibbs weights**: if `A` is positive
semidefinite and each coordinate potential `u j` satisfies a second-derivative tail bound with tail
curvature `c₀ > 0` and quadratic shift `γ < c₀`, then the exponentially tilted Gibbs measure on
`EuclideanSpace ℝ (Fin d)` is a probability measure. -/
theorem isProbabilityMeasure_tilted_quadForm_add_tailTilt {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA_psd : A.PosSemidef)
    {u : Fin d → ℝ → ℝ} (hu : ∀ j, ContDiff ℝ 2 (u j))
    {c₀ r₀ C : ℝ} (hc₀ : 0 < c₀) (hr₀ : 0 ≤ r₀) (hC : 0 ≤ C)
    (hbound : ∀ j x, |iteratedDeriv 2 (u j) x| ≤ C)
    (htail : ∀ j x, r₀ ≤ |x| → c₀ ≤ -iteratedDeriv 2 (u j) x)
    {γ : ℝ} (hγ : γ < c₀) (b : Fin d → ℝ) :
    IsProbabilityMeasure
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).tilted
        (fun θ : EuclideanSpace ℝ (Fin d) ↦
          -(1 / 2) * (θ.ofLp ⬝ᵥ A *ᵥ θ.ofLp) +
            ∑ j : Fin d, (u j (θ.ofLp j) + (γ / 2) * (θ.ofLp j) ^ 2 + b j * θ.ofLp j))) :=
  isProbabilityMeasure_tilted
    (integrable_exp_quadForm_add_tailTilt hA_psd hu hc₀ hr₀ hC hbound htail hγ b)

/-- **Spectral-gap curvature threshold**: the spectral-gap inequality
`(2 / c₀) * exp (8 * r₀ ^ 2 * (c₀ + C) ^ 2 / (π * c₀)) ≤ (1 - η) * τSq` with `c₀ > 0`,
`τSq > 0`, and `η > 0` implies `τSq⁻¹ < c₀ / 2`. -/
theorem tauSq_inv_lt_half_c0_of_spectral_gap {c₀ r₀ C τSq η : ℝ}
    (hc₀ : 0 < c₀) (_hr₀ : 0 ≤ r₀) (_hC : 0 ≤ C) (hτ : 0 < τSq) (hη_pos : 0 < η)
    (hspec : (2 / c₀) * Real.exp (8 * r₀ ^ 2 * (c₀ + C) ^ 2 / (Real.pi * c₀)) ≤
      (1 - η) * τSq) :
    τSq⁻¹ < c₀ / 2 := by
  have hexp_ge : 1 ≤ Real.exp (8 * r₀ ^ 2 * (c₀ + C) ^ 2 / (Real.pi * c₀)) :=
    Real.one_le_exp (by positivity)
  have h1 : 2 / c₀ ≤ (1 - η) * τSq := by
    calc 2 / c₀ = (2 / c₀) * 1 := (mul_one _).symm
      _ ≤ (2 / c₀) * Real.exp (8 * r₀ ^ 2 * (c₀ + C) ^ 2 / (Real.pi * c₀)) :=
            mul_le_mul_of_nonneg_left hexp_ge (by positivity)
      _ ≤ (1 - η) * τSq := hspec
  have h3 : 2 / c₀ < τSq := h1.trans_lt (by nlinarith)
  calc τSq⁻¹ = 1 / τSq := (one_div τSq).symm
    _ < 1 / (2 / c₀) := one_div_lt_one_div_of_lt (by positivity) h3
    _ = c₀ / 2 := one_div_div 2 c₀

end IntegrabilityAndNormalization

/-! ### Part 2: General linearly tilted product measures -/

section LinearTiltedProduct

/-- One-dimensional linearly tilted Gibbs measure `x ↦ ℓ₀ j x + α * φ j * x` against Lebesgue
measure on `ℝ`. -/
def linearTiltedProduct1D {d : ℕ} (ℓ₀ : Fin d → ℝ → ℝ) (α : ℝ) (φ : Fin d → ℝ) (j : Fin d) :
    Measure ℝ :=
  (volume : Measure ℝ).tilted (fun x : ℝ ↦ ℓ₀ j x + α * φ j * x)

/-- Unapplied definitional equation for `PaperLib.ProbabilityTheory.linearTiltedProduct1D`. -/
theorem linearTiltedProduct1D_def {d : ℕ} (ℓ₀ : Fin d → ℝ → ℝ) (α : ℝ) (φ : Fin d → ℝ)
    (j : Fin d) :
    linearTiltedProduct1D ℓ₀ α φ j =
      (volume : Measure ℝ).tilted (fun x : ℝ ↦ ℓ₀ j x + α * φ j * x) := by
  rw [linearTiltedProduct1D]

/-- Applied definitional equation for `PaperLib.ProbabilityTheory.linearTiltedProduct1D`. -/
@[simp, grind =]
theorem linearTiltedProduct1D_apply {d : ℕ} (ℓ₀ : Fin d → ℝ → ℝ) (α : ℝ) (φ : Fin d → ℝ)
    (j : Fin d) :
    linearTiltedProduct1D ℓ₀ α φ j =
      (volume : Measure ℝ).tilted (fun x : ℝ ↦ ℓ₀ j x + α * φ j * x) := by
  rw [linearTiltedProduct1D]

/-- Product of one-dimensional linearly tilted Gibbs measures pushed forward to
`EuclideanSpace ℝ (Fin d)` via `WithLp.toLp 2`. -/
def linearTiltedProduct {d : ℕ} (ℓ₀ : Fin d → ℝ → ℝ) (α : ℝ) (φ : Fin d → ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi (linearTiltedProduct1D ℓ₀ α φ)).map (WithLp.toLp 2)

/-- Unapplied definitional equation for `PaperLib.ProbabilityTheory.linearTiltedProduct`. -/
theorem linearTiltedProduct_def {d : ℕ} (ℓ₀ : Fin d → ℝ → ℝ) (α : ℝ) (φ : Fin d → ℝ) :
    linearTiltedProduct ℓ₀ α φ =
      (Measure.pi (linearTiltedProduct1D ℓ₀ α φ)).map (WithLp.toLp 2) := by
  rw [linearTiltedProduct]

/-- Applied definitional equation for `PaperLib.ProbabilityTheory.linearTiltedProduct`. -/
@[simp, grind =]
theorem linearTiltedProduct_apply {d : ℕ} (ℓ₀ : Fin d → ℝ → ℝ) (α : ℝ) (φ : Fin d → ℝ) :
    linearTiltedProduct ℓ₀ α φ =
      (Measure.pi fun j : Fin d ↦
        (volume : Measure ℝ).tilted (fun x : ℝ ↦ ℓ₀ j x + α * φ j * x)).map
        (WithLp.toLp 2) := by rw [linearTiltedProduct_def]; rfl

private lemma measurePreserving_update_prod_pi {d : ℕ} {α : Fin d → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] (i : Fin d) :
    MeasurePreserving (fun q : (∀ j, α j) × α i ↦ Function.update q.1 i q.2)
      ((Measure.pi μ).prod (μ i)) (Measure.pi μ) := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e := MeasurableEquiv.piFinSuccAbove α i
    let mp := measurePreserving_piFinSuccAbove μ i
    have hsnd : MeasurePreserving (fun x : ∀ j, α j ↦ (e x).2)
        (Measure.pi μ) (Measure.pi fun j : Fin n ↦ μ (i.succAbove j)) :=
      measurePreserving_snd.comp mp
    have h1 : MeasurePreserving
        (fun q : (∀ j, α j) × α i ↦ (q.2, (e q.1).2))
        ((Measure.pi μ).prod (μ i))
        ((μ i).prod (Measure.pi fun j : Fin n ↦ μ (i.succAbove j))) :=
      (Measure.measurePreserving_swap).comp
        (hsnd.prod (MeasurePreserving.id (μ i)))
    have heq : (fun q : (∀ j, α j) × α i ↦ Function.update q.1 i q.2) =
        (fun p ↦ e.symm p) ∘ (fun q : (∀ j, α j) × α i ↦ (q.2, (e q.1).2)) := by
      ext q j
      change Function.update q.1 i q.2 j = e.symm (q.2, (e q.1).2) j
      have he_symm (a : α i) (w : ∀ k : Fin n, α (i.succAbove k)) :
          e.symm (a, w) = i.insertNth a w := rfl
      have he_snd (x : ∀ j, α j) : (e x).2 = i.removeNth x := rfl
      rw [he_symm, he_snd]
      by_cases hji : j = i
      · subst hji; simp
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
        simp [Fin.succAbove_ne]; rfl
    rw [heq]
    exact (mp.symm e).comp h1

private lemma integral_integral_update_pi {d : ℕ} {α : Fin d → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] (i : Fin d)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : (∀ j, α j) → E} (hh : Integrable h (Measure.pi μ)) :
    (∫ x, ∫ y, h (Function.update x i y) ∂μ i ∂Measure.pi μ) = ∫ x, h x ∂Measure.pi μ := by
  have hmp := measurePreserving_update_prod_pi μ i
  have hint : Integrable (fun q : (∀ j, α j) × α i ↦ h (Function.update q.1 i q.2))
      ((Measure.pi μ).prod (μ i)) := hmp.integrable_comp_of_integrable hh
  rw [← integral_prod _ hint]
  have heq := integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hh.aestronglyMeasurable)
  rw [hmp.map_eq] at heq
  exact heq.symm

private lemma sq_integral_mul_le_of_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
  have hconj : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h2 : (ENNReal.ofReal (2 : ℝ)) = 2 := by norm_num
  have hle := integral_mul_le_Lp_mul_Lq_of_nonneg hconj (.of_forall hf0)
    (.of_forall hg0) (h2 ▸ hf) (h2 ▸ hg)
  have hnn : 0 ≤ ∫ x, f x * g x ∂μ := integral_nonneg fun x ↦ mul_nonneg (hf0 x) (hg0 x)
  have hsq := pow_le_pow_left₀ hnn hle 2
  rw [mul_pow, one_div] at hsq
  have hsimp (u : α → ℝ) (hu : ∀ x, 0 ≤ u x) :
      ((∫ a : α, u a ^ (2 : ℝ) ∂μ) ^ (2 : ℝ)⁻¹) ^ (2 : ℕ) = ∫ a : α, u a ^ (2 : ℕ) ∂μ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun x ↦
      Real.rpow_nonneg (hu x) _)]
    simp
  simpa only [hsimp f hf0, hsimp g hg0] using hsq

private lemma sq_le_of_abs_le {a M : ℝ} (h : |a| ≤ M) : a ^ 2 ≤ M ^ 2 := by
  rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg a) h 2

private lemma tilted_eq_withDensity {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    (f : α → ℝ) :
    μ.tilted f =
      μ.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (f x) / ∫ y, Real.exp (f y) ∂μ)) :=
  Measure.ext fun s hs ↦ by rw [tilted_apply, withDensity_apply _ hs]

private lemma integrable_of_bounded_continuous {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [BorelSpace E] {ν : Measure E} [IsFiniteMeasure ν] {g : E → ℝ} (hg : Continuous g)
    (M : ℝ) (hbd : ∀ x, |g x| ≤ M) : Integrable g ν :=
  Integrable.of_bound hg.aestronglyMeasurable M
    (.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hbd x)

private lemma exists_bounds_of_compactSupport_contDiff1 {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f) (hf_cs : HasCompactSupport f) :
    ∃ (M_f M_df : ℝ), 0 ≤ M_f ∧ 0 ≤ M_df ∧
      (∀ θ, |f θ| ≤ M_f) ∧ (∀ θ, ‖fderiv ℝ f θ‖ ≤ M_df) := by
  obtain ⟨M_f, hM_f⟩ := hf_cs.exists_bound_of_continuous hf.continuous
  obtain ⟨M_df, hM_df⟩ := (hf_cs.fderiv ℝ).exists_bound_of_continuous
    (hf.continuous_fderiv one_ne_zero)
  exact ⟨max M_f 0, max M_df 0, le_max_right _ _, le_max_right _ _,
    fun θ ↦ (hM_f θ).trans (le_max_left _ _), fun θ ↦ (hM_df θ).trans (le_max_left _ _)⟩

private def iotaCLM {d : ℕ} (j : Fin d) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℝ (fun _ : Fin d ↦ ℝ) j)

private lemma iotaCLM_apply {d : ℕ} (j : Fin d) (r : ℝ) :
    iotaCLM j r = r • PiLp.single 2 j (1 : ℝ) := by
  ext k; by_cases hk : k = j <;> simp [iotaCLM, hk]

private lemma toLp_update_eq_add_iotaCLM {d : ℕ} (x : Fin d → ℝ) (j : Fin d) (y : ℝ) :
    WithLp.toLp 2 (Function.update x j y) =
      WithLp.toLp 2 (Function.update x j 0) + iotaCLM j y := by
  ext k; by_cases hk : k = j <;> simp [iotaCLM, hk]

private lemma contDiff1_update_toLp {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 1 f) (x : Fin d → ℝ) (j : Fin d) :
    ContDiff ℝ 1 (fun y : ℝ ↦ f (WithLp.toLp 2 (Function.update x j y))) := by
  rw [show (fun y : ℝ ↦ f (WithLp.toLp 2 (Function.update x j y))) =
    fun y : ℝ ↦ f (WithLp.toLp 2 (Function.update x j 0) + iotaCLM j y) from
    funext fun y ↦ congrArg f (toLp_update_eq_add_iotaCLM x j y)]
  exact hf.comp (contDiff_const.add (iotaCLM j).contDiff)

private lemma norm_fderiv_update_toLp_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 1 f) {M_df : ℝ} (hdf_bd : ∀ θ, ‖fderiv ℝ f θ‖ ≤ M_df)
    (x : Fin d → ℝ) (j : Fin d) (y : ℝ) :
    ‖fderiv ℝ (fun z : ℝ ↦ f (WithLp.toLp 2 (Function.update x j z))) y‖ ≤ M_df := by
  have hpyth := PiLp.norm_fderiv_sq_eq_sum_update_of_contDiff hf
    (WithLp.toLp 2 (Function.update x j y))
  have hupd_id :
      (fun z : ℝ ↦ f (WithLp.toLp 2
        (Function.update (WithLp.toLp 2 (Function.update x j y)).ofLp j z))) =
        fun z : ℝ ↦ f (WithLp.toLp 2 (Function.update x j z)) := by
    ext z; simp
  have hle_sum :
      ‖fderiv ℝ (fun z : ℝ ↦ f (WithLp.toLp 2 (Function.update x j z))) y‖ ^ 2 ≤
        ‖fderiv ℝ f (WithLp.toLp 2 (Function.update x j y))‖ ^ 2 := by
    rw [hpyth]
    have hsingle := Finset.single_le_sum (fun i _ ↦
      sq_nonneg ‖fderiv ℝ (fun z ↦ f (WithLp.toLp 2
        (Function.update (WithLp.toLp 2 (Function.update x j y)).ofLp i z)))
        ((WithLp.toLp 2 (Function.update x j y)) i)‖) (Finset.mem_univ j)
    rwa [hupd_id, PiLp.toLp_apply, Function.update_self] at hsingle
  have hMdf0 : 0 ≤ M_df := (norm_nonneg _).trans (hdf_bd 0)
  have hsq := hle_sum.trans (pow_le_pow_left₀ (norm_nonneg _) (hdf_bd _) 2)
  nlinarith [norm_nonneg (fderiv ℝ (fun z : ℝ ↦ f (WithLp.toLp 2 (Function.update x j z))) y)]

private lemma continuous_norm_fderiv_update_toLp_sq {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 1 f) (j : Fin d) :
    Continuous (fun x : Fin d → ℝ ↦
      ‖fderiv ℝ (fun z : ℝ ↦ f (WithLp.toLp 2 (Function.update x j z))) (x j)‖ ^ 2) := by
  have heq : (fun x : Fin d → ℝ ↦
      ‖fderiv ℝ (fun z : ℝ ↦ f (WithLp.toLp 2 (Function.update x j z))) (x j)‖ ^ 2) =
      fun x ↦ ‖fderiv ℝ f (WithLp.toLp 2 x) (PiLp.single 2 j (1 : ℝ))‖ ^ 2 := by
    ext x
    have hlin : HasFDerivAt (fun z : ℝ ↦ WithLp.toLp 2 (Function.update x j z))
        (iotaCLM j) (x j) := by
      rw [funext (toLp_update_eq_add_iotaCLM x j)]
      simpa using (iotaCLM j).hasFDerivAt.const_add (WithLp.toLp 2 (Function.update x j 0))
    have hfd : HasFDerivAt f (fderiv ℝ f (WithLp.toLp 2 x))
        (WithLp.toLp 2 (Function.update x j (x j))) := by
      rw [show WithLp.toLp 2 (Function.update x j (x j)) = WithLp.toLp 2 x from by ext k; simp]
      exact (hf.differentiable one_ne_zero (WithLp.toLp 2 x)).hasFDerivAt
    have hcomp := (hfd.comp (x j) hlin).fderiv
    change fderiv ℝ (fun z ↦ f (WithLp.toLp 2 (Function.update x j z))) (x j) = _ at hcomp
    rw [hcomp]
    have hop : ‖(fderiv ℝ f (WithLp.toLp 2 x)).comp (iotaCLM j)‖ =
        |fderiv ℝ f (WithLp.toLp 2 x) (PiLp.single 2 j (1 : ℝ))| := by
      refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun r ↦ ?_) ?_
      · rw [ContinuousLinearMap.comp_apply, iotaCLM_apply, map_smul, smul_eq_mul,
          Real.norm_eq_abs, abs_mul, mul_comm, Real.norm_eq_abs]
      · have h1 := ((fderiv ℝ f (WithLp.toLp 2 x)).comp (iotaCLM j)).le_opNorm (1 : ℝ)
        simpa only [ContinuousLinearMap.comp_apply, iotaCLM_apply, one_smul, Real.norm_eq_abs,
          norm_one, mul_one] using h1
    rw [hop, sq_abs, Real.norm_eq_abs, sq_abs]
  rw [heq]
  exact ((hf.continuous_fderiv one_ne_zero).comp
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)) |>.clm_apply continuous_const).norm.pow 2

private lemma update_update_idem {d : ℕ} (x : Fin d → ℝ) (j : Fin d) (y : ℝ) :
    Function.update (Function.update x j y) j = Function.update x j := by
  ext z; simp

private lemma integrable_norm_fderiv_update_toLp_sq {d : ℕ}
    {μ : Measure (Fin d → ℝ)} [IsFiniteMeasure μ]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f)
    {M_df : ℝ} (hdf_bd : ∀ θ, ‖fderiv ℝ f θ‖ ≤ M_df) (j : Fin d) :
    Integrable (fun x : Fin d → ℝ ↦
      ‖fderiv ℝ (fun z : ℝ ↦ f (WithLp.toLp 2 (Function.update x j z))) (x j)‖ ^ 2) μ :=
  integrable_of_bounded_continuous (continuous_norm_fderiv_update_toLp_sq hf j) (M_df ^ 2)
    fun x ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_update_toLp_le hf hdf_bd x j (x j)) 2

private lemma sum_integral_norm_fderiv_update_toLp_sq {d : ℕ}
    {q : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (q j)]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f)
    {M_df : ℝ} (hdf_bd : ∀ θ, ‖fderiv ℝ f θ‖ ≤ M_df) :
    (∑ j : Fin d,
        ∫ x, ‖fderiv ℝ (fun z : ℝ ↦ f (WithLp.toLp 2 (Function.update x j z))) (x j)‖ ^ 2
          ∂Measure.pi q) =
      ∫ θ, ‖fderiv ℝ f θ‖ ^ 2 ∂((Measure.pi q).map (WithLp.toLp 2)) := by
  rw [← integral_finsetSum Finset.univ fun j _ ↦
    integrable_norm_fderiv_update_toLp_sq hf hdf_bd j]
  have hpyth : (fun x : Fin d → ℝ ↦
      ∑ j : Fin d,
        ‖fderiv ℝ (fun z : ℝ ↦ f (WithLp.toLp 2 (Function.update x j z))) (x j)‖ ^ 2) =
      fun x ↦ ‖fderiv ℝ f (WithLp.toLp 2 x)‖ ^ 2 := by
    ext x
    simpa only [WithLp.ofLp_toLp, PiLp.toLp_apply] using
      (PiLp.norm_fderiv_sq_eq_sum_update_of_contDiff hf (WithLp.toLp 2 x)).symm
  rw [hpyth]
  exact (integral_map (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.aemeasurable
    ((hf.continuous_fderiv one_ne_zero).norm.pow 2).aestronglyMeasurable).symm


/-- **Probability normalization for linearly tilted product measures**: if each tilted density
`x ↦ exp (ℓ₀ j x + α * φ j * x)` is Lebesgue integrable on `ℝ`, then
`linearTiltedProduct ℓ₀ α φ` is a probability measure on `EuclideanSpace ℝ (Fin d)`. -/
theorem isProbabilityMeasure_linearTiltedProduct {d : ℕ} {ℓ₀ : Fin d → ℝ → ℝ}
    {α : ℝ} {φ : Fin d → ℝ}
    (h_int : ∀ j : Fin d, Integrable (fun x : ℝ ↦ Real.exp (ℓ₀ j x + α * φ j * x)) volume) :
    IsProbabilityMeasure (linearTiltedProduct ℓ₀ α φ) := by
  have (j : Fin d) : IsProbabilityMeasure (linearTiltedProduct1D ℓ₀ α φ j) :=
    isProbabilityMeasure_tilted (h_int j)
  exact ⟨by
    rw [linearTiltedProduct_def,
      Measure.map_apply (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable
        MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩


/-- **Tensorized `C¹` logarithmic Sobolev inequality for linearly tilted product measures**: if
each 1D factor measure `linearTiltedProduct1D ℓ₀ α φ j` satisfies `LogSobolevInequality C_LSI`,
then for every compactly supported `C¹` function `f` on `EuclideanSpace ℝ (Fin d)`,
`Ent(f²) ≤ 2 * C_LSI * ∫ ‖Df‖²` under `linearTiltedProduct ℓ₀ α φ`. -/
theorem entropy_sq_linearTiltedProduct_le {d : ℕ} {ℓ₀ : Fin d → ℝ → ℝ}
    {α : ℝ} {φ : Fin d → ℝ}
    (h_int : ∀ j : Fin d, Integrable (fun x : ℝ ↦ Real.exp (ℓ₀ j x + α * φ j * x)) volume)
    {C_LSI : ℝ}
    (h_lsi : ∀ j : Fin d, (linearTiltedProduct1D ℓ₀ α φ j).LogSobolevInequality C_LSI)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f) (hf_cs : HasCompactSupport f) :
    (linearTiltedProduct ℓ₀ α φ).entropy (fun θ ↦ f θ ^ 2) ≤
      (2 * C_LSI) * ∫ θ, ‖fderiv ℝ f θ‖ ^ 2 ∂(linearTiltedProduct ℓ₀ α φ) := by
  obtain ⟨M_f, M_df, _hMf0, _hMdf0, hf_bd, hdf_bd⟩ :=
    exists_bounds_of_compactSupport_contDiff1 hf hf_cs
  have hq_prob (j : Fin d) : IsProbabilityMeasure (linearTiltedProduct1D ℓ₀ α φ j) :=
    isProbabilityMeasure_tilted (h_int j)
  have _ : IsProbabilityMeasure (linearTiltedProduct ℓ₀ α φ) :=
    isProbabilityMeasure_linearTiltedProduct h_int
  let q := linearTiltedProduct1D ℓ₀ α φ
  let qPi := Measure.pi q
  let qEucl := linearTiltedProduct ℓ₀ α φ
  have hm : MeasurePreserving (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) qPi qEucl :=
    ⟨WithLp.measurable_toLp 2 _, rfl⟩
  let F : (Fin d → ℝ) → ℝ := fun x ↦ f (WithLp.toLp 2 x) ^ 2
  have hF_cont : Continuous F :=
    (hf.continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ))).pow 2
  obtain ⟨M_l, hM_l⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) (M_f ^ 2))).exists_bound_of_continuousOn
      Real.continuous_mul_log.continuousOn
  have hF_int : Integrable F qPi :=
    integrable_of_bounded_continuous hF_cont (M_f ^ 2) fun x ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]; exact sq_le_of_abs_le (hf_bd _)
  have hFlog_int : Integrable (fun x ↦ F x * Real.log (F x)) qPi :=
    integrable_of_bounded_continuous (Real.continuous_mul_log.comp hF_cont) M_l fun x ↦
      hM_l (F x) ⟨sq_nonneg _, sq_le_of_abs_le (hf_bd _)⟩
  have hg_sq_int := integrable_norm_fderiv_update_toLp_sq (μ := qPi) hf hdf_bd
  have hent_eq : qEucl.entropy (fun θ ↦ f θ ^ 2) = qPi.entropy F :=
    (hm.entropy_comp (hf.continuous.pow 2).aestronglyMeasurable
      (Real.continuous_mul_log.comp (hf.continuous.pow 2)).aestronglyMeasurable).symm
  have hcoord (j : Fin d) :
      ∫ x, (q j).entropy (fun y ↦ F (Function.update x j y)) ∂qPi ≤
        (2 * C_LSI) * ∫ x,
          ‖fderiv ℝ (fun z : ℝ ↦ f (WithLp.toLp 2 (Function.update x j z))) (x j)‖ ^ 2
          ∂qPi := by
    have hslice (x : Fin d → ℝ) :
        (q j).entropy (fun y ↦ F (Function.update x j y)) ≤
          (2 * C_LSI) * ∫ y,
            ‖fderiv ℝ (fun z : ℝ ↦ f (WithLp.toLp 2 (Function.update x j z))) y‖ ^ 2
            ∂q j :=
      (h_lsi j).apply_of_contDiff_one_of_bdd (contDiff1_update_toLp hf x j) (fun _ ↦ hf_bd _)
        (norm_fderiv_update_toLp_le hf hdf_bd x j)
    have hcongr (x : Fin d → ℝ) (y : ℝ) :
        ‖fderiv ℝ (fun z : ℝ ↦ f (WithLp.toLp 2 (Function.update x j z))) y‖ ^ 2 =
          ‖fderiv ℝ (fun z : ℝ ↦ f (WithLp.toLp 2
            (Function.update (Function.update x j y) j z))) ((Function.update x j y) j)‖ ^ 2 := by
      rw [update_update_idem, Function.update_self]
    have hRHS_eq :
        ∫ x, ∫ y, ‖fderiv ℝ (fun z : ℝ ↦ f (WithLp.toLp 2 (Function.update x j z))) y‖ ^ 2
            ∂q j ∂qPi =
          ∫ x, ‖fderiv ℝ (fun z : ℝ ↦ f (WithLp.toLp 2 (Function.update x j z))) (x j)‖ ^ 2
            ∂qPi := by
      rw [show (fun x ↦ ∫ y, ‖fderiv ℝ (fun z ↦ f (WithLp.toLp 2 (Function.update x j z))) y‖ ^ 2
          ∂q j) = fun x ↦ ∫ y, ‖fderiv ℝ (fun z ↦ f (WithLp.toLp 2
          (Function.update (Function.update x j y) j z))) ((Function.update x j y) j)‖ ^ 2 ∂q j from
        funext fun x ↦ integral_congr_ae (.of_forall fun y ↦ hcongr x y)]
      exact integral_integral_update_pi q j (hg_sq_int j)
    have hRHS_int :
        Integrable (fun x ↦
          (2 * C_LSI) * ∫ y,
            ‖fderiv ℝ (fun z : ℝ ↦ f (WithLp.toLp 2 (Function.update x j z))) y‖ ^ 2
            ∂q j) qPi := by
      have hm_upd := (measurePreserving_update_prod_pi q j).integrable_comp_of_integrable
        (hg_sq_int j)
      refine (hm_upd.integral_prod_left.const_mul (2 * C_LSI)).congr (.of_forall fun x ↦ ?_)
      dsimp only; congr 1; exact integral_congr_ae (.of_forall fun y ↦ (hcongr x y).symm)
    calc ∫ x, (q j).entropy (fun y ↦ F (Function.update x j y)) ∂qPi
        ≤ ∫ x, (2 * C_LSI) *
            ∫ y, ‖fderiv ℝ (fun z : ℝ ↦ f (WithLp.toLp 2 (Function.update x j z))) y‖ ^ 2
              ∂q j ∂qPi :=
          integral_mono (Measure.integrable_entropy_update_pi q (fun _ ↦ sq_nonneg _)
            hF_int hFlog_int j) hRHS_int hslice
      _ = (2 * C_LSI) * ∫ x,
            ∫ y, ‖fderiv ℝ (fun z : ℝ ↦ f (WithLp.toLp 2 (Function.update x j z))) y‖ ^ 2
              ∂q j ∂qPi := integral_const_mul _ _
      _ = (2 * C_LSI) * ∫ x,
            ‖fderiv ℝ (fun z : ℝ ↦ f (WithLp.toLp 2 (Function.update x j z))) (x j)‖ ^ 2
              ∂qPi := by rw [hRHS_eq]
  have henergy_eq := sum_integral_norm_fderiv_update_toLp_sq (q := q) hf hdf_bd
  calc qEucl.entropy (fun θ ↦ f θ ^ 2)
      = qPi.entropy F := hent_eq
    _ ≤ ∑ j : Fin d, ∫ x, (q j).entropy (fun y ↦ F (Function.update x j y)) ∂qPi :=
        Measure.entropy_pi_le q (fun _ ↦ sq_nonneg _) hF_int hFlog_int
    _ ≤ ∑ j : Fin d, (2 * C_LSI) *
          ∫ x, ‖fderiv ℝ (fun z : ℝ ↦ f (WithLp.toLp 2 (Function.update x j z))) (x j)‖ ^ 2
            ∂qPi := Finset.sum_le_sum fun j _ ↦ hcoord j
    _ = (2 * C_LSI) * ∑ j : Fin d,
          ∫ x, ‖fderiv ℝ (fun z : ℝ ↦ f (WithLp.toLp 2 (Function.update x j z))) (x j)‖ ^ 2
            ∂qPi := (Finset.mul_sum _ _ _).symm
    _ = (2 * C_LSI) * ∫ θ, ‖fderiv ℝ f θ‖ ^ 2 ∂qEucl := by rw [henergy_eq]; rfl

private lemma integrable_id_linearTilted1D {ℓ_j : ℝ → ℝ} (hℓ_cont : Continuous ℓ_j)
    {α t : ℝ} (h_int : Integrable (fun x : ℝ ↦ Real.exp (ℓ_j x + α * t * x)) volume)
    (K_d : ℝ) (c : ℝ) (hc : 0 < c)
    (hdom : ∀ x : ℝ, |x| * Real.exp (ℓ_j x + α * t * x) ≤ K_d * Real.exp (-c * x ^ 2)) :
    Integrable (id : ℝ → ℝ) ((volume : Measure ℝ).tilted (fun x : ℝ ↦ ℓ_j x + α * t * x)) := by
  rw [integrable_tilted_iff h_int]
  have hcont : Continuous (fun y : ℝ ↦ Real.exp (ℓ_j y + α * t * y) • id y) :=
    (Real.continuous_exp.comp (hℓ_cont.add (continuous_const.mul continuous_id))).smul continuous_id
  refine ((integrable_exp_neg_mul_sq hc).const_mul K_d).mono' hcont.aestronglyMeasurable
    (.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  exact hdom y

private lemma linearTilted1D_integrable_of_dom {d : ℕ} {ℓ₀ : Fin d → ℝ → ℝ}
    (hℓ₀_cont : ∀ j, Continuous (ℓ₀ j)) {α : ℝ}
    (hdom : ∀ {M_t : ℝ}, 0 ≤ M_t → ∀ j : Fin d, ∃ (K : ℝ) (c : ℝ), 0 < K ∧ 0 < c ∧
      ∀ t x : ℝ, |t| ≤ M_t →
        Real.exp (ℓ₀ j x + α * t * x) ≤ K * Real.exp (-c * x ^ 2) ∧
        |x| * Real.exp (ℓ₀ j x + α * t * x) ≤ K * Real.exp (-c * x ^ 2))
    (j : Fin d) (t : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (ℓ₀ j x + α * t * x)) volume := by
  obtain ⟨K, c, _, hc, hK⟩ := hdom (abs_nonneg t) j
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (ℓ₀ j x + α * t * x)) volume :=
    (Real.continuous_exp.comp
      ((hℓ₀_cont j).add (continuous_const.mul continuous_id))).aestronglyMeasurable
  refine ((integrable_exp_neg_mul_sq hc).const_mul K).mono' hmeas (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (hK t x le_rfl).1

private lemma linearTilted1D_partition_hasDerivAt_and_contDiff1 {d : ℕ} {ℓ₀ : Fin d → ℝ → ℝ}
    (hℓ₀_cont : ∀ j, Continuous (ℓ₀ j)) {α : ℝ}
    (hdom : ∀ {M_t : ℝ}, 0 ≤ M_t → ∀ j : Fin d, ∃ (K : ℝ) (c : ℝ), 0 < K ∧ 0 < c ∧
      ∀ t x : ℝ, |t| ≤ M_t →
        Real.exp (ℓ₀ j x + α * t * x) ≤ K * Real.exp (-c * x ^ 2) ∧
        |x| * Real.exp (ℓ₀ j x + α * t * x) ≤ K * Real.exp (-c * x ^ 2)) :
    (∀ (j : Fin d) (t₀ : ℝ), HasDerivAt
      (fun t : ℝ ↦ ∫ x : ℝ, Real.exp (ℓ₀ j x + α * t * x) ∂volume)
      (∫ x : ℝ, (α * x) * Real.exp (ℓ₀ j x + α * t₀ * x) ∂volume) t₀) ∧
    (∀ j : Fin d, ContDiff ℝ 1
      (fun t : ℝ ↦ ∫ x : ℝ, Real.exp (ℓ₀ j x + α * t * x) ∂volume)) := by
  have hhd (j : Fin d) (t₀ : ℝ) :
      HasDerivAt (fun t : ℝ ↦ ∫ x : ℝ, Real.exp (ℓ₀ j x + α * t * x) ∂volume)
        (∫ x : ℝ, (α * x) * Real.exp (ℓ₀ j x + α * t₀ * x) ∂volume) t₀ := by
    obtain ⟨K, c, _, hc, hK⟩ := hdom (by positivity : 0 ≤ |t₀| + 1) j
    have hgauss : Integrable (fun x : ℝ ↦ (|α| * K) * Real.exp (-c * x ^ 2)) volume :=
      (integrable_exp_neg_mul_sq hc).const_mul _
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun t x ↦ Real.exp (ℓ₀ j x + α * t * x))
      (F' := fun t x ↦ (α * x) * Real.exp (ℓ₀ j x + α * t * x))
      (x₀ := t₀) (bound := fun x ↦ (|α| * K) * Real.exp (-c * x ^ 2))
      (s := Metric.ball t₀ 1) (Metric.ball_mem_nhds t₀ zero_lt_one)
      (.of_forall fun t ↦ (Real.continuous_exp.comp
        ((hℓ₀_cont j).add (continuous_const.mul continuous_id))).aestronglyMeasurable)
      (linearTilted1D_integrable_of_dom hℓ₀_cont hdom j t₀)
      (((continuous_const.mul continuous_id).mul (Real.continuous_exp.comp
        ((hℓ₀_cont j).add (continuous_const.mul continuous_id)))).aestronglyMeasurable)
      (.of_forall fun x t ht ↦ ?_) hgauss (.of_forall fun x t _ ↦ ?_)).2
    · have ht_abs : |t| ≤ |t₀| + 1 := by
        rw [Metric.mem_ball, Real.dist_eq] at ht; linarith [abs_sub_abs_le_abs_sub t t₀]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc,
        mul_assoc |α| K]
      exact mul_le_mul_of_nonneg_left (hK t x ht_abs).2 (abs_nonneg α)
    · have h1 : HasDerivAt (fun s : ℝ ↦ ℓ₀ j x + α * s * x) (α * x) t := by
        simpa [mul_comm, mul_assoc] using
          (((hasDerivAt_id t).const_mul α).mul_const x).const_add (ℓ₀ j x)
      simpa only [mul_comm] using h1.exp
  refine ⟨hhd, fun j ↦ contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hhd j t).differentiableAt, ?_⟩⟩
  rw [show deriv (fun t : ℝ ↦ ∫ x : ℝ, Real.exp (ℓ₀ j x + α * t * x) ∂volume) =
      fun t ↦ ∫ x : ℝ, (α * x) * Real.exp (ℓ₀ j x + α * t * x) ∂volume from
    funext fun t ↦ (hhd j t).deriv, continuous_iff_continuousAt]
  intro t₀
  obtain ⟨K, c, _, hc, hK⟩ := hdom (by positivity : 0 ≤ |t₀| + 1) j
  have hgauss : Integrable (fun x : ℝ ↦ (|α| * K) * Real.exp (-c * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq hc).const_mul _
  have hcontOn :
      ContinuousOn (fun t ↦ ∫ x : ℝ, (α * x) * Real.exp (ℓ₀ j x + α * t * x) ∂volume)
        (Metric.ball t₀ 1) := by
    refine continuousOn_of_dominated
      (fun t _ ↦ (((continuous_const.mul continuous_id).mul (Real.continuous_exp.comp
        ((hℓ₀_cont j).add (continuous_const.mul continuous_id)))).aestronglyMeasurable))
      (fun t ht ↦ .of_forall fun x ↦ ?_) hgauss
      (.of_forall fun x ↦ Continuous.continuousOn (by fun_prop))
    have ht_abs : |t| ≤ |t₀| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at ht; linarith [abs_sub_abs_le_abs_sub t t₀]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc,
      mul_assoc |α| K]
    exact mul_le_mul_of_nonneg_left (hK t x ht_abs).2 (abs_nonneg α)
  exact hcontOn.continuousAt (Metric.ball_mem_nhds t₀ zero_lt_one)


end LinearTiltedProduct

/-! ### Part 3: Gaussian-convolution conditional product specializations -/

section GaussianConvolutionMixture

/-- One-dimensional conditional tilted measure `q_{j, φ_j}` in the Gaussian-convolution
decomposition. -/
def gaussianConvolutionCond1D {d : ℕ} (u : Fin d → ℝ → ℝ) (a_eff : ℝ) (b : Fin d → ℝ)
    (τSq : ℝ) (φ : Fin d → ℝ) (j : Fin d) : Measure ℝ :=
  linearTiltedProduct1D (fun i x ↦ u i x - (a_eff / 2) * x ^ 2 + b i * x) τSq⁻¹ φ j

/-- Unapplied definitional equation for `PaperLib.ProbabilityTheory.gaussianConvolutionCond1D`. -/
theorem gaussianConvolutionCond1D_def {d : ℕ} (u : Fin d → ℝ → ℝ) (a_eff : ℝ) (b : Fin d → ℝ)
    (τSq : ℝ) (φ : Fin d → ℝ) (j : Fin d) :
    gaussianConvolutionCond1D u a_eff b τSq φ j =
      (volume : Measure ℝ).tilted
        (MeasureTheory.Measure.gaussianConvolutionTilt1D (u j) a_eff (b j) τSq (φ j)) := by
  rw [gaussianConvolutionCond1D, linearTiltedProduct1D_def,
    MeasureTheory.Measure.gaussianConvolutionTilt1D_def]
  congr 1; ext x; ring

/-- Applied definitional equation for `PaperLib.ProbabilityTheory.gaussianConvolutionCond1D`. -/
@[simp, grind =]
theorem gaussianConvolutionCond1D_apply {d : ℕ} (u : Fin d → ℝ → ℝ) (a_eff : ℝ) (b : Fin d → ℝ)
    (τSq : ℝ) (φ : Fin d → ℝ) (j : Fin d) :
    gaussianConvolutionCond1D u a_eff b τSq φ j =
      (volume : Measure ℝ).tilted
        (fun x ↦ u j x - (a_eff / 2) * x ^ 2 + (b j + φ j / τSq) * x) := by
  rw [gaussianConvolutionCond1D_def, MeasureTheory.Measure.gaussianConvolutionTilt1D_def]

/-- Product conditional tilted measure on `EuclideanSpace ℝ (Fin d)` given latent vector `φ`. -/
def gaussianConvolutionCondProduct {d : ℕ} (u : Fin d → ℝ → ℝ) (a_eff : ℝ) (b : Fin d → ℝ)
    (τSq : ℝ) (φ : Fin d → ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi (gaussianConvolutionCond1D u a_eff b τSq φ)).map (WithLp.toLp 2)

/-- Unapplied definitional equation for
`PaperLib.ProbabilityTheory.gaussianConvolutionCondProduct`. -/
theorem gaussianConvolutionCondProduct_def {d : ℕ} (u : Fin d → ℝ → ℝ) (a_eff : ℝ) (b : Fin d → ℝ)
    (τSq : ℝ) (φ : Fin d → ℝ) :
    gaussianConvolutionCondProduct u a_eff b τSq φ =
      (Measure.pi (gaussianConvolutionCond1D u a_eff b τSq φ)).map (WithLp.toLp 2) := by
  rw [gaussianConvolutionCondProduct]

/-- Applied definitional equation for
`PaperLib.ProbabilityTheory.gaussianConvolutionCondProduct`. -/
@[simp, grind =]
theorem gaussianConvolutionCondProduct_apply {d : ℕ} (u : Fin d → ℝ → ℝ) (a_eff : ℝ)
    (b : Fin d → ℝ) (τSq : ℝ) (φ : Fin d → ℝ) :
    gaussianConvolutionCondProduct u a_eff b τSq φ =
      (Measure.pi fun j : Fin d ↦
        (volume : Measure ℝ).tilted
          (MeasureTheory.Measure.gaussianConvolutionTilt1D (u j) a_eff (b j) τSq (φ j))).map
        (WithLp.toLp 2) := by
  rw [gaussianConvolutionCondProduct_def]
  exact congrArg (Measure.map (WithLp.toLp 2))
    (congrArg Measure.pi (funext fun j ↦ gaussianConvolutionCond1D_def u a_eff b τSq φ j))

private lemma gaussianConvolutionCondProduct_eq_linearTiltedProduct {d : ℕ}
    (u : Fin d → ℝ → ℝ) (a_eff : ℝ) (b : Fin d → ℝ) (τSq : ℝ) (φ : Fin d → ℝ) :
    gaussianConvolutionCondProduct u a_eff b τSq φ =
      linearTiltedProduct (fun i x ↦ u i x - (a_eff / 2) * x ^ 2 + b i * x) τSq⁻¹ φ := by
  rw [gaussianConvolutionCondProduct_def, linearTiltedProduct_def]; rfl

/-- Univariate Holley–Stroock / Bardet–Gozlan–Malrieu–Zitt tail-curvature LSI constant
`(4 / c₀) * exp (8 * r₀ ^ 2 * (c₀ + C) ^ 2 / (π * c₀))`. -/
def gaussianConvolutionTailConst (c₀ r₀ C : ℝ) : ℝ :=
  (4 / c₀) * Real.exp (8 * r₀ ^ 2 * (c₀ + C) ^ 2 / (Real.pi * c₀))

/-- Unapplied definitional equation for
`PaperLib.ProbabilityTheory.gaussianConvolutionTailConst`. -/
theorem gaussianConvolutionTailConst_def :
    gaussianConvolutionTailConst =
      fun c₀ r₀ C : ℝ ↦ (4 / c₀) * Real.exp (8 * r₀ ^ 2 * (c₀ + C) ^ 2 / (Real.pi * c₀)) := by
  ext c₀ r₀ C; rw [gaussianConvolutionTailConst]

/-- Applied definitional equation for `PaperLib.ProbabilityTheory.gaussianConvolutionTailConst`. -/
@[simp, grind =]
theorem gaussianConvolutionTailConst_apply (c₀ r₀ C : ℝ) :
    gaussianConvolutionTailConst c₀ r₀ C =
      (4 / c₀) * Real.exp (8 * r₀ ^ 2 * (c₀ + C) ^ 2 / (Real.pi * c₀)) := by
  rw [gaussianConvolutionTailConst]

private lemma integrable_exp_gcl1D {d : ℕ} {u : Fin d → ℝ → ℝ} (hu : ∀ j, ContDiff ℝ 2 (u j))
    {c₀ r₀ C a_eff τSq : ℝ} (hc₀ : 0 < c₀) (hr₀ : 0 ≤ r₀) (hC : 0 ≤ C) (ha : 0 ≤ a_eff)
    (b : Fin d → ℝ) (hbound : ∀ j x, |iteratedDeriv 2 (u j) x| ≤ C)
    (htail : ∀ j x, r₀ ≤ |x| → c₀ ≤ -iteratedDeriv 2 (u j) x) (j : Fin d) (t : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp ((u j x - (a_eff / 2) * x ^ 2 + b j * x) + τSq⁻¹ * t * x))
      volume := by
  have heq : (fun x : ℝ ↦ Real.exp ((u j x - (a_eff / 2) * x ^ 2 + b j * x) + τSq⁻¹ * t * x)) =
      fun x : ℝ ↦ Real.exp (u j x - (a_eff / 2) * x ^ 2 + (b j + t / τSq) * x) :=
    funext fun x ↦ congrArg Real.exp (by rw [div_eq_mul_inv]; ring)
  rw [heq]
  exact MeasureTheory.Measure.integrable_exp_quadraticTilt_of_deriv2_tail
    (hu j) hc₀ hr₀ hC ha (b j + t / τSq) (hbound j) (htail j)

private lemma logSobolevInequality_gcl1D {d : ℕ} {u : Fin d → ℝ → ℝ}
    (hu : ∀ j, ContDiff ℝ 2 (u j)) {c₀ r₀ C a_eff τSq : ℝ} (hc₀ : 0 < c₀) (hr₀ : 0 ≤ r₀)
    (hC : 0 ≤ C) (ha : 0 ≤ a_eff) (b : Fin d → ℝ) (hbound : ∀ j x, |iteratedDeriv 2 (u j) x| ≤ C)
    (htail : ∀ j x, r₀ ≤ |x| → c₀ ≤ -iteratedDeriv 2 (u j) x) (ψ : Fin d → ℝ) (j : Fin d) :
    (linearTiltedProduct1D (fun i x ↦ u i x - (a_eff / 2) * x ^ 2 + b i * x)
        τSq⁻¹ ψ j).LogSobolevInequality
      (gaussianConvolutionTailConst c₀ r₀ C / 2) := by
  have htilt_eq :
      linearTiltedProduct1D (fun i x ↦ u i x - (a_eff / 2) * x ^ 2 + b i * x) τSq⁻¹ ψ j =
        (volume : Measure ℝ).tilted
          (fun x ↦ u j x - (a_eff / 2) * x ^ 2 + (b j + ψ j / τSq) * x) := by
    rw [linearTiltedProduct1D_def]
    congr 1; ext x; rw [div_eq_mul_inv]; ring
  rw [htilt_eq, gaussianConvolutionTailConst_apply,
    show (4 / c₀ * Real.exp (8 * r₀ ^ 2 * (c₀ + C) ^ 2 / (Real.pi * c₀))) / 2 =
      (2 / c₀) * Real.exp (8 * r₀ ^ 2 * (c₀ + C) ^ 2 / (Real.pi * c₀)) by ring]
  exact MeasureTheory.Measure.logSobolevInequality_of_logDensity_quadraticTilt
    (hu j) hc₀ hr₀ hC ha (b j + ψ j / τSq) (hbound j) (htail j)

/-- Probability normalization of the Euclidean conditional product measure
`gaussianConvolutionCondProduct`. -/
theorem isProbabilityMeasure_gaussianConvolutionCondProduct {d : ℕ} {u : Fin d → ℝ → ℝ}
    (hu : ∀ j, ContDiff ℝ 2 (u j)) {c₀ r₀ C a_eff τSq : ℝ} (hc₀ : 0 < c₀) (hr₀ : 0 ≤ r₀)
    (hC : 0 ≤ C) (ha : 0 ≤ a_eff) (b : Fin d → ℝ) (_hτ : 0 < τSq)
    (hbound : ∀ j x, |iteratedDeriv 2 (u j) x| ≤ C)
    (htail : ∀ j x, r₀ ≤ |x| → c₀ ≤ -iteratedDeriv 2 (u j) x) (φ : Fin d → ℝ) :
    IsProbabilityMeasure (gaussianConvolutionCondProduct u a_eff b τSq φ) := by
  rw [gaussianConvolutionCondProduct_eq_linearTiltedProduct]
  exact isProbabilityMeasure_linearTiltedProduct fun j ↦
    integrable_exp_gcl1D hu hc₀ hr₀ hC ha b hbound htail j (φ j)

/-- Tensorized `C¹` logarithmic Sobolev inequality for the conditional product measure
`gaussianConvolutionCondProduct` on compactly supported test functions. -/
theorem entropy_sq_gaussianConvolutionCondProduct_le {d : ℕ} {u : Fin d → ℝ → ℝ}
    (hu : ∀ j, ContDiff ℝ 2 (u j)) {c₀ r₀ C a_eff τSq : ℝ} (hc₀ : 0 < c₀) (hr₀ : 0 ≤ r₀)
    (hC : 0 ≤ C) (ha : 0 ≤ a_eff) (b : Fin d → ℝ) (_hτ : 0 < τSq)
    (hbound : ∀ j x, |iteratedDeriv 2 (u j) x| ≤ C)
    (htail : ∀ j x, r₀ ≤ |x| → c₀ ≤ -iteratedDeriv 2 (u j) x) (φ : Fin d → ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f) (hf_cs : HasCompactSupport f) :
    (gaussianConvolutionCondProduct u a_eff b τSq φ).entropy (fun θ ↦ f θ ^ 2) ≤
      gaussianConvolutionTailConst c₀ r₀ C *
        ∫ θ, ‖fderiv ℝ f θ‖ ^ 2 ∂(gaussianConvolutionCondProduct u a_eff b τSq φ) := by
  have h2C : 2 * (gaussianConvolutionTailConst c₀ r₀ C / 2) =
      gaussianConvolutionTailConst c₀ r₀ C := by ring
  rw [gaussianConvolutionCondProduct_eq_linearTiltedProduct, ← h2C]
  exact entropy_sq_linearTiltedProduct_le
    (fun j ↦ integrable_exp_gcl1D hu hc₀ hr₀ hC ha b hbound htail j (φ j))
    (logSobolevInequality_gcl1D hu hc₀ hr₀ hC ha b hbound htail φ) hf hf_cs

private lemma gcl1D_dom {d : ℕ} {u : Fin d → ℝ → ℝ} (hu : ∀ j, ContDiff ℝ 2 (u j))
    {c₀ r₀ C a_eff τSq : ℝ} (hc₀ : 0 < c₀) (hr₀ : 0 ≤ r₀) (hC : 0 ≤ C) (ha : 0 ≤ a_eff)
    (b : Fin d → ℝ) (hτ : 0 < τSq) (hbound : ∀ j x, |iteratedDeriv 2 (u j) x| ≤ C)
    (htail : ∀ j x, r₀ ≤ |x| → c₀ ≤ -iteratedDeriv 2 (u j) x) {M_t : ℝ} (hMt : 0 ≤ M_t)
    (j : Fin d) :
    ∃ (K : ℝ) (c : ℝ), 0 < K ∧ 0 < c ∧ ∀ t x : ℝ, |t| ≤ M_t →
      Real.exp ((u j x - (a_eff / 2) * x ^ 2 + b j * x) + τSq⁻¹ * t * x) ≤
        K * Real.exp (-c * x ^ 2) ∧
      |x| * Real.exp ((u j x - (a_eff / 2) * x ^ 2 + b j * x) + τSq⁻¹ * t * x) ≤
        K * Real.exp (-c * x ^ 2) := by
  obtain ⟨K, hK, hdom⟩ := MeasureTheory.Measure.exists_gaussian_dominator_tilt1D
    (hu j) hc₀ hr₀ hC ha (b j) hτ (hbound j) (htail j) hMt
  refine ⟨K, c₀ / 4, hK, by positivity, fun t x ht ↦ ?_⟩
  have heq : (u j x - (a_eff / 2) * x ^ 2 + b j * x) + τSq⁻¹ * t * x =
      MeasureTheory.Measure.gaussianConvolutionTilt1D (u j) a_eff (b j) τSq t x := by
    rw [MeasureTheory.Measure.gaussianConvolutionTilt1D_apply, div_eq_mul_inv]; ring
  rw [heq]
  exact ⟨(hdom t x ht).1, (hdom t x ht).2.1⟩


end GaussianConvolutionMixture

end PaperLib.ProbabilityTheory
