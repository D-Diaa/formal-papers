module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Probability.Distributions.Fernique
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Gaussian Correlation Interpolation and Overlap Correlation Functionals

This module defines the affine-orthogonal Gaussian correlation interpolation
`PaperLib.ProbabilityTheory.gaussianCorrInterp` and the Gaussian overlap correlation functionals
`PaperLib.ProbabilityTheory.gaussianOverlapCorr` ($\Gamma_A(\tau)$) and
`PaperLib.ProbabilityTheory.normalizedGaussianOverlapCorr` ($\chi_A(\tau)$), and establishes their
foundational algebraic, distributional, integrability, coordinate-decomposition, and endpoint
properties.

## Main definitions

- `PaperLib.ProbabilityTheory.gaussianCorrInterp`: the correlation interpolation
  $I_\tau(g, g') = (1 - \tau) g + \sqrt{2\tau - \tau^2}\,g'$.
- `PaperLib.ProbabilityTheory.gaussianOverlapCorr`: $\Gamma_A(\tau) = \mathbb{E}[\langle A(G),
  A(I_\tau(G, G'))\rangle]$ under `stdGaussian (EuclideanSpace ℝ ι)`.
- `PaperLib.ProbabilityTheory.normalizedGaussianOverlapCorr`: $\chi_A(\tau) = N^{-1} \Gamma_A(\tau)$
  for `A : EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin N)`.

## Main results

- `PaperLib.ProbabilityTheory.measurePreserving_gaussianCorrInterp`: rotational pushforward
  invariance $(I_\tau)_\#(\gamma_F \otimes \gamma_F) = \gamma_F$ for $\tau \in [0, 1]$ on every
  finite-dimensional real inner product space $F$.
- `PaperLib.ProbabilityTheory.integrable_inner_comp_gaussianCorrInterp_of_lipschitzWith`,
  `PaperLib.ProbabilityTheory.gaussianOverlapCorr_eq_sum_coords`,
  `PaperLib.ProbabilityTheory.normalizedGaussianOverlapCorr_eq_sum_coords`: integrability and
  coordinate decomposition for Lipschitz observables.
- `PaperLib.ProbabilityTheory.gaussianOverlapCorr_zero`,
  `PaperLib.ProbabilityTheory.gaussianOverlapCorr_one`,
  `PaperLib.ProbabilityTheory.normalizedGaussianOverlapCorr_zero`,
  `PaperLib.ProbabilityTheory.normalizedGaussianOverlapCorr_one`: endpoint evaluations at
  $\tau = 0$ and $\tau = 1$.

## References

* F. Guerra and F. L. Toninelli, *The Thermodynamic Limit in Mean Field Spin Glass Models*,
  Comm. Math. Phys. 230 (2002), 71–79, DOI: 10.1007/s00220-002-0699-y.
* M. Talagrand, *Construction of pure states in mean field models for spin glasses*,
  Probab. Theory Related Fields 148 (2009), 601–643, DOI: 10.1007/s00440-009-0242-6.
* D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer (2013),
  DOI: 10.1007/978-1-4614-6289-7.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### Gaussian correlation interpolation -/

section CorrelationInterpolation

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Affine-orthogonal Gaussian correlation interpolation
$I_\tau(g, g') = (1 - \tau) g + \sqrt{2\tau - \tau^2}\,g'$. -/
def gaussianCorrInterp (τ : ℝ) (g g' : E) : E :=
  (1 - τ) • g + Real.sqrt (2 * τ - τ ^ 2) • g'

lemma gaussianCorrInterp_def (τ : ℝ) (g g' : E) :
    gaussianCorrInterp τ g g' = (1 - τ) • g + Real.sqrt (2 * τ - τ ^ 2) • g' := by rfl

@[simp, grind =] lemma gaussianCorrInterp_zero (g g' : E) :
    gaussianCorrInterp 0 g g' = g := by
  simp [gaussianCorrInterp_def]

@[simp, grind =] lemma gaussianCorrInterp_one (g g' : E) :
    gaussianCorrInterp 1 g g' = g' := by
  rw [gaussianCorrInterp_def]
  norm_num

@[simp, grind =] lemma gaussianCorrInterp_zero_vectors (τ : ℝ) :
    gaussianCorrInterp τ (0 : E) 0 = 0 := by
  simp [gaussianCorrInterp_def]

@[simp, grind =] lemma gaussianCorrInterp_add (τ : ℝ) (g h g' h' : E) :
    gaussianCorrInterp τ (g + h) (g' + h') =
      gaussianCorrInterp τ g g' + gaussianCorrInterp τ h h' := by
  simp only [gaussianCorrInterp_def, smul_add]
  abel

@[simp, grind =] lemma gaussianCorrInterp_sub (τ : ℝ) (g h g' h' : E) :
    gaussianCorrInterp τ (g - h) (g' - h') =
      gaussianCorrInterp τ g g' - gaussianCorrInterp τ h h' := by
  simp only [gaussianCorrInterp_def, smul_sub]
  abel

@[simp, grind =] lemma gaussianCorrInterp_smul (τ c : ℝ) (g g' : E) :
    gaussianCorrInterp τ (c • g) (c • g') = c • gaussianCorrInterp τ g g' := by
  simp only [gaussianCorrInterp_def, smul_add, smul_comm _ c]

private lemma two_mul_sub_sq_nonneg {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    0 ≤ 2 * τ - τ ^ 2 := by
  nlinarith [hτ.1, hτ.2]

/-- Unit-circle identity $(1 - \tau)^2 + (\sqrt{2\tau - \tau^2})^2 = 1$ for $\tau \in [0, 1]$. -/
theorem one_sub_sq_add_sqrt_sq {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    (1 - τ) ^ 2 + (Real.sqrt (2 * τ - τ ^ 2)) ^ 2 = 1 := by
  rw [Real.sq_sqrt (two_mul_sub_sq_nonneg hτ)]
  ring

/-- Trigonometric parametrization of `gaussianCorrInterp` via $\theta = \arccos(1 - \tau)$. -/
theorem gaussianCorrInterp_eq_cos_sin {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (g g' : E) :
    gaussianCorrInterp τ g g' =
      Real.cos (Real.arccos (1 - τ)) • g + Real.sin (Real.arccos (1 - τ)) • g' := by
  have h1 : 1 - τ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  rw [gaussianCorrInterp_def, Real.cos_arccos h1.1 h1.2, Real.sin_arccos]
  congr 3
  ring

end CorrelationInterpolation

section ContinuityAndLaw

@[fun_prop] theorem continuous_gaussianCorrInterp {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (τ : ℝ) :
    Continuous (fun p : F × F ↦ gaussianCorrInterp τ p.1 p.2) := by
  unfold gaussianCorrInterp
  fun_prop

@[fun_prop] theorem measurable_gaussianCorrInterp {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] (τ : ℝ) :
    Measurable (fun p : F × F ↦ gaussianCorrInterp τ p.1 p.2) :=
  (continuous_gaussianCorrInterp τ).measurable

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- Rotational pushforward invariance: for every finite-dimensional real inner product space $F$
and $\tau \in [0, 1]$, $(g, g') \mapsto I_\tau(g, g')$ preserves `stdGaussian F`. -/
theorem measurePreserving_gaussianCorrInterp {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    MeasurePreserving (fun p : F × F ↦ gaussianCorrInterp τ p.1 p.2)
      ((stdGaussian F).prod (stdGaussian F)) (stdGaussian F) := by
  refine ⟨measurable_gaussianCorrInterp τ, ?_⟩
  let θ : ℝ := Real.arccos (1 - τ)
  have hcomp : (fun p : F × F ↦ gaussianCorrInterp τ p.1 p.2) =
      Prod.fst ∘ (ContinuousLinearMap.rotation θ : F × F → F × F) := by
    funext p
    simp only [Function.comp_apply, ContinuousLinearMap.rotation_apply, θ,
      gaussianCorrInterp_eq_cos_sin hτ]
  have hmean : (∫ x : F, x ∂stdGaussian F) = 0 := by simp
  rw [hcomp,
    ← Measure.map_map measurable_fst (ContinuousLinearMap.rotation θ).continuous.measurable,
    IsGaussian.map_rotation_eq_self (μ := stdGaussian F) hmean θ, Measure.map_fst_prod]
  simp

/-- Pushforward equality $(I_\tau)_\#(\gamma_F \otimes \gamma_F) = \gamma_F$ for
$\tau \in [0, 1]$. -/
theorem map_gaussianCorrInterp_stdGaussian {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ((stdGaussian F).prod (stdGaussian F)).map (fun p : F × F ↦ gaussianCorrInterp τ p.1 p.2) =
      stdGaussian F :=
  (measurePreserving_gaussianCorrInterp (F := F) hτ).map_eq

end ContinuityAndLaw

/-! ### Overlap correlation functionals -/

section OverlapCorrelation

variable {ι : Type*} [Fintype ι]

/-- Gaussian overlap correlation functional
$\Gamma_A(\tau) = \int \langle A(g), A(I_\tau(g, g'))\rangle_E\,d(\gamma_\iota^{\otimes 2})$
for an observable $A : \mathbb{R}^\iota \to E$. -/
def gaussianOverlapCorr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : EuclideanSpace ℝ ι → E) (τ : ℝ) : ℝ :=
  ∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
    ⟪A p.1, A (gaussianCorrInterp τ p.1 p.2)⟫
    ∂((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι)))

lemma gaussianOverlapCorr_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : EuclideanSpace ℝ ι → E) (τ : ℝ) :
    gaussianOverlapCorr A τ =
      ∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        ⟪A p.1, A (gaussianCorrInterp τ p.1 p.2)⟫
        ∂((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))) := by rfl

/-- Normalized Gaussian overlap correlation
$\chi_A(\tau) = N^{-1} \Gamma_A(\tau)$ for a vector observable
$A : \mathbb{R}^\iota \to \mathbb{R}^N$. -/
def normalizedGaussianOverlapCorr {N : ℕ}
    (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin N)) (τ : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * gaussianOverlapCorr A τ

lemma normalizedGaussianOverlapCorr_def {N : ℕ}
    (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin N)) (τ : ℝ) :
    normalizedGaussianOverlapCorr A τ = (N : ℝ)⁻¹ * gaussianOverlapCorr A τ := by rfl

@[simp, grind =] lemma gaussianOverlapCorr_zero_map {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (τ : ℝ) :
    gaussianOverlapCorr (fun _ : EuclideanSpace ℝ ι ↦ (0 : E)) τ = 0 := by
  simp [gaussianOverlapCorr_def]

@[simp, grind =] lemma normalizedGaussianOverlapCorr_zero_dim
    (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin 0)) (τ : ℝ) :
    normalizedGaussianOverlapCorr A τ = 0 := by
  simp [normalizedGaussianOverlapCorr_def]

/-- Norm-squared integrability of any Lipschitz map under `stdGaussian F`. -/
theorem integrable_norm_sq_of_lipschitzWith {F E : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    [NormedAddCommGroup E]
    {K : ℝ≥0} {A : F → E} (hA : LipschitzWith K A) :
    Integrable (fun x : F ↦ ‖A x‖ ^ 2) (stdGaussian F) := by
  have hsq : Integrable (fun x : F ↦ ‖x‖ ^ 2) (stdGaussian F) :=
    (IsGaussian.memLp_two_id (μ := stdGaussian F)).integrable_norm_pow two_ne_zero
  have hdom : Integrable (fun x : F ↦ 2 * ‖A 0‖ ^ 2 + 2 * (K : ℝ) ^ 2 * ‖x‖ ^ 2) (stdGaussian F) :=
    (integrable_const _).add (hsq.const_mul _)
  refine hdom.mono' (hA.continuous.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have htri : ‖A x‖ ≤ ‖A 0‖ + (K : ℝ) * ‖x‖ := by
    have h1 := hA.dist_le_mul x 0
    rw [dist_eq_norm, dist_zero_right] at h1
    have h2 : ‖A x‖ - ‖A 0‖ ≤ ‖A x - A 0‖ := norm_sub_norm_le (A x) (A 0)
    linarith
  nlinarith [sq_nonneg (‖A 0‖ - (K : ℝ) * ‖x‖), norm_nonneg (A x), norm_nonneg (A 0),
    norm_nonneg x, K.coe_nonneg]

/-- Bochner integrability of any Lipschitz map under `stdGaussian F`. -/
theorem integrable_of_lipschitzWith_stdGaussian {F E : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    [NormedAddCommGroup E]
    {K : ℝ≥0} {A : F → E} (hA : LipschitzWith K A) :
    Integrable A (stdGaussian F) := by
  have h1 : Integrable (fun x : F ↦ ‖x‖) (stdGaussian F) :=
    (IsGaussian.integrable_id (μ := stdGaussian F)).norm
  have hdom : Integrable (fun x : F ↦ ‖A 0‖ + (K : ℝ) * ‖x‖) (stdGaussian F) :=
    (integrable_const _).add (h1.const_mul _)
  refine hdom.mono' hA.continuous.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hlip := hA.dist_le_mul x 0
  rw [dist_eq_norm, dist_zero_right] at hlip
  linarith [norm_sub_norm_le (A x) (A 0)]

/-- Product integrability of $(g, g') \mapsto \langle A(g), A(I_\tau(g, g'))\rangle$ for any
Lipschitz observable $A : \mathbb{R}^\iota \to E$ and every $\tau \in \mathbb{R}$. -/
theorem integrable_inner_comp_gaussianCorrInterp_of_lipschitzWith {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℝ≥0} {A : EuclideanSpace ℝ ι → E} (hA : LipschitzWith K A) (τ : ℝ) :
    Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ⟪A p.1, A (gaussianCorrInterp τ p.1 p.2)⟫)
      ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))) := by
  set γ := stdGaussian (EuclideanSpace ℝ ι)
  have hsq : Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ 2) γ :=
    (IsGaussian.memLp_two_id (μ := γ)).integrable_norm_pow two_ne_zero
  have hsq1 : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖p.1‖ ^ 2)
      (γ.prod γ) := hsq.comp_fst γ
  have hsq2 : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖p.2‖ ^ 2)
      (γ.prod γ) := hsq.comp_snd γ
  set a : ℝ := |1 - τ|
  set b : ℝ := Real.sqrt (2 * τ - τ ^ 2)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hdom : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      2 * ‖A 0‖ ^ 2 + (K : ℝ) ^ 2 * (1 + 2 * a ^ 2) * ‖p.1‖ ^ 2 +
        2 * (K : ℝ) ^ 2 * b ^ 2 * ‖p.2‖ ^ 2) (γ.prod γ) :=
    ((integrable_const _).add (hsq1.const_mul _)).add (hsq2.const_mul _)
  have hcont : Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ⟪A p.1, A (gaussianCorrInterp τ p.1 p.2)⟫) :=
    (hA.continuous.comp continuous_fst).inner
      (hA.continuous.comp (continuous_gaussianCorrInterp τ))
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs]
  have hlip (x : EuclideanSpace ℝ ι) : ‖A x‖ ≤ ‖A 0‖ + (K : ℝ) * ‖x‖ := by
    have h1 := hA.dist_le_mul x 0
    rw [dist_eq_norm, dist_zero_right] at h1
    linarith [norm_sub_norm_le (A x) (A 0)]
  have hI : ‖gaussianCorrInterp τ p.1 p.2‖ ≤ a * ‖p.1‖ + b * ‖p.2‖ := by
    rw [gaussianCorrInterp_def]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hb]
  have hcs : |⟪A p.1, A (gaussianCorrInterp τ p.1 p.2)⟫| ≤
      ‖A p.1‖ * ‖A (gaussianCorrInterp τ p.1 p.2)‖ := abs_real_inner_le_norm _ _
  have hA1 : ‖A p.1‖ ^ 2 ≤ 2 * ‖A 0‖ ^ 2 + 2 * (K : ℝ) ^ 2 * ‖p.1‖ ^ 2 := by
    nlinarith [hlip p.1, sq_nonneg (‖A 0‖ - (K : ℝ) * ‖p.1‖), norm_nonneg (A p.1),
      norm_nonneg (A 0), norm_nonneg p.1, K.coe_nonneg]
  have hI2 : ‖gaussianCorrInterp τ p.1 p.2‖ ^ 2 ≤
      2 * a ^ 2 * ‖p.1‖ ^ 2 + 2 * b ^ 2 * ‖p.2‖ ^ 2 := by
    nlinarith [hI, sq_nonneg (a * ‖p.1‖ - b * ‖p.2‖), norm_nonneg (gaussianCorrInterp τ p.1 p.2),
      abs_nonneg (1 - τ), hb, norm_nonneg p.1, norm_nonneg p.2]
  have hA2 : ‖A (gaussianCorrInterp τ p.1 p.2)‖ ^ 2 ≤
      2 * ‖A 0‖ ^ 2 + 2 * (K : ℝ) ^ 2 * (2 * a ^ 2 * ‖p.1‖ ^ 2 + 2 * b ^ 2 * ‖p.2‖ ^ 2) := by
    have h1 : ‖A (gaussianCorrInterp τ p.1 p.2)‖ ^ 2 ≤
        2 * ‖A 0‖ ^ 2 + 2 * (K : ℝ) ^ 2 * ‖gaussianCorrInterp τ p.1 p.2‖ ^ 2 := by
      nlinarith [hlip (gaussianCorrInterp τ p.1 p.2),
        sq_nonneg (‖A 0‖ - (K : ℝ) * ‖gaussianCorrInterp τ p.1 p.2‖),
        norm_nonneg (A (gaussianCorrInterp τ p.1 p.2)), norm_nonneg (A 0),
        norm_nonneg (gaussianCorrInterp τ p.1 p.2), K.coe_nonneg]
    nlinarith [hI2, sq_nonneg (K : ℝ)]
  nlinarith [hcs, hA1, hA2, sq_nonneg (‖A p.1‖ - ‖A (gaussianCorrInterp τ p.1 p.2)‖)]

/-- Each Euclidean coordinate $A_k(g) = A(g)_k$ of a $K$-Lipschitz map $A : \mathbb{R}^\iota \to
\mathbb{R}^N$ is $K$-Lipschitz. -/
theorem lipschitzWith_coord {N : ℕ} {K : ℝ≥0}
    {A : EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin N)} (hA : LipschitzWith K A) (k : Fin N) :
    LipschitzWith K (fun x : EuclideanSpace ℝ ι ↦ A x k) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hproj : dist (A x k) (A y k) ≤ dist (A x) (A y) := by
    rw [Real.dist_eq, dist_eq_norm]
    simpa [PiLp.sub_apply] using PiLp.norm_apply_le (A x - A y) k
  exact hproj.trans (hA.dist_le_mul x y)

/-- Coordinate decomposition $\Gamma_A(\tau) = \sum_{k=1}^N \Gamma_{A_k}(\tau)$ for Lipschitz
vector observables $A : \mathbb{R}^\iota \to \mathbb{R}^N$. -/
theorem gaussianOverlapCorr_eq_sum_coords {N : ℕ} {K : ℝ≥0}
    {A : EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin N)} (hA : LipschitzWith K A) (τ : ℝ) :
    gaussianOverlapCorr A τ =
      ∑ k : Fin N, gaussianOverlapCorr (fun x : EuclideanSpace ℝ ι ↦ A x k) τ := by
  rw [gaussianOverlapCorr_def]
  have hexpand : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ⟪A p.1, A (gaussianCorrInterp τ p.1 p.2)⟫) =
      fun p ↦ ∑ k : Fin N, ⟪A p.1 k, A (gaussianCorrInterp τ p.1 p.2) k⟫ := by
    funext p
    exact PiLp.inner_apply _ _
  rw [hexpand, integral_finsetSum Finset.univ fun k _ ↦
    integrable_inner_comp_gaussianCorrInterp_of_lipschitzWith (lipschitzWith_coord hA k) τ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [gaussianOverlapCorr_def]

/-- Coordinate decomposition $\chi_A(\tau) = N^{-1} \sum_{k=1}^N \Gamma_{A_k}(\tau)$ for Lipschitz
vector observables $A : \mathbb{R}^\iota \to \mathbb{R}^N$. -/
theorem normalizedGaussianOverlapCorr_eq_sum_coords {N : ℕ} {K : ℝ≥0}
    {A : EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin N)} (hA : LipschitzWith K A) (τ : ℝ) :
    normalizedGaussianOverlapCorr A τ =
      (N : ℝ)⁻¹ * ∑ k : Fin N, gaussianOverlapCorr (fun x : EuclideanSpace ℝ ι ↦ A x k) τ := by
  rw [normalizedGaussianOverlapCorr_def, gaussianOverlapCorr_eq_sum_coords hA τ]

/-- Endpoint evaluation at $\tau = 0$: $\Gamma_A(0) = \mathbb{E}[\|A(G)\|^2]$. -/
theorem gaussianOverlapCorr_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : EuclideanSpace ℝ ι → E) :
    gaussianOverlapCorr A 0 =
      ∫ g : EuclideanSpace ℝ ι, ‖A g‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) := by
  rw [gaussianOverlapCorr_def]
  simp_rw [gaussianCorrInterp_zero, real_inner_self_eq_norm_sq]
  simpa using integral_fun_fst (μ := stdGaussian (EuclideanSpace ℝ ι))
    (ν := stdGaussian (EuclideanSpace ℝ ι)) (fun g ↦ ‖A g‖ ^ 2)

/-- Endpoint evaluation at $\tau = 0$ for the normalized functional:
$\chi_A(0) = N^{-1} \mathbb{E}[\|A(G)\|^2]$. -/
theorem normalizedGaussianOverlapCorr_zero {N : ℕ}
    (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin N)) :
    normalizedGaussianOverlapCorr A 0 =
      (N : ℝ)⁻¹ * ∫ g : EuclideanSpace ℝ ι, ‖A g‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) := by
  rw [normalizedGaussianOverlapCorr_def, gaussianOverlapCorr_zero]

/-- Endpoint evaluation at $\tau = 1$ for scalar observables:
$\Gamma_f(1) = (\mathbb{E}[f(G)])^2$. -/
theorem gaussianOverlapCorr_one_real (f : EuclideanSpace ℝ ι → ℝ) :
    gaussianOverlapCorr f 1 =
      (∫ g : EuclideanSpace ℝ ι, f g ∂stdGaussian (EuclideanSpace ℝ ι)) ^ 2 := by
  rw [gaussianOverlapCorr_def]
  have hrew : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ⟪f p.1, f (gaussianCorrInterp 1 p.1 p.2)⟫) = fun p ↦ f p.1 * f p.2 := by
    funext p
    rw [gaussianCorrInterp_one, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hrew, integral_prod_mul, sq]

/-- Endpoint evaluation at $\tau = 1$ for vector observables:
$\Gamma_A(1) = \|\mathbb{E}[A(G)]\|^2$. -/
theorem gaussianOverlapCorr_one {N : ℕ} {K : ℝ≥0}
    {A : EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin N)} (hA : LipschitzWith K A) :
    gaussianOverlapCorr A 1 =
      ‖∫ g : EuclideanSpace ℝ ι, A g ∂stdGaussian (EuclideanSpace ℝ ι)‖ ^ 2 := by
  rw [gaussianOverlapCorr_eq_sum_coords hA 1]
  simp_rw [gaussianOverlapCorr_one_real]
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]
  have hint := integrable_of_lipschitzWith_stdGaussian hA
  have hproj : (∫ g : EuclideanSpace ℝ ι, A g ∂stdGaussian (EuclideanSpace ℝ ι)) k =
      ∫ g : EuclideanSpace ℝ ι, A g k ∂stdGaussian (EuclideanSpace ℝ ι) := by
    exact (EuclideanSpace.proj k).integral_comp_comm hint |>.symm
  rw [hproj]

/-- Endpoint evaluation at $\tau = 1$ for the normalized functional:
$\chi_A(1) = N^{-1} \|\mathbb{E}[A(G)]\|^2$. -/
theorem normalizedGaussianOverlapCorr_one {N : ℕ} {K : ℝ≥0}
    {A : EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin N)} (hA : LipschitzWith K A) :
    normalizedGaussianOverlapCorr A 1 =
      (N : ℝ)⁻¹ * ‖∫ g : EuclideanSpace ℝ ι, A g ∂stdGaussian (EuclideanSpace ℝ ι)‖ ^ 2 := by
  rw [normalizedGaussianOverlapCorr_def, gaussianOverlapCorr_one hA]

end OverlapCorrelation

end PaperLib.ProbabilityTheory
