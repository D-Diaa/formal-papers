module

public import PaperLib.Statistics.SpatialPeriodogram.Multivariate.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Fuentes Mixed-Domain Asymptotics for Multivariate Spatial Periodograms

Fourth-moment real and circular-complex Isserlis (Wick) random fields, exact finite-sample
expectation and covariance identities for continuous-coordinate multivariate spatial periodograms,
Fuentes (2002) mixed infill/increasing-domain asymptotic unbiasedness, variance, and
cross-frequency asymptotic uncorrelatedness, and `[Nontrivial]` Gaussian and Rademacher witnesses
(including active Gaussian random-field witnesses with continuous power-decay spectral densities).

## Main declarations

* `ProbabilityTheory.IsRealMultivariateIsserlis`,
  `ProbabilityTheory.isRealMultivariateIsserlis_iff`,
  `ProbabilityTheory.IsCircularComplexIsserlis`,
  `ProbabilityTheory.isCircularComplexIsserlis_iff`
* `ProbabilityTheory.integral_spatialGridDFT_mul_conj_eq_integral`,
  `ProbabilityTheory.integral_spatialPeriodogramMatrix_eq_integral`
* `ProbabilityTheory.IsCircularComplexIsserlis.integral_centered_spatialPeriodogramMatrix_mul_conj`,
  `ProbabilityTheory.IsRealMultivariateIsserlis.integral_centered_spatialPeriodogramMatrix_mul_conj`
* `ProbabilityTheory.tendsto_integral_spatialPeriodogramMatrix`,
  `ProbabilityTheory.IsCircularComplexIsserlis.tendsto_covariance_spatialPeriodogramMatrix`,
  `ProbabilityTheory.IsCircularComplexIsserlis.tendsto_variance_spatialPeriodogramMatrix`,
  `ProbabilityTheory.IsRealMultivariateIsserlis.tendsto_covariance_spatialPeriodogramMatrix`,
  `ProbabilityTheory.IsRealMultivariateIsserlis.tendsto_variance_spatialPeriodogramMatrix`
* `ProbabilityTheory.nontrivial_witnesses_multivariateSpatialPeriodogram`,
  `ProbabilityTheory.exists_isRealMultivariateIsserlis_gaussian_spectralDensity`,
  `ProbabilityTheory.exists_isCircularComplexIsserlis_gaussian_spectralDensity`
-/

public section
noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate ComplexOrder ENNReal Finset InnerProductSpace Matrix Topology

namespace ProbabilityTheory

private lemma integrable_of_power_decay {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : Continuous f) {M τ : ℝ} (hM : 0 ≤ M) (hτ : (d : ℝ) < τ)
    (hdecay : ∀ ξ, ‖f ξ‖ ≤ M / (1 + ‖ξ‖) ^ τ) :
    Integrable f ∧ ∀ ξ, ‖f ξ‖ ≤ M :=
  ⟨((integrable_one_add_norm (by simpa [finrank_euclideanSpace_fin] using hτ)).const_mul M).mono'
    hf.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ (hdecay ξ).trans_eq (by
      rw [Real.rpow_neg (by positivity), div_eq_mul_inv])),
   fun ξ ↦ (hdecay ξ).trans (div_le_self hM (Real.one_le_rpow (by linarith [norm_nonneg ξ])
    (lt_of_le_of_lt (Nat.cast_nonneg d) hτ).le))⟩

/-! ### 3. Fuentes (2002) multivariate mixed-domain periodogram asymptotics and witnesses -/

section FuentesMixedDomainAsymptotics

variable {d : ℕ} {ι Ω : Type*} [MeasurableSpace Ω]

/-- Fourth-moment Isserlis (Wick) condition for a mean-zero stationary real multivariate random
field `Z : ι → ℝ^d → Ω → ℝ` with matrix covariance `C`. -/
structure IsRealMultivariateIsserlis (P : Measure Ω)
    (Z : ι → EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (C : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℝ) : Prop where
  /-- Every coordinate random variable `Z k s` lies in `L⁴(P)`. -/
  memLp_four : ∀ k s, MemLp (Z k s) 4 P
  /-- Every coordinate random variable `Z k s` has mean zero. -/
  mean_zero : ∀ k s, ∫ ω, Z k s ω ∂P = 0
  /-- Stationary two-point covariance `𝔼[Z k s₁ * Z l s₂] = C (s₁ - s₂) k l`. -/
  cov_eq : ∀ k l s₁ s₂, ∫ ω, Z k s₁ ω * Z l s₂ ω ∂P = C (s₁ - s₂) k l
  /-- Real four-point Isserlis (Wick) moment factorization. -/
  fourth_moment : ∀ k₁ k₂ k₃ k₄ s₁ s₂ s₃ s₄,
    ∫ ω, Z k₁ s₁ ω * Z k₂ s₂ ω * Z k₃ s₃ ω * Z k₄ s₄ ω ∂P =
      C (s₁ - s₂) k₁ k₂ * C (s₃ - s₄) k₃ k₄ + C (s₁ - s₃) k₁ k₃ * C (s₂ - s₄) k₂ k₄ +
        C (s₁ - s₄) k₁ k₄ * C (s₂ - s₃) k₂ k₃

/-- Equivalence characterization of `IsRealMultivariateIsserlis`. -/
theorem isRealMultivariateIsserlis_iff {P : Measure Ω}
    {Z : ι → EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    {C : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℝ} :
    IsRealMultivariateIsserlis P Z C ↔
      (∀ k s, MemLp (Z k s) 4 P) ∧
      (∀ k s, ∫ ω, Z k s ω ∂P = 0) ∧
      (∀ k l s₁ s₂, ∫ ω, Z k s₁ ω * Z l s₂ ω ∂P = C (s₁ - s₂) k l) ∧
      (∀ k₁ k₂ k₃ k₄ s₁ s₂ s₃ s₄,
        ∫ ω, Z k₁ s₁ ω * Z k₂ s₂ ω * Z k₃ s₃ ω * Z k₄ s₄ ω ∂P =
          C (s₁ - s₂) k₁ k₂ * C (s₃ - s₄) k₃ k₄ + C (s₁ - s₃) k₁ k₃ * C (s₂ - s₄) k₂ k₄ +
            C (s₁ - s₄) k₁ k₄ * C (s₂ - s₃) k₂ k₃) :=
  ⟨fun h ↦ ⟨h.memLp_four, h.mean_zero, h.cov_eq, h.fourth_moment⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Fourth-moment circular Isserlis (Wick) condition for a mean-zero stationary complex
multivariate random field `Z : ι → ℝ^d → Ω → ℂ` with matrix covariance `C`. -/
structure IsCircularComplexIsserlis (P : Measure Ω)
    (Z : ι → EuclideanSpace ℝ (Fin d) → Ω → ℂ)
    (C : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℂ) : Prop where
  /-- Every coordinate random variable `Z k s` lies in `L⁴(P)`. -/
  memLp_four : ∀ k s, MemLp (Z k s) 4 P
  /-- Every coordinate random variable `Z k s` has mean zero. -/
  mean_zero : ∀ k s, ∫ ω, Z k s ω ∂P = 0
  /-- Stationary two-point covariance `𝔼[Z k s₁ * conj (Z l s₂)] = C (s₁ - s₂) k l`. -/
  cov_eq : ∀ k l s₁ s₂, ∫ ω, Z k s₁ ω * conj (Z l s₂ ω) ∂P = C (s₁ - s₂) k l
  /-- Circular complex four-point Isserlis (Wick) moment factorization. -/
  fourth_moment : ∀ k₁ k₂ k₃ k₄ s₁ s₂ s₃ s₄,
    ∫ ω, Z k₁ s₁ ω * conj (Z k₂ s₂ ω) * conj (Z k₃ s₃ ω) * Z k₄ s₄ ω ∂P =
      C (s₁ - s₂) k₁ k₂ * C (s₄ - s₃) k₄ k₃ + C (s₁ - s₃) k₁ k₃ * C (s₄ - s₂) k₄ k₂

/-- Equivalence characterization of `IsCircularComplexIsserlis`. -/
theorem isCircularComplexIsserlis_iff {P : Measure Ω}
    {Z : ι → EuclideanSpace ℝ (Fin d) → Ω → ℂ}
    {C : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℂ} :
    IsCircularComplexIsserlis P Z C ↔
      (∀ k s, MemLp (Z k s) 4 P) ∧
      (∀ k s, ∫ ω, Z k s ω ∂P = 0) ∧
      (∀ k l s₁ s₂, ∫ ω, Z k s₁ ω * conj (Z l s₂ ω) ∂P = C (s₁ - s₂) k l) ∧
      (∀ k₁ k₂ k₃ k₄ s₁ s₂ s₃ s₄,
        ∫ ω, Z k₁ s₁ ω * conj (Z k₂ s₂ ω) * conj (Z k₃ s₃ ω) * Z k₄ s₄ ω ∂P =
          C (s₁ - s₂) k₁ k₂ * C (s₄ - s₃) k₄ k₃ + C (s₁ - s₃) k₁ k₃ * C (s₄ - s₂) k₄ k₂) :=
  ⟨fun h ↦ ⟨h.memLp_four, h.mean_zero, h.cov_eq, h.fourth_moment⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

private lemma holderTriple_four_four_two : ENNReal.HolderTriple 4 4 2 :=
  ⟨by rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
        ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl (by simp)), ← mul_assoc,
        ENNReal.mul_inv_cancel two_ne_zero (by simp), one_mul]⟩

private lemma memLp_two_of_four {E : Type*} [NormedAddCommGroup E] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → E} (hf : MemLp f 4 P) : MemLp f 2 P :=
  hf.mono_exponent (by norm_num)

private lemma integrable_quad_of_memLp_four {𝕜 : Type*} [NormedRing 𝕜] {P : Measure Ω}
    {f₁ f₂ f₃ f₄ : Ω → 𝕜} (h1 : MemLp f₁ 4 P) (h2 : MemLp f₂ 4 P) (h3 : MemLp f₃ 4 P)
    (h4 : MemLp f₄ 4 P) : Integrable (fun ω ↦ f₁ ω * f₂ ω * f₃ ω * f₄ ω) P := by
  have := holderTriple_four_four_two
  have h12 : MemLp (fun ω ↦ f₁ ω * f₂ ω) 2 P := h1.fun_mul h2
  have h34 : MemLp (fun ω ↦ f₃ ω * f₄ ω) 2 P := h3.fun_mul h4
  exact (h12.integrable_mul h34).congr (Eventually.of_forall fun _ ↦ by simp [mul_assoc])

private lemma memLp_conj_of {P : Measure Ω} {p : ℝ≥0∞} {f : Ω → ℂ} (hf : MemLp f p P) :
    MemLp (fun ω ↦ conj (f ω)) p P :=
  Complex.conjCLE.toContinuousLinearMap.comp_memLp' hf

private lemma sum_exp_inner_latticeGridPoint (δ : Fin d → ℝ) (n : Fin d → ℕ)
    (ζ : EuclideanSpace ℝ (Fin d)) :
    ∑ r : ∀ i, Fin (n i), Complex.exp ((⟪latticeGridPoint δ n r, ζ⟫_ℝ : ℂ) * Complex.I) =
      ∏ i : Fin d, dirichletSum1D (n i) (δ i) (ζ i) := by
  simp_rw [inner_latticeGridPoint_eq_sum, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum,
    dirichletSum1D_def]
  exact (Fintype.prod_sum fun i (r : Fin (n i)) ↦
    Complex.exp ((δ i * (r : ℝ) * ζ i : ℝ) * Complex.I)).symm.trans
    (Finset.prod_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by congr 1; push_cast; ring)

private lemma prod_div_two_pi_mul_nat (δ : Fin d → ℝ) (n : Fin d → ℕ) :
    ∏ i : Fin d, (δ i / (2 * Real.pi * (n i : ℝ))) =
      (∏ i, δ i) / ((2 * Real.pi) ^ d * ∏ i, (n i : ℝ)) := by
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

private lemma exp_conj_neg_inner (x ξ : EuclideanSpace ℝ (Fin d)) :
    conj (Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) =
      Complex.exp ((⟪x, ξ⟫_ℝ : ℂ) * Complex.I) := by
  rw [← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]; ring_nf

private lemma mul_double_sum_eq {α : Type*} [Fintype α] (c : ℂ) (A B : α → α → ℂ) :
    (c * ∑ r₁, ∑ r₂, A r₁ r₂) * (c * ∑ r₃, ∑ r₄, B r₃ r₄) =
      (c * c) * ∑ r₁, ∑ r₂, ∑ r₃, ∑ r₄, A r₁ r₂ * B r₃ r₄ := by
  rw [show (c * ∑ r₁, ∑ r₂, A r₁ r₂) * (c * ∑ r₃, ∑ r₄, B r₃ r₄) =
      (c * c) * ((∑ r₁, ∑ r₂, A r₁ r₂) * (∑ r₃, ∑ r₄, B r₃ r₄)) by ring]
  congr 1; simp_rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]

private lemma sum4_perm_1342 {α : Type*} [Fintype α] (g : α → α → α → α → ℂ) :
    ∑ r₁, ∑ r₃, ∑ r₄, ∑ r₂, g r₁ r₂ r₃ r₄ = ∑ r₁, ∑ r₂, ∑ r₃, ∑ r₄, g r₁ r₂ r₃ r₄ := by
  symm; refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]

private lemma sum4_perm_1432 {α : Type*} [Fintype α] (g : α → α → α → α → ℂ) :
    ∑ r₁, ∑ r₄, ∑ r₃, ∑ r₂, g r₁ r₂ r₃ r₄ = ∑ r₁, ∑ r₂, ∑ r₃, ∑ r₄, g r₁ r₂ r₃ r₄ := by
  symm; refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
  trans ∑ r₂, ∑ r₄, ∑ r₃, g r₁ r₂ r₃ r₄
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma integral_spatialGridDFT_mul_conj_eq_sum {P : Measure Ω}
    {Z : ι → EuclideanSpace ℝ (Fin d) → Ω → ℂ} {C : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℂ}
    (hZ_L2 : ∀ k s, MemLp (Z k s) 2 P)
    (hcov : ∀ k l s₁ s₂, ∫ ω, Z k s₁ ω * conj (Z l s₂ ω) ∂P = C (s₁ - s₂) k l)
    (δ : Fin d → ℝ) (n : Fin d → ℕ) (k l : ι) (ω₁ ω₂ : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, spatialGridDFT δ n (fun s ↦ Z k s ω) ω₁ *
        conj (spatialGridDFT δ n (fun s ↦ Z l s ω) ω₂) ∂P =
      ∑ r : ∀ i, Fin (n i), ∑ s : ∀ i, Fin (n i),
        C (latticeGridPoint δ n r - latticeGridPoint δ n s) k l *
          (Complex.exp (-(⟪latticeGridPoint δ n r, ω₁⟫_ℝ : ℂ) * Complex.I) *
            conj (Complex.exp (-(⟪latticeGridPoint δ n s, ω₂⟫_ℝ : ℂ) * Complex.I))) := by
  let x := latticeGridPoint δ n
  have hint (r s : ∀ i, Fin (n i)) : Integrable (fun ω ↦ (Z k (x r) ω * conj (Z l (x s) ω)) *
      (Complex.exp (-(⟪x r, ω₁⟫_ℝ : ℂ) * Complex.I) *
        conj (Complex.exp (-(⟪x s, ω₂⟫_ℝ : ℂ) * Complex.I)))) P :=
    ((hZ_L2 k (x r)).integrable_mul (memLp_conj_of (hZ_L2 l (x s)))).mul_const _
  simp_rw [show ∀ ω, spatialGridDFT δ n (fun s ↦ Z k s ω) ω₁ *
      conj (spatialGridDFT δ n (fun s ↦ Z l s ω) ω₂) = ∑ r, ∑ s,
        (Z k (x r) ω * conj (Z l (x s) ω)) * (Complex.exp (-(⟪x r, ω₁⟫_ℝ : ℂ) * Complex.I) *
          conj (Complex.exp (-(⟪x s, ω₂⟫_ℝ : ℂ) * Complex.I))) from fun ω ↦ by
    rw [spatialGridDFT_def, spatialGridDFT_def, map_sum, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [map_mul]; dsimp only [x]; ring,
    integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦ hint r s,
    integral_finsetSum _ fun s _ ↦ hint _ s, integral_mul_const, hcov]; rfl

/-- Exact finite-sample expectation of a cross-frequency DFT pair in terms of the product
Dirichlet kernel and spectral density matrix `f`. -/
theorem integral_spatialGridDFT_mul_conj_eq_integral {P : Measure Ω}
    {Z : ι → EuclideanSpace ℝ (Fin d) → Ω → ℂ} {C f : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℂ}
    (hZ_L2 : ∀ k s, MemLp (Z k s) 2 P)
    (hcov : ∀ k l s₁ s₂, ∫ ω, Z k s₁ ω * conj (Z l s₂ ω) ∂P = C (s₁ - s₂) k l)
    (hf_int : ∀ k l, Integrable (fun ξ ↦ f ξ k l))
    (hbochner : ∀ h k l, C h k l = ∫ ξ, Complex.exp ((⟪h, ξ⟫_ℝ : ℂ) * Complex.I) * f ξ k l)
    (δ : Fin d → ℝ) (n : Fin d → ℕ) (k l : ι) (ω₁ ω₂ : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, spatialGridDFT δ n (fun s ↦ Z k s ω) ω₁ *
        conj (spatialGridDFT δ n (fun s ↦ Z l s ω) ω₂) ∂P =
      ∫ ξ, (∏ i : Fin d, dirichletSum1D (n i) (δ i) (ξ i - ω₁ i) *
        conj (dirichletSum1D (n i) (δ i) (ξ i - ω₂ i))) * f ξ k l := by
  rw [integral_spatialGridDFT_mul_conj_eq_sum hZ_L2 hcov]; let x := latticeGridPoint δ n
  let e (r : ∀ i, Fin (n i)) (ζ : EuclideanSpace ℝ (Fin d)) : ℂ :=
    Complex.exp ((⟪x r, ζ⟫_ℝ : ℂ) * Complex.I)
  have hint (r s : ∀ i, Fin (n i)) : Integrable (fun ξ ↦ e r (ξ - ω₁) * conj (e s (ξ - ω₂)) *
      f ξ k l) := (hf_int k l).norm.mono' ((by dsimp only [e]; fun_prop : Continuous fun ξ ↦
        e r (ξ - ω₁) * conj (e s (ξ - ω₂))).aestronglyMeasurable.mul
      (hf_int k l).aestronglyMeasurable) (Eventually.of_forall fun _ ↦ by
        simp [e, Complex.norm_exp_ofReal_mul_I])
  have hterm (r s : ∀ i, Fin (n i)) : C (x r - x s) k l *
      (Complex.exp (-(⟪x r, ω₁⟫_ℝ : ℂ) * Complex.I) *
        conj (Complex.exp (-(⟪x s, ω₂⟫_ℝ : ℂ) * Complex.I))) =
      ∫ ξ, e r (ξ - ω₁) * conj (e s (ξ - ω₂)) * f ξ k l := by
    rw [hbochner, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [e]; rw [exp_conj_neg_inner, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    have h1 : Complex.exp ((⟪x r - x s, ξ⟫_ℝ : ℂ) * Complex.I) *
        (Complex.exp (-(⟪x r, ω₁⟫_ℝ : ℂ) * Complex.I) *
          Complex.exp ((⟪x s, ω₂⟫_ℝ : ℂ) * Complex.I)) =
        Complex.exp ((⟪x r, ξ - ω₁⟫_ℝ : ℂ) * Complex.I) *
          Complex.exp ((⟪x s, ξ - ω₂⟫_ℝ : ℂ) * -Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; simp only [inner_sub_left, inner_sub_right]; push_cast; ring
    linear_combination f ξ k l * h1
  rw [show (∑ r, ∑ s, C (x r - x s) k l * (Complex.exp (-(⟪x r, ω₁⟫_ℝ : ℂ) * Complex.I) *
        conj (Complex.exp (-(⟪x s, ω₂⟫_ℝ : ℂ) * Complex.I)))) =
      ∫ ξ, ∑ r, ∑ s, e r (ξ - ω₁) * conj (e s (ξ - ω₂)) * f ξ k l by
    rw [integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦ hint r s]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [integral_finsetSum _ fun s _ ↦ hint r s]; exact Finset.sum_congr rfl fun s _ ↦ hterm r s]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_); dsimp only; set w : ℂ := f ξ k l
  rw [show (∑ r, ∑ s, e r (ξ - ω₁) * conj (e s (ξ - ω₂)) * w) =
      (∑ r, e r (ξ - ω₁)) * conj (∑ s, e s (ξ - ω₂)) * w by
    rw [map_sum, Finset.sum_mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_mul],
    show ∑ r, e r (ξ - ω₁) = ∏ i, dirichletSum1D (n i) (δ i) (ξ i - ω₁ i) from
      sum_exp_inner_latticeGridPoint δ n (ξ - ω₁),
    show ∑ s, e s (ξ - ω₂) = ∏ i, dirichletSum1D (n i) (δ i) (ξ i - ω₂ i) from
      sum_exp_inner_latticeGridPoint δ n (ξ - ω₂),
    map_prod, ← Finset.prod_mul_distrib]

/-- Exact finite-sample expectation of `spatialPeriodogramMatrix` as the Fejér-kernel convolution
of the spectral density matrix `f`. -/
theorem integral_spatialPeriodogramMatrix_eq_integral {P : Measure Ω}
    {Z : ι → EuclideanSpace ℝ (Fin d) → Ω → ℂ} {C f : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℂ}
    (hZ_L2 : ∀ k s, MemLp (Z k s) 2 P)
    (hcov : ∀ k l s₁ s₂, ∫ ω, Z k s₁ ω * conj (Z l s₂ ω) ∂P = C (s₁ - s₂) k l)
    (hf_int : ∀ k l, Integrable (fun ξ ↦ f ξ k l))
    (hbochner : ∀ h k l, C h k l = ∫ ξ, Complex.exp ((⟪h, ξ⟫_ℝ : ℂ) * Complex.I) * f ξ k l)
    (δ : Fin d → ℝ) (n : Fin d → ℕ) (ξ₀ : EuclideanSpace ℝ (Fin d)) (k l : ι) :
    ∫ ω, spatialPeriodogramMatrix δ n (fun m s ↦ Z m s ω) ξ₀ k l ∂P =
      ∫ ξ, (∏ i : Fin d, (fejerKernel1D (n i) (δ i) (ξ i - ξ₀ i) : ℂ)) * f ξ k l := by
  simp_rw [spatialPeriodogramMatrix_apply, mul_assoc]
  rw [integral_const_mul, integral_spatialGridDFT_mul_conj_eq_integral hZ_L2 hcov hf_int hbochner,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun _ ↦ ?_); dsimp only
  rw [← mul_assoc, ← prod_div_two_pi_mul_nat, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  congr 1; exact Finset.prod_congr rfl fun _ _ ↦ by
    rw [fejerKernel1D_def, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj']

private lemma integral_sub_mul_conj_sub {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℂ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    ∫ ω, (X ω - ∫ ω', X ω' ∂P) * conj (Y ω - ∫ ω', Y ω' ∂P) ∂P =
      (∫ ω, X ω * conj (Y ω) ∂P) - (∫ ω, X ω ∂P) * conj (∫ ω, Y ω ∂P) := by
  set μX := ∫ ω, X ω ∂P; set μY := ∫ ω, Y ω ∂P
  have hX1 := hX.integrable one_le_two
  have hY1 : Integrable (fun ω ↦ conj (Y ω)) P := (memLp_conj_of hY).integrable one_le_two
  have hXY : Integrable (fun ω ↦ X ω * conj (Y ω)) P := hX.integrable_mul (memLp_conj_of hY)
  simp_rw [show ∀ ω, (X ω - μX) * conj (Y ω - μY) =
      (X ω * conj (Y ω) - X ω * conj μY) - (μX * conj (Y ω) - μX * conj μY) from
    fun _ ↦ by rw [map_sub]; ring]
  rw [integral_sub (f := fun ω ↦ X ω * conj (Y ω) - X ω * conj μY)
      (g := fun ω ↦ μX * conj (Y ω) - μX * conj μY)
      (hXY.sub (hX1.mul_const _)) ((hY1.const_mul _).sub (integrable_const _)),
    integral_sub hXY (hX1.mul_const _), integral_sub (hY1.const_mul _) (integrable_const _),
    integral_mul_const, integral_const_mul, integral_const, probReal_univ, one_smul, integral_conj]
  ring

private lemma memLp_two_spatialPeriodogramMatrix {P : Measure Ω}
    {Z : ι → EuclideanSpace ℝ (Fin d) → Ω → ℂ} (hZ : ∀ k s, MemLp (Z k s) 4 P)
    (δ : Fin d → ℝ) (n : Fin d → ℕ) (ξ : EuclideanSpace ℝ (Fin d)) (k l : ι) :
    MemLp (fun ω ↦ spatialPeriodogramMatrix δ n (fun a s ↦ Z a s ω) ξ k l) 2 P := by
  have := holderTriple_four_four_two
  have hJ (m : ι) : MemLp (fun ω ↦ spatialGridDFT δ n (fun s ↦ Z m s ω) ξ) 4 P := by
    simp_rw [spatialGridDFT_def]; exact memLp_finsetSum _ fun _ _ ↦ (hZ m _).mul_const _
  simp_rw [spatialPeriodogramMatrix_apply, mul_assoc]
  exact ((hJ k).fun_mul (memLp_conj_of (hJ l))).const_mul _

private lemma centered_periodogram_of_fourth_moment {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ι → EuclideanSpace ℝ (Fin d) → Ω → ℂ} {C : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℂ}
    (hZ4 : ∀ k s, MemLp (Z k s) 4 P)
    (hcov : ∀ k l s₁ s₂, ∫ ω, Z k s₁ ω * conj (Z l s₂ ω) ∂P = C (s₁ - s₂) k l)
    (δ : Fin d → ℝ) (n : Fin d → ℕ) (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin d)) (k l : ι)
    {R : (∀ i, Fin (n i)) → (∀ i, Fin (n i)) → (∀ i, Fin (n i)) → (∀ i, Fin (n i)) → ℂ}
    (h4 : ∀ r₁ r₂ r₃ r₄,
      ∫ ω, Z k (latticeGridPoint δ n r₁) ω * conj (Z l (latticeGridPoint δ n r₂) ω) *
          conj (Z k (latticeGridPoint δ n r₃) ω) * Z l (latticeGridPoint δ n r₄) ω ∂P =
        C (latticeGridPoint δ n r₁ - latticeGridPoint δ n r₂) k l *
          conj (C (latticeGridPoint δ n r₃ - latticeGridPoint δ n r₄) k l) + R r₁ r₂ r₃ r₄) :
    let c : ℂ := (((∏ i, δ i) / ((2 * Real.pi) ^ d * ∏ i, (n i : ℝ)) : ℝ) : ℂ)
    let e (r : ∀ i, Fin (n i)) (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
      Complex.exp (-(⟪latticeGridPoint δ n r, ξ⟫_ℝ : ℂ) * Complex.I)
    ∫ ω, (spatialPeriodogramMatrix δ n (fun a s ↦ Z a s ω) ξ₁ k l -
            ∫ ω', spatialPeriodogramMatrix δ n (fun a s ↦ Z a s ω') ξ₁ k l ∂P) *
          conj (spatialPeriodogramMatrix δ n (fun a s ↦ Z a s ω) ξ₂ k l -
            ∫ ω', spatialPeriodogramMatrix δ n (fun a s ↦ Z a s ω') ξ₂ k l ∂P) ∂P =
      (c * c) * ∑ r₁, ∑ r₂, ∑ r₃, ∑ r₄,
        R r₁ r₂ r₃ r₄ * (e r₁ ξ₁ * conj (e r₂ ξ₁) * conj (e r₃ ξ₂) * e r₄ ξ₂) := by
  intro c e; let x := latticeGridPoint δ n
  have hL2 (a : ι) (s : EuclideanSpace ℝ (Fin d)) := memLp_two_of_four (hZ4 a s)
  rw [integral_sub_mul_conj_sub (memLp_two_spatialPeriodogramMatrix hZ4 δ n ξ₁ k l)
    (memLp_two_spatialPeriodogramMatrix hZ4 δ n ξ₂ k l)]
  have hint4 (r₁ r₂ r₃ r₄ : ∀ i, Fin (n i)) :=
    (integrable_quad_of_memLp_four (hZ4 k (x r₁)) (memLp_conj_of (hZ4 l (x r₂)))
      (memLp_conj_of (hZ4 k (x r₃))) (hZ4 l (x r₄))).mul_const
      (e r₁ ξ₁ * conj (e r₂ ξ₁) * conj (e r₃ ξ₂) * e r₄ ξ₂)
  have hprod : ∫ ω, spatialPeriodogramMatrix δ n (fun a s ↦ Z a s ω) ξ₁ k l *
      conj (spatialPeriodogramMatrix δ n (fun a s ↦ Z a s ω) ξ₂ k l) ∂P =
      (c * c) * ∑ r₁, ∑ r₂, ∑ r₃, ∑ r₄,
        (∫ ω, Z k (x r₁) ω * conj (Z l (x r₂) ω) * conj (Z k (x r₃) ω) * Z l (x r₄) ω ∂P) *
        (e r₁ ξ₁ * conj (e r₂ ξ₁) * conj (e r₃ ξ₂) * e r₄ ξ₂) := by
    simp_rw [show ∀ ω, spatialPeriodogramMatrix δ n (fun a s ↦ Z a s ω) ξ₁ k l *
        conj (spatialPeriodogramMatrix δ n (fun a s ↦ Z a s ω) ξ₂ k l) =
        (c * c) * ∑ r₁, ∑ r₂, ∑ r₃, ∑ r₄, (Z k (x r₁) ω * conj (Z l (x r₂) ω) *
          conj (Z k (x r₃) ω) * Z l (x r₄) ω) *
          (e r₁ ξ₁ * conj (e r₂ ξ₁) * conj (e r₃ ξ₂) * e r₄ ξ₂) from fun ω ↦ by
      rw [spatialPeriodogramMatrix_apply, spatialPeriodogramMatrix_apply, map_mul, map_mul,
        Complex.conj_ofReal, Complex.conj_conj, spatialGridDFT_def, spatialGridDFT_def,
        spatialGridDFT_def, spatialGridDFT_def, map_sum, map_sum,
        show ∀ A B C D : ℂ, c * A * B * (c * C * D) = (c * (A * B)) * (c * (C * D)) from
          fun _ _ _ _ ↦ by ring, Finset.sum_mul_sum, Finset.sum_mul_sum, mul_double_sum_eq]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp only [map_mul]; ring,
      integral_const_mul,
      integral_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦
        integrable_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦ hint4 _ _ _ _,
      integral_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦
        integrable_finsetSum _ fun _ _ ↦ hint4 _ _ _ _,
      integral_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦ hint4 _ _ _ _,
      integral_finsetSum _ fun _ _ ↦ hint4 _ _ _ _, integral_mul_const]
  have hmean (ξ : EuclideanSpace ℝ (Fin d)) :
      ∫ ω, spatialPeriodogramMatrix δ n (fun a s ↦ Z a s ω) ξ k l ∂P =
        c * ∑ r₁, ∑ r₂, C (x r₁ - x r₂) k l * (e r₁ ξ * conj (e r₂ ξ)) := by
    simp_rw [spatialPeriodogramMatrix_apply, mul_assoc]
    rw [integral_const_mul, integral_spatialGridDFT_mul_conj_eq_sum hL2 hcov]
  have hsum4 : (c * c) * ∑ r₁, ∑ r₂, ∑ r₃, ∑ r₄,
      (∫ ω, Z k (x r₁) ω * conj (Z l (x r₂) ω) * conj (Z k (x r₃) ω) * Z l (x r₄) ω ∂P) *
        (e r₁ ξ₁ * conj (e r₂ ξ₁) * conj (e r₃ ξ₂) * e r₄ ξ₂) =
      (c * c) * (∑ r₁, ∑ r₂, ∑ r₃, ∑ r₄, C (x r₁ - x r₂) k l * conj (C (x r₃ - x r₄) k l) *
        (e r₁ ξ₁ * conj (e r₂ ξ₁) * conj (e r₃ ξ₂) * e r₄ ξ₂)) +
      (c * c) * ∑ r₁, ∑ r₂, ∑ r₃, ∑ r₄,
        R r₁ r₂ r₃ r₄ * (e r₁ ξ₁ * conj (e r₂ ξ₁) * conj (e r₃ ξ₂) * e r₄ ξ₂) := by
    rw [← mul_add]; congr 1
    trans ∑ r₁, ∑ r₂, ∑ r₃, ∑ r₄, (C (x r₁ - x r₂) k l * conj (C (x r₃ - x r₄) k l) *
        (e r₁ ξ₁ * conj (e r₂ ξ₁) * conj (e r₃ ξ₂) * e r₄ ξ₂) +
        R r₁ r₂ r₃ r₄ * (e r₁ ξ₁ * conj (e r₂ ξ₁) * conj (e r₃ ξ₂) * e r₄ ξ₂))
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [h4, add_mul]
    simp_rw [Finset.sum_add_distrib]
  have h1 : (c * ∑ r₁, ∑ r₂, C (x r₁ - x r₂) k l * (e r₁ ξ₁ * conj (e r₂ ξ₁))) *
      conj (c * ∑ r₃, ∑ r₄, C (x r₃ - x r₄) k l * (e r₃ ξ₂ * conj (e r₄ ξ₂))) =
      (c * c) * ∑ r₁, ∑ r₂, ∑ r₃, ∑ r₄, C (x r₁ - x r₂) k l * conj (C (x r₃ - x r₄) k l) *
        (e r₁ ξ₁ * conj (e r₂ ξ₁) * conj (e r₃ ξ₂) * e r₄ ξ₂) := by
    simp only [map_mul, show conj c = c from Complex.conj_ofReal _, map_sum, Complex.conj_conj]
    rw [mul_double_sum_eq]; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hprod, hmean, hmean, hsum4, h1, add_sub_cancel_left]

private lemma tendsto_norm_sq_centered_of_tendsto {P : Measure Ω} [IsProbabilityMeasure P]
    {I : ℕ → Ω → ℂ} {L : ℂ} (hI : ∀ m, MemLp (I m) 2 P)
    (hcov : Tendsto (fun m ↦ ∫ ω, (I m ω - ∫ ω', I m ω' ∂P) *
        conj (I m ω - ∫ ω', I m ω' ∂P) ∂P) atTop (𝓝 L)) :
    Tendsto (fun m ↦ ∫ ω, ‖I m ω - ∫ ω', I m ω' ∂P‖ ^ 2 ∂P) atTop (𝓝 L.re) := by
  refine ((Complex.continuous_re.tendsto _).comp hcov).congr fun m ↦ ?_
  have hsub := (hI m).sub (memLp_const (∫ ω', I m ω' ∂P))
  have hint : Integrable (fun ω ↦ (I m ω - ∫ ω', I m ω' ∂P) *
      conj (I m ω - ∫ ω', I m ω' ∂P)) P := hsub.integrable_mul (memLp_conj_of hsub)
  rw [Function.comp_apply, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
    dsimp only
    rw [Complex.reCLM_apply, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re])

/-- Exact finite-sample centered complex covariance of `spatialPeriodogramMatrix` for a circular
complex Isserlis field. -/
theorem IsCircularComplexIsserlis.integral_centered_spatialPeriodogramMatrix_mul_conj
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ι → EuclideanSpace ℝ (Fin d) → Ω → ℂ}
    {C : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℂ} (hZ : IsCircularComplexIsserlis P Z C)
    (δ : Fin d → ℝ) (n : Fin d → ℕ) (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin d)) (k l : ι) :
    ∫ ω, (spatialPeriodogramMatrix δ n (fun a s ↦ Z a s ω) ξ₁ k l -
            ∫ ω', spatialPeriodogramMatrix δ n (fun a s ↦ Z a s ω') ξ₁ k l ∂P) *
          conj (spatialPeriodogramMatrix δ n (fun a s ↦ Z a s ω) ξ₂ k l -
            ∫ ω', spatialPeriodogramMatrix δ n (fun a s ↦ Z a s ω') ξ₂ k l ∂P) ∂P =
      ((((∏ i, δ i) / ((2 * Real.pi) ^ d * ∏ i, (n i : ℝ)) : ℝ) : ℂ) *
        ∫ ω, spatialGridDFT δ n (fun s ↦ Z k s ω) ξ₁ *
          conj (spatialGridDFT δ n (fun s ↦ Z k s ω) ξ₂) ∂P) *
      ((((∏ i, δ i) / ((2 * Real.pi) ^ d * ∏ i, (n i : ℝ)) : ℝ) : ℂ) *
        ∫ ω, spatialGridDFT δ n (fun s ↦ Z l s ω) ξ₂ *
          conj (spatialGridDFT δ n (fun s ↦ Z l s ω) ξ₁) ∂P) := by
  have hL2 (a : ι) (s : EuclideanSpace ℝ (Fin d)) := memLp_two_of_four (hZ.memLp_four a s)
  have hC_symm (s₁ s₂ : EuclideanSpace ℝ (Fin d)) : conj (C (s₁ - s₂) k l) = C (s₂ - s₁) l k := by
    rw [← hZ.cov_eq k l s₁ s₂, ← hZ.cov_eq l k s₂ s₁, ← integral_conj]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
      dsimp only; rw [map_mul, Complex.conj_conj, mul_comm])
  rw [centered_periodogram_of_fourth_moment hZ.memLp_four hZ.cov_eq δ n ξ₁ ξ₂ k l fun _ _ _ _ ↦ by
      rw [hZ.fourth_moment, hC_symm],
    integral_spatialGridDFT_mul_conj_eq_sum hL2 hZ.cov_eq,
    integral_spatialGridDFT_mul_conj_eq_sum hL2 hZ.cov_eq, mul_double_sum_eq, ← sum4_perm_1342]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma IsRealMultivariateIsserlis.memLp_four_coe {P : Measure Ω}
    {Z : ι → EuclideanSpace ℝ (Fin d) → Ω → ℝ} {C : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℝ}
    (hZ : IsRealMultivariateIsserlis P Z C) (a : ι) (s : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun ω ↦ (Z a s ω : ℂ)) 4 P :=
  Complex.ofRealCLM.comp_memLp' (hZ.memLp_four a s)

private lemma IsRealMultivariateIsserlis.cov_eq_coe {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ι → EuclideanSpace ℝ (Fin d) → Ω → ℝ} {C : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℝ}
    (hZ : IsRealMultivariateIsserlis P Z C) (a b : ι) (s₁ s₂ : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, (Z a s₁ ω : ℂ) * conj (Z b s₂ ω : ℂ) ∂P =
      (fun h ↦ Matrix.of fun k l ↦ (C h k l : ℂ)) (s₁ - s₂) a b := by
  have hint : Integrable (fun ω ↦ Z a s₁ ω * Z b s₂ ω) P :=
    (memLp_two_of_four (hZ.memLp_four a s₁)).integrable_mul
      (memLp_two_of_four (hZ.memLp_four b s₂))
  rw [show (fun ω ↦ (Z a s₁ ω : ℂ) * conj (Z b s₂ ω : ℂ)) =
      fun ω ↦ Complex.ofRealCLM (Z a s₁ ω * Z b s₂ ω) by ext; simp,
    Complex.ofRealCLM.integral_comp_comm hint, Complex.ofRealCLM_apply, hZ.cov_eq]; rfl

/-- Exact finite-sample centered complex covariance of `spatialPeriodogramMatrix` for a real
multivariate Isserlis field. -/
theorem IsRealMultivariateIsserlis.integral_centered_spatialPeriodogramMatrix_mul_conj
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ι → EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    {C : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℝ} (hZ : IsRealMultivariateIsserlis P Z C)
    (δ : Fin d → ℝ) (n : Fin d → ℕ) (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin d)) (k l : ι) :
    ∫ ω, (spatialPeriodogramMatrix δ n (fun a s ↦ (Z a s ω : ℂ)) ξ₁ k l -
            ∫ ω', spatialPeriodogramMatrix δ n (fun a s ↦ (Z a s ω' : ℂ)) ξ₁ k l ∂P) *
          conj (spatialPeriodogramMatrix δ n (fun a s ↦ (Z a s ω : ℂ)) ξ₂ k l -
            ∫ ω', spatialPeriodogramMatrix δ n (fun a s ↦ (Z a s ω' : ℂ)) ξ₂ k l ∂P) ∂P =
      ((((∏ i, δ i) / ((2 * Real.pi) ^ d * ∏ i, (n i : ℝ)) : ℝ) : ℂ) *
        ∫ ω, spatialGridDFT δ n (fun s ↦ (Z k s ω : ℂ)) ξ₁ *
          conj (spatialGridDFT δ n (fun s ↦ (Z k s ω : ℂ)) ξ₂) ∂P) *
      ((((∏ i, δ i) / ((2 * Real.pi) ^ d * ∏ i, (n i : ℝ)) : ℝ) : ℂ) *
        ∫ ω, spatialGridDFT δ n (fun s ↦ (Z l s ω : ℂ)) ξ₂ *
          conj (spatialGridDFT δ n (fun s ↦ (Z l s ω : ℂ)) ξ₁) ∂P) +
      ((((∏ i, δ i) / ((2 * Real.pi) ^ d * ∏ i, (n i : ℝ)) : ℝ) : ℂ) *
        ∫ ω, spatialGridDFT δ n (fun s ↦ (Z k s ω : ℂ)) ξ₁ *
          conj (spatialGridDFT δ n (fun s ↦ (Z l s ω : ℂ)) (-ξ₂)) ∂P) *
      ((((∏ i, δ i) / ((2 * Real.pi) ^ d * ∏ i, (n i : ℝ)) : ℝ) : ℂ) *
        ∫ ω, spatialGridDFT δ n (fun s ↦ (Z k s ω : ℂ)) (-ξ₂) *
          conj (spatialGridDFT δ n (fun s ↦ (Z l s ω : ℂ)) ξ₁) ∂P) := by
  let Cc (h : EuclideanSpace ℝ (Fin d)) : Matrix ι ι ℂ := Matrix.of fun a b ↦ (C h a b : ℂ)
  have hZc2 (a : ι) (s : EuclideanSpace ℝ (Fin d)) := memLp_two_of_four (hZ.memLp_four_coe a s)
  have hC_swap (a b : ι) (s₁ s₂ : EuclideanSpace ℝ (Fin d)) :
      Cc (s₁ - s₂) a b = Cc (s₂ - s₁) b a := by
    simp only [Cc, Matrix.of_apply, ← hZ.cov_eq a b s₁ s₂, ← hZ.cov_eq b a s₂ s₁]
    congr 1; exact integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
  let x := latticeGridPoint δ n
  let e (r : ∀ i, Fin (n i)) (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
    Complex.exp (-(⟪x r, ξ⟫_ℝ : ℂ) * Complex.I)
  have he_neg (r : ∀ i, Fin (n i)) (ξ : EuclideanSpace ℝ (Fin d)) : conj (e r (-ξ)) = e r ξ := by
    dsimp only [e]; rw [exp_conj_neg_inner, inner_neg_right, Complex.ofReal_neg]
  have h4 (r₁ r₂ r₃ r₄ : ∀ i, Fin (n i)) :
      ∫ ω, (Z k (x r₁) ω : ℂ) * conj (Z l (x r₂) ω : ℂ) * conj (Z k (x r₃) ω : ℂ) *
          (Z l (x r₄) ω : ℂ) ∂P =
        Cc (x r₁ - x r₂) k l * conj (Cc (x r₃ - x r₄) k l) +
          (Cc (x r₁ - x r₃) k k * Cc (x r₂ - x r₄) l l +
            Cc (x r₁ - x r₄) k l * Cc (x r₂ - x r₃) l k) := by
    rw [show (fun ω ↦ (Z k (x r₁) ω : ℂ) * conj (Z l (x r₂) ω : ℂ) * conj (Z k (x r₃) ω : ℂ) *
          (Z l (x r₄) ω : ℂ)) = fun ω ↦ Complex.ofRealCLM (Z k (x r₁) ω * Z l (x r₂) ω *
          Z k (x r₃) ω * Z l (x r₄) ω) by ext; simp,
      Complex.ofRealCLM.integral_comp_comm (integrable_quad_of_memLp_four (hZ.memLp_four k (x r₁))
        (hZ.memLp_four l (x r₂)) (hZ.memLp_four k (x r₃)) (hZ.memLp_four l (x r₄))),
      Complex.ofRealCLM_apply, hZ.fourth_moment]; simp [Cc, add_assoc]
  rw [centered_periodogram_of_fourth_moment (C := Cc) hZ.memLp_four_coe hZ.cov_eq_coe δ n ξ₁ ξ₂
    k l h4]
  simp_rw [add_mul, Finset.sum_add_distrib, mul_add]
  have hpair (a b : ι) (ω₁ ω₂ : EuclideanSpace ℝ (Fin d)) :
      ∫ ω, spatialGridDFT δ n (fun s ↦ (Z a s ω : ℂ)) ω₁ *
          conj (spatialGridDFT δ n (fun s ↦ (Z b s ω : ℂ)) ω₂) ∂P =
        ∑ r₁, ∑ r₂, Cc (x r₁ - x r₂) a b * (e r₁ ω₁ * conj (e r₂ ω₂)) :=
    integral_spatialGridDFT_mul_conj_eq_sum (C := Cc) hZc2 hZ.cov_eq_coe δ n a b ω₁ ω₂
  rw [hpair k k ξ₁ ξ₂, hpair l l ξ₂ ξ₁, hpair k l ξ₁ (-ξ₂), hpair k l (-ξ₂) ξ₁,
    mul_double_sum_eq, mul_double_sum_eq]
  refine congrArg₂ (· + ·) (congrArg _ ?_) (congrArg _ ?_)
  · refine (sum4_perm_1342 fun r₁ r₂ r₃ r₄ ↦ Cc (x r₁ - x r₃) k k * Cc (x r₂ - x r₄) l l *
      (e r₁ ξ₁ * conj (e r₂ ξ₁) * conj (e r₃ ξ₂) * e r₄ ξ₂)).symm.trans ?_
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [hC_swap l l]; ring
  · refine (sum4_perm_1432 fun r₁ r₂ r₃ r₄ ↦ Cc (x r₁ - x r₄) k l * Cc (x r₂ - x r₃) l k *
      (e r₁ ξ₁ * conj (e r₂ ξ₁) * conj (e r₃ ξ₂) * e r₄ ξ₂)).symm.trans ?_
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun r₃ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        rw [hC_swap l k, he_neg, ← he_neg r₃ (-ξ₂), neg_neg]; ring

section MixedDomainTheorems

variable {P : Measure Ω} {n : ℕ → Fin d → ℕ} {δ : ℕ → Fin d → ℝ}
  (hn : ∀ i, Tendsto (fun m ↦ (n m i : ℝ)) atTop atTop) (hδ_pos : ∀ m i, 0 < δ m i)
  (hδ_zero : ∀ i, Tendsto (fun m ↦ δ m i) atTop (𝓝 0))
  (hnδ : ∀ i, Tendsto (fun m ↦ (n m i : ℝ) * δ m i) atTop atTop)
  {f : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℂ}
  (hf_cont : ∀ k l, Continuous fun ξ ↦ f ξ k l)
  (hdecay : ∀ k l, ∃ M ≥ 0, ∃ τ > (d : ℝ), ∀ ξ, ‖f ξ k l‖ ≤ M / (1 + ‖ξ‖) ^ τ)

include hn hδ_pos hδ_zero hnδ hf_cont hdecay

private lemma tendsto_scaled_dft_pair {Z : ι → EuclideanSpace ℝ (Fin d) → Ω → ℂ}
    {C : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℂ} (hZ_L2 : ∀ k s, MemLp (Z k s) 2 P)
    (hcov : ∀ k l s₁ s₂, ∫ ω, Z k s₁ ω * conj (Z l s₂ ω) ∂P = C (s₁ - s₂) k l)
    (hbochner : ∀ h k l, C h k l = ∫ ξ, Complex.exp ((⟪h, ξ⟫_ℝ : ℂ) * Complex.I) * f ξ k l)
    (k l : ι) (ω₁ ω₂ : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun m ↦ (((∏ i, δ m i) / ((2 * Real.pi) ^ d * ∏ i, (n m i : ℝ)) : ℝ) : ℂ) *
        ∫ ω, spatialGridDFT (δ m) (n m) (fun s ↦ Z k s ω) ω₁ *
          conj (spatialGridDFT (δ m) (n m) (fun s ↦ Z l s ω) ω₂) ∂P)
      atTop (𝓝 (if ω₁ = ω₂ then f ω₁ k l else 0)) := by
  have hf_int (a b : ι) : Integrable (fun ξ ↦ f ξ a b) := by
    rcases hdecay a b with ⟨_, hM, _, hτ, hd⟩
    exact (integrable_of_power_decay (hf_cont a b) hM hτ hd).1
  split_ifs with heq
  · subst heq
    refine (tendsto_integral_prod_fejerKernel1D_mul hn hδ_pos hδ_zero hnδ (hf_cont k l)
      (hdecay k l) ω₁).congr fun m ↦ ?_
    rw [← integral_spatialPeriodogramMatrix_eq_integral hZ_L2 hcov hf_int hbochner]
    simp_rw [spatialPeriodogramMatrix_apply, mul_assoc]; rw [integral_const_mul]
  · refine (tendsto_integral_prod_dirichletSum1D_mul_conj_mul hn hδ_pos hδ_zero hnδ (hf_cont k l)
      (hdecay k l) heq).congr fun m ↦ ?_
    rw [integral_spatialGridDFT_mul_conj_eq_integral hZ_L2 hcov hf_int hbochner,
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun _ ↦ ?_); dsimp only
    rw [← mul_assoc, ← prod_div_two_pi_mul_nat, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    congr 1; exact Finset.prod_congr rfl fun _ _ ↦ by ring

/-- **Asymptotic unbiasedness of the multivariate spatial periodogram** under mixed infill and
increasing-domain sampling for general `L²` stationary complex fields (no Isserlis condition). -/
theorem tendsto_integral_spatialPeriodogramMatrix {Z : ι → EuclideanSpace ℝ (Fin d) → Ω → ℂ}
    {C : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℂ} (hZ_L2 : ∀ k s, MemLp (Z k s) 2 P)
    (hcov : ∀ k l s₁ s₂, ∫ ω, Z k s₁ ω * conj (Z l s₂ ω) ∂P = C (s₁ - s₂) k l)
    (hbochner : ∀ h k l, C h k l = ∫ ξ, Complex.exp ((⟪h, ξ⟫_ℝ : ℂ) * Complex.I) * f ξ k l)
    (ξ : EuclideanSpace ℝ (Fin d)) (k l : ι) :
    Tendsto (fun m ↦ ∫ ω, spatialPeriodogramMatrix (δ m) (n m) (fun a s ↦ Z a s ω) ξ k l ∂P)
      atTop (𝓝 (f ξ k l)) := by
  simpa only [spatialPeriodogramMatrix_apply, mul_assoc, integral_const_mul, ↓reduceIte] using
    tendsto_scaled_dft_pair hn hδ_pos hδ_zero hnδ hf_cont hdecay hZ_L2 hcov hbochner k l ξ ξ

/-- **Fuentes (2002) mixed-domain asymptotic covariance for circular complex Isserlis fields**:
the centered periodogram covariance converges to `f(ξ₁)_{k,k} f(ξ₁)_{l,l}` when `ξ₁ = ξ₂` and `0`
for every `ξ₁ ≠ ξ₂`. -/
theorem IsCircularComplexIsserlis.tendsto_covariance_spatialPeriodogramMatrix
    [IsProbabilityMeasure P] {Z : ι → EuclideanSpace ℝ (Fin d) → Ω → ℂ}
    {C : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℂ} (hZ : IsCircularComplexIsserlis P Z C)
    (hbochner : ∀ h k l, C h k l = ∫ ξ, Complex.exp ((⟪h, ξ⟫_ℝ : ℂ) * Complex.I) * f ξ k l)
    (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin d)) (k l : ι) :
    Tendsto (fun m ↦ ∫ ω,
        (spatialPeriodogramMatrix (δ m) (n m) (fun a s ↦ Z a s ω) ξ₁ k l -
          ∫ ω', spatialPeriodogramMatrix (δ m) (n m) (fun a s ↦ Z a s ω') ξ₁ k l ∂P) *
        conj (spatialPeriodogramMatrix (δ m) (n m) (fun a s ↦ Z a s ω) ξ₂ k l -
          ∫ ω', spatialPeriodogramMatrix (δ m) (n m) (fun a s ↦ Z a s ω') ξ₂ k l ∂P) ∂P)
      atTop (𝓝 (if ξ₁ = ξ₂ then f ξ₁ k k * f ξ₁ l l else 0)) := by
  simp_rw [hZ.integral_centered_spatialPeriodogramMatrix_mul_conj]
  have hp := tendsto_scaled_dft_pair hn hδ_pos hδ_zero hnδ hf_cont hdecay
    (fun a s ↦ memLp_two_of_four (hZ.memLp_four a s)) hZ.cov_eq hbochner
  convert (hp k k ξ₁ ξ₂).mul (hp l l ξ₂ ξ₁) using 2
  by_cases h12 : ξ₁ = ξ₂ <;> simp [h12, eq_comm]

/-- **Fuentes (2002) mixed-domain asymptotic variance for circular complex Isserlis fields**:
`𝔼[|I_{k,l}(ξ) - 𝔼[I_{k,l}(ξ)]|^2] → Re(f(ξ)_{k,k} f(ξ)_{l,l})`. -/
theorem IsCircularComplexIsserlis.tendsto_variance_spatialPeriodogramMatrix
    [IsProbabilityMeasure P] {Z : ι → EuclideanSpace ℝ (Fin d) → Ω → ℂ}
    {C : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℂ} (hZ : IsCircularComplexIsserlis P Z C)
    (hbochner : ∀ h k l, C h k l = ∫ ξ, Complex.exp ((⟪h, ξ⟫_ℝ : ℂ) * Complex.I) * f ξ k l)
    (ξ : EuclideanSpace ℝ (Fin d)) (k l : ι) :
    Tendsto (fun m ↦ ∫ ω,
        ‖spatialPeriodogramMatrix (δ m) (n m) (fun a s ↦ Z a s ω) ξ k l -
          ∫ ω', spatialPeriodogramMatrix (δ m) (n m) (fun a s ↦ Z a s ω') ξ k l ∂P‖ ^ 2 ∂P)
      atTop (𝓝 ((f ξ k k * f ξ l l).re)) :=
  tendsto_norm_sq_centered_of_tendsto
    (fun m ↦ memLp_two_spatialPeriodogramMatrix hZ.memLp_four (δ m) (n m) ξ k l) (by
      simpa only [↓reduceIte] using hZ.tendsto_covariance_spatialPeriodogramMatrix hn hδ_pos hδ_zero
        hnδ hf_cont hdecay hbochner ξ ξ k l)

/-- **Fuentes (2002) mixed-domain asymptotic covariance for real multivariate Isserlis fields**:
the centered periodogram covariance converges to
`(if ξ₁ = ξ₂ then f(ξ₁)_{k,k} f(ξ₁)_{l,l} else 0) + (if ξ₁ = -ξ₂ then f(ξ₁)_{k,l}^2 else 0)`. -/
theorem IsRealMultivariateIsserlis.tendsto_covariance_spatialPeriodogramMatrix
    [IsProbabilityMeasure P] {Z : ι → EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    {C : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℝ} (hZ : IsRealMultivariateIsserlis P Z C)
    (hbochner : ∀ h k l, (C h k l : ℂ) = ∫ ξ, Complex.exp ((⟪h, ξ⟫_ℝ : ℂ) * Complex.I) * f ξ k l)
    (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin d)) (k l : ι) :
    Tendsto (fun m ↦ ∫ ω,
        (spatialPeriodogramMatrix (δ m) (n m) (fun a s ↦ (Z a s ω : ℂ)) ξ₁ k l -
          ∫ ω', spatialPeriodogramMatrix (δ m) (n m) (fun a s ↦ (Z a s ω' : ℂ)) ξ₁ k l ∂P) *
        conj (spatialPeriodogramMatrix (δ m) (n m) (fun a s ↦ (Z a s ω : ℂ)) ξ₂ k l -
          ∫ ω', spatialPeriodogramMatrix (δ m) (n m) (fun a s ↦ (Z a s ω' : ℂ)) ξ₂ k l ∂P) ∂P)
      atTop (𝓝 ((if ξ₁ = ξ₂ then f ξ₁ k k * f ξ₁ l l else 0) +
        (if ξ₁ = -ξ₂ then f ξ₁ k l * f ξ₁ k l else 0))) := by
  simp_rw [hZ.integral_centered_spatialPeriodogramMatrix_mul_conj]
  have hp := tendsto_scaled_dft_pair hn hδ_pos hδ_zero hnδ hf_cont hdecay
    (fun a s ↦ memLp_two_of_four (hZ.memLp_four_coe a s)) hZ.cov_eq_coe hbochner
  convert ((hp k k ξ₁ ξ₂).mul (hp l l ξ₂ ξ₁)).add ((hp k l ξ₁ (-ξ₂)).mul (hp k l (-ξ₂) ξ₁)) using 2
  congr 1
  · by_cases h : ξ₁ = ξ₂ <;> simp [h, eq_comm]
  · by_cases h : ξ₁ = -ξ₂ <;> simp [h, eq_comm]

/-- **Fuentes (2002) mixed-domain asymptotic variance for real multivariate Isserlis fields**:
`𝔼[|I_{k,l}(ξ) - 𝔼[I_{k,l}(ξ)]|^2] → Re(f(ξ)_{k,k} f(ξ)_{l,l}) +
(if ξ = 0 then ‖f(0)_{k,l}‖^2 else 0)`. -/
theorem IsRealMultivariateIsserlis.tendsto_variance_spatialPeriodogramMatrix
    [IsProbabilityMeasure P] {Z : ι → EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    {C : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℝ} (hZ : IsRealMultivariateIsserlis P Z C)
    (hbochner : ∀ h k l, (C h k l : ℂ) = ∫ ξ, Complex.exp ((⟪h, ξ⟫_ℝ : ℂ) * Complex.I) * f ξ k l)
    (ξ : EuclideanSpace ℝ (Fin d)) (k l : ι) :
    Tendsto (fun m ↦ ∫ ω,
        ‖spatialPeriodogramMatrix (δ m) (n m) (fun a s ↦ (Z a s ω : ℂ)) ξ k l -
          ∫ ω', spatialPeriodogramMatrix (δ m) (n m) (fun a s ↦ (Z a s ω' : ℂ)) ξ k l ∂P‖ ^ 2 ∂P)
      atTop (𝓝 ((f ξ k k * f ξ l l).re + if ξ = 0 then ‖f 0 k l‖ ^ 2 else 0)) := by
  have him0 : (f 0 k l).im = 0 := tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp
    (tendsto_integral_spatialPeriodogramMatrix hn hδ_pos hδ_zero hnδ hf_cont hdecay
      (fun a s ↦ memLp_two_of_four (hZ.memLp_four_coe a s)) hZ.cov_eq_coe hbochner 0 k l)) (by
    simp_rw [Function.comp_def, show ∀ m, (∫ ω, spatialPeriodogramMatrix (δ m) (n m)
        (fun a s ↦ (Z a s ω : ℂ)) 0 k l ∂P).im = 0 from fun m ↦ by
      rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm
        ((memLp_two_spatialPeriodogramMatrix hZ.memLp_four_coe (δ m) (n m) 0 k l).integrable
          one_le_two)]
      exact integral_eq_zero_of_ae (Eventually.of_forall fun _ ↦ by
        simp only [Pi.zero_apply, Complex.imCLM_apply, spatialPeriodogramMatrix_apply,
          spatialGridDFT_def, inner_zero_right, Complex.ofReal_zero, neg_zero, zero_mul,
          Complex.exp_zero, mul_one, ← Complex.ofReal_sum, Complex.conj_ofReal,
          ← Complex.ofReal_mul, Complex.ofReal_im])]
    exact tendsto_const_nhds)
  rw [← show (f ξ k k * f ξ l l + if ξ = -ξ then f ξ k l * f ξ k l else 0).re =
      (f ξ k k * f ξ l l).re + if ξ = 0 then ‖f 0 k l‖ ^ 2 else 0 by
    rw [Complex.add_re]; congr 1; by_cases hξ : ξ = 0
    · subst hξ; simp only [neg_zero, ↓reduceIte, Complex.mul_re, him0, mul_zero, sub_zero,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    · have hne : ξ ≠ -ξ := fun h ↦ hξ ((smul_eq_zero.mp (show (2 : ℝ) • ξ = 0 by
        rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h)).resolve_left two_ne_zero)
      simp [hξ, hne]]
  exact tendsto_norm_sq_centered_of_tendsto
    (fun m ↦ memLp_two_spatialPeriodogramMatrix hZ.memLp_four_coe (δ m) (n m) ξ k l) (by
      simpa only [↓reduceIte] using hZ.tendsto_covariance_spatialPeriodogramMatrix hn hδ_pos hδ_zero
        hnδ hf_cont hdecay hbochner ξ ξ k l)

end MixedDomainTheorems

private lemma IsRealMultivariateIsserlis.toCircularComplex
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ι → EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    {C : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℝ} (hZ : IsRealMultivariateIsserlis P Z C) :
    IsCircularComplexIsserlis (P.prod P)
      (fun k s (p : Ω × Ω) ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        ((Z k s p.1 : ℂ) + (Z k s p.2 : ℂ) * Complex.I))
      (fun h ↦ Matrix.of fun k l ↦ (C h k l : ℂ)) := by
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  have hc2 : c * conj c = (2⁻¹ : ℂ) := by
    dsimp only [c]; rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, inv_pow,
      Real.sq_sqrt (by norm_num)]; push_cast; rfl
  have hc4 : c * conj c * conj c * c = (4⁻¹ : ℂ) := by
    rw [show c * conj c * conj c * c = (c * conj c) * (c * conj c) by ring, hc2]; norm_num
  have h1 (k s) : Integrable (Z k s) P := (hZ.memLp_four k s).integrable (by norm_num)
  have h2 (k s) : MemLp (Z k s) 2 P := memLp_two_of_four (hZ.memLp_four k s)
  have h2i (k l s₁ s₂) : Integrable (fun ω ↦ Z k s₁ ω * Z l s₂ ω) P :=
    (h2 k s₁).integrable_mul (h2 l s₂)
  have h3i (k₁ k₂ k₃ s₁ s₂ s₃) : Integrable (fun ω ↦ Z k₁ s₁ ω * Z k₂ s₂ ω * Z k₃ s₃ ω) P := by
    have := holderTriple_four_four_two
    exact ((hZ.memLp_four k₁ s₁).fun_mul (hZ.memLp_four k₂ s₂) :
      MemLp (fun ω ↦ Z k₁ s₁ ω * Z k₂ s₂ ω) 2 P).integrable_mul (h2 k₃ s₃)
  have h4i (k₁ k₂ k₃ k₄ s₁ s₂ s₃ s₄) :
      Integrable (fun ω ↦ Z k₁ s₁ ω * Z k₂ s₂ ω * Z k₃ s₃ ω * Z k₄ s₄ ω) P :=
    integrable_quad_of_memLp_four (hZ.memLp_four k₁ s₁) (hZ.memLp_four k₂ s₂)
      (hZ.memLp_four k₃ s₃) (hZ.memLp_four k₄ s₄)
  have hC_symm (k l s₁ s₂) : C (s₂ - s₁) l k = C (s₁ - s₂) k l := by
    rw [← hZ.cov_eq l k s₂ s₁, ← hZ.cov_eq k l s₁ s₂]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hfst (f : Ω → ℝ) : ∫ p : Ω × Ω, f p.1 ∂(P.prod P) = ∫ x, f x ∂P := by
    simpa using integral_prod_mul (μ := P) (ν := P) f (fun _ ↦ (1 : ℝ))
  have hsnd (f : Ω → ℝ) : ∫ p : Ω × Ω, f p.2 ∂(P.prod P) = ∫ y, f y ∂P := by
    simpa using integral_prod_mul (μ := P) (ν := P) (fun _ ↦ (1 : ℝ)) f
  have hcoe_int {f : Ω × Ω → ℝ} (hf : Integrable f (P.prod P)) :
      ∫ p, (f p : ℂ) ∂(P.prod P) = ((∫ p, f p ∂(P.prod P) : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hf
  have hint_c {f g : Ω × Ω → ℝ} (hf : Integrable f (P.prod P)) (hg : Integrable g (P.prod P)) :
      ∫ p, ((f p : ℂ) + (g p : ℂ) * Complex.I) ∂(P.prod P) =
        ((∫ p, f p ∂(P.prod P) : ℝ) : ℂ) + ((∫ p, g p ∂(P.prod P) : ℝ) : ℂ) * Complex.I := by
    have hfC : Integrable (fun p ↦ (f p : ℂ)) (P.prod P) := Complex.ofRealCLM.integrable_comp hf
    have hgC : Integrable (fun p ↦ (g p : ℂ)) (P.prod P) := Complex.ofRealCLM.integrable_comp hg
    rw [integral_add hfC (hgC.mul_const _), integral_mul_const, hcoe_int hf, hcoe_int hg]
  refine ⟨fun k s ↦ ?_, fun k s ↦ ?_, fun k l s₁ s₂ ↦ ?_, fun k₁ k₂ k₃ k₄ s₁ s₂ s₃ s₄ ↦ ?_⟩
  · exact ((Complex.ofRealCLM.comp_memLp' ((hZ.memLp_four k s).comp_fst P)).add
      ((Complex.ofRealCLM.comp_memLp' ((hZ.memLp_four k s).comp_snd P)).mul_const _)).const_mul c
  · rw [integral_const_mul, hint_c ((h1 k s).comp_fst P) ((h1 k s).comp_snd P),
      hfst, hsnd, hZ.mean_zero]; simp
  · have hre_int : Integrable (fun p : Ω × Ω ↦ Z k s₁ p.1 * Z l s₂ p.1 + Z k s₁ p.2 * Z l s₂ p.2)
        (P.prod P) := ((h2i k l s₁ s₂).comp_fst P).add ((h2i k l s₁ s₂).comp_snd P)
    have him_int : Integrable (fun p : Ω × Ω ↦ Z l s₂ p.1 * Z k s₁ p.2 - Z k s₁ p.1 * Z l s₂ p.2)
        (P.prod P) := ((h1 l s₂).mul_prod (h1 k s₁)).sub ((h1 k s₁).mul_prod (h1 l s₂))
    have hpt2 : ∀ p : Ω × Ω, (c * ((Z k s₁ p.1 : ℂ) + (Z k s₁ p.2 : ℂ) * Complex.I)) *
          conj (c * ((Z l s₂ p.1 : ℂ) + (Z l s₂ p.2 : ℂ) * Complex.I)) =
        (c * conj c) * (((Z k s₁ p.1 * Z l s₂ p.1 + Z k s₁ p.2 * Z l s₂ p.2 : ℝ) : ℂ) +
          ((Z l s₂ p.1 * Z k s₁ p.2 - Z k s₁ p.1 * Z l s₂ p.2 : ℝ) : ℂ) * Complex.I) := fun _ ↦ by
      simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [integral_congr_ae (Eventually.of_forall hpt2), integral_const_mul, hc2,
      hint_c hre_int him_int, integral_add ((h2i k l s₁ s₂).comp_fst P)
        ((h2i k l s₁ s₂).comp_snd P), hfst (fun x ↦ Z k s₁ x * Z l s₂ x),
      hsnd (fun y ↦ Z k s₁ y * Z l s₂ y), hZ.cov_eq,
      integral_sub ((h1 l s₂).mul_prod (h1 k s₁)) ((h1 k s₁).mul_prod (h1 l s₂)),
      integral_prod_mul (μ := P) (ν := P) (Z l s₂) (Z k s₁),
      integral_prod_mul (μ := P) (ν := P) (Z k s₁) (Z l s₂), hZ.mean_zero, hZ.mean_zero]
    simp only [Matrix.of_apply]; push_cast; ring
  · let b (k : ι) (s : EuclideanSpace ℝ (Fin d)) (i : Bool) (p : Ω × Ω) : ℝ :=
      if i then Z k s p.1 else Z k s p.2
    let P4 (i₁ i₂ i₃ i₄ : Bool) (p : Ω × Ω) : ℝ :=
      b k₁ s₁ i₁ p * b k₂ s₂ i₂ p * b k₃ s₃ i₃ p * b k₄ s₄ i₄ p
    have hsep {f g : Ω → ℝ} {i₁ i₂ i₃ i₄ : Bool} (hf : Integrable f P) (hg : Integrable g P)
        (heq : ∀ p : Ω × Ω, P4 i₁ i₂ i₃ i₄ p = f p.1 * g p.2) :
        Integrable (P4 i₁ i₂ i₃ i₄) (P.prod P) ∧
          ∫ p, P4 i₁ i₂ i₃ i₄ p ∂(P.prod P) = (∫ x, f x ∂P) * ∫ y, g y ∂P :=
      ⟨(hf.mul_prod hg).congr (Eventually.of_forall fun p ↦ (heq p).symm),
        (integral_congr_ae (Eventually.of_forall heq)).trans (integral_prod_mul f g)⟩
    have hP4 (i₁ i₂ i₃ i₄ : Bool) : Integrable (P4 i₁ i₂ i₃ i₄) (P.prod P) ∧
        ∫ p, P4 i₁ i₂ i₃ i₄ p ∂(P.prod P) = match i₁, i₂, i₃, i₄ with
          | true, true, true, true | false, false, false, false =>
            C (s₁ - s₂) k₁ k₂ * C (s₃ - s₄) k₃ k₄ + C (s₁ - s₃) k₁ k₃ * C (s₂ - s₄) k₂ k₄ +
              C (s₁ - s₄) k₁ k₄ * C (s₂ - s₃) k₂ k₃
          | true, true, false, false => C (s₁ - s₂) k₁ k₂ * C (s₃ - s₄) k₃ k₄
          | false, false, true, true => C (s₃ - s₄) k₃ k₄ * C (s₁ - s₂) k₁ k₂
          | true, false, true, false => C (s₁ - s₃) k₁ k₃ * C (s₂ - s₄) k₂ k₄
          | false, true, false, true => C (s₂ - s₄) k₂ k₄ * C (s₁ - s₃) k₁ k₃
          | true, false, false, true => C (s₁ - s₄) k₁ k₄ * C (s₂ - s₃) k₂ k₃
          | false, true, true, false => C (s₂ - s₃) k₂ k₃ * C (s₁ - s₄) k₁ k₄
          | _, _, _, _ => 0 := by
      let u1 := h1 k₁ s₁; let u2 := h1 k₂ s₂; let u3 := h1 k₃ s₃; let u4 := h1 k₄ s₄
      let v12 := h2i k₁ k₂ s₁ s₂; let v13 := h2i k₁ k₃ s₁ s₃; let v14 := h2i k₁ k₄ s₁ s₄
      let v23 := h2i k₂ k₃ s₂ s₃; let v24 := h2i k₂ k₄ s₂ s₄; let v34 := h2i k₃ k₄ s₃ s₄
      let q1 := h3i k₂ k₃ k₄ s₂ s₃ s₄; let q2 := h3i k₁ k₃ k₄ s₁ s₃ s₄
      let q3 := h3i k₁ k₂ k₄ s₁ s₂ s₄; let q4 := h3i k₁ k₂ k₃ s₁ s₂ s₃
      cases i₁ <;> cases i₂ <;> cases i₃ <;> cases i₄
      · exact ⟨(h4i k₁ k₂ k₃ k₄ s₁ s₂ s₃ s₄).comp_snd P,
          by simpa [P4, b] using (hsnd _).trans (hZ.fourth_moment k₁ k₂ k₃ k₄ s₁ s₂ s₃ s₄)⟩
      · simpa [hZ.mean_zero] using hsep u4 q4 fun _ ↦ by dsimp [P4, b]; ring
      · simpa [hZ.mean_zero] using hsep u3 q3 fun _ ↦ by dsimp [P4, b]; ring
      · simpa [hZ.cov_eq] using hsep v34 v12 fun _ ↦ by dsimp [P4, b]; ring
      · simpa [hZ.mean_zero] using hsep u2 q2 fun _ ↦ by dsimp [P4, b]; ring
      · simpa [hZ.cov_eq] using hsep v24 v13 fun _ ↦ by dsimp [P4, b]; ring
      · simpa [hZ.cov_eq] using hsep v23 v14 fun _ ↦ by dsimp [P4, b]; ring
      · simpa [hZ.mean_zero] using hsep q1 u1 fun _ ↦ by dsimp [P4, b]; ring
      · simpa [hZ.mean_zero] using hsep u1 q1 fun _ ↦ by dsimp [P4, b]; ring
      · simpa [hZ.cov_eq] using hsep v14 v23 fun _ ↦ by dsimp [P4, b]; ring
      · simpa [hZ.cov_eq] using hsep v13 v24 fun _ ↦ by dsimp [P4, b]; ring
      · simpa [hZ.mean_zero] using hsep q2 u2 fun _ ↦ by dsimp [P4, b]; ring
      · simpa [hZ.cov_eq] using hsep v12 v34 fun _ ↦ by dsimp [P4, b]; ring
      · simpa [hZ.mean_zero] using hsep q3 u3 fun _ ↦ by dsimp [P4, b]; ring
      · simpa [hZ.mean_zero] using hsep q4 u4 fun _ ↦ by dsimp [P4, b]
      · exact ⟨(h4i k₁ k₂ k₃ k₄ s₁ s₂ s₃ s₄).comp_fst P,
          by simpa [P4, b] using (hfst _).trans (hZ.fourth_moment k₁ k₂ k₃ k₄ s₁ s₂ s₃ s₄)⟩
    let w (i₁ i₂ i₃ i₄ : Bool) : ℂ :=
      (if i₁ then 1 else Complex.I) * (if i₂ then 1 else -Complex.I) *
        (if i₃ then 1 else -Complex.I) * (if i₄ then 1 else Complex.I)
    have hpt4 : ∀ p : Ω × Ω,
        (c * ((Z k₁ s₁ p.1 : ℂ) + (Z k₁ s₁ p.2 : ℂ) * Complex.I)) *
          conj (c * ((Z k₂ s₂ p.1 : ℂ) + (Z k₂ s₂ p.2 : ℂ) * Complex.I)) *
          conj (c * ((Z k₃ s₃ p.1 : ℂ) + (Z k₃ s₃ p.2 : ℂ) * Complex.I)) *
          (c * ((Z k₄ s₄ p.1 : ℂ) + (Z k₄ s₄ p.2 : ℂ) * Complex.I)) =
        (c * conj c * conj c * c) * ∑ i₁ : Bool, ∑ i₂ : Bool, ∑ i₃ : Bool, ∑ i₄ : Bool,
          w i₁ i₂ i₃ i₄ * (P4 i₁ i₂ i₃ i₄ p : ℂ) := fun _ ↦ by
      simp only [Fintype.sum_bool, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I,
        w, P4, b, ↓reduceIte, Bool.false_eq_true]; push_cast; ring
    have hC4_int (i₁ i₂ i₃ i₄ : Bool) :
        Integrable (fun p ↦ w i₁ i₂ i₃ i₄ * (P4 i₁ i₂ i₃ i₄ p : ℂ)) (P.prod P) :=
      (Complex.ofRealCLM.integrable_comp (hP4 i₁ i₂ i₃ i₄).1).const_mul _
    rw [integral_congr_ae (Eventually.of_forall hpt4), integral_const_mul, hc4,
      integral_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦
        integrable_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦ hC4_int _ _ _ _]
    simp_rw [integral_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦
        integrable_finsetSum _ fun _ _ ↦ hC4_int _ _ _ _,
      integral_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦ hC4_int _ _ _ _,
      integral_finsetSum _ fun _ _ ↦ hC4_int _ _ _ _, integral_const_mul,
      fun i₁ i₂ i₃ i₄ ↦ hcoe_int (hP4 i₁ i₂ i₃ i₄).1, fun i₁ i₂ i₃ i₄ ↦ (hP4 i₁ i₂ i₃ i₄).2]
    simp only [Fintype.sum_bool, w, ↓reduceIte, Bool.false_eq_true, Matrix.of_apply,
      hC_symm k₃ k₄ s₃ s₄, hC_symm k₂ k₄ s₂ s₄]
    push_cast; ring_nf
    rw [Complex.I_sq, show Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 by ring, Complex.I_sq]; ring

/-- Domain-authentic `[Nontrivial]` witnesses for `IsRealMultivariateIsserlis` (standard real
Gaussian field), `IsCircularComplexIsserlis` (independent `(N(0, 1/2), N(0, 1/2))` circular complex
Gaussian field), and a non-Isserlis Rademacher counterexample (`Ber(1, -1, 1/2)` with mean `0`,
variance `1`, and fourth moment `1 ≠ 3`). -/
theorem nontrivial_witnesses_multivariateSpatialPeriodogram :
    IsRealMultivariateIsserlis (d := 1) (ι := Fin 2) (gaussianReal 0 1)
      (fun _ _ x ↦ x) (fun _ ↦ Matrix.of fun _ _ ↦ 1) ∧
    IsCircularComplexIsserlis (d := 1) (ι := Fin 2)
      ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2)))
      (fun _ _ p ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) (fun _ ↦ Matrix.of fun _ _ ↦ 1) ∧
    let P_rad : Measure ℝ := bernoulliMeasure (1 : ℝ) (-1 : ℝ) ⟨1 / 2, by norm_num, by norm_num⟩
    (∫ x, x ∂P_rad = 0) ∧ (∫ x, x * x ∂P_rad = 1) ∧
    ¬ IsRealMultivariateIsserlis (d := 1) (ι := Fin 2) P_rad
      (fun _ _ x ↦ x) (fun _ ↦ Matrix.of fun _ _ ↦ 1) := by
  refine ⟨⟨fun _ _ ↦ memLp_id_gaussianReal' 4 (by simp), fun _ _ ↦ integral_id_gaussianReal,
    fun _ _ _ _ ↦ by simpa [sq] using TauCeti.Probability.integral_sq_gaussianReal 0 1,
    fun _ _ _ _ _ _ _ _ ↦ by
      have h4 := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
      simp only [sub_zero, NNReal.coe_one, one_pow, mul_one] at h4
      simpa only [Matrix.of_apply, show ∀ x : ℝ, x * x * x * x = x ^ 4 by intro; ring] using
        h4.trans (by norm_num)⟩, ?_, ?_⟩
  · have hhalf : IsRealMultivariateIsserlis (d := 1) (ι := Fin 2) (gaussianReal 0 (1 / 2))
        (fun _ _ x ↦ Real.sqrt 2 * x) (fun _ ↦ Matrix.of fun _ _ ↦ 1) :=
      ⟨fun _ _ ↦ (memLp_id_gaussianReal' 4 (by simp)).const_mul _,
        fun _ _ ↦ by rw [integral_const_mul, integral_id_gaussianReal]; simp,
        fun _ _ _ _ ↦ by
          have h2 := TauCeti.Probability.integral_sq_gaussianReal 0 (1 / 2)
          simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at h2
          rw [show (fun ω : ℝ ↦ Real.sqrt 2 * ω * (Real.sqrt 2 * ω)) =
              fun ω ↦ 2 * ω ^ 2 by ext; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)],
            integral_const_mul, h2]; norm_num,
        fun _ _ _ _ _ _ _ _ ↦ by
          have h4 := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 (1 / 2)
          simp only [sub_zero, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at h4
          rw [show (fun ω : ℝ ↦ Real.sqrt 2 * ω * (Real.sqrt 2 * ω) * (Real.sqrt 2 * ω) *
                (Real.sqrt 2 * ω)) = fun ω ↦ 4 * ω ^ 4 by
              ext ω; calc _ = (Real.sqrt 2 ^ 2) ^ 2 * ω ^ 4 := by ring
                _ = 4 * ω ^ 4 := by rw [Real.sq_sqrt (by norm_num)]; ring,
            integral_const_mul, h4]; norm_num⟩
    convert hhalf.toCircularComplex using 1
    · ext k s p; have hs : (Real.sqrt 2 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
      push_cast; field_simp [hs]
    · ext; simp
  · refine ⟨by rw [integral_bernoulliMeasure]; norm_num,
      by rw [integral_bernoulliMeasure]; norm_num, fun h ↦ ?_⟩
    have h4 := h.fourth_moment 0 0 0 0 0 0 0 0; rw [integral_bernoulliMeasure] at h4; norm_num at h4

private lemma gaussian_scalar_bochner {d : ℕ} (h : EuclideanSpace ℝ (Fin d)) :
    (Real.exp (-‖h‖ ^ 2 / 2) : ℂ) =
      ∫ ξ : EuclideanSpace ℝ (Fin d), Complex.exp ((⟪h, ξ⟫_ℝ : ℂ) * Complex.I) *
        (((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖ξ‖ ^ 2 / 2) : ℝ) : ℂ) := by
  have hI := GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace (ι := Fin d)
    (b := (1 / 2 : ℂ)) (by norm_num) Complex.I h
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hnorm : (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
      ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (Fintype.card (Fin d) / 2 : ℂ) = 1 := by
    rw [Fintype.card_fin, show (Real.pi : ℂ) / (1 / 2 : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by
        push_cast; ring, Complex.ofReal_cpow hpi.le,
      ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hpi.ne'),
      show ((-(d : ℝ) / 2 : ℝ) : ℂ) + (d : ℂ) / 2 = 0 by push_cast; ring, Complex.cpow_zero]
  have hint : ∫ ξ : EuclideanSpace ℝ (Fin d), Complex.exp ((⟪h, ξ⟫_ℝ : ℂ) * Complex.I) *
        (((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖ξ‖ ^ 2 / 2) : ℝ) : ℂ) =
      (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * ∫ ξ : EuclideanSpace ℝ (Fin d),
        Complex.exp (-(1 / 2 : ℂ) * (‖ξ‖ : ℂ) ^ 2 + Complex.I * (⟪h, ξ⟫_ℝ : ℂ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_); dsimp only
    rw [Complex.ofReal_mul, Complex.ofReal_exp, ← mul_assoc,
      mul_comm (Complex.exp _) (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ), mul_assoc,
      ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hint, hI, ← mul_assoc, hnorm, one_mul,
    show Complex.I ^ 2 * (‖h‖ : ℂ) ^ 2 / (4 * (1 / 2 : ℂ)) = ((-‖h‖ ^ 2 / 2 : ℝ) : ℂ) by
      rw [Complex.I_sq]; push_cast; ring, ← Complex.ofReal_exp]

private lemma gaussian_scalar_decay (d : ℕ) :
    ∃ M ≥ 0, ∃ τ > (d : ℝ), ∀ ξ : EuclideanSpace ℝ (Fin d),
      ‖(((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖ξ‖ ^ 2 / 2) : ℝ) : ℂ)‖ ≤
        M / (1 + ‖ξ‖) ^ τ := by
  let N : ℕ := d + 1; let c : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2)
  have hc : 0 ≤ c := by positivity
  refine ⟨c * (4 ^ N * (N.factorial : ℝ)), by positivity, (N : ℝ), by simp [N], fun ξ ↦ ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hc (Real.exp_nonneg _)),
    Real.rpow_natCast, le_div_iff₀ (by positivity : (0 : ℝ) < (1 + ‖ξ‖) ^ N)]
  have hmain : Real.exp (-‖ξ‖ ^ 2 / 2) * (1 + ‖ξ‖) ^ N ≤ 4 ^ N * (N.factorial : ℝ) := by
    by_cases hr : ‖ξ‖ ≤ 1
    · have h1 : (1 + ‖ξ‖) ^ N ≤ 4 ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
      have h2 : Real.exp (-‖ξ‖ ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have h4 : (1 : ℝ) ≤ (N.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos N)
      nlinarith [Real.exp_nonneg (-‖ξ‖ ^ 2 / 2), pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) N]
    · have h1 : (1 + ‖ξ‖) ^ N ≤ (2 * ‖ξ‖) ^ N :=
        pow_le_pow_left₀ (by positivity) (by linarith [lt_of_not_ge hr]) N
      have h3 : (2 * ‖ξ‖) ^ N ≤ 4 ^ N * (‖ξ‖ ^ 2 / 2) ^ N := by
        calc (2 * ‖ξ‖) ^ N = 2 ^ N * ‖ξ‖ ^ N := mul_pow 2 ‖ξ‖ N
          _ ≤ 2 ^ N * ‖ξ‖ ^ (2 * N) := mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ (lt_of_not_ge hr).le (by omega)) (by positivity)
          _ = 4 ^ N * (‖ξ‖ ^ 2 / 2) ^ N := by rw [← mul_pow, pow_mul, ← mul_pow]; congr 1; ring
      have h5 : Real.exp (-‖ξ‖ ^ 2 / 2) * (‖ξ‖ ^ 2 / 2) ^ N ≤ (N.factorial : ℝ) := by
        rw [neg_div, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
        exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos N))).mp
          (Real.pow_div_factorial_le_exp (x := ‖ξ‖ ^ 2 / 2) (by positivity) N)
      calc Real.exp (-‖ξ‖ ^ 2 / 2) * (1 + ‖ξ‖) ^ N
          ≤ 4 ^ N * (Real.exp (-‖ξ‖ ^ 2 / 2) * (‖ξ‖ ^ 2 / 2) ^ N) := by
            nlinarith [mul_le_mul_of_nonneg_left (h1.trans h3) (Real.exp_nonneg (-‖ξ‖ ^ 2 / 2))]
        _ ≤ 4 ^ N * (N.factorial : ℝ) := mul_le_mul_of_nonneg_left h5 (by positivity)
  nlinarith

private lemma isCovarianceKernel_diagGaussian {d : ℕ} {ι : Type*} [DecidableEq ι] :
    IsCovarianceKernel fun p q : ι × EuclideanSpace ℝ (Fin d) ↦
      if p.1 = q.1 then Real.exp (-‖p.2 - q.2‖ ^ 2 / 2) else 0 := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun ξ ↦ (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖ξ‖ ^ 2 / 2)
  have hg_int : Integrable (fun ξ ↦ (g ξ : ℂ)) := by
    rcases gaussian_scalar_decay d with ⟨_, hM, _, hτ, hd⟩
    exact (integrable_of_power_decay (by fun_prop) hM hτ hd).1
  intro I
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.IsHermitian.ext fun i j ↦ ?_) fun c ↦ ?_
  · simp only [Matrix.of_apply, star_trivial, eq_comm (a := i.1.1), norm_sub_rev]
  · let φ (p : ι × EuclideanSpace ℝ (Fin d)) (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
      Complex.exp ((⟪p.2, ξ⟫_ℝ : ℂ) * Complex.I)
    let S (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
      ∑ k ∈ I.image Prod.fst, ‖∑ i : I, if i.1.1 = k then (c i : ℂ) * φ i.1 ξ else 0‖ ^ 2 * g ξ
    have hint_ij (i j : I) : Integrable (fun ξ ↦
        (if i.1.1 = j.1.1 then ((c i : ℂ) * φ i.1 ξ) * conj ((c j : ℂ) * φ j.1 ξ) else 0) *
          (g ξ : ℂ)) := by
      split_ifs
      · refine (hg_int.norm.const_mul (‖(c i : ℂ)‖ * ‖(c j : ℂ)‖)).mono'
          ((by dsimp only [φ]; fun_prop : Continuous fun ξ ↦
            ((c i : ℂ) * φ i.1 ξ) * conj ((c j : ℂ) * φ j.1 ξ) * (g ξ : ℂ)).aestronglyMeasurable)
          (Eventually.of_forall fun ξ ↦ by simp [φ, Complex.norm_exp_ofReal_mul_I])
      · simp
    have hpt (ξ : EuclideanSpace ℝ (Fin d)) :
        (∑ i : I, ∑ j : I,
          (if i.1.1 = j.1.1 then ((c i : ℂ) * φ i.1 ξ) * conj ((c j : ℂ) * φ j.1 ξ) else 0) *
            (g ξ : ℂ)) = ((S ξ : ℝ) : ℂ) := by
      dsimp only [S]; simp_rw [← Finset.sum_mul]
      rw [show (((∑ k ∈ I.image Prod.fst,
          ‖∑ i : I, if i.1.1 = k then (c i : ℂ) * φ i.1 ξ else 0‖ ^ 2) * g ξ : ℝ) : ℂ) =
        (∑ k ∈ I.image Prod.fst,
          ((‖∑ i : I, if i.1.1 = k then (c i : ℂ) * φ i.1 ξ else 0‖ ^ 2 : ℝ) : ℂ)) * (g ξ : ℂ) by
          rw [Complex.ofReal_mul, Complex.ofReal_sum]]
      congr 1; simp_rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
      symm; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single i.1.1]
      · by_cases hij : i.1.1 = j.1.1
        · simp [hij]
        · simp [hij, Ne.symm hij]
      · intro k _ hki; simp [Ne.symm hki]
      · intro hi; exact absurd (Finset.mem_image_of_mem Prod.fst i.2) hi
    have hS_int : Integrable S := by
      have hcs : Integrable (fun ξ ↦ ((S ξ : ℝ) : ℂ)) :=
        (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j).congr
          (Eventually.of_forall hpt)
      exact (Complex.reCLM.integrable_comp hcs).congr (Eventually.of_forall fun _ ↦ by simp)
    have hterm (i j : I) :
        (c i : ℂ) * ((if i.1.1 = j.1.1 then Real.exp (-‖i.1.2 - j.1.2‖ ^ 2 / 2) else 0 : ℝ) : ℂ) *
          (c j : ℂ) = ∫ ξ, (if i.1.1 = j.1.1 then
            ((c i : ℂ) * φ i.1 ξ) * conj ((c j : ℂ) * φ j.1 ξ) else 0) * (g ξ : ℂ) := by
      split_ifs with hij
      · rw [gaussian_scalar_bochner (i.1.2 - j.1.2), ← integral_const_mul, ← integral_mul_const]
        refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_); dsimp only [φ, g]
        rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
          Complex.conj_I, show Complex.exp ((⟪i.1.2 - j.1.2, ξ⟫_ℝ : ℂ) * Complex.I) =
            Complex.exp ((⟪i.1.2, ξ⟫_ℝ : ℂ) * Complex.I) *
              Complex.exp ((⟪j.1.2, ξ⟫_ℝ : ℂ) * -Complex.I) by
            rw [← Complex.exp_add]; congr 1; rw [inner_sub_left]; push_cast; ring]; ring
      · simp
    have hq_eq : ((star c ⬝ᵥ ((Matrix.of fun i j : I ↦
          if i.1.1 = j.1.1 then Real.exp (-‖i.1.2 - j.1.2‖ ^ 2 / 2) else 0) *ᵥ c) : ℝ) : ℂ) =
        ((∫ ξ, S ξ : ℝ) : ℂ) := by
      rw [show ((∫ ξ, S ξ : ℝ) : ℂ) = ∫ ξ, ((S ξ : ℝ) : ℂ) from
        (Complex.ofRealCLM.integral_comp_comm hS_int).symm]
      refine Eq.trans ?_ (integral_congr_ae (Eventually.of_forall hpt))
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
        Finset.mul_sum, Complex.ofReal_sum, Complex.ofReal_mul]
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ hint_ij i j]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← hterm i j]; ring
    rw [Complex.ofReal_inj.mp hq_eq]; exact integral_nonneg fun _ ↦
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (by positivity)

private lemma fourth_moment_of_isGaussianProcess {T : Type*}
    {P : Measure Ω} {X : T → Ω → ℝ} (hX : IsGaussianProcess X P) (hm : ∀ t, ∫ ω, X t ω ∂P = 0)
    (t₀ t₁ t₂ t₃ : T) :
    ∫ ω, X t₀ ω * X t₁ ω * X t₂ ω * X t₃ ω ∂P =
      (∫ ω, X t₀ ω * X t₁ ω ∂P) * (∫ ω, X t₂ ω * X t₃ ω ∂P) +
      (∫ ω, X t₀ ω * X t₂ ω ∂P) * (∫ ω, X t₁ ω * X t₃ ω ∂P) +
      (∫ ω, X t₀ ω * X t₃ ω ∂P) * (∫ ω, X t₁ ω * X t₂ ω ∂P) := by
  classical
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have h4 (t : T) : MemLp (X t) 4 P := (hX.hasGaussianLaw_eval t).memLp (by simp)
  have h2 (t : T) : MemLp (X t) 2 P := memLp_two_of_four (h4 t)
  have h1 (t : T) : Integrable (X t) P := (h2 t).integrable one_le_two
  have hint2 (s t : T) : Integrable (fun ω ↦ X s ω * X t ω) P := (h2 s).integrable_mul (h2 t)
  let t : Fin 4 → T := ![t₀, t₁, t₂, t₃]; let a (s₁ s₂ s₃ : ℝ) : Fin 4 → ℝ := ![1, s₁, s₂, s₃]
  let Y (s₁ s₂ s₃ : ℝ) (ω : Ω) : ℝ := ∑ i : Fin 4, a s₁ s₂ s₃ i * X (t i) ω
  let C (s u : T) : ℝ := ∫ ω, X s ω * X u ω ∂P
  let Q (s₁ s₂ s₃ : ℝ) : ℝ := ∑ i : Fin 4, ∑ j : Fin 4, a s₁ s₂ s₃ i * a s₁ s₂ s₃ j * C (t i) (t j)
  have hY_int4 (s₁ s₂ s₃ : ℝ) : Integrable (fun ω ↦ (Y s₁ s₂ s₃ ω) ^ 4) P := by
    have hYm : MemLp (fun ω ↦ X t₀ ω + s₁ * X t₁ ω + s₂ * X t₂ ω + s₃ * X t₃ ω) 4 P :=
      (((h4 t₀).add ((h4 t₁).const_mul s₁)).add ((h4 t₂).const_mul s₂)).add ((h4 t₃).const_mul s₃)
    exact (integrable_quad_of_memLp_four hYm hYm hYm hYm).congr (Eventually.of_forall fun ω ↦ by
      simp only [Y, Fin.sum_univ_four, a, t, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; ring)
  have hY_gauss (s₁ s₂ s₃ : ℝ) : HasGaussianLaw (Y s₁ s₂ s₃) P := by
    let I : Finset T := {t₀, t₁, t₂, t₃}
    have htI (i : Fin 4) : t i ∈ I := by fin_cases i <;> simp [I, t]
    let L : (I → ℝ) →L[ℝ] ℝ := ∑ i : Fin 4,
      a s₁ s₂ s₃ i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) ⟨t i, htI i⟩
    have hL : (fun ω ↦ L (fun j : I ↦ X j.1 ω)) = Y s₁ s₂ s₃ := by ext ω; simp [L, Y, smul_eq_mul]
    rw [← hL]; exact (hX.hasGaussianLaw I).map L
  have hY_mean (s₁ s₂ s₃ : ℝ) : ∫ ω, Y s₁ s₂ s₃ ω ∂P = 0 := by
    dsimp only [Y]; rw [integral_finsetSum _ fun i _ ↦ (h1 (t i)).const_mul _]
    simp [integral_const_mul, hm]
  have hY_sq (s₁ s₂ s₃ : ℝ) : ∫ ω, (Y s₁ s₂ s₃ ω) ^ 2 ∂P = Q s₁ s₂ s₃ := by
    have hexp : (fun ω ↦ (Y s₁ s₂ s₃ ω) ^ 2) = fun ω ↦
        ∑ i : Fin 4, ∑ j : Fin 4, (a s₁ s₂ s₃ i * a s₁ s₂ s₃ j) * (X (t i) ω * X (t j) ω) := by
      ext ω; simp only [Y, sq, Finset.sum_mul_sum]; refine Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hexp, integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hint2 (t i) (t j)).const_mul _]
    simp_rw [integral_finsetSum _ fun j _ ↦ (hint2 _ (t j)).const_mul _, integral_const_mul]; rfl
  have hY_fourth (s₁ s₂ s₃ : ℝ) : ∫ ω, (Y s₁ s₂ s₃ ω) ^ 4 ∂P = 3 * (Q s₁ s₂ s₃) ^ 2 := by
    have hg := hY_gauss s₁ s₂ s₃; have hmap := hg.map_eq_gaussianReal; rw [hY_mean] at hmap
    have hmom := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0
      Var[Y s₁ s₂ s₃; P].toNNReal
    simp only [sub_zero] at hmom
    rw [← hmap, integral_map hg.aemeasurable (by fun_prop),
      Real.coe_toNNReal _ (variance_nonneg _ _), variance_eq_integral hg.aemeasurable,
      hY_mean s₁ s₂ s₃] at hmom
    simpa only [sub_zero, hY_sq s₁ s₂ s₃] using hmom
  have hcomm (s u : T) : C s u = C u s :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
  let sgn (b : Bool) : ℝ := if b then 1 else -1
  have hpol : ∫ ω, ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool, (sgn b₁ * sgn b₂ * sgn b₃) *
        (Y (sgn b₁) (sgn b₂) (sgn b₃) ω) ^ 4 ∂P =
      192 * (C t₀ t₁ * C t₂ t₃ + C t₀ t₂ * C t₁ t₃ + C t₀ t₃ * C t₁ t₂) := by
    rw [integral_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦
      integrable_finsetSum _ fun _ _ ↦ (hY_int4 _ _ _).const_mul _]
    simp_rw [integral_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦
      (hY_int4 _ _ _).const_mul _,
      integral_finsetSum _ fun _ _ ↦ (hY_int4 _ _ _).const_mul _, integral_const_mul, hY_fourth]
    simp only [Fintype.sum_bool, sgn, ↓reduceIte, Bool.false_eq_true, Q, Fin.sum_univ_four, a, t,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hcomm t₁ t₀, hcomm t₂ t₀,
      hcomm t₃ t₀, hcomm t₂ t₁, hcomm t₃ t₁, hcomm t₃ t₂]; ring
  have hlhs : ∫ ω, ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool, (sgn b₁ * sgn b₂ * sgn b₃) *
        (Y (sgn b₁) (sgn b₂) (sgn b₃) ω) ^ 4 ∂P =
      192 * ∫ ω, X t₀ ω * X t₁ ω * X t₂ ω * X t₃ ω ∂P := by
    rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
      simp only [Fintype.sum_bool, sgn, ↓reduceIte, Bool.false_eq_true, Y, Fin.sum_univ_four, a, t,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring)
  linarith

/-- Active joint witness for a mean-zero stationary real Gaussian multivariate random field on
`ℝ^d` satisfying `IsRealMultivariateIsserlis` together with an exact Bochner representation against
a continuous, strictly positive diagonal Gaussian spectral density of arbitrary power decay. -/
theorem exists_isRealMultivariateIsserlis_gaussian_spectralDensity (d : ℕ) (ι : Type)
    [DecidableEq ι] :
    let C : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℝ :=
      fun h ↦ Matrix.of fun k l ↦ if k = l then Real.exp (-‖h‖ ^ 2 / 2) else 0
    let f : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℂ :=
      fun ξ ↦ Matrix.of fun k l ↦
        if k = l then (((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖ξ‖ ^ 2 / 2) : ℝ) : ℂ) else 0
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z : ι → EuclideanSpace ℝ (Fin d) → Ω → ℝ),
      IsRealMultivariateIsserlis P Z C ∧
      (∀ h k l, (C h k l : ℂ) = ∫ ξ, Complex.exp ((⟪h, ξ⟫_ℝ : ℂ) * Complex.I) * f ξ k l) ∧
      (∀ k l, Continuous fun ξ ↦ f ξ k l) ∧
      (∀ k l, ∃ M ≥ 0, ∃ τ > (d : ℝ), ∀ ξ, ‖f ξ k l‖ ≤ M / (1 + ‖ξ‖) ^ τ) := by
  intro C f
  let K : (ι × EuclideanSpace ℝ (Fin d)) → (ι × EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun p q ↦ if p.1 = q.1 then Real.exp (-‖p.2 - q.2‖ ^ 2 / 2) else 0
  have hK : IsCovarianceKernel K := isCovarianceKernel_diagGaussian
  let P := gaussianProcessLaw 0 K hK
  have hGP : IsGaussianProcess (fun t (ω : (ι × EuclideanSpace ℝ (Fin d)) → ℝ) ↦ ω t) P :=
    isGaussianProcess_eval_gaussianProcessLaw 0 K hK
  have hmean (t : ι × EuclideanSpace ℝ (Fin d)) : ∫ ω, ω t ∂P = 0 :=
    integral_eval_gaussianProcessLaw 0 K hK t
  have hcov (p q : ι × EuclideanSpace ℝ (Fin d)) : ∫ ω, ω p * ω q ∂P = K p q := by
    simpa [covariance, hmean p, hmean q] using covariance_eval_gaussianProcessLaw 0 K hK p q
  refine ⟨(ι × EuclideanSpace ℝ (Fin d)) → ℝ, inferInstance, P, inferInstance,
    fun k s ω ↦ ω (k, s), ⟨fun k s ↦ (hGP.hasGaussianLaw_eval (k, s)).memLp (by simp),
      fun k s ↦ hmean (k, s), fun k l s₁ s₂ ↦ hcov (k, s₁) (l, s₂),
      fun k₁ k₂ k₃ k₄ s₁ s₂ s₃ s₄ ↦ by simpa only [hcov, C, K, Matrix.of_apply] using
        fourth_moment_of_isGaussianProcess hGP hmean (k₁, s₁) (k₂, s₂) (k₃, s₃) (k₄, s₄)⟩,
    fun h k l ↦ ?_, fun k l ↦ ?_, fun k l ↦ ?_⟩
  · dsimp only [C, f]; simp only [Matrix.of_apply]; split_ifs
    · exact gaussian_scalar_bochner h
    · simp
  · dsimp only [f]; simp only [Matrix.of_apply]; split_ifs <;> fun_prop
  · dsimp only [f]; simp only [Matrix.of_apply]; split_ifs
    · exact gaussian_scalar_decay d
    · exact ⟨0, le_rfl, (d : ℝ) + 1, by linarith, fun _ ↦ by simp⟩

/-- Active joint witness for a mean-zero stationary circular-complex Gaussian multivariate random
field on `ℝ^d` satisfying `IsCircularComplexIsserlis` together with an exact Bochner representation
against a continuous, strictly positive diagonal Gaussian spectral density of arbitrary power
decay. -/
theorem exists_isCircularComplexIsserlis_gaussian_spectralDensity (d : ℕ) (ι : Type)
    [DecidableEq ι] :
    let C : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℂ :=
      fun h ↦ Matrix.of fun k l ↦ if k = l then (Real.exp (-‖h‖ ^ 2 / 2) : ℂ) else 0
    let f : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℂ :=
      fun ξ ↦ Matrix.of fun k l ↦
        if k = l then (((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖ξ‖ ^ 2 / 2) : ℝ) : ℂ) else 0
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z : ι → EuclideanSpace ℝ (Fin d) → Ω → ℂ),
      IsCircularComplexIsserlis P Z C ∧
      (∀ h k l, C h k l = ∫ ξ, Complex.exp ((⟪h, ξ⟫_ℝ : ℂ) * Complex.I) * f ξ k l) ∧
      (∀ k l, Continuous fun ξ ↦ f ξ k l) ∧
      (∀ k l, ∃ M ≥ 0, ∃ τ > (d : ℝ), ∀ ξ, ‖f ξ k l‖ ≤ M / (1 + ‖ξ‖) ^ τ) := by
  intro C f
  obtain ⟨Ω, mΩ, P, hP, Z, hIss, _, hcont, hdecay⟩ :=
    exists_isRealMultivariateIsserlis_gaussian_spectralDensity d ι
  refine ⟨Ω × Ω, inferInstance, P.prod P, inferInstance,
    fun k s p ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((Z k s p.1 : ℂ) + (Z k s p.2 : ℂ) * Complex.I),
    by convert hIss.toCircularComplex using 1; ext; simp only [C, Matrix.of_apply]; split_ifs <;>
      simp, fun h k l ↦ ?_, hcont, hdecay⟩
  dsimp only [C, f]; simp only [Matrix.of_apply]; split_ifs
  · exact gaussian_scalar_bochner h
  · simp

end FuentesMixedDomainAsymptotics

end ProbabilityTheory
