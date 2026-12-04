module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.Statistics.Asymptotic.MixtureEMContraction
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Symmetric Two-Component Isotropic Gaussian Mixtures, EM Dynamics, and $W_1$ Coupling Bounds

This module develops the symmetric two-component isotropic Gaussian mixture model
`(1 / 2) N(μ, σ² I_d) + (1 / 2) N(-μ, σ² I_d)` on `EuclideanSpace ℝ (Fin d)`, its finite-sample
and population Expectation-Maximization (EM) operators, exact first-order Wasserstein (`W_1`)
coupling inequalities and zero-noise identities, the local finite-sample EM contraction guarantee
of Balakrishnan, Wainwright, and Yu (*Ann. Statist.* **45** (2017), 77–120), and an unconditional
global finite-sample squared-error and `W_1` estimation guarantee via sphere-net second-moment
estimation, all proved under standard Lean axioms.

## Main declarations

- `Statistics.symTwoGmmMeasure`, `Statistics.isProbabilityMeasure_symTwoGmmMeasure`,
  `Statistics.symTwoGmmMeasure_neg`, `Statistics.symTwoGmmMeasure_zero`,
  `Statistics.symTwoGmmMeasure_zero_noise`, `Statistics.integral_id_symTwoGmmMeasure`.
- `Statistics.symTwoGmmEmStep`, `Statistics.symTwoGmmPopEmOp`,
  `Statistics.IsSymTwoGmmEmTrajectory`, `Statistics.symTwoGmmEmTrajectory`,
  `Statistics.IsSymTwoGmmEmTrajectory.eq_zero_of_zero`.
- `Statistics.wassersteinEDist_one_symTwoGmmMeasure_le`,
  `Statistics.wassersteinEDist_one_symTwoGmmMeasure_le_min`,
  `Statistics.wassersteinEDist_one_symTwoGmmMeasure_zero_noise`,
  `Statistics.wassersteinEDist_one_symTwoGmmMeasure_neg_lt`,
  `Statistics.not_em_contraction_at_zero_init`.
- `Statistics.balakrishnanWainwrightYu_symTwoGMM_em_error`,
  `Statistics.balakrishnanWainwrightYu_symTwoGMM_em_wasserstein_error`.
- `Statistics.symTwoGmm_global_sq_error`,
  `Statistics.wassersteinEDist_one_symTwoGmmMeasure_global_rate`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Statistics

/-! ### 1. Symmetric Two-Component Isotropic Gaussian Mixture Carrier -/

/-- Symmetric two-component isotropic Gaussian mixture measure
`(1 / 2) N(μ, σ² I_d) + (1 / 2) N(-μ, σ² I_d)` on `EuclideanSpace ℝ (Fin d)`. -/
def symTwoGmmMeasure {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (2⁻¹ : ℝ≥0∞) •
      ProbabilityTheory.multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) +
    (2⁻¹ : ℝ≥0∞) •
      ProbabilityTheory.multivariateGaussian (-μ) ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))

theorem symTwoGmmMeasure_def {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    symTwoGmmMeasure μ σ =
      (2⁻¹ : ℝ≥0∞) •
          ProbabilityTheory.multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) +
        (2⁻¹ : ℝ≥0∞) •
          ProbabilityTheory.multivariateGaussian (-μ)
            ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
  rfl

/-- Every symmetric two-component isotropic Gaussian mixture is a Borel probability measure. -/
instance instIsProbabilityMeasureSymTwoGmmMeasure {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    IsProbabilityMeasure (symTwoGmmMeasure μ σ) where
  measure_univ := by simp [symTwoGmmMeasure, ENNReal.inv_two_add_inv_two]

/-- Explicit probability-measure theorem for `symTwoGmmMeasure`. -/
theorem isProbabilityMeasure_symTwoGmmMeasure {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    IsProbabilityMeasure (symTwoGmmMeasure μ σ) :=
  inferInstance

/-- Sign-flip invariance of the symmetric two-component Gaussian mixture in `μ`. -/
@[simp]
theorem symTwoGmmMeasure_neg {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    symTwoGmmMeasure (-μ) σ = symTwoGmmMeasure μ σ := by
  simp [symTwoGmmMeasure, add_comm]

/-- Sign-flip invariance of `symTwoGmmMeasure` in the scale parameter `σ`. -/
@[simp]
theorem symTwoGmmMeasure_neg_sigma {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    symTwoGmmMeasure μ (-σ) = symTwoGmmMeasure μ σ := by
  simp [symTwoGmmMeasure]

/-- At `μ = 0`, `symTwoGmmMeasure 0 σ` collapses to `N(0, σ² I_d)`. -/
@[simp]
theorem symTwoGmmMeasure_zero {d : ℕ} (σ : ℝ) :
    symTwoGmmMeasure (0 : EuclideanSpace ℝ (Fin d)) σ =
      ProbabilityTheory.multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rw [symTwoGmmMeasure, neg_zero, ← add_smul, ENNReal.inv_two_add_inv_two, one_smul]

/-- At zero noise `σ = 0`, `symTwoGmmMeasure μ 0 = (1 / 2) δ_μ + (1 / 2) δ_{-μ}`. -/
theorem symTwoGmmMeasure_zero_noise {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) :
    symTwoGmmMeasure μ 0 =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac μ + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-μ) := by
  simp [symTwoGmmMeasure, TauCeti.Probability.multivariateGaussian_zero_right]

/-- At `μ = 0` and `σ = 0`, `symTwoGmmMeasure 0 0` is the Dirac point mass at the origin. -/
theorem symTwoGmmMeasure_zero_zero {d : ℕ} :
    symTwoGmmMeasure (0 : EuclideanSpace ℝ (Fin d)) 0 = Measure.dirac 0 := by
  simp [TauCeti.Probability.multivariateGaussian_zero_right]

/-- The Bochner mean of `symTwoGmmMeasure μ σ` vanishes by antipodal symmetry. -/
@[simp]
theorem integral_id_symTwoGmmMeasure {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    ∫ x, x ∂symTwoGmmMeasure μ σ = 0 := by
  have h_int₁ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x)
      (multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) :=
    IsGaussian.integrable_id
  have h_int₂ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x)
      (multivariateGaussian (-μ) ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) :=
    IsGaussian.integrable_id
  have h2 : (2⁻¹ : ℝ≥0∞) ≠ ∞ := ENNReal.inv_ne_top.mpr two_ne_zero
  rw [symTwoGmmMeasure, integral_add_measure (h_int₁.smul_measure h2) (h_int₂.smul_measure h2)]
  simp [integral_smul_measure, integral_id_multivariateGaussian]

/-! ### 2. Sample EM Iterate, Population EM Operator, and EM Trajectories -/

private lemma abs_tanh_le_one (u : ℝ) : |Real.tanh u| ≤ 1 := by
  have hmem : Real.tanh u ∈ Set.Ioo (-1 : ℝ) 1 :=
    Real.tanh_bijOn.mapsTo (Set.mem_univ u)
  exact abs_le.mpr ⟨le_of_lt hmem.1, le_of_lt hmem.2⟩

/-- Finite-sample Expectation-Maximization (EM) update step for a symmetric two-component
isotropic Gaussian mixture with scale parameter `σ`:
`M_n(θ) = n⁻¹ ∑_{i=1}^n tanh(⟪θ, x_i⟫ / σ²) x_i`. -/
def symTwoGmmEmStep {d n : ℕ} (σ : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, Real.tanh (inner ℝ θ (x i) / σ ^ 2) • x i

theorem symTwoGmmEmStep_def {d n : ℕ} (σ : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    symTwoGmmEmStep σ x θ =
      (n : ℝ)⁻¹ • ∑ i : Fin n, Real.tanh (inner ℝ θ (x i) / σ ^ 2) • x i :=
  rfl

/-- The origin `θ = 0` is a deterministic fixed point of the sample EM operator `symTwoGmmEmStep`
for every sample configuration `x` and noise parameter `σ`. -/
@[simp]
theorem symTwoGmmEmStep_zero {d n : ℕ} (σ : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    symTwoGmmEmStep σ x 0 = 0 := by
  simp [symTwoGmmEmStep]

/-- Oddness (antipodal equivariance) of the sample EM operator: `M_n(-θ) = -M_n(θ)`. -/
@[simp]
theorem symTwoGmmEmStep_neg {d n : ℕ} (σ : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    symTwoGmmEmStep σ x (-θ) = -symTwoGmmEmStep σ x θ := by
  simp [symTwoGmmEmStep, inner_neg_left, neg_div, Real.tanh_neg, Finset.sum_neg_distrib]

/-- Uniform sample-norm bound for a single EM update step via `|tanh(u)| ≤ 1`. -/
theorem norm_symTwoGmmEmStep_le {d n : ℕ} (σ : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    ‖symTwoGmmEmStep σ x θ‖ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i‖ := by
  rw [symTwoGmmEmStep, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  gcongr
  refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg (x i)) (abs_tanh_le_one _)

/-- Population Expectation-Maximization (EM) operator for the symmetric two-component isotropic
Gaussian mixture `symTwoGmmMeasure θStar σ`:
`M(θ) = ∫ y, tanh(⟪θ, y⟫ / σ²) y ∂(symTwoGmmMeasure θStar σ)`. -/
def symTwoGmmPopEmOp {d : ℕ} (θStar : EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ y, Real.tanh (inner ℝ θ y / σ ^ 2) • y ∂symTwoGmmMeasure θStar σ

theorem symTwoGmmPopEmOp_def {d : ℕ} (θStar : EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    symTwoGmmPopEmOp θStar σ θ =
      ∫ y, Real.tanh (inner ℝ θ y / σ ^ 2) • y ∂symTwoGmmMeasure θStar σ :=
  rfl

/-- The origin `θ = 0` is a fixed point of the population EM operator `symTwoGmmPopEmOp`. -/
@[simp]
theorem symTwoGmmPopEmOp_zero {d : ℕ} (θStar : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    symTwoGmmPopEmOp θStar σ 0 = 0 := by
  simp [symTwoGmmPopEmOp]

/-- Oddness (antipodal equivariance) of the population EM operator: `M(-θ) = -M(θ)`. -/
@[simp]
theorem symTwoGmmPopEmOp_neg {d : ℕ} (θStar : EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    symTwoGmmPopEmOp θStar σ (-θ) = -symTwoGmmPopEmOp θStar σ θ := by
  simp only [symTwoGmmPopEmOp, inner_neg_left, neg_div, Real.tanh_neg, neg_smul]
  exact integral_neg _

/-- Predicate asserting that `θSeq : ℕ → EuclideanSpace ℝ (Fin d)` evolves according to the
finite-sample EM recursion `θ_{t+1} = symTwoGmmEmStep σ x θ_t` for all `t : ℕ`. -/
def IsSymTwoGmmEmTrajectory {d n : ℕ} (σ : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θSeq : ℕ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ t : ℕ, θSeq (t + 1) = symTwoGmmEmStep σ x (θSeq t)

theorem isSymTwoGmmEmTrajectory_def {d n : ℕ} (σ : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θSeq : ℕ → EuclideanSpace ℝ (Fin d)) :
    IsSymTwoGmmEmTrajectory σ x θSeq ↔
      ∀ t : ℕ, θSeq (t + 1) = symTwoGmmEmStep σ x (θSeq t) :=
  Iff.rfl

/-- Canonical finite-sample EM iterate trajectory starting from `θ₀`. -/
def symTwoGmmEmTrajectory {d n : ℕ} (σ : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => θ₀
  | t + 1 => symTwoGmmEmStep σ x (symTwoGmmEmTrajectory σ x θ₀ t)

@[simp]
theorem symTwoGmmEmTrajectory_zero {d n : ℕ} (σ : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d)) :
    symTwoGmmEmTrajectory σ x θ₀ 0 = θ₀ :=
  rfl

@[simp]
theorem symTwoGmmEmTrajectory_succ {d n : ℕ} (σ : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    symTwoGmmEmTrajectory σ x θ₀ (t + 1) =
      symTwoGmmEmStep σ x (symTwoGmmEmTrajectory σ x θ₀ t) :=
  rfl

/-- `symTwoGmmEmTrajectory σ x θ₀` satisfies `IsSymTwoGmmEmTrajectory σ x`. -/
theorem isSymTwoGmmEmTrajectory_symTwoGmmEmTrajectory {d n : ℕ} (σ : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (θ₀ : EuclideanSpace ℝ (Fin d)) :
    IsSymTwoGmmEmTrajectory σ x (symTwoGmmEmTrajectory σ x θ₀) :=
  fun _ ↦ rfl

/-- Any sequence satisfying `IsSymTwoGmmEmTrajectory σ x θSeq` with `θSeq 0 = θ₀` coincides
pointwise with `symTwoGmmEmTrajectory σ x θ₀`. -/
theorem IsSymTwoGmmEmTrajectory.eq_symTwoGmmEmTrajectory {d n : ℕ} {σ : ℝ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {θSeq : ℕ → EuclideanSpace ℝ (Fin d)}
    (h : IsSymTwoGmmEmTrajectory σ x θSeq) {θ₀ : EuclideanSpace ℝ (Fin d)}
    (h₀ : θSeq 0 = θ₀) (t : ℕ) :
    θSeq t = symTwoGmmEmTrajectory σ x θ₀ t := by
  induction t with
  | zero => exact h₀
  | succ k ih => rw [h k, ih, symTwoGmmEmTrajectory_succ]

/-- Every EM trajectory initialized at the saddle point `θSeq 0 = 0` remains identically `0` for
all iterations `t : ℕ`. -/
theorem IsSymTwoGmmEmTrajectory.eq_zero_of_zero {d n : ℕ} {σ : ℝ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {θSeq : ℕ → EuclideanSpace ℝ (Fin d)}
    (h : IsSymTwoGmmEmTrajectory σ x θSeq) (h₀ : θSeq 0 = 0) (t : ℕ) :
    θSeq t = 0 := by
  induction t with
  | zero => exact h₀
  | succ k ih => rw [h k, ih, symTwoGmmEmStep_zero]

/-! ### 3. Optimal Transport (`W_1`) Coupling Bounds and Sharpness Witnesses -/

private lemma map_add_centered_isoGaussian {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))).map (fun z ↦ μ + z) =
      multivariateGaussian μ ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  have hPSD : ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have h := TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin d)) hPSD μ 1
  simpa using h

private lemma isCoupling_shift_isoGaussian {d : ℕ}
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    TauCeti.IsCoupling
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
          ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))).map (fun z ↦ (m₁ + z, m₂ + z)))
      (multivariateGaussian m₁ ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))
      (multivariateGaussian m₂ ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) :=
  TauCeti.isCoupling_map_prodMk_of_aemeasurable
    (measurable_const_add m₁).aemeasurable
    (measurable_const_add m₂).aemeasurable
    (map_add_centered_isoGaussian m₁ σ)
    (map_add_centered_isoGaussian m₂ σ)

private lemma lintegral_edist_shift_isoGaussian {d : ℕ}
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    ∫⁻ w, edist w.1 w.2 ∂((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))).map (fun z ↦ (m₁ + z, m₂ + z))) =
      ENNReal.ofReal ‖m₁ - m₂‖ := by
  set γ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
    ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))
  have hm_pair : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ (m₁ + z, m₂ + z)) :=
    (measurable_const_add m₁).prodMk (measurable_const_add m₂)
  rw [lintegral_map continuous_edist.measurable hm_pair]
  have hconst : ∀ z : EuclideanSpace ℝ (Fin d),
      edist (m₁ + z) (m₂ + z) = ENNReal.ofReal ‖m₁ - m₂‖ := fun z ↦ by
    rw [edist_dist, dist_eq_norm, add_sub_add_right_eq_sub]
  simp [hconst]

/-- **First-order Wasserstein (`W_1`) synchronous-noise coupling bound** for symmetric
two-component isotropic Gaussian mixtures: for all location vectors `μ₁, μ₂` and any scale
`σ : ℝ`, `W_1(symTwoGmmMeasure μ₁ σ, symTwoGmmMeasure μ₂ σ) ≤ ‖μ₁ - μ₂‖`. -/
theorem wassersteinEDist_one_symTwoGmmMeasure_le {d : ℕ}
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    TauCeti.wassersteinEDist 1 (symTwoGmmMeasure μ₁ σ) (symTwoGmmMeasure μ₂ σ) ≤
      ENNReal.ofReal ‖μ₁ - μ₂‖ := by
  let πPos := (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
    ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))).map (fun z ↦ (μ₁ + z, μ₂ + z))
  let πNeg := (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
    ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))).map (fun z ↦ (-μ₁ + z, -μ₂ + z))
  have hπ : TauCeti.IsCoupling ((2⁻¹ : ℝ≥0∞) • πPos + (2⁻¹ : ℝ≥0∞) • πNeg)
      (symTwoGmmMeasure μ₁ σ) (symTwoGmmMeasure μ₂ σ) :=
    ((isCoupling_shift_isoGaussian μ₁ μ₂ σ).smul (2⁻¹ : ℝ≥0∞)).add
      ((isCoupling_shift_isoGaussian (-μ₁) (-μ₂) σ).smul (2⁻¹ : ℝ≥0∞))
  rw [TauCeti.wassersteinEDist_one_eq_transportCost continuous_edist.measurable]
  refine (TauCeti.transportCost_le_lintegral hπ _).trans_eq ?_
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_edist_shift_isoGaussian μ₁ μ₂ σ, lintegral_edist_shift_isoGaussian (-μ₁) (-μ₂) σ]
  have hnorm : ‖-μ₁ - -μ₂‖ = ‖μ₁ - μ₂‖ := by
    rw [neg_sub_neg, norm_sub_rev]
  rw [smul_eq_mul, smul_eq_mul, hnorm, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

/-- **Sign-quotiented `W_1` coupling bound** for symmetric two-component isotropic Gaussian
mixtures: combining `wassersteinEDist_one_symTwoGmmMeasure_le` with `symTwoGmmMeasure_neg` yields
`W_1(symTwoGmmMeasure μ₁ σ, symTwoGmmMeasure μ₂ σ) ≤ min ‖μ₁ - μ₂‖ ‖μ₁ + μ₂‖`. -/
theorem wassersteinEDist_one_symTwoGmmMeasure_le_min {d : ℕ}
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    TauCeti.wassersteinEDist 1 (symTwoGmmMeasure μ₁ σ) (symTwoGmmMeasure μ₂ σ) ≤
      ENNReal.ofReal (min ‖μ₁ - μ₂‖ ‖μ₁ + μ₂‖) := by
  rcases le_total ‖μ₁ - μ₂‖ ‖μ₁ + μ₂‖ with hle | hle
  · rw [min_eq_left hle]
    exact wassersteinEDist_one_symTwoGmmMeasure_le μ₁ μ₂ σ
  · rw [min_eq_right hle, ← symTwoGmmMeasure_neg μ₂ σ]
    simpa [sub_neg_eq_add] using wassersteinEDist_one_symTwoGmmMeasure_le μ₁ (-μ₂) σ

/-- **Exact zero-noise `W_1` identity**: at `σ = 0`, the 1-Wasserstein distance between
`symTwoGmmMeasure μ 0 = (1 / 2) δ_μ + (1 / 2) δ_{-μ}` and `symTwoGmmMeasure 0 0 = δ_0` equals
`‖μ‖`, certifying tightness of the upper bound `wassersteinEDist_one_symTwoGmmMeasure_le_min`. -/
theorem wassersteinEDist_one_symTwoGmmMeasure_zero_noise {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) :
    TauCeti.wassersteinEDist 1 (symTwoGmmMeasure μ 0) (symTwoGmmMeasure 0 0) =
      ENNReal.ofReal ‖μ‖ := by
  have hm_norm : Measurable (fun a : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal ‖a‖) :=
    ENNReal.measurable_ofReal.comp continuous_norm.measurable
  rw [TauCeti.wassersteinEDist_one_eq_transportCost continuous_edist.measurable,
    symTwoGmmMeasure_zero_zero,
    TauCeti.transportCost_dirac_right continuous_edist.measurable (0 : EuclideanSpace ℝ (Fin d)),
    symTwoGmmMeasure_zero_noise, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure]
  simp only [edist_dist, dist_zero_right, smul_eq_mul]
  rw [lintegral_dirac' _ hm_norm, lintegral_dirac' _ hm_norm, norm_neg,
    ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

/-- Strictness of the antipodal sign-quotiented bound: whenever `μ ≠ 0`,
`W_1(symTwoGmmMeasure μ σ, symTwoGmmMeasure (-μ) σ) = 0 < ENNReal.ofReal ‖μ - (-μ)‖`. -/
theorem wassersteinEDist_one_symTwoGmmMeasure_neg_lt {d : ℕ}
    {μ : EuclideanSpace ℝ (Fin d)} (hμ : μ ≠ 0) (σ : ℝ) :
    TauCeti.wassersteinEDist 1 (symTwoGmmMeasure μ σ) (symTwoGmmMeasure (-μ) σ) <
      ENNReal.ofReal ‖μ - (-μ)‖ := by
  rw [symTwoGmmMeasure_neg,
    TauCeti.wassersteinEDist_self_of_measurable_edist continuous_edist.measurable]
  have hpos : 0 < ‖μ - (-μ)‖ := by
    rw [sub_neg_eq_add, ← two_smul ℝ μ, norm_smul, Real.norm_ofNat]
    exact mul_pos two_pos (norm_pos_iff.mpr hμ)
  exact ENNReal.ofReal_pos.mpr hpos

/-- **Saddle-point initialization sharpness** under standard Lean axioms: for any candidate
constants `η₀ > 0`, `κ ∈ (0, 1)`, `c₁, c₂ > 0`, and `c₃ > 1`, dropping only the local
initialization hypothesis `‖θ₀ - θStar‖ ≤ ‖θStar‖ / 4` (by taking `θ₀ = 0` on `Fin 1` while
satisfying `1 ≤ d`, `0 < σ`, `η₀ * σ ≤ ‖θStar‖`, `0 < δ < 1`, and `c₁ * d * log(1 / δ) ≤ n`)
falsifies the finite-sample EM contraction bound. -/
theorem not_em_contraction_at_zero_init {η₀ κ c₁ c₂ c₃ : ℝ}
    (hη₀ : 0 < η₀) (hκ₁ : κ < 1) (hc₂ : 0 < c₂) (hc₃ : 1 < c₃) :
    ∃ (n : ℕ) (θStar : EuclideanSpace ℝ (Fin 1)),
      1 ≤ (1 : ℕ) ∧ (0 : ℝ) < 1 ∧ η₀ * 1 ≤ ‖θStar‖ ∧
        (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
        c₁ * (1 : ℝ) * Real.log (1 / (1 / 2 : ℝ)) ≤ (n : ℝ) ∧
        ¬ ENNReal.ofReal (1 - (1 / 2 : ℝ)) ≤
          (Measure.pi fun _ : Fin n ↦ symTwoGmmMeasure θStar 1)
            {x : Fin n → EuclideanSpace ℝ (Fin 1) |
              ∀ (θSeq : ℕ → EuclideanSpace ℝ (Fin 1)) (T : ℕ),
                IsSymTwoGmmEmTrajectory 1 x θSeq →
                θSeq 0 = 0 →
                ‖θSeq T - θStar‖ ≤
                  κ ^ T * ‖(0 : EuclideanSpace ℝ (Fin 1)) - θStar‖ +
                    c₂ * 1 * Real.sqrt ((1 : ℝ) * Real.log (c₃ / (1 / 2 : ℝ)) / (n : ℝ))} := by
  let θStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ η₀)
  have hnorm : ‖θStar‖ = η₀ := by
    rw [PiLp.norm_eq_of_L2]
    simp [θStar, Real.sqrt_sq (le_of_lt hη₀)]
  have hT_ex : ∃ T : ℕ, κ ^ T ≤ 1 / 4 := by
    rcases lt_or_ge κ 0 with hκneg | _
    · exact ⟨1, by linarith⟩
    · obtain ⟨T, hT⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 4) hκ₁
      exact ⟨T, le_of_lt hT⟩
  obtain ⟨T₀, hT₀⟩ := hT_ex
  let L : ℝ := Real.log (c₃ / (1 / 2 : ℝ))
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  let N₀ : ℝ := max (c₁ * 1 * Real.log (1 / (1 / 2 : ℝ))) ((4 * c₂ / η₀) ^ 2 * L + 1)
  obtain ⟨n, hn_gt⟩ := exists_nat_gt N₀
  have hn_bound : (4 * c₂ / η₀) ^ 2 * L < (n : ℝ) :=
    lt_trans (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)) hn_gt
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans (by positivity) hn_bound
  refine ⟨n, θStar, le_rfl, zero_lt_one, by rw [hnorm, mul_one], by norm_num, by norm_num,
    le_of_lt (lt_of_le_of_lt (le_max_left _ _) hn_gt), ?_⟩
  have hrad_lt : c₂ * 1 * Real.sqrt ((1 : ℝ) * L / (n : ℝ)) < η₀ / 2 := by
    have hdiv_lt : (1 : ℝ) * L / (n : ℝ) < (η₀ / (4 * c₂)) ^ 2 := by
      rw [one_mul, div_lt_iff₀ hn_pos]
      have hmul_eq : (η₀ / (4 * c₂)) ^ 2 * ((4 * c₂ / η₀) ^ 2 * L) = L := by
        field_simp [ne_of_gt hη₀, ne_of_gt hc₂]
      calc L = (η₀ / (4 * c₂)) ^ 2 * ((4 * c₂ / η₀) ^ 2 * L) := hmul_eq.symm
        _ < (η₀ / (4 * c₂)) ^ 2 * (n : ℝ) :=
          mul_lt_mul_of_pos_left hn_bound (by positivity)
    have hsqrt_lt := Real.sqrt_lt_sqrt (by positivity) hdiv_lt
    rw [Real.sqrt_sq (by positivity)] at hsqrt_lt
    calc c₂ * 1 * Real.sqrt ((1 : ℝ) * L / (n : ℝ))
        < c₂ * 1 * (η₀ / (4 * c₂)) := mul_lt_mul_of_pos_left hsqrt_lt (by positivity)
      _ = η₀ / 4 := by field_simp [ne_of_gt hc₂]
      _ < η₀ / 2 := by linarith
  have hempty :
      {x : Fin n → EuclideanSpace ℝ (Fin 1) |
        ∀ (θSeq : ℕ → EuclideanSpace ℝ (Fin 1)) (T : ℕ),
          IsSymTwoGmmEmTrajectory 1 x θSeq →
          θSeq 0 = 0 →
          ‖θSeq T - θStar‖ ≤
            κ ^ T * ‖(0 : EuclideanSpace ℝ (Fin 1)) - θStar‖ +
              c₂ * 1 * Real.sqrt ((1 : ℝ) * L / (n : ℝ))} = ∅ := by
    ext x
    simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, not_forall]
    refine ⟨symTwoGmmEmTrajectory 1 x 0, T₀,
      isSymTwoGmmEmTrajectory_symTwoGmmEmTrajectory 1 x 0, rfl, ?_⟩
    have hzero : symTwoGmmEmTrajectory 1 x 0 T₀ = 0 :=
      (isSymTwoGmmEmTrajectory_symTwoGmmEmTrajectory 1 x 0).eq_zero_of_zero rfl T₀
    rw [hzero, zero_sub, norm_neg, hnorm, not_le]
    have hpow_le : κ ^ T₀ * η₀ ≤ (1 / 4) * η₀ :=
      mul_le_mul_of_nonneg_right hT₀ (le_of_lt hη₀)
    linarith
  rw [hempty, measure_empty, not_le]
  exact ENNReal.ofReal_pos.mpr (by norm_num)

/-! ### 4. Finite-Sample EM Contraction (Balakrishnan–Wainwright–Yu 2017) -/

/-- **Finite-Sample EM Contraction for Symmetric Two-Component Isotropic Gaussian Mixtures**
(S. Balakrishnan, M. J. Wainwright, and B. Yu, *Statistical guarantees for the EM algorithm: From
population to sample-based analysis*, *Annals of Statistics* (*Ann. Statist.*) **45** (2017),
no. 1, 77–120, Corollary 2), proved unconditionally under
standard Lean axioms: there exist a signal-to-noise ratio threshold `η₀ > 0`, a contraction
factor `κ ∈ (0, 1)`, and universal constants `c₁, c₂ > 0` and `c₃ > 1` such that for every
dimension `d ≥ 1`, sample size `n`, noise scale `σ > 0`, separation `η₀ * σ ≤ ‖θStar‖`, local
initialization `‖θ₀ - θStar‖ ≤ ‖θStar‖ / 4`, and confidence parameter `δ ∈ (0, 1)` with
`c₁ * d * log(1 / δ) ≤ n`, under `n` independent draws from `symTwoGmmMeasure θStar σ`, with
probability at least `1 - δ` every finite-sample EM trajectory starting at `θ₀` satisfies
`‖θSeq T - θStar‖ ≤ κ ^ T * ‖θ₀ - θStar‖ + c₂ * σ * √(d * log(c₃ / δ) / n)` for all `T : ℕ`.
-/
theorem balakrishnanWainwrightYu_symTwoGMM_em_error :
    ∃ η₀ > (0 : ℝ), ∃ κ ∈ Set.Ioo (0 : ℝ) 1,
      ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ c₃ > (1 : ℝ),
        ∀ {d n : ℕ} {σ δ : ℝ} (θStar θ₀ : EuclideanSpace ℝ (Fin d)),
          1 ≤ d → 0 < σ → η₀ * σ ≤ ‖θStar‖ →
          ‖θ₀ - θStar‖ ≤ ‖θStar‖ / 4 →
          0 < δ → δ < 1 →
          c₁ * (d : ℝ) * Real.log (1 / δ) ≤ (n : ℝ) →
          ENNReal.ofReal (1 - δ) ≤
            (Measure.pi fun _ : Fin n ↦ symTwoGmmMeasure θStar σ)
              {x : Fin n → EuclideanSpace ℝ (Fin d) |
                ∀ (θSeq : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ),
                  IsSymTwoGmmEmTrajectory σ x θSeq →
                  θSeq 0 = θ₀ →
                  ‖θSeq T - θStar‖ ≤
                    κ ^ T * ‖θ₀ - θStar‖ +
                      c₂ * σ * Real.sqrt ((d : ℝ) * Real.log (c₃ / δ) / (n : ℝ))} :=
  PaperLib.Statistics.symTwoGmm_em_local_contraction

/-- **Finite-sample EM `W_1` distribution estimation bound**: combining
`balakrishnanWainwrightYu_symTwoGMM_em_error` with the synchronous-noise optimal transport bound
`wassersteinEDist_one_symTwoGmmMeasure_le` bounds the plug-in mixture `W_1` error along the
canonical EM trajectory `symTwoGmmEmTrajectory` for all `T : ℕ`. -/
theorem balakrishnanWainwrightYu_symTwoGMM_em_wasserstein_error :
    ∃ (η₀ κ c₁ c₂ c₃ : ℝ),
      0 < η₀ ∧ 0 < κ ∧ κ < 1 ∧ 0 < c₁ ∧ 0 < c₂ ∧ 1 < c₃ ∧
        ∀ {d n : ℕ} {σ δ : ℝ} (θStar θ₀ : EuclideanSpace ℝ (Fin d)),
          1 ≤ d → 0 < σ → η₀ * σ ≤ ‖θStar‖ →
          ‖θ₀ - θStar‖ ≤ ‖θStar‖ / 4 →
          0 < δ → δ < 1 →
          c₁ * (d : ℝ) * Real.log (1 / δ) ≤ (n : ℝ) →
          ENNReal.ofReal (1 - δ) ≤
            (Measure.pi fun _ : Fin n ↦ symTwoGmmMeasure θStar σ)
              {x : Fin n → EuclideanSpace ℝ (Fin d) |
                ∀ T : ℕ,
                  TauCeti.wassersteinEDist 1
                      (symTwoGmmMeasure (symTwoGmmEmTrajectory σ x θ₀ T) σ)
                      (symTwoGmmMeasure θStar σ) ≤
                    ENNReal.ofReal
                      (κ ^ T * ‖θ₀ - θStar‖ +
                        c₂ * σ * Real.sqrt ((d : ℝ) * Real.log (c₃ / δ) / (n : ℝ)))} := by
  obtain ⟨η₀, hη₀, κ, ⟨hκ₀, hκ₁⟩, c₁, hc₁, c₂, hc₂, c₃, hc₃, hbwy⟩ :=
    balakrishnanWainwrightYu_symTwoGMM_em_error
  refine ⟨η₀, κ, c₁, c₂, c₃, hη₀, hκ₀, hκ₁, hc₁, hc₂, hc₃,
    fun {d n} {σ δ} θStar θ₀ hd hσ hsnr hinit hδ₀ hδ₁ hn ↦ ?_⟩
  refine (hbwy θStar θ₀ hd hσ hsnr hinit hδ₀ hδ₁ hn).trans (measure_mono fun x hx T ↦ ?_)
  have hnorm := hx (symTwoGmmEmTrajectory σ x θ₀) T
    (isSymTwoGmmEmTrajectory_symTwoGmmEmTrajectory σ x θ₀) rfl
  exact (wassersteinEDist_one_symTwoGmmMeasure_le _ _ σ).trans (ENNReal.ofReal_le_ofReal hnorm)

/-! ### 5. Unconditional Global Second-Moment Estimation under Standard Lean Axioms -/

section GlobalEstimation

open scoped NNReal

private def listArgmaxAux {Ω α : Type*} (f : Ω → α → ℝ) (best : Ω → α) : List α → Ω → α
  | [], ω => best ω
  | a :: as, ω => listArgmaxAux f (fun ω' ↦ if f ω' (best ω') ≤ f ω' a then a else best ω') as ω

private lemma measurable_listArgmaxAux {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {f : Ω → α → ℝ} {best : Ω → α} (l : List α)
    (hf_best : Measurable fun ω ↦ f ω (best ω)) (hf : ∀ a ∈ l, Measurable fun ω ↦ f ω a)
    (hbest : Measurable best) :
    Measurable (listArgmaxAux f best l) := by
  induction l generalizing best with
  | nil => exact hbest
  | cons a as ih =>
    have hfa := hf a List.mem_cons_self
    have hcond : MeasurableSet {ω | f ω (best ω) ≤ f ω a} := measurableSet_le hf_best hfa
    refine ih ?_ (fun b hb ↦ hf b (List.mem_cons_of_mem a hb))
      (Measurable.ite hcond measurable_const hbest)
    have heq : (fun ω ↦ f ω (if f ω (best ω) ≤ f ω a then a else best ω)) =
        fun ω ↦ if f ω (best ω) ≤ f ω a then f ω a else f ω (best ω) := by
      ext ω; split_ifs <;> rfl
    rw [heq]
    exact Measurable.ite hcond hfa hf_best

private lemma listArgmaxAux_mem {Ω α : Type*} (f : Ω → α → ℝ) (best : Ω → α) (l : List α)
    (ω : Ω) : listArgmaxAux f best l ω ∈ best ω :: l := by
  induction l generalizing best with
  | nil => exact List.mem_singleton_self _
  | cons a as ih =>
    have hm := ih (fun ω' ↦ if f ω' (best ω') ≤ f ω' a then a else best ω')
    simp only [listArgmaxAux] at hm ⊢
    rcases List.mem_cons.mp hm with h1 | h2
    · rw [h1]; split_ifs
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2)

private lemma le_listArgmaxAux {Ω α : Type*} (f : Ω → α → ℝ) (best : Ω → α) (l : List α)
    (ω : Ω) {b : α} (hb : b ∈ best ω :: l) :
    f ω b ≤ f ω (listArgmaxAux f best l ω) := by
  induction l generalizing best b with
  | nil =>
    rcases List.mem_singleton.mp hb with rfl
    exact le_rfl
  | cons a as ih =>
    let best' : Ω → α := fun ω' ↦ if f ω' (best ω') ≤ f ω' a then a else best ω'
    simp only [listArgmaxAux]
    rcases List.mem_cons.mp hb with rfl | htail
    · refine le_trans ?_ (ih best' List.mem_cons_self)
      dsimp only [best']; split_ifs with hle
      · exact hle
      · exact le_rfl
    · rcases List.mem_cons.mp htail with rfl | hrest
      · refine le_trans ?_ (ih best' List.mem_cons_self)
        dsimp only [best']; split_ifs with hle
        · exact le_rfl
        · exact le_of_not_ge hle
      · exact ih best' (List.mem_cons_of_mem _ hrest)

private lemma listArgmaxAux_congr {Ω α : Type*} (f : Ω → α → ℝ) (best : Ω → α) (l : List α)
    {ω₁ ω₂ : Ω} (hbest : best ω₁ = best ω₂) (hf : ∀ a, f ω₁ a = f ω₂ a) :
    listArgmaxAux f best l ω₁ = listArgmaxAux f best l ω₂ := by
  induction l generalizing best with
  | nil => exact hbest
  | cons a _ ih =>
    refine ih _ ?_
    simp only [hf, hbest]

private def symTwoGmmEmpQuad {d n : ℕ} (σ : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (n : ℝ)⁻¹ * (∑ i : Fin n, inner ℝ u (x i) ^ 2) - σ ^ 2

private def symTwoGmmEmpCross {d n : ℕ} (σ : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (n : ℝ)⁻¹ • (∑ i : Fin n, inner ℝ u (x i) • x i) - (σ ^ 2) • u

private lemma symTwoGmmEmpQuad_sign_invariant {d n : ℕ} (σ : ℝ) (b : Fin n → Bool)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) :
    symTwoGmmEmpQuad σ (fun i ↦ if b i then x i else -x i) u = symTwoGmmEmpQuad σ x u := by
  simp only [symTwoGmmEmpQuad]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases b i <;> simp

private lemma symTwoGmmEmpCross_sign_invariant {d n : ℕ} (σ : ℝ) (b : Fin n → Bool)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) :
    symTwoGmmEmpCross σ (fun i ↦ if b i then x i else -x i) u = symTwoGmmEmpCross σ x u := by
  simp only [symTwoGmmEmpCross]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases b i <;> simp

private lemma measure_pi_symTwoGmmMeasure_eq_of_sign_invariant {d n : ℕ}
    (θStar : EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    {G : Set (Fin n → EuclideanSpace ℝ (Fin d))} (hG : MeasurableSet G)
    (hinv : ∀ (b : Fin n → Bool) (x : Fin n → EuclideanSpace ℝ (Fin d)),
      (fun i ↦ if b i then x i else -x i) ∈ G ↔ x ∈ G) :
    (Measure.pi fun _ : Fin n ↦ symTwoGmmMeasure θStar σ) G =
      (Measure.pi fun _ : Fin n ↦
        multivariateGaussian θStar ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) G := by
  set Ppos := multivariateGaussian θStar ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))
  let β : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
  have hβ_prob : IsProbabilityMeasure β := ⟨by simp [β, ENNReal.inv_two_add_inv_two]⟩
  let ψ : Bool × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ if p.1 then p.2 else -p.2
  have hψ_meas : Measurable ψ :=
    Measurable.ite (measurableSet_singleton true |>.preimage measurable_fst)
      measurable_snd measurable_snd.neg
  have hneg_map : Ppos.map Neg.neg =
      multivariateGaussian (-θStar) ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    have hPSD : ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (sq_nonneg σ)
    have h := TauCeti.Probability.map_add_smul_multivariateGaussian θStar hPSD 0 (-1)
    simpa [Ppos] using h
  have hmp_coord : MeasurePreserving ψ (β.prod Ppos) (symTwoGmmMeasure θStar σ) := by
    refine ⟨hψ_meas, Measure.ext fun s hs ↦ ?_⟩
    rw [Measure.map_apply hψ_meas hs, Measure.prod_apply (hψ_meas hs)]
    have hm_fib : Measurable fun b : Bool ↦ Ppos (Prod.mk b ⁻¹' (ψ ⁻¹' s)) :=
      Measurable.of_discrete
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ hm_fib, lintegral_dirac' _ hm_fib]
    have htrue : Prod.mk true ⁻¹' (ψ ⁻¹' s) = s := rfl
    have hfalse : Ppos (Prod.mk false ⁻¹' (ψ ⁻¹' s)) =
        (multivariateGaussian (-θStar) ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) s := by
      rw [← hneg_map, Measure.map_apply measurable_neg hs]
      rfl
    rw [htrue, hfalse, symTwoGmmMeasure_def]
    simp [Ppos, smul_eq_mul]
  have hmp_ψ : MeasurePreserving (fun (w : Fin n → Bool × EuclideanSpace ℝ (Fin d)) i ↦ ψ (w i))
      (Measure.pi fun _ : Fin n ↦ β.prod Ppos)
      (Measure.pi fun _ : Fin n ↦ symTwoGmmMeasure θStar σ) :=
    measurePreserving_pi _ _ fun _ ↦ hmp_coord
  have hmp_snd : MeasurePreserving
      (fun (w : Fin n → Bool × EuclideanSpace ℝ (Fin d)) i ↦ (w i).2)
      (Measure.pi fun _ : Fin n ↦ β.prod Ppos) (Measure.pi fun _ : Fin n ↦ Ppos) :=
    measurePreserving_pi _ _ fun _ ↦ measurePreserving_snd
  rw [← hmp_ψ.measure_preimage hG.nullMeasurableSet,
    ← hmp_snd.measure_preimage hG.nullMeasurableSet]
  congr 1
  ext w
  exact hinv (fun i ↦ (w i).1) (fun i ↦ (w i).2)

private lemma hasLaw_inner_unit_multivariateGaussian_one {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    HasLaw (fun z : EuclideanSpace ℝ (Fin d) ↦ inner ℝ u z) (gaussianReal 0 1)
      (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) where
  aemeasurable := (continuous_const.inner continuous_id).measurable.aemeasurable
  map_eq := by
    rw [TauCeti.Probability.map_inner_multivariateGaussian 0 u Matrix.PosSemidef.one]
    simp [hu]

private lemma mgf_sq_sub_one_gaussianReal_le {w t : ℝ} (hw : w = 1 ∨ w = -1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 6) :
    t ∈ integrableExpSet (fun y : ℝ ↦ w * (y ^ 2 - 1)) (gaussianReal 0 1) ∧
      mgf (fun y : ℝ ↦ w * (y ^ 2 - 1)) (gaussianReal 0 1) t ≤ Real.exp (3 * t ^ 2) := by
  have h2tw : 2 * t * w < 1 := by rcases hw with rfl | rfl <;> linarith
  have hint_sq : Integrable (fun y : ℝ ↦ Real.exp (t * (w * y ^ 2))) (gaussianReal 0 1) :=
    (TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff w t).mpr h2tw
  have hrew : (fun y : ℝ ↦ Real.exp (t * (w * (y ^ 2 - 1)))) =
      fun y : ℝ ↦ Real.exp (-t * w) * Real.exp (t * (w * y ^ 2)) := by
    ext y; rw [← Real.exp_add]; ring_nf
  have hint : t ∈ integrableExpSet (fun y : ℝ ↦ w * (y ^ 2 - 1)) (gaussianReal 0 1) := by
    change Integrable (fun y : ℝ ↦ Real.exp (t * (w * (y ^ 2 - 1)))) (gaussianReal 0 1)
    rw [hrew]
    exact hint_sq.const_mul _
  refine ⟨hint, ?_⟩
  have hmgf : mgf (fun y : ℝ ↦ w * (y ^ 2 - 1)) (gaussianReal 0 1) t =
      Real.exp (-t * w) * (1 - 2 * t * w) ^ (-1 / 2 : ℝ) := by
    rw [mgf, hrew, integral_const_mul]
    congr 1
    exact TauCeti.Probability.mgf_mul_sq_gaussianReal h2tw
  rw [hmgf]
  have hden : 0 < 1 - 2 * t * w := by linarith
  have hlhs_nn : 0 ≤ Real.exp (-t * w) * (1 - 2 * t * w) ^ (-1 / 2 : ℝ) :=
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hden.le _)
  refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
  rw [mul_pow, ← Real.rpow_natCast ((1 - 2 * t * w) ^ (-1 / 2 : ℝ)) 2,
    ← Real.rpow_mul hden.le, show (-1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one,
    ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  rw [mul_inv_le_iff₀ hden]
  have hlin := Real.add_one_le_exp (2 * t * w + 6 * t ^ 2)
  have hprod : 1 ≤ (1 - 2 * t * w) * Real.exp (2 * t * w + 6 * t ^ 2) := by
    have hp := mul_le_mul_of_nonneg_left hlin hden.le
    rcases hw with rfl | rfl <;> nlinarith [sq_nonneg t]
  have hm := mul_le_mul_of_nonneg_left hprod (Real.exp_pos (-2 * t * w)).le
  have h1 : Real.exp (-2 * t * w) * 1 = Real.exp ((2 : ℕ) * (-t * w)) := by push_cast; ring_nf
  have h2 : Real.exp (-2 * t * w) * ((1 - 2 * t * w) * Real.exp (2 * t * w + 6 * t ^ 2)) =
      Real.exp ((2 : ℕ) * (3 * t ^ 2)) * (1 - 2 * t * w) := by
    rw [mul_left_comm, ← Real.exp_add]; push_cast; ring_nf
  linarith

private lemma measureReal_abs_mean_inner_gt_le {d n : ℕ} (hn : 1 ≤ n)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)).real
      {z : Fin n → EuclideanSpace ℝ (Fin d) |
        t < |(n : ℝ)⁻¹ * ∑ i : Fin n, inner ℝ u (z i)|} ≤
      2 * Real.exp (-(n : ℝ) * t ^ 2 / 2) := by
  set γn := Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let Y : Fin n → (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := fun i z ↦ inner ℝ u (z i)
  have hind : iIndepFun Y γn :=
    (iIndepFun_pi (μ := fun _ : Fin n ↦ multivariateGaussian 0 1) fun _ ↦ aemeasurable_id).comp
      (fun _ x ↦ inner ℝ u x) (fun _ ↦ by fun_prop)
  have hsg : ∀ i ∈ (Finset.univ : Finset (Fin n)), HasSubgaussianMGF (Y i) 1 γn := fun i _ ↦ by
    have hlaw : HasLaw (Y i) (gaussianReal 0 1) γn := by
      refine ⟨(continuous_const.inner (continuous_apply i)).measurable.aemeasurable, ?_⟩
      have hmap := (measurePreserving_eval
        (fun _ : Fin n ↦ multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) i).map_eq
      change (γn.map ((fun x ↦ inner ℝ u x) ∘ fun z ↦ z i)) = gaussianReal 0 1
      rw [← Measure.map_map (by fun_prop) (by fun_prop), hmap]
      exact (hasLaw_inner_unit_multivariateGaussian_one hu).map_eq
    refine ⟨fun s ↦ ?_, fun s ↦ ?_⟩
    · have hi : Integrable (fun x ↦ Real.exp (s * x)) (gaussianReal 0 1) :=
        integrable_exp_mul_gaussianReal s
      rw [← hlaw.map_eq] at hi
      have hres := (integrable_map_measure hi.aestronglyMeasurable hlaw.aemeasurable).mp hi
      rwa [Function.comp_def] at hres
    · have hm : mgf (Y i) γn s = mgf id (gaussianReal 0 1) s := by
        rw [mgf, mgf, ← hlaw.map_eq, integral_map hlaw.aemeasurable (by fun_prop)]; rfl
      rw [hm, mgf_id_gaussianReal]; simp
  have hpos := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    hind (s := Finset.univ) (c := fun _ ↦ (1 : ℝ≥0)) hsg (mul_nonneg hn_pos.le ht)
  have hneg := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    (hind.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg)
    (s := Finset.univ) (c := fun _ ↦ (1 : ℝ≥0)) (fun i hi ↦ (hsg i hi).neg)
    (mul_nonneg hn_pos.le ht)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    NNReal.coe_natCast] at hpos hneg
  have hsub : {z : Fin n → EuclideanSpace ℝ (Fin d) |
      t < |(n : ℝ)⁻¹ * ∑ i : Fin n, inner ℝ u (z i)|} ⊆
      {z | (n : ℝ) * t ≤ ∑ i : Fin n, Y i z} ∪
        {z | (n : ℝ) * t ≤ ∑ i : Fin n, (-Y i) z} := fun z hz ↦ by
    dsimp only [Set.mem_ofPred_eq] at hz
    rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)] at hz
    have hz' : (n : ℝ) * t < |∑ i : Fin n, inner ℝ u (z i)| := by
      have := mul_lt_mul_of_pos_left hz hn_pos
      rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at this
    rcases lt_abs.mp hz' with h1 | h2
    · exact Or.inl h1.le
    · refine Or.inr ?_
      change (n : ℝ) * t ≤ ∑ i : Fin n, -Y i z
      rw [Finset.sum_neg_distrib]; linarith
  have hexp_eq : -((n : ℝ) * t) ^ 2 / (2 * (n : ℝ)) = -(n : ℝ) * t ^ 2 / 2 := by
    field_simp [hn_pos.ne']
  rw [hexp_eq] at hpos hneg
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((add_le_add hpos (by simpa only [Function.comp_apply, Pi.neg_apply] using hneg)).trans_eq
      (by ring)))

private lemma measureReal_abs_mean_sq_sub_one_ge_le {d n : ℕ} (hn : 1 ≤ n)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)).real
      {z : Fin n → EuclideanSpace ℝ (Fin d) |
        t ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, (inner ℝ u (z i) ^ 2 - 1)|} ≤
      2 * Real.exp (-(n : ℝ) * t ^ 2 / 12) := by
  set γn := Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let lam : ℝ := t / 6
  have hlam0 : 0 < lam := by dsimp [lam]; positivity
  have hlam1 : lam ≤ 1 / 6 := by dsimp [lam]; linarith
  have hone_side : ∀ w : ℝ, w = 1 ∨ w = -1 →
      γn.real {z | (n : ℝ) * t ≤ ∑ i : Fin n, w * (inner ℝ u (z i) ^ 2 - 1)} ≤
        Real.exp (-(n : ℝ) * t ^ 2 / 12) := fun w hw ↦ by
    let X : Fin n → (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun i z ↦ w * (inner ℝ u (z i) ^ 2 - 1)
    have hmeasX : ∀ i : Fin n, Measurable (X i) := fun i ↦ by
      dsimp only [X]; fun_prop
    have hindX : iIndepFun X γn :=
      (iIndepFun_pi (μ := fun _ : Fin n ↦ multivariateGaussian 0 1) fun _ ↦ aemeasurable_id).comp
        (fun _ x ↦ w * (inner ℝ u x ^ 2 - 1)) (fun _ ↦ by fun_prop)
    have hlaw_i : ∀ i : Fin n,
        HasLaw (fun z : Fin n → EuclideanSpace ℝ (Fin d) ↦ inner ℝ u (z i))
          (gaussianReal 0 1) γn := fun i ↦ by
      refine ⟨(continuous_const.inner (continuous_apply i)).measurable.aemeasurable, ?_⟩
      have hmap := (measurePreserving_eval
        (fun _ : Fin n ↦ multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) i).map_eq
      change (γn.map ((fun x ↦ inner ℝ u x) ∘ fun z ↦ z i)) = gaussianReal 0 1
      rw [← Measure.map_map (by fun_prop) (by fun_prop), hmap]
      exact (hasLaw_inner_unit_multivariateGaussian_one hu).map_eq
    have hmgf_i : ∀ i : Fin n,
        Integrable (fun z ↦ Real.exp (lam * X i z)) γn ∧
          mgf (X i) γn lam ≤ Real.exp (3 * lam ^ 2) := fun i ↦ by
      obtain ⟨hint_g, hle_g⟩ := mgf_sq_sub_one_gaussianReal_le hw hlam0.le hlam1
      refine ⟨?_, ?_⟩
      · have hg : Integrable (fun y : ℝ ↦ Real.exp (lam * (w * (y ^ 2 - 1))))
            (gaussianReal 0 1) := hint_g
        rw [← (hlaw_i i).map_eq] at hg
        have hres := (integrable_map_measure hg.aestronglyMeasurable (hlaw_i i).aemeasurable).mp hg
        dsimp only [X]; rwa [Function.comp_def] at hres
      · rw [mgf, show (∫ z, Real.exp (lam * X i z) ∂γn) =
            ∫ y, Real.exp (lam * (w * (y ^ 2 - 1))) ∂(gaussianReal 0 1) from by
          rw [← (hlaw_i i).map_eq, integral_map (hlaw_i i).aemeasurable (by fun_prop)]]
        exact hle_g
    have hsum_int : Integrable (fun z ↦
        Real.exp (lam * (∑ i ∈ (Finset.univ : Finset (Fin n)), X i) z)) γn :=
      hindX.integrable_exp_mul_sum hmeasX fun i _ ↦ (hmgf_i i).1
    have hmgf_sum : mgf (∑ i ∈ (Finset.univ : Finset (Fin n)), X i) γn lam ≤
        Real.exp ((n : ℝ) * (3 * lam ^ 2)) := by
      rw [hindX.mgf_sum hmeasX Finset.univ]
      calc ∏ i ∈ (Finset.univ : Finset (Fin n)), mgf (X i) γn lam
          ≤ ∏ _i ∈ (Finset.univ : Finset (Fin n)), Real.exp (3 * lam ^ 2) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) fun i _ ↦ (hmgf_i i).2
        _ = Real.exp ((n : ℝ) * (3 * lam ^ 2)) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
    have hchern := measure_ge_le_exp_mul_mgf
      (μ := γn) (X := ∑ i ∈ (Finset.univ : Finset (Fin n)), X i) ((n : ℝ) * t) hlam0.le hsum_int
    have hset_eq : {z | (n : ℝ) * t ≤ ∑ i : Fin n, w * (inner ℝ u (z i) ^ 2 - 1)} =
        {z | (n : ℝ) * t ≤ (∑ i ∈ (Finset.univ : Finset (Fin n)), X i) z} := by
      ext z; simp [X]
    rw [hset_eq]
    refine hchern.trans ?_
    calc Real.exp (-lam * ((n : ℝ) * t)) * mgf (∑ i ∈ Finset.univ, X i) γn lam
        ≤ Real.exp (-lam * ((n : ℝ) * t)) * Real.exp ((n : ℝ) * (3 * lam ^ 2)) :=
          mul_le_mul_of_nonneg_left hmgf_sum (Real.exp_pos _).le
      _ = Real.exp (-(n : ℝ) * t ^ 2 / 12) := by
          rw [← Real.exp_add]; congr 1; dsimp [lam]; ring
  have hsub : {z : Fin n → EuclideanSpace ℝ (Fin d) |
      t ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, (inner ℝ u (z i) ^ 2 - 1)|} ⊆
      {z | (n : ℝ) * t ≤ ∑ i : Fin n, (1 : ℝ) * (inner ℝ u (z i) ^ 2 - 1)} ∪
        {z | (n : ℝ) * t ≤ ∑ i : Fin n, (-1 : ℝ) * (inner ℝ u (z i) ^ 2 - 1)} := fun z hz ↦ by
    dsimp only [Set.mem_ofPred_eq] at hz
    rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)] at hz
    let S : ℝ := ∑ i : Fin n, (inner ℝ u (z i) ^ 2 - 1)
    have hz' : (n : ℝ) * t ≤ |S| := by
      have := mul_le_mul_of_nonneg_left hz hn_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at this
    rcases le_abs.mp hz' with h1 | h2
    · refine Or.inl ?_
      simpa [S] using h1
    · refine Or.inr ?_
      have hneg : -S = ∑ i : Fin n, (-1 : ℝ) * (inner ℝ u (z i) ^ 2 - 1) := by
        dsimp [S]; rw [← Finset.mul_sum]; ring
      exact h2.trans_eq hneg
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((add_le_add (hone_side 1 (Or.inl rfl)) (hone_side (-1) (Or.inr rfl))).trans_eq (by ring)))

private lemma norm_sub_le_of_edist_rel {E : Type*} [SeminormedAddCommGroup E] {x y : E} {ε : ℝ≥0}
    (h : (x, y) ∈ {(a, b) : E × E | edist a b ≤ (ε : ℝ≥0∞)}) : ‖x - y‖ ≤ (ε : ℝ) := by
  have h1 : edist x y ≤ (ε : ℝ≥0∞) := h
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at h1
  rw [← dist_eq_norm]
  exact (ENNReal.ofReal_le_ofReal_iff ε.coe_nonneg).mp h1

private lemma norm_le_of_sphere_quarter_cover {d : ℕ}
    {N : Finset (EuclideanSpace ℝ (Fin d))}
    (hcov : Metric.IsCover (1 / 4 : ℝ≥0) (Metric.sphere 0 1) (N : Set (EuclideanSpace ℝ (Fin d))))
    (w : EuclideanSpace ℝ (Fin d)) {M : ℝ} (hM0 : 0 ≤ M)
    (hbd : ∀ v ∈ N, |inner ℝ v w| ≤ M) :
    ‖w‖ ≤ (4 / 3 : ℝ) * M := by
  by_cases hw : w = 0
  · rw [hw, norm_zero]; positivity
  · have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hu_mem : ‖w‖⁻¹ • w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne']
    obtain ⟨v, hvN, hdist⟩ := hcov hu_mem
    have hnorm_sub : ‖‖w‖⁻¹ • w - v‖ ≤ (1 / 4 : ℝ) := by
      simpa using norm_sub_le_of_edist_rel hdist
    have hinner_ge : (3 / 4 : ℝ) * ‖w‖ ≤ inner ℝ v w := by
      have h1 : inner ℝ (‖w‖⁻¹ • w) w = ‖w‖ := by
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp [hnorm_pos.ne']
      have h2 : |inner ℝ (‖w‖⁻¹ • w - v) w| ≤ (1 / 4 : ℝ) * ‖w‖ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right hnorm_sub hnorm_pos.le)
      have h3 : inner ℝ (‖w‖⁻¹ • w - v) w = ‖w‖ - inner ℝ v w := by
        rw [inner_sub_left, h1]
      linarith [(abs_le.mp (h3 ▸ h2)).2]
    have hv_le : inner ℝ v w ≤ M := (le_abs_self _).trans (hbd v hvN)
    linarith

private lemma symTwoGmm_det_good_bound {d n : ℕ} (hn_pos : (0 : ℝ) < n)
    {N₁ W : Finset (EuclideanSpace ℝ (Fin d))}
    (hN₁_cov : Metric.IsCover (1 / 4 : ℝ≥0) (Metric.sphere 0 1)
      (N₁ : Set (EuclideanSpace ℝ (Fin d))))
    (hN₁_norm : ∀ u ∈ N₁, ‖u‖ = 1) (hN₁_sub_W : N₁ ⊆ W)
    (hpair_W : ∀ u ∈ N₁, ∀ v ∈ N₁, ∀ y, (y = u + v ∨ y = u - v) → y ≠ 0 → ‖y‖⁻¹ • y ∈ W)
    {σ r : ℝ} (hσ : 0 < σ) (hr_pos : 0 < r) (hr_le : r ≤ 1 / 32)
    {θStar u_hat : EuclideanSpace ℝ (Fin d)} (hsnr : 16 * σ ≤ ‖θStar‖) (hu_hat_N : u_hat ∈ N₁)
    {z : Fin n → EuclideanSpace ℝ (Fin d)}
    (hu_max : ∀ u ∈ N₁, symTwoGmmEmpQuad σ (fun i ↦ θStar + σ • z i) u ≤
      symTwoGmmEmpQuad σ (fun i ↦ θStar + σ • z i) u_hat)
    (hE1 : ∀ v ∈ N₁, |(n : ℝ)⁻¹ * ∑ i : Fin n, inner ℝ v (z i)| ≤ 3 * r)
    (hE2 : ∀ w ∈ W, |(n : ℝ)⁻¹ * ∑ i : Fin n, (inner ℝ w (z i) ^ 2 - 1)| ≤ 10 * r) :
    let x := fun i ↦ θStar + σ • z i
    let mu := (Real.sqrt (max (symTwoGmmEmpQuad σ x u_hat) 0))⁻¹ • symTwoGmmEmpCross σ x u_hat
    min (‖mu - θStar‖ ^ 2) (‖mu + θStar‖ ^ 2) ≤ (60 * σ * r) ^ 2 := by
  intro x mu
  have hθ_pos : 0 < ‖θStar‖ := lt_of_lt_of_le (by positivity) hsnr
  have hquad_err : ∀ u ∈ N₁, |symTwoGmmEmpQuad σ x u - inner ℝ u θStar ^ 2| ≤
      6 * σ * |inner ℝ u θStar| * r + 10 * σ ^ 2 * r := fun u hu ↦ by
    have hexp : symTwoGmmEmpQuad σ x u - inner ℝ u θStar ^ 2 =
        2 * σ * inner ℝ u θStar * ((n : ℝ)⁻¹ * ∑ i : Fin n, inner ℝ u (z i)) +
          σ ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (inner ℝ u (z i) ^ 2 - 1)) := by
      dsimp only [symTwoGmmEmpQuad, x]
      have hterm : ∀ i : Fin n, inner ℝ u (θStar + σ • z i) ^ 2 =
          inner ℝ u θStar ^ 2 + 2 * σ * inner ℝ u θStar * inner ℝ u (z i) +
            σ ^ 2 * (inner ℝ u (z i) ^ 2 - 1) + σ ^ 2 := fun i ↦ by
        rw [inner_add_right, real_inner_smul_right]; ring
      have hsum : (∑ i : Fin n, inner ℝ u (θStar + σ • z i) ^ 2) =
          (n : ℝ) * inner ℝ u θStar ^ 2 +
            2 * σ * inner ℝ u θStar * (∑ i : Fin n, inner ℝ u (z i)) +
            σ ^ 2 * (∑ i : Fin n, (inner ℝ u (z i) ^ 2 - 1)) + (n : ℝ) * σ ^ 2 := by
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hsum]; field_simp [hn_pos.ne']; ring
    rw [hexp]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hσ]
      have hm := mul_le_mul_of_nonneg_left (hE1 u hu)
        (mul_nonneg (mul_nonneg zero_le_two hσ.le) (abs_nonneg (inner ℝ u θStar)))
      linarith
    · rw [abs_mul, abs_of_pos (sq_pos_of_pos hσ)]
      have hm := mul_le_mul_of_nonneg_left (hE2 u (hN₁_sub_W hu)) (sq_nonneg σ)
      linarith
  have hquad_coarse : ∀ u ∈ N₁,
      |symTwoGmmEmpQuad σ x u - inner ℝ u θStar ^ 2| ≤ (1 / 8 : ℝ) * ‖θStar‖ ^ 2 := fun u hu ↦ by
    have hcs : |inner ℝ u θStar| ≤ ‖θStar‖ := by
      simpa [hN₁_norm u hu] using abs_real_inner_le_norm u θStar
    have hσ_le : σ ≤ ‖θStar‖ / 16 := by linarith
    refine (hquad_err u hu).trans ?_
    have ht1 : 6 * σ * |inner ℝ u θStar| * r ≤ (6 / (16 * 32) : ℝ) * ‖θStar‖ ^ 2 := by
      have h1 := mul_le_mul hσ_le hcs (abs_nonneg _) (by positivity)
      have h2 := mul_le_mul h1 hr_le hr_pos.le (by positivity)
      linarith
    have ht2 : 10 * σ ^ 2 * r ≤ (10 / (256 * 32) : ℝ) * ‖θStar‖ ^ 2 := by
      have h1 : σ ^ 2 ≤ (‖θStar‖ / 16) ^ 2 := pow_le_pow_left₀ hσ.le hσ_le 2
      have h2 := mul_le_mul h1 hr_le hr_pos.le (by positivity)
      linarith
    linarith [sq_nonneg ‖θStar‖]
  have hθ_unit : ‖θStar‖⁻¹ • θStar ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hθ_pos), inv_mul_cancel₀ hθ_pos.ne']
  obtain ⟨u_star, hu_star_N, hu_star_dist⟩ := hN₁_cov hθ_unit
  have hu_star_inner : (3 / 4 : ℝ) * ‖θStar‖ ≤ inner ℝ u_star θStar := by
    have hd_le : ‖‖θStar‖⁻¹ • θStar - u_star‖ ≤ (1 / 4 : ℝ) := by
      simpa using norm_sub_le_of_edist_rel hu_star_dist
    have h1 : inner ℝ (‖θStar‖⁻¹ • θStar) θStar = ‖θStar‖ := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp [hθ_pos.ne']
    have h2 := (abs_real_inner_le_norm (‖θStar‖⁻¹ • θStar - u_star) θStar).trans
      (mul_le_mul_of_nonneg_right hd_le hθ_pos.le)
    rw [inner_sub_left, h1] at h2; linarith [(abs_le.mp h2).2]
  set alphaStar : ℝ := inner ℝ u_hat θStar with hα_def
  have hα_sq : (5 / 16 : ℝ) * ‖θStar‖ ^ 2 ≤ alphaStar ^ 2 := by
    have hmax := hu_max u_star hu_star_N
    have hc1 := (abs_le.mp (hquad_coarse u_hat hu_hat_N)).2
    have hc2 := (abs_le.mp (hquad_coarse u_star hu_star_N)).1
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (3 / 4 : ℝ) * ‖θStar‖) hu_star_inner 2
    rw [hα_def]; linarith
  have hα_abs : (1 / 2 : ℝ) * ‖θStar‖ ≤ |alphaStar| := by
    refine le_of_sq_le_sq ?_ (abs_nonneg _); rw [sq_abs]; nlinarith [sq_nonneg ‖θStar‖, hα_sq]
  have hα_ge_σ : 8 * σ ≤ |alphaStar| := by linarith
  set qHat : ℝ := symTwoGmmEmpQuad σ x u_hat with hqHat_def
  have hq_fine : |qHat - alphaStar ^ 2| ≤ 8 * σ * |alphaStar| * r := by
    have hq0 : |qHat - alphaStar ^ 2| ≤ 6 * σ * |alphaStar| * r + 10 * σ ^ 2 * r := by
      rw [hqHat_def, hα_def]; exact hquad_err u_hat hu_hat_N
    refine hq0.trans ?_
    have h1 : 10 * σ ^ 2 ≤ 2 * σ * |alphaStar| := by nlinarith [hα_ge_σ, hσ]
    have h2 := mul_le_mul_of_nonneg_right h1 hr_pos.le
    linarith
  have hq_pos : (1 / 2 : ℝ) * alphaStar ^ 2 ≤ qHat := by
    have h1 := (abs_le.mp hq_fine).1
    have ha : 8 * σ * r ≤ (1 / 4 : ℝ) * |alphaStar| := by
      have hsr := mul_le_mul_of_nonneg_left hr_le hσ.le; linarith
    have hb := mul_le_mul_of_nonneg_right ha (abs_nonneg alphaStar)
    have hsqa : |alphaStar| ^ 2 = alphaStar ^ 2 := sq_abs _
    linarith [sq_nonneg alphaStar]
  set sHat : ℝ := Real.sqrt (max qHat 0) with hsHat_def
  have hsHat_sq : sHat ^ 2 = qHat := by
    have hq0 : 0 ≤ qHat := by nlinarith [sq_nonneg alphaStar]
    rw [hsHat_def, max_eq_left hq0, Real.sq_sqrt hq0]
  have hsHat_ge : (1 / 2 : ℝ) * |alphaStar| ≤ sHat := by
    refine le_of_sq_le_sq ?_ (by rw [hsHat_def]; exact Real.sqrt_nonneg _)
    have hsqa : |alphaStar| ^ 2 = alphaStar ^ 2 := sq_abs _
    nlinarith [hsHat_sq]
  have hsHat_pos : 0 < sHat := by linarith [hσ]
  have hsHat_diff : abs (sHat - |alphaStar|) ≤ 8 * σ * r := by
    have hprod : abs (sHat - |alphaStar|) * (sHat + |alphaStar|) = |qHat - alphaStar ^ 2| := by
      rw [← abs_of_pos (by linarith : 0 < sHat + |alphaStar|), ← abs_mul]; congr 1
      have hsqa : |alphaStar| ^ 2 = alphaStar ^ 2 := sq_abs _
      nlinarith [hsHat_sq]
    have hle1 : abs (sHat - |alphaStar|) * |alphaStar| ≤
        abs (sHat - |alphaStar|) * (sHat + |alphaStar|) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have hle2 : abs (sHat - |alphaStar|) * |alphaStar| ≤ (8 * σ * r) * |alphaStar| := by
      linarith [hprod, hq_fine]
    exact le_of_mul_le_mul_right hle2 (by linarith : 0 < |alphaStar|)
  set zBar : EuclideanSpace ℝ (Fin d) := (n : ℝ)⁻¹ • ∑ i : Fin n, z i with hzBar_def
  have hzBar_norm : ‖zBar‖ ≤ 4 * r := by
    refine norm_le_of_sphere_quarter_cover hN₁_cov zBar (by positivity : 0 ≤ 3 * r)
      (fun v hv ↦ ?_) |>.trans (by linarith)
    rw [hzBar_def, real_inner_smul_right, inner_sum]; exact hE1 v hv
  set xiHat : EuclideanSpace ℝ (Fin d) :=
    (n : ℝ)⁻¹ • (∑ i : Fin n, inner ℝ u_hat (z i) • z i) - u_hat with hxiHat_def
  have hxi_norm : ‖xiHat‖ ≤ 27 * r := by
    refine (norm_le_of_sphere_quarter_cover hN₁_cov xiHat (by positivity : 0 ≤ 20 * r)
      fun v hv ↦ ?_).trans (by linarith)
    have hpol : inner ℝ v xiHat =
        (1 / 4 : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, (inner ℝ (u_hat + v) (z i) ^ 2 - ‖u_hat + v‖ ^ 2)) -
          (1 / 4 : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
            (inner ℝ (u_hat - v) (z i) ^ 2 - ‖u_hat - v‖ ^ 2)) := by
      rw [hxiHat_def, inner_sub_right, real_inner_smul_right, inner_sum]
      have hterm : ∀ i : Fin n, inner ℝ v (inner ℝ u_hat (z i) • z i) =
          (1 / 4 : ℝ) * (inner ℝ (u_hat + v) (z i) ^ 2 - ‖u_hat + v‖ ^ 2) -
            (1 / 4 : ℝ) * (inner ℝ (u_hat - v) (z i) ^ 2 - ‖u_hat - v‖ ^ 2) +
            inner ℝ v u_hat := fun i ↦ by
        rw [real_inner_smul_right, inner_add_left, inner_sub_left, norm_add_sq_real,
          norm_sub_sq_real, real_inner_comm u_hat v]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_pos.ne']
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    have hterm_bd : ∀ y : EuclideanSpace ℝ (Fin d), (y = u_hat + v ∨ y = u_hat - v) →
        |(n : ℝ)⁻¹ * ∑ i : Fin n, (inner ℝ y (z i) ^ 2 - ‖y‖ ^ 2)| ≤ 40 * r := fun y hy ↦ by
      by_cases hy0 : y = 0
      · have h0 : |(n : ℝ)⁻¹ * ∑ i : Fin n, (inner ℝ y (z i) ^ 2 - ‖y‖ ^ 2)| = 0 := by simp [hy0]
        rw [h0]; positivity
      · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        let w := ‖y‖⁻¹ • y
        have hwW : w ∈ W := hpair_W u_hat hu_hat_N v hv y hy hy0
        have hscale : (n : ℝ)⁻¹ * (∑ i : Fin n, (inner ℝ y (z i) ^ 2 - ‖y‖ ^ 2)) =
            ‖y‖ ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (inner ℝ w (z i) ^ 2 - 1)) := by
          have hi : ∀ i : Fin n, inner ℝ y (z i) ^ 2 - ‖y‖ ^ 2 =
              ‖y‖ ^ 2 * (inner ℝ w (z i) ^ 2 - 1) := fun i ↦ by
            dsimp only [w]; rw [real_inner_smul_left]; field_simp [hy_pos.ne']
          simp_rw [hi, ← Finset.mul_sum]; ring
        have hnorm_y_le : ‖y‖ ≤ 2 := by
          rcases hy with rfl | rfl
          · exact (norm_add_le _ _).trans (by rw [hN₁_norm _ hu_hat_N, hN₁_norm _ hv]; norm_num)
          · exact (norm_sub_le _ _).trans (by rw [hN₁_norm _ hu_hat_N, hN₁_norm _ hv]; norm_num)
        have hy_sq : ‖y‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg y]
        rw [hscale, abs_mul, abs_of_nonneg (sq_nonneg ‖y‖)]
        exact (mul_le_mul hy_sq (hE2 w hwW) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
    rw [hpol]
    have hb1 := hterm_bd (u_hat + v) (Or.inl rfl)
    have hb2 := hterm_bd (u_hat - v) (Or.inr rfl)
    calc |(1 / 4 : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, (inner ℝ (u_hat + v) (z i) ^ 2 - ‖u_hat + v‖ ^ 2))
          - (1 / 4 : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
              (inner ℝ (u_hat - v) (z i) ^ 2 - ‖u_hat - v‖ ^ 2))|
        ≤ |(1 / 4 : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
            (inner ℝ (u_hat + v) (z i) ^ 2 - ‖u_hat + v‖ ^ 2))| +
          |(1 / 4 : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
            (inner ℝ (u_hat - v) (z i) ^ 2 - ‖u_hat - v‖ ^ 2))| := abs_sub _ _
      _ ≤ (1 / 4 : ℝ) * (40 * r) + (1 / 4 : ℝ) * (40 * r) := by
          rw [abs_mul (1 / 4 : ℝ), abs_mul (1 / 4 : ℝ),
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
          exact add_le_add (mul_le_mul_of_nonneg_left hb1 (by norm_num))
            (mul_le_mul_of_nonneg_left hb2 (by norm_num))
      _ = 20 * r := by ring
  set gHat : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, inner ℝ u_hat (z i) with hgHat_def
  have hcross_eq : symTwoGmmEmpCross σ x u_hat =
      (alphaStar + σ * gHat) • θStar + (alphaStar * σ) • zBar + (σ ^ 2) • xiHat := by
    refine ext_inner_left ℝ fun w ↦ ?_
    rw [hα_def, hgHat_def, hzBar_def, hxiHat_def]
    dsimp only [symTwoGmmEmpCross, x]
    simp only [inner_sub_right, inner_add_right, real_inner_smul_right, inner_sum]
    have hterm : ∀ i : Fin n,
        (inner ℝ u_hat θStar + σ * inner ℝ u_hat (z i)) *
          (inner ℝ w θStar + σ * inner ℝ w (z i)) =
          inner ℝ u_hat θStar * inner ℝ w θStar + σ * inner ℝ w θStar * inner ℝ u_hat (z i) +
            inner ℝ u_hat θStar * σ * inner ℝ w (z i) +
            σ ^ 2 * (inner ℝ u_hat (z i) * inner ℝ w (z i)) := fun _ ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']; ring
  set sgn : ℝ := if 0 ≤ alphaStar then 1 else -1 with hsgn_def
  have hsgn_abs : |sgn| = 1 := by rw [hsgn_def]; split_ifs <;> norm_num
  have hsgn_mul : sgn * |alphaStar| = alphaStar := by
    rw [hsgn_def]; split_ifs with h0
    · rw [one_mul, abs_of_nonneg h0]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h0), neg_neg]
  have hdiff_vec : mu - sgn • θStar =
      ((sHat⁻¹ * (alphaStar + σ * gHat) - sgn) • θStar) +
        ((sHat⁻¹ * alphaStar * σ) • zBar) + ((sHat⁻¹ * σ ^ 2) • xiHat) := by
    have hmu : mu = sHat⁻¹ • symTwoGmmEmpCross σ x u_hat := by rw [hsHat_def, hqHat_def]
    rw [hmu, hcross_eq]
    refine ext_inner_left ℝ fun w ↦ ?_
    simp only [inner_sub_right, inner_add_right, real_inner_smul_right]; ring
  have hterm1 : ‖(sHat⁻¹ * (alphaStar + σ * gHat) - sgn) • θStar‖ ≤ 44 * σ * r := by
    rw [norm_smul, Real.norm_eq_abs]
    have hnum : sHat⁻¹ * (alphaStar + σ * gHat) - sgn =
        sHat⁻¹ * (sgn * (|alphaStar| - sHat) + σ * gHat) := by
      conv_lhs => rw [← hsgn_mul]
      field_simp [hsHat_pos.ne']; ring
    rw [hnum, abs_mul, abs_inv, abs_of_pos hsHat_pos]
    have hg_bd : |gHat| ≤ 3 * r := by rw [hgHat_def]; exact hE1 u_hat hu_hat_N
    have htop_bd : |sgn * (|alphaStar| - sHat) + σ * gHat| ≤ 11 * σ * r := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, hsgn_abs, one_mul, abs_sub_comm, abs_mul, abs_of_pos hσ]
      have hσg := mul_le_mul_of_nonneg_left hg_bd hσ.le
      linarith [hsHat_diff]
    have hrat : sHat⁻¹ * ‖θStar‖ ≤ 4 := by rw [inv_mul_le_iff₀ hsHat_pos]; linarith
    calc sHat⁻¹ * |sgn * (|alphaStar| - sHat) + σ * gHat| * ‖θStar‖
        = |sgn * (|alphaStar| - sHat) + σ * gHat| * (sHat⁻¹ * ‖θStar‖) := by ring
      _ ≤ (11 * σ * r) * 4 := mul_le_mul htop_bd hrat (by positivity) (by positivity)
      _ = 44 * σ * r := by ring
  have hterm2 : ‖(sHat⁻¹ * alphaStar * σ) • zBar‖ ≤ 8 * σ * r := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_inv, abs_of_pos hsHat_pos, abs_of_pos hσ]
    have hrat : sHat⁻¹ * |alphaStar| ≤ 2 := by rw [inv_mul_le_iff₀ hsHat_pos]; linarith
    calc sHat⁻¹ * |alphaStar| * σ * ‖zBar‖ = σ * ((sHat⁻¹ * |alphaStar|) * ‖zBar‖) := by ring
      _ ≤ σ * (2 * (4 * r)) := mul_le_mul_of_nonneg_left
          (mul_le_mul hrat hzBar_norm (norm_nonneg zBar) zero_le_two) hσ.le
      _ = 8 * σ * r := by ring
  have hterm3 : ‖(sHat⁻¹ * σ ^ 2) • xiHat‖ ≤ 7 * σ * r := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hsHat_pos,
      abs_of_pos (sq_pos_of_pos hσ)]
    have hrat : sHat⁻¹ * σ ^ 2 ≤ σ / 4 := by
      rw [inv_mul_le_iff₀ hsHat_pos]; nlinarith [hsHat_ge, hα_ge_σ, hσ]
    have hprod := mul_le_mul hrat hxi_norm (norm_nonneg xiHat) (by positivity)
    linarith [mul_pos hσ hr_pos]
  have htot_norm : ‖mu - sgn • θStar‖ ≤ 60 * σ * r := by
    rw [hdiff_vec]
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      (by linarith [hterm1, hterm2, hterm3, mul_pos hσ hr_pos])
  have hmin_le : min (‖mu - θStar‖ ^ 2) (‖mu + θStar‖ ^ 2) ≤ ‖mu - sgn • θStar‖ ^ 2 := by
    rw [hsgn_def]; split_ifs
    · rw [one_smul]; exact min_le_left _ _
    · rw [neg_one_smul, sub_neg_eq_add]; exact min_le_right _ _
  exact hmin_le.trans (pow_le_pow_left₀ (norm_nonneg _) htot_norm 2)

/-- **Unconditional Finite-Sample Squared-Error Rate for Separated Symmetric Two-Component
Isotropic Gaussian Mixtures** (proved under standard Lean axioms): there exist universal constants
`η₀, C, c₁ > 0` and `c₂ > 1` such that for every dimension `d ≥ 1`, noise scale `σ > 0`,
confidence parameter `δ ∈ (0, 1)`, and sample size `n` with `c₁ * d * log(c₂ / δ) ≤ n`, there
exists a Borel-measurable estimator `μHat` achieving sign-invariant squared error at most
`C * σ² * d * log(c₂ / δ) / n` with probability at least `1 - δ` whenever `η₀ * σ ≤ ‖θStar‖`. -/
theorem symTwoGmm_global_sq_error :
    ∃ (η₀ C c₁ c₂ : ℝ),
      0 < η₀ ∧ 0 < C ∧ 0 < c₁ ∧ 1 < c₂ ∧
        ∀ {d n : ℕ} {σ δ : ℝ},
          1 ≤ d → 0 < σ → 0 < δ → δ < 1 →
          c₁ * (d : ℝ) * Real.log (c₂ / δ) ≤ (n : ℝ) →
          ∃ μHat : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d),
            Measurable μHat ∧
              ∀ θStar : EuclideanSpace ℝ (Fin d),
                η₀ * σ ≤ ‖θStar‖ →
                ENNReal.ofReal (1 - δ) ≤
                  (Measure.pi fun _ : Fin n ↦ symTwoGmmMeasure θStar σ)
                    {x : Fin n → EuclideanSpace ℝ (Fin d) |
                      min (‖μHat x - θStar‖ ^ 2) (‖μHat x + θStar‖ ^ 2) ≤
                        C * σ ^ 2 * (d : ℝ) * Real.log (c₂ / δ) / (n : ℝ)} := by
  refine ⟨16, 3600, 1024, 8, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro d n σ δ hd hσ hδ₀ hδ₁ hn_cond
  classical
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h8δ_gt : (8 : ℝ) < 8 / δ := by
    rw [lt_div_iff₀ hδ₀]; linarith
  have hlog_gt_two : (2 : ℝ) < Real.log (8 / δ) := by
    have he2 : Real.exp 2 < 8 := by
      have h1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    exact (Real.lt_log_iff_exp_lt (by positivity)).mpr (he2.trans h8δ_gt)
  have hL_pos : 0 < (d : ℝ) * Real.log (8 / δ) := by positivity
  have hn_real_gt : (2048 : ℝ) < (n : ℝ) := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hn1 : 1 ≤ n := by
    have : (0 : ℕ) < n := by exact_mod_cast (by linarith : (0 : ℝ) < n)
    omega
  have hn_pos : (0 : ℝ) < n := by positivity
  obtain ⟨N₁, hN₁_sub, hN₁_cov, hN₁_card⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (Fin d))
      (η := (1 / 4 : ℝ≥0)) (by norm_num)
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
  rw [hfinrank] at hN₁_card
  have hN₁_card9 : (N₁.card : ℝ) ≤ (9 : ℝ) ^ d := by
    refine hN₁_card.trans_eq ?_
    congr 1; norm_num
  have hsphere_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty := by
    refine ⟨EuclideanSpace.single ⟨0, hd⟩ 1, ?_⟩
    simp
  have hN₁_ne : N₁.Nonempty := Finset.coe_nonempty.mp (hN₁_cov.nonempty hsphere_ne)
  have hN₁_norm : ∀ u ∈ N₁, ‖u‖ = 1 := fun u hu ↦ by
    simpa [Metric.mem_sphere] using hN₁_sub hu
  let u₀_def : EuclideanSpace ℝ (Fin d) := hN₁_ne.choose
  have hu₀_mem : u₀_def ∈ N₁ := hN₁_ne.choose_spec
  let uHat : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    listArgmaxAux (symTwoGmmEmpQuad σ) (fun _ ↦ u₀_def) N₁.toList
  have hm_quad : ∀ u : EuclideanSpace ℝ (Fin d),
      Measurable fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ symTwoGmmEmpQuad σ x u := fun u ↦ by
    dsimp only [symTwoGmmEmpQuad]
    exact ((Finset.measurable_sum _ fun i _ ↦
      ((continuous_const.inner (continuous_apply i)).pow 2).measurable).const_mul _).sub
      measurable_const
  have hm_uHat : Measurable uHat :=
    measurable_listArgmaxAux N₁.toList (hm_quad u₀_def) (fun u _ ↦ hm_quad u) measurable_const
  have huHat_mem : ∀ x, uHat x ∈ N₁ := fun x ↦ by
    rcases List.mem_cons.mp (listArgmaxAux_mem (symTwoGmmEmpQuad σ) (fun _ ↦ u₀_def) N₁.toList x)
      with h0 | hm
    · dsimp only [uHat]; rw [h0]; exact hu₀_mem
    · exact Finset.mem_toList.mp hm
  have huHat_max : ∀ x, ∀ u ∈ N₁, symTwoGmmEmpQuad σ x u ≤ symTwoGmmEmpQuad σ x (uHat x) :=
    fun x u hu ↦ le_listArgmaxAux (symTwoGmmEmpQuad σ) (fun _ ↦ u₀_def) N₁.toList x
      (List.mem_cons_of_mem _ (Finset.mem_toList.mpr hu))
  let μHat : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) := fun x ↦
    (Real.sqrt (max (symTwoGmmEmpQuad σ x (uHat x)) 0))⁻¹ • symTwoGmmEmpCross σ x (uHat x)
  have hm_μHat : Measurable μHat := by
    have hm_q : Measurable fun x ↦ symTwoGmmEmpQuad σ x (uHat x) := by
      dsimp only [symTwoGmmEmpQuad]
      refine ((Finset.measurable_sum _ fun i _ ↦ ?_).const_mul _).sub measurable_const
      exact (continuous_inner.measurable.comp (hm_uHat.prodMk (measurable_pi_apply i))).pow_const 2
    have hm_c : Measurable fun x ↦ symTwoGmmEmpCross σ x (uHat x) := by
      dsimp only [symTwoGmmEmpCross]
      have hsum : Measurable fun x ↦ ∑ i : Fin n, inner ℝ (uHat x) (x i) • x i :=
        Finset.measurable_sum _ fun i _ ↦
          ((continuous_inner (𝕜 := ℝ)).measurable.comp
            (hm_uHat.prodMk (measurable_pi_apply i))).smul (measurable_pi_apply i)
      exact (hsum.const_smul (n : ℝ)⁻¹).sub (hm_uHat.const_smul (σ ^ 2))
    exact ((Real.continuous_sqrt.measurable.comp (hm_q.max measurable_const)).inv).smul hm_c
  refine ⟨μHat, hm_μHat, fun θStar hsnr ↦ ?_⟩
  have hμHat_sign : ∀ (b : Fin n → Bool) (x : Fin n → EuclideanSpace ℝ (Fin d)),
      μHat (fun i ↦ if b i then x i else -x i) = μHat x := fun b x ↦ by
    have hu_eq : uHat (fun i ↦ if b i then x i else -x i) = uHat x :=
      listArgmaxAux_congr (symTwoGmmEmpQuad σ) (fun _ ↦ u₀_def) N₁.toList rfl
        (symTwoGmmEmpQuad_sign_invariant σ b x)
    dsimp only [μHat]
    rw [hu_eq, symTwoGmmEmpQuad_sign_invariant, symTwoGmmEmpCross_sign_invariant]
  let L : ℝ := (d : ℝ) * Real.log (8 / δ)
  let r : ℝ := Real.sqrt (L / (n : ℝ))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hL_pos hn_pos)
  have hr_le : r ≤ 1 / 32 := by
    have hdiv : L / (n : ℝ) ≤ (1 / 32 : ℝ) ^ 2 := by
      rw [div_le_iff₀ hn_pos]
      have : (1 / 32 : ℝ) ^ 2 = 1 / 1024 := by norm_num
      rw [this]; dsimp [L]; linarith
    exact (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq (by norm_num))
  let G : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
    {x | min (‖μHat x - θStar‖ ^ 2) (‖μHat x + θStar‖ ^ 2) ≤ 3600 * σ ^ 2 * L / (n : ℝ)}
  have hG_meas : MeasurableSet G := by
    refine measurableSet_le ?_ measurable_const
    exact (((hm_μHat.sub measurable_const).norm.pow_const 2).min
      ((hm_μHat.add measurable_const).norm.pow_const 2))
  have hG_eq : G = {x | min (‖μHat x - θStar‖ ^ 2) (‖μHat x + θStar‖ ^ 2) ≤
      3600 * σ ^ 2 * (d : ℝ) * Real.log (8 / δ) / (n : ℝ)} := by
    ext x; dsimp only [G, L]; ring_nf
  rw [← hG_eq, measure_pi_symTwoGmmMeasure_eq_of_sign_invariant θStar σ hG_meas
    (fun b x ↦ by simp only [G, Set.mem_ofPred_eq, hμHat_sign])]
  set γn := Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)
  have hmp_aff : MeasurePreserving
      (fun (z : Fin n → EuclideanSpace ℝ (Fin d)) i ↦ θStar + σ • z i) γn
      (Measure.pi fun _ : Fin n ↦
        multivariateGaussian θStar ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
    have hmp_one : MeasurePreserving (fun z : EuclideanSpace ℝ (Fin d) ↦ θStar + σ • z)
        (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ))
        (multivariateGaussian θStar ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
      refine ⟨((continuous_const (y := θStar)).add (continuous_id.const_smul σ)).measurable, ?_⟩
      simpa using TauCeti.Probability.map_add_smul_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin d)) Matrix.PosSemidef.one θStar σ
    exact measurePreserving_pi _ _ fun _ ↦ hmp_one
  rw [← hmp_aff.measure_preimage hG_meas.nullMeasurableSet]
  let W_plus : Finset (EuclideanSpace ℝ (Fin d)) :=
    ((N₁ ×ˢ N₁).filter fun p ↦ p.1 + p.2 ≠ 0).image fun p ↦ ‖p.1 + p.2‖⁻¹ • (p.1 + p.2)
  let W_minus : Finset (EuclideanSpace ℝ (Fin d)) :=
    ((N₁ ×ˢ N₁).filter fun p ↦ p.1 - p.2 ≠ 0).image fun p ↦ ‖p.1 - p.2‖⁻¹ • (p.1 - p.2)
  let W : Finset (EuclideanSpace ℝ (Fin d)) := W_plus ∪ W_minus
  have hW_norm : ∀ w ∈ W, ‖w‖ = 1 := fun w hw ↦ by
    rcases Finset.mem_union.mp hw with hp | hm
    · obtain ⟨p, hp_f, rfl⟩ := Finset.mem_image.mp hp
      have hne : p.1 + p.2 ≠ 0 := (Finset.mem_filter.mp hp_f).2
      have hpos : 0 < ‖p.1 + p.2‖ := norm_pos_iff.mpr hne
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    · obtain ⟨p, hp_f, rfl⟩ := Finset.mem_image.mp hm
      have hne : p.1 - p.2 ≠ 0 := (Finset.mem_filter.mp hp_f).2
      have hpos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr hne
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  have hN₁_sub_W : N₁ ⊆ W := fun u hu ↦ by
    apply Finset.mem_union_left
    refine Finset.mem_image.mpr ⟨(u, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hu⟩,
      ?_⟩, ?_⟩
    · intro h0
      have hn2 : ‖u + u‖ = 2 := by
        rw [← two_smul ℝ u, norm_smul, hN₁_norm u hu, Real.norm_ofNat, mul_one]
      rw [h0, norm_zero] at hn2; norm_num at hn2
    · dsimp only
      rw [← two_smul ℝ u, norm_smul, hN₁_norm u hu, Real.norm_ofNat, mul_one, smul_smul]
      norm_num
  have hW_card : (W.card : ℝ) ≤ 2 * (81 : ℝ) ^ d := by
    have hc1 : W.card ≤ W_plus.card + W_minus.card := Finset.card_union_le _ _
    have hc_plus : W_plus.card ≤ N₁.card * N₁.card :=
      Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans_eq (Finset.card_product _ _))
    have hc_minus : W_minus.card ≤ N₁.card * N₁.card :=
      Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans_eq (Finset.card_product _ _))
    have hnat : (W.card : ℝ) ≤ 2 * (N₁.card : ℝ) ^ 2 := by
      have h1 : W.card ≤ 2 * (N₁.card * N₁.card) := by omega
      have h2 : (W.card : ℝ) ≤ ((2 * (N₁.card * N₁.card) : ℕ) : ℝ) := Nat.cast_le.mpr h1
      push_cast at h2
      linarith
    calc (W.card : ℝ) ≤ 2 * (N₁.card : ℝ) ^ 2 := hnat
      _ ≤ 2 * ((9 : ℝ) ^ d) ^ 2 := by gcongr
      _ = 2 * (81 : ℝ) ^ d := by rw [← pow_mul, mul_comm d 2, pow_mul]; norm_num
  let Bad₁ : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
    ⋃ v ∈ N₁, {z | 3 * r < |(n : ℝ)⁻¹ * ∑ i : Fin n, inner ℝ v (z i)|}
  let Bad₂ : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
    ⋃ w ∈ W, {z | 10 * r ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, (inner ℝ w (z i) ^ 2 - 1)|}
  have hBad₁_prob : γn.real Bad₁ ≤ δ / 2 := by
    have hterm : ∀ v ∈ N₁,
        γn.real {z | 3 * r < |(n : ℝ)⁻¹ * ∑ i : Fin n, inner ℝ v (z i)|} ≤
          2 * Real.exp (-9 * L / 2) := fun v hv ↦ by
      have h := measureReal_abs_mean_inner_gt_le hn1 (hN₁_norm v hv) (by positivity : 0 ≤ 3 * r)
      have heq : -(n : ℝ) * (3 * r) ^ 2 / 2 = -9 * L / 2 := by
        dsimp [r]; rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hn_pos.ne']; ring
      rwa [heq] at h
    have h9 : (9 : ℝ) ^ d ≤ (8 / δ) ^ (2 * d) := by
      rw [pow_mul]; refine pow_le_pow_left₀ (by norm_num) ?_ d
      have : (8 : ℝ) ^ 2 ≤ (8 / δ) ^ 2 := pow_le_pow_left₀ (by norm_num) h8δ_gt.le 2
      linarith
    have hpos8 : (0 : ℝ) < 8 / δ := by positivity
    have hd_pow : 8 / δ ≤ (8 / δ) ^ d := by
      simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 8 / δ) hd
    have hexp_le : Real.exp (-9 * L / 2) ≤ ((8 / δ) ^ (3 * d))⁻¹ := by
      have h1 : -9 * L / 2 ≤ -(((3 * d : ℕ) : ℝ) * Real.log (8 / δ)) := by
        dsimp [L]; push_cast; nlinarith [hlog_gt_two]
      refine (Real.exp_le_exp.mpr h1).trans_eq ?_
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hpos8]
    calc γn.real Bad₁
        ≤ ∑ v ∈ N₁, γn.real {z | 3 * r < |(n : ℝ)⁻¹ * ∑ i : Fin n, inner ℝ v (z i)|} :=
          measureReal_biUnion_finset_le N₁ _
      _ ≤ ∑ _v ∈ N₁, 2 * Real.exp (-9 * L / 2) := Finset.sum_le_sum hterm
      _ ≤ (9 : ℝ) ^ d * (2 * Real.exp (-9 * L / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hN₁_card9 (by positivity)
      _ ≤ (8 / δ) ^ (2 * d) * (2 * ((8 / δ) ^ (3 * d))⁻¹) :=
          mul_le_mul h9 (mul_le_mul_of_nonneg_left hexp_le zero_le_two)
            (by positivity) (by positivity)
      _ = 2 * ((8 / δ) ^ d)⁻¹ := by
          have h3 : 3 * d = 2 * d + d := by omega
          rw [h3, pow_add]; field_simp [hpos8.ne']
      _ ≤ 2 * (8 / δ)⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ hpos8 hd_pow) zero_le_two
      _ ≤ δ / 2 := by rw [inv_div]; linarith
  have hBad₂_prob : γn.real Bad₂ ≤ δ / 2 := by
    have hpos8 : (0 : ℝ) < 8 / δ := by positivity
    have hd_pow : 8 / δ ≤ (8 / δ) ^ d := by
      simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 8 / δ) hd
    have h10r_pos : 0 < 10 * r := by positivity
    have h10r_le : 10 * r ≤ 1 := by linarith
    have hterm : ∀ w ∈ W,
        γn.real {z | 10 * r ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, (inner ℝ w (z i) ^ 2 - 1)|} ≤
          2 * Real.exp (-8 * L) := fun w hw ↦ by
      have h := measureReal_abs_mean_sq_sub_one_ge_le hn1 (hW_norm w hw) h10r_pos h10r_le
      have hle : -(n : ℝ) * (10 * r) ^ 2 / 12 ≤ -8 * L := by
        have heq : -(n : ℝ) * (10 * r) ^ 2 / 12 = -(25 / 3 : ℝ) * L := by
          dsimp [r]; rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hn_pos.ne']; ring
        rw [heq]; linarith
      exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) zero_le_two)
    have h81 : (81 : ℝ) ^ d ≤ (8 / δ) ^ (7 * d) := by
      rw [pow_mul]; refine pow_le_pow_left₀ (by norm_num) ?_ d
      have : (8 : ℝ) ^ 7 ≤ (8 / δ) ^ 7 := pow_le_pow_left₀ (by norm_num) h8δ_gt.le 7
      linarith [show (81 : ℝ) ≤ (8 : ℝ) ^ 7 by norm_num]
    have hexp_le : Real.exp (-8 * L) = ((8 / δ) ^ (8 * d))⁻¹ := by
      rw [show -8 * L = -(((8 * d : ℕ) : ℝ) * Real.log (8 / δ)) by dsimp [L]; push_cast; ring,
        Real.exp_neg, Real.exp_nat_mul, Real.exp_log hpos8]
    calc γn.real Bad₂
        ≤ ∑ w ∈ W, γn.real {z | 10 * r ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, (inner ℝ w (z i) ^ 2 - 1)|} :=
          measureReal_biUnion_finset_le W _
      _ ≤ ∑ _w ∈ W, 2 * Real.exp (-8 * L) := Finset.sum_le_sum hterm
      _ ≤ 2 * (81 : ℝ) ^ d * (2 * Real.exp (-8 * L)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hW_card (by positivity)
      _ ≤ 2 * (8 / δ) ^ (7 * d) * (2 * ((8 / δ) ^ (8 * d))⁻¹) := by rw [hexp_le]; gcongr
      _ = 4 * ((8 / δ) ^ d)⁻¹ := by
          have h8 : 8 * d = 7 * d + d := by omega
          rw [h8, pow_add]; field_simp [hpos8.ne']; ring
      _ ≤ 4 * (8 / δ)⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ hpos8 hd_pow) (by norm_num)
      _ = δ / 2 := by rw [inv_div]; ring
  have hpair_W : ∀ u ∈ N₁, ∀ v ∈ N₁, ∀ y, (y = u + v ∨ y = u - v) → y ≠ 0 → ‖y‖⁻¹ • y ∈ W :=
    fun u hu v hv y hy hy0 ↦ by
      rcases hy with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, hy0⟩, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, hy0⟩, rfl⟩)
  have hGood_sub : ∀ z : Fin n → EuclideanSpace ℝ (Fin d),
      z ∉ Bad₁ ∪ Bad₂ → (fun i ↦ θStar + σ • z i) ∈ G := fun z hnot ↦ by
    have hE1 : ∀ v ∈ N₁, |(n : ℝ)⁻¹ * ∑ i : Fin n, inner ℝ v (z i)| ≤ 3 * r := fun v hv ↦ by
      by_contra hgt
      exact hnot (Or.inl (Set.mem_iUnion₂.mpr ⟨v, hv, not_le.mp hgt⟩))
    have hE2 : ∀ w ∈ W, |(n : ℝ)⁻¹ * ∑ i : Fin n, (inner ℝ w (z i) ^ 2 - 1)| ≤ 10 * r :=
      fun w hw ↦ by
        by_contra hgt
        exact hnot (Or.inr (Set.mem_iUnion₂.mpr ⟨w, hw, le_of_lt (not_le.mp hgt)⟩))
    let x := fun i ↦ θStar + σ • z i
    have hdet := symTwoGmm_det_good_bound hn_pos hN₁_cov hN₁_norm hN₁_sub_W hpair_W hσ hr_pos hr_le
      hsnr (huHat_mem x) (huHat_max x) hE1 hE2
    dsimp only [Set.mem_preimage, G, Set.mem_ofPred_eq]
    refine hdet.trans_eq ?_
    dsimp [r]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have huniv : Set.univ ⊆ ((fun z i ↦ θStar + σ • z i) ⁻¹' G) ∪ (Bad₁ ∪ Bad₂) := fun z _ ↦ by
    by_cases hz : z ∈ Bad₁ ∪ Bad₂
    · exact Or.inr hz
    · exact Or.inl (hGood_sub z hz)
  have hbad_tot : γn.real (Bad₁ ∪ Bad₂) ≤ δ :=
    (measureReal_union_le _ _).trans (by linarith [hBad₁_prob, hBad₂_prob])
  have h1 : 1 ≤ γn.real ((fun z i ↦ θStar + σ • z i) ⁻¹' G) + γn.real (Bad₁ ∪ Bad₂) :=
    (probReal_univ (μ := γn)).symm.le.trans
      ((measureReal_mono huniv).trans (measureReal_union_le _ _))
  have hreal : 1 - δ ≤ γn.real ((fun z i ↦ θStar + σ • z i) ⁻¹' G) := by linarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top γn _)]
  exact ENNReal.ofReal_le_ofReal hreal

end GlobalEstimation

/-- **Unconditional Global `W_1` Mixture Estimation Bound** under standard Lean axioms: combining
`symTwoGmm_global_sq_error` with the sign-quotiented coupling bound
`wassersteinEDist_one_symTwoGmmMeasure_le_min` yields a Borel-measurable plug-in estimator
achieving `W_1` error `O(σ √(d log(c₂ / δ) / n))` with probability at least `1 - δ`. -/
theorem wassersteinEDist_one_symTwoGmmMeasure_global_rate :
    ∃ (η₀ C c₁ c₂ : ℝ),
      0 < η₀ ∧ 0 < C ∧ 0 < c₁ ∧ 1 < c₂ ∧
        ∀ {d n : ℕ} {σ δ : ℝ},
          1 ≤ d → 0 < σ → 0 < δ → δ < 1 →
          c₁ * (d : ℝ) * Real.log (c₂ / δ) ≤ (n : ℝ) →
          ∃ μHat : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d),
            Measurable μHat ∧
              ∀ θStar : EuclideanSpace ℝ (Fin d),
                η₀ * σ ≤ ‖θStar‖ →
                ENNReal.ofReal (1 - δ) ≤
                  (Measure.pi fun _ : Fin n ↦ symTwoGmmMeasure θStar σ)
                    {x : Fin n → EuclideanSpace ℝ (Fin d) |
                      TauCeti.wassersteinEDist 1 (symTwoGmmMeasure (μHat x) σ)
                          (symTwoGmmMeasure θStar σ) ≤
                        ENNReal.ofReal
                          (Real.sqrt C * σ *
                            Real.sqrt ((d : ℝ) * Real.log (c₂ / δ) / (n : ℝ)))} := by
  obtain ⟨η₀, C, c₁, c₂, hη₀, hC, hc₁, hc₂, hEst⟩ := symTwoGmm_global_sq_error
  refine ⟨η₀, C, c₁, c₂, hη₀, hC, hc₁, hc₂, fun {d n} {σ δ} hd hσ hδ₀ hδ₁ hn ↦ ?_⟩
  obtain ⟨μHat, hMeas, hProb⟩ := hEst hd hσ hδ₀ hδ₁ hn
  refine ⟨μHat, hMeas, fun θStar hsnr ↦ (hProb θStar hsnr).trans (measure_mono fun x hx ↦ ?_)⟩
  have hmin_sq : min ‖μHat x - θStar‖ ‖μHat x + θStar‖ ^ 2 ≤
      min (‖μHat x - θStar‖ ^ 2) (‖μHat x + θStar‖ ^ 2) := by
    rcases le_total ‖μHat x - θStar‖ ‖μHat x + θStar‖ with h | h
    · rw [min_eq_left h]
      exact le_min le_rfl (pow_le_pow_left₀ (norm_nonneg _) h 2)
    · rw [min_eq_right h]
      exact le_min (pow_le_pow_left₀ (norm_nonneg _) h 2) le_rfl
  have hmin_nn : 0 ≤ min ‖μHat x - θStar‖ ‖μHat x + θStar‖ :=
    le_min (norm_nonneg _) (norm_nonneg _)
  have hsqrt_le : min ‖μHat x - θStar‖ ‖μHat x + θStar‖ ≤
      Real.sqrt C * σ * Real.sqrt ((d : ℝ) * Real.log (c₂ / δ) / (n : ℝ)) := by
    have h1 := Real.sqrt_le_sqrt (hmin_sq.trans hx)
    rw [Real.sqrt_sq hmin_nn] at h1
    refine h1.trans_eq ?_
    have hrew : C * σ ^ 2 * (d : ℝ) * Real.log (c₂ / δ) / (n : ℝ) =
        (C * σ ^ 2) * ((d : ℝ) * Real.log (c₂ / δ) / (n : ℝ)) := by ring
    rw [hrew, Real.sqrt_mul (mul_nonneg (le_of_lt hC) (sq_nonneg σ)),
      Real.sqrt_mul (le_of_lt hC), Real.sqrt_sq (le_of_lt hσ)]
  exact (wassersteinEDist_one_symTwoGmmMeasure_le_min (μHat x) θStar σ).trans
    (ENNReal.ofReal_le_ofReal hsqrt_le)

end Statistics
end
