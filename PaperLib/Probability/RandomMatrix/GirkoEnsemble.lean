module

public import PaperLib.Probability.CentralLimitTheorem.ComplexDistributionConvergence
public import PaperLib.Probability.RandomMatrix.ComplexGaussianMatrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

/-!
# Girko Random Matrix Ensembles, Moment Matching, and Bounded Complex Densities

This module formalizes the structural hypotheses for complex non-Hermitian Girko random matrix
ensembles with independent identically distributed entries on canonical `Mathlib`, `TauCeti`,
and `PaperLib` carriers under standard Lean axioms, and proves that the standard complex
Gaussian matrix ensemble (`ProbabilityTheory.stdComplexGaussianMatrix`) satisfies all conditions
jointly:

1. **Bounded complex density (`ProbabilityTheory.HasBoundedComplexDensity`)**:
   existence of a uniformly bounded measurable real density `0 ≤ φ z ≤ D₀` with respect to
   planar Lebesgue measure `volume` on `ℂ`.
2. **Complex moment deviation and fourth-moment matching
   (`ProbabilityTheory.complexMomentDeviation`, `ProbabilityTheory.HasFourthMomentMatching`)**:
   maximal discrepancy over monomials `z.re ^ a * z.im ^ b` with `a + b = k` against
   `ProbabilityTheory.standardComplexGaussian`, requiring exact matching for orders `1` and `2`
   and polynomial decay `n ^ (-1/2 - c₀)`, `n ^ (-c₀)` at orders `3` and `4`.
3. **Uniform finite moments (`ProbabilityTheory.HasUniformFiniteMoments`)**:
   integrability and explicit upper bounds `∫ z, ‖z‖ ^ k ∂μ < D k` for all orders `k ≥ 1`.
4. **Girko ensemble predicate (`ProbabilityTheory.IsGirkoEnsemble`)**:
   joint i.i.d. entry law on `Ω → Matrix (Fin n) (Fin n) ℂ` combining bounded density, fourth
   moment matching, and uniform finite moments.
5. **Standard complex Gaussian realization**:
   computes the explicit Gaussian density `π⁻¹ * exp (-‖z‖ ^ 2)` of `standardComplexGaussian`,
   bounds all radial moments via `expMeasure 1`, proves entrywise independence and i.i.d.
   `standardComplexGaussian` marginals for `stdComplexGaussianMatrix n n`, and concludes
   `IsGirkoEnsemble n (Real.pi⁻¹) (1 / 2) (fun k ↦ (k.factorial : ℝ) + 2)` together with a
   concrete `2 × 2` witness.

## Main declarations

* `ProbabilityTheory.HasBoundedComplexDensity`,
  `ProbabilityTheory.hasBoundedComplexDensity_def`,
  `ProbabilityTheory.hasBoundedComplexDensity_iff`,
  `ProbabilityTheory.HasBoundedComplexDensity.pos`,
  `ProbabilityTheory.HasBoundedComplexDensity.mono`: bounded planar Lebesgue density condition.
* `ProbabilityTheory.complexMomentDeviation`, `ProbabilityTheory.complexMomentDeviation_def`,
  `ProbabilityTheory.complexMomentDeviation_apply`,
  `ProbabilityTheory.complexMomentDeviation_nonneg`,
  `ProbabilityTheory.complexMomentDeviation_self`,
  `ProbabilityTheory.complexMomentDeviation_symm`,
  `ProbabilityTheory.abs_integral_re_pow_mul_im_pow_sub_le`: order-`k` complex monomial moment
  deviation.
* `ProbabilityTheory.HasFourthMomentMatching`, `ProbabilityTheory.hasFourthMomentMatching_def`,
  `ProbabilityTheory.hasFourthMomentMatching_iff`: fourth-moment matching condition against
  `standardComplexGaussian`.
* `ProbabilityTheory.HasUniformFiniteMoments`, `ProbabilityTheory.hasUniformFiniteMoments_def`,
  `ProbabilityTheory.hasUniformFiniteMoments_iff`,
  `ProbabilityTheory.HasUniformFiniteMoments.integrable`,
  `ProbabilityTheory.HasUniformFiniteMoments.integral_lt`: uniform moment bounds for `k ≥ 1`.
* `ProbabilityTheory.IsGirkoEnsemble`, `ProbabilityTheory.isGirkoEnsemble_def`,
  `ProbabilityTheory.isGirkoEnsemble_iff`, and projection lemmas: Girko matrix ensemble
  predicate.
* `ProbabilityTheory.standardComplexGaussian_eq_withDensity`,
  `ProbabilityTheory.hasBoundedComplexDensity_standardComplexGaussian`,
  `ProbabilityTheory.hasFourthMomentMatching_standardComplexGaussian`,
  `ProbabilityTheory.hasUniformFiniteMoments_standardComplexGaussian`,
  `ProbabilityTheory.properComplexGaussianMeasure_zero_one_eq_pi_standardComplexGaussian`,
  `ProbabilityTheory.standardComplexGaussian_map_star`,
  `ProbabilityTheory.map_uncurry_stdComplexGaussianMatrix`,
  `ProbabilityTheory.iIndepFun_stdComplexGaussianMatrix`,
  `ProbabilityTheory.hasLaw_apply_stdComplexGaussianMatrix`,
  `ProbabilityTheory.isGirkoEnsemble_stdComplexGaussianMatrix`,
  `ProbabilityTheory.exists_girkoEnsemble_witness`: standard complex Gaussian Girko realization
  and non-vacuity witness.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ComplexOrder ENNReal Matrix NNReal

namespace ProbabilityTheory

/-! ### 1. Bounded Complex Density Predicate -/

section BoundedComplexDensity

/-- A Borel measure `μ` on `ℂ` has a density bounded by `D₀` with respect to planar Lebesgue
measure `volume` if `0 < D₀` and `μ = volume.withDensity (fun z ↦ ENNReal.ofReal (φ z))` for
some measurable `φ : ℂ → ℝ` satisfying `0 ≤ φ z ≤ D₀` everywhere. -/
def HasBoundedComplexDensity (μ : Measure ℂ) (D₀ : ℝ) : Prop :=
  0 < D₀ ∧ ∃ φ : ℂ → ℝ, Measurable φ ∧ (∀ z, 0 ≤ φ z) ∧ (∀ z, φ z ≤ D₀) ∧
    μ = volume.withDensity (fun z ↦ ENNReal.ofReal (φ z))

/-- Definitional unfolding of `ProbabilityTheory.HasBoundedComplexDensity`. -/
theorem hasBoundedComplexDensity_def :
    HasBoundedComplexDensity = fun (μ : Measure ℂ) (D₀ : ℝ) ↦
      0 < D₀ ∧ ∃ φ : ℂ → ℝ, Measurable φ ∧ (∀ z, 0 ≤ φ z) ∧ (∀ z, φ z ≤ D₀) ∧
        μ = volume.withDensity (fun z ↦ ENNReal.ofReal (φ z)) := by
  rfl

/-- Characterization of `ProbabilityTheory.HasBoundedComplexDensity`. -/
@[simp]
theorem hasBoundedComplexDensity_iff (μ : Measure ℂ) (D₀ : ℝ) :
    HasBoundedComplexDensity μ D₀ ↔
      0 < D₀ ∧ ∃ φ : ℂ → ℝ, Measurable φ ∧ (∀ z, 0 ≤ φ z) ∧ (∀ z, φ z ≤ D₀) ∧
        μ = volume.withDensity (fun z ↦ ENNReal.ofReal (φ z)) := by
  rfl

/-- Positivity of the density bound in `ProbabilityTheory.HasBoundedComplexDensity`. -/
theorem HasBoundedComplexDensity.pos {μ : Measure ℂ} {D₀ : ℝ}
    (h : HasBoundedComplexDensity μ D₀) : 0 < D₀ :=
  h.1

/-- Monotonicity of `ProbabilityTheory.HasBoundedComplexDensity` in the upper bound `D₀`. -/
theorem HasBoundedComplexDensity.mono {μ : Measure ℂ} {D₀ D₁ : ℝ}
    (h : HasBoundedComplexDensity μ D₀) (hle : D₀ ≤ D₁) :
    HasBoundedComplexDensity μ D₁ := by
  rcases h with ⟨hD₀, φ, hφ_meas, hφ_nonneg, hφ_le, hμ⟩
  exact ⟨lt_of_lt_of_le hD₀ hle, φ, hφ_meas, hφ_nonneg, fun z ↦ (hφ_le z).trans hle, hμ⟩

end BoundedComplexDensity

/-! ### 2. Complex Moment Deviation and Moment Matching -/

section MomentMatching

/-- Maximum absolute difference between mixed real-imaginary polynomial moments of order `k`
under two measures `μ, ν` on `ℂ`:
`sup_{a + b = k} |∫ z.re ^ a * z.im ^ b ∂μ - ∫ z.re ^ a * z.im ^ b ∂ν|`. -/
noncomputable def complexMomentDeviation (μ ν : Measure ℂ) (k : ℕ) : ℝ :=
  Finset.sup' (Finset.antidiagonal k) ⟨(k, 0), Finset.mem_antidiagonal.mpr (add_zero k)⟩
    fun ab ↦ |∫ z : ℂ, z.re ^ ab.1 * z.im ^ ab.2 ∂μ - ∫ z : ℂ, z.re ^ ab.1 * z.im ^ ab.2 ∂ν|

/-- Definitional unfolding of `ProbabilityTheory.complexMomentDeviation`. -/
theorem complexMomentDeviation_def (μ ν : Measure ℂ) :
    complexMomentDeviation μ ν = fun k : ℕ ↦
      Finset.sup' (Finset.antidiagonal k) ⟨(k, 0), Finset.mem_antidiagonal.mpr (add_zero k)⟩
        fun ab ↦
          |∫ z : ℂ, z.re ^ ab.1 * z.im ^ ab.2 ∂μ - ∫ z : ℂ, z.re ^ ab.1 * z.im ^ ab.2 ∂ν| := by
  rfl

/-- Applied formula for `ProbabilityTheory.complexMomentDeviation`. -/
@[simp]
theorem complexMomentDeviation_apply (μ ν : Measure ℂ) (k : ℕ) :
    complexMomentDeviation μ ν k =
      Finset.sup' (Finset.antidiagonal k) ⟨(k, 0), Finset.mem_antidiagonal.mpr (add_zero k)⟩
        fun ab ↦
          |∫ z : ℂ, z.re ^ ab.1 * z.im ^ ab.2 ∂μ - ∫ z : ℂ, z.re ^ ab.1 * z.im ^ ab.2 ∂ν| := by
  rfl

/-- `ProbabilityTheory.complexMomentDeviation μ ν k` is nonnegative. -/
theorem complexMomentDeviation_nonneg (μ ν : Measure ℂ) (k : ℕ) :
    0 ≤ complexMomentDeviation μ ν k := by
  rw [complexMomentDeviation_apply]
  exact le_trans (abs_nonneg _)
    (Finset.le_sup' (fun ab : ℕ × ℕ ↦
      |∫ z : ℂ, z.re ^ ab.1 * z.im ^ ab.2 ∂μ - ∫ z : ℂ, z.re ^ ab.1 * z.im ^ ab.2 ∂ν|)
      (by simp : (k, 0) ∈ Finset.antidiagonal k))

/-- `ProbabilityTheory.complexMomentDeviation μ μ k` vanishes for every measure `μ` and order
`k`. -/
theorem complexMomentDeviation_self (μ : Measure ℂ) (k : ℕ) :
    complexMomentDeviation μ μ k = 0 := by
  rw [complexMomentDeviation_apply]
  refine le_antisymm (Finset.sup'_le _ _ fun ab _ ↦ ?_) ?_
  · simp only [sub_self, abs_zero, le_refl]
  · exact le_trans (abs_nonneg _)
      (Finset.le_sup' (fun ab : ℕ × ℕ ↦
        |∫ z : ℂ, z.re ^ ab.1 * z.im ^ ab.2 ∂μ - ∫ z : ℂ, z.re ^ ab.1 * z.im ^ ab.2 ∂μ|)
        (by simp : (k, 0) ∈ Finset.antidiagonal k))

/-- Symmetry of `ProbabilityTheory.complexMomentDeviation` in its two measure arguments. -/
theorem complexMomentDeviation_symm (μ ν : Measure ℂ) (k : ℕ) :
    complexMomentDeviation μ ν k = complexMomentDeviation ν μ k := by
  simp only [complexMomentDeviation_apply]
  congr 1
  funext ab
  exact abs_sub_comm _ _

/-- Any mixed monomial moment discrepancy of total order `a + b = k` is bounded by
`ProbabilityTheory.complexMomentDeviation μ ν k`. -/
theorem abs_integral_re_pow_mul_im_pow_sub_le (μ ν : Measure ℂ) {a b k : ℕ} (hab : a + b = k) :
    |∫ z : ℂ, z.re ^ a * z.im ^ b ∂μ - ∫ z : ℂ, z.re ^ a * z.im ^ b ∂ν| ≤
      complexMomentDeviation μ ν k := by
  rw [complexMomentDeviation_apply]
  exact Finset.le_sup' (fun ab : ℕ × ℕ ↦
    |∫ z : ℂ, z.re ^ ab.1 * z.im ^ ab.2 ∂μ - ∫ z : ℂ, z.re ^ ab.1 * z.im ^ ab.2 ∂ν|)
    (by simpa [Finset.mem_antidiagonal] using hab : (a, b) ∈ Finset.antidiagonal k)

/-- A complex probability measure `μ` satisfies fourth-moment matching at matrix dimension `n`
with decay exponent `c₀ > 0` if its order-`1` and order-`2` mixed moments match
`ProbabilityTheory.standardComplexGaussian` exactly and its order-`3` and order-`4` moment
deviations satisfy `≤ n ^ (-1 / 2 - c₀)` and `≤ n ^ (-c₀)` respectively. -/
def HasFourthMomentMatching (n : ℕ) (c₀ : ℝ) (μ : Measure ℂ) : Prop :=
  0 < c₀ ∧
    complexMomentDeviation μ standardComplexGaussian 1 = 0 ∧
    complexMomentDeviation μ standardComplexGaussian 2 = 0 ∧
    complexMomentDeviation μ standardComplexGaussian 3 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ) - c₀) ∧
    complexMomentDeviation μ standardComplexGaussian 4 ≤ (n : ℝ) ^ (-c₀)

/-- Definitional unfolding of `ProbabilityTheory.HasFourthMomentMatching`. -/
theorem hasFourthMomentMatching_def :
    HasFourthMomentMatching = fun (n : ℕ) (c₀ : ℝ) (μ : Measure ℂ) ↦
      0 < c₀ ∧
        complexMomentDeviation μ standardComplexGaussian 1 = 0 ∧
        complexMomentDeviation μ standardComplexGaussian 2 = 0 ∧
        complexMomentDeviation μ standardComplexGaussian 3 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ) - c₀) ∧
        complexMomentDeviation μ standardComplexGaussian 4 ≤ (n : ℝ) ^ (-c₀) := by
  rfl

/-- Characterization of `ProbabilityTheory.HasFourthMomentMatching`. -/
@[simp]
theorem hasFourthMomentMatching_iff (n : ℕ) (c₀ : ℝ) (μ : Measure ℂ) :
    HasFourthMomentMatching n c₀ μ ↔
      0 < c₀ ∧
        complexMomentDeviation μ standardComplexGaussian 1 = 0 ∧
        complexMomentDeviation μ standardComplexGaussian 2 = 0 ∧
        complexMomentDeviation μ standardComplexGaussian 3 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ) - c₀) ∧
        complexMomentDeviation μ standardComplexGaussian 4 ≤ (n : ℝ) ^ (-c₀) := by
  rfl

/-- Uniform finite-moment bounds of all positive integer orders `k ≥ 1` against `D : ℕ → ℝ`. -/
def HasUniformFiniteMoments (D : ℕ → ℝ) (μ : Measure ℂ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → 0 < D k ∧ Integrable (fun z : ℂ ↦ ‖z‖ ^ k) μ ∧ ∫ z : ℂ, ‖z‖ ^ k ∂μ < D k

/-- Definitional unfolding of `ProbabilityTheory.HasUniformFiniteMoments`. -/
theorem hasUniformFiniteMoments_def :
    HasUniformFiniteMoments = fun (D : ℕ → ℝ) (μ : Measure ℂ) ↦
      ∀ k : ℕ, 1 ≤ k → 0 < D k ∧
        Integrable (fun z : ℂ ↦ ‖z‖ ^ k) μ ∧ ∫ z : ℂ, ‖z‖ ^ k ∂μ < D k := by
  rfl

/-- Characterization of `ProbabilityTheory.HasUniformFiniteMoments`. -/
@[simp]
theorem hasUniformFiniteMoments_iff (D : ℕ → ℝ) (μ : Measure ℂ) :
    HasUniformFiniteMoments D μ ↔
      ∀ k : ℕ, 1 ≤ k → 0 < D k ∧
        Integrable (fun z : ℂ ↦ ‖z‖ ^ k) μ ∧ ∫ z : ℂ, ‖z‖ ^ k ∂μ < D k := by
  rfl

/-- Under `ProbabilityTheory.HasUniformFiniteMoments D μ`, `z ↦ ‖z‖ ^ k` is `μ`-integrable
for every `k ≥ 1`. -/
theorem HasUniformFiniteMoments.integrable {D : ℕ → ℝ} {μ : Measure ℂ}
    (h : HasUniformFiniteMoments D μ) {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ k) μ :=
  (h k hk).2.1

/-- Under `ProbabilityTheory.HasUniformFiniteMoments D μ`, `∫ z, ‖z‖ ^ k ∂μ < D k` for every
`k ≥ 1`. -/
theorem HasUniformFiniteMoments.integral_lt {D : ℕ → ℝ} {μ : Measure ℂ}
    (h : HasUniformFiniteMoments D μ) {k : ℕ} (hk : 1 ≤ k) :
    ∫ z : ℂ, ‖z‖ ^ k ∂μ < D k :=
  (h k hk).2.2

end MomentMatching

/-! ### 3. Girko Random Matrix Ensemble Predicate -/

section GirkoEnsembleDef

/-- An `n × n` complex random matrix `A : Ω → Matrix (Fin n) (Fin n) ℂ` on a measure space
`(Ω, P)` forms a Girko ensemble with parameters `(D₀, c₀, D)` if its entries `(i, j)` are
independent and identically distributed with common probability law `μ` on `ℂ` satisfying
`HasBoundedComplexDensity μ D₀`, `HasFourthMomentMatching n c₀ μ`, and
`HasUniformFiniteMoments D μ`. -/
def IsGirkoEnsemble (n : ℕ) (D₀ c₀ : ℝ) (D : ℕ → ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : Ω → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ μ : Measure ℂ, IsProbabilityMeasure μ ∧
    iIndepFun (fun (ij : Fin n × Fin n) ω ↦ A ω ij.1 ij.2) P ∧
    (∀ ij : Fin n × Fin n, HasLaw (fun ω ↦ A ω ij.1 ij.2) μ P) ∧
    HasBoundedComplexDensity μ D₀ ∧
    HasFourthMomentMatching n c₀ μ ∧
    HasUniformFiniteMoments D μ

/-- Definitional unfolding of `ProbabilityTheory.IsGirkoEnsemble`. -/
theorem isGirkoEnsemble_def (n : ℕ) (D₀ c₀ : ℝ) (D : ℕ → ℝ) {Ω : Type*} [MeasurableSpace Ω] :
    IsGirkoEnsemble n D₀ c₀ D (Ω := Ω) = fun P A ↦
      ∃ μ : Measure ℂ, IsProbabilityMeasure μ ∧
        iIndepFun (fun (ij : Fin n × Fin n) ω ↦ A ω ij.1 ij.2) P ∧
        (∀ ij : Fin n × Fin n, HasLaw (fun ω ↦ A ω ij.1 ij.2) μ P) ∧
        HasBoundedComplexDensity μ D₀ ∧
        HasFourthMomentMatching n c₀ μ ∧
        HasUniformFiniteMoments D μ := by
  rfl

/-- Characterization of `ProbabilityTheory.IsGirkoEnsemble`. -/
@[simp]
theorem isGirkoEnsemble_iff (n : ℕ) (D₀ c₀ : ℝ) (D : ℕ → ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : Ω → Matrix (Fin n) (Fin n) ℂ) :
    IsGirkoEnsemble n D₀ c₀ D P A ↔
      ∃ μ : Measure ℂ, IsProbabilityMeasure μ ∧
        iIndepFun (fun (ij : Fin n × Fin n) ω ↦ A ω ij.1 ij.2) P ∧
        (∀ ij : Fin n × Fin n, HasLaw (fun ω ↦ A ω ij.1 ij.2) μ P) ∧
        HasBoundedComplexDensity μ D₀ ∧
        HasFourthMomentMatching n c₀ μ ∧
        HasUniformFiniteMoments D μ := by
  rfl

/-- The ambient measure `P` of a Girko ensemble is a probability measure. -/
theorem IsGirkoEnsemble.isProbabilityMeasure {n : ℕ} {D₀ c₀ : ℝ} {D : ℕ → ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {A : Ω → Matrix (Fin n) (Fin n) ℂ}
    (hA : IsGirkoEnsemble n D₀ c₀ D P A) : IsProbabilityMeasure P := by
  rcases hA with ⟨_, _, hind, _⟩
  exact hind.isProbabilityMeasure

/-- The entries `(i, j)` of a Girko ensemble are mutually independent. -/
theorem IsGirkoEnsemble.iIndepFun {n : ℕ} {D₀ c₀ : ℝ} {D : ℕ → ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {A : Ω → Matrix (Fin n) (Fin n) ℂ}
    (hA : IsGirkoEnsemble n D₀ c₀ D P A) :
    iIndepFun (fun (ij : Fin n × Fin n) ω ↦ A ω ij.1 ij.2) P := by
  rcases hA with ⟨_, _, hind, _⟩
  exact hind

/-- Any two entries of a Girko ensemble are identically distributed. -/
theorem IsGirkoEnsemble.identDistrib {n : ℕ} {D₀ c₀ : ℝ} {D : ℕ → ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {A : Ω → Matrix (Fin n) (Fin n) ℂ}
    (hA : IsGirkoEnsemble n D₀ c₀ D P A) (i₁ j₁ i₂ j₂ : Fin n) :
    IdentDistrib (fun ω ↦ A ω i₁ j₁) (fun ω ↦ A ω i₂ j₂) P P := by
  rcases hA with ⟨μ, _, _, hlaw, _⟩
  exact (hlaw (i₁, j₁)).identDistrib (hlaw (i₂, j₂))

/-- Each entry of a Girko ensemble is `P`-a.e. measurable. -/
theorem IsGirkoEnsemble.aemeasurable_apply {n : ℕ} {D₀ c₀ : ℝ} {D : ℕ → ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {A : Ω → Matrix (Fin n) (Fin n) ℂ}
    (hA : IsGirkoEnsemble n D₀ c₀ D P A) (i j : Fin n) :
    AEMeasurable (fun ω ↦ A ω i j) P := by
  rcases hA with ⟨_, _, _, hlaw, _⟩
  exact (hlaw (i, j)).aemeasurable

/-- The pushforward law of each entry of a Girko ensemble satisfies
`ProbabilityTheory.HasBoundedComplexDensity`. -/
theorem IsGirkoEnsemble.hasBoundedComplexDensity_map {n : ℕ} {D₀ c₀ : ℝ} {D : ℕ → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A : Ω → Matrix (Fin n) (Fin n) ℂ}
    (hA : IsGirkoEnsemble n D₀ c₀ D P A) (i j : Fin n) :
    HasBoundedComplexDensity (P.map fun ω ↦ A ω i j) D₀ := by
  rcases hA with ⟨μ, _, _, hlaw, hbdd, _⟩
  rwa [(hlaw (i, j)).map_eq]

/-- The pushforward law of each entry of a Girko ensemble satisfies
`ProbabilityTheory.HasFourthMomentMatching`. -/
theorem IsGirkoEnsemble.hasFourthMomentMatching_map {n : ℕ} {D₀ c₀ : ℝ} {D : ℕ → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A : Ω → Matrix (Fin n) (Fin n) ℂ}
    (hA : IsGirkoEnsemble n D₀ c₀ D P A) (i j : Fin n) :
    HasFourthMomentMatching n c₀ (P.map fun ω ↦ A ω i j) := by
  rcases hA with ⟨μ, _, _, hlaw, _, h4, _⟩
  rwa [(hlaw (i, j)).map_eq]

/-- The pushforward law of each entry of a Girko ensemble satisfies
`ProbabilityTheory.HasUniformFiniteMoments`. -/
theorem IsGirkoEnsemble.hasUniformFiniteMoments_map {n : ℕ} {D₀ c₀ : ℝ} {D : ℕ → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A : Ω → Matrix (Fin n) (Fin n) ℂ}
    (hA : IsGirkoEnsemble n D₀ c₀ D P A) (i j : Fin n) :
    HasUniformFiniteMoments D (P.map fun ω ↦ A ω i j) := by
  rcases hA with ⟨μ, _, _, hlaw, _, _, hmom⟩
  rwa [(hlaw (i, j)).map_eq]

end GirkoEnsembleDef

/-! ### 4. Standard Complex Gaussian Density, Moments, and Girko Realization -/

section StandardComplexGaussianGirko

/-- The standard proper complex Gaussian `ProbabilityTheory.standardComplexGaussian` has density
`π⁻¹ * exp (-‖z‖ ^ 2)` with respect to planar Lebesgue measure `volume` on `ℂ`. -/
theorem standardComplexGaussian_eq_withDensity :
    standardComplexGaussian =
      volume.withDensity (fun z : ℂ ↦ ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2))) := by
  let e : (Unit → ℂ) ≃ᵐ ℂ := MeasurableEquiv.funUnique Unit ℂ
  have he : (e : (Unit → ℂ) → ℂ) = fun z ↦ z () := rfl
  have hpdf := TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity
    (0 : Unit → ℂ) (Matrix.PosDef.one : (1 : Matrix Unit Unit ℂ).PosDef)
  have hmap := MeasurableEquiv.map_withDensity e (volume : Measure (Unit → ℂ))
    (TauCeti.Probability.properComplexGaussianPDF (0 : Unit → ℂ) 1)
  rw [standardComplexGaussian_def, ← he, hpdf, hmap,
    (volume_preserving_funUnique Unit ℂ).map_eq]
  refine withDensity_congr_ae (ae_of_all _ fun z ↦ ?_)
  rw [TauCeti.Probability.properComplexGaussianPDF_eq_ofReal]
  dsimp only
  rw [TauCeti.Probability.properComplexGaussianPDFReal_of_posDef _ _ Matrix.PosDef.one]
  have hesymm : e.symm z = fun _ : Unit ↦ z := rfl
  have hquad : (star (e.symm z - 0) ⬝ᵥ (1 : Matrix Unit Unit ℂ)⁻¹ *ᵥ (e.symm z - 0)).re =
      ‖z‖ ^ 2 := by
    rw [hesymm]
    simp only [sub_zero, inv_one, Matrix.one_mulVec, dotProduct, Pi.star_apply,
      Fintype.sum_unique]
    rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re]
  rw [hquad, Fintype.card_unique, pow_one, Matrix.det_one, Complex.one_re, mul_one,
    div_eq_inv_mul]

/-- `ProbabilityTheory.standardComplexGaussian` has bounded complex density with `D₀ = π⁻¹`. -/
theorem hasBoundedComplexDensity_standardComplexGaussian :
    HasBoundedComplexDensity standardComplexGaussian Real.pi⁻¹ := by
  refine ⟨inv_pos.mpr Real.pi_pos, fun z : ℂ ↦ Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2), by fun_prop,
    fun z ↦ mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (Real.exp_nonneg _), fun z ↦ ?_,
    standardComplexGaussian_eq_withDensity⟩
  exact mul_le_of_le_one_right (inv_nonneg.mpr Real.pi_pos.le)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg ‖z‖)))

/-- `ProbabilityTheory.standardComplexGaussian` satisfies fourth-moment matching for every `n`
and every `c₀ > 0`. -/
theorem hasFourthMomentMatching_standardComplexGaussian (n : ℕ) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    HasFourthMomentMatching n c₀ standardComplexGaussian := by
  refine ⟨hc₀, complexMomentDeviation_self _ 1, complexMomentDeviation_self _ 2, ?_, ?_⟩
  · rw [complexMomentDeviation_self]
    exact Real.rpow_nonneg (Nat.cast_nonneg n) _
  · rw [complexMomentDeviation_self]
    exact Real.rpow_nonneg (Nat.cast_nonneg n) _

/-- `ProbabilityTheory.standardComplexGaussian` satisfies uniform finite-moment bounds with
explicit majorant `D k := (k.factorial : ℝ) + 2`. -/
theorem hasUniformFiniteMoments_standardComplexGaussian :
    HasUniformFiniteMoments (fun k : ℕ ↦ (k.factorial : ℝ) + 2) standardComplexGaussian := by
  intro k hk
  have hD_pos : 0 < (k.factorial : ℝ) + 2 := by positivity
  have hint_exp : Integrable (fun z : ℂ ↦ (‖z‖ ^ 2) ^ k) standardComplexGaussian := by
    have h1 : Integrable (fun x : ℝ ↦ x ^ k) (expMeasure 1) :=
      TauCeti.Probability.integrable_pow_expMeasure zero_lt_one k
    rw [← standardComplexGaussian_map_norm_sq] at h1
    exact (integrable_map_measure h1.aestronglyMeasurable (by fun_prop)).mp h1
  have hdom : Integrable (fun z : ℂ ↦ 1 + (‖z‖ ^ 2) ^ k) standardComplexGaussian :=
    (integrable_const (1 : ℝ)).add hint_exp
  have hbound : ∀ z : ℂ, ‖‖z‖ ^ k‖ ≤ 1 + (‖z‖ ^ 2) ^ k := by
    intro z
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg z) k)]
    rcases le_or_gt ‖z‖ 1 with hz | hz
    · exact le_trans (pow_le_one₀ (norm_nonneg z) hz) (le_add_of_nonneg_right (by positivity))
    · have hz2 : ‖z‖ ≤ ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      exact le_trans (pow_le_pow_left₀ (norm_nonneg z) hz2 k)
        (le_add_of_nonneg_left zero_le_one)
  have hint_k : Integrable (fun z : ℂ ↦ ‖z‖ ^ k) standardComplexGaussian :=
    hdom.mono' (by fun_prop) (ae_of_all _ hbound)
  have hint_val : ∫ z : ℂ, ‖z‖ ^ k ∂standardComplexGaussian ≤ 1 + (k.factorial : ℝ) := by
    have hle : ∫ z : ℂ, ‖z‖ ^ k ∂standardComplexGaussian ≤
        ∫ z : ℂ, (1 + (‖z‖ ^ 2) ^ k) ∂standardComplexGaussian := by
      refine integral_mono hint_k hdom fun z ↦ ?_
      simpa only [Real.norm_of_nonneg (pow_nonneg (norm_nonneg z) k)] using hbound z
    have hcalc :
        ∫ z : ℂ, (1 + (‖z‖ ^ 2) ^ k) ∂standardComplexGaussian = 1 + (k.factorial : ℝ) := by
      rw [integral_add (integrable_const _) hint_exp, integral_const, probReal_univ,
        smul_eq_mul, mul_one]
      have hmap : ∫ z : ℂ, (‖z‖ ^ 2) ^ k ∂standardComplexGaussian =
          ∫ x : ℝ, x ^ k ∂(standardComplexGaussian.map (fun z : ℂ ↦ ‖z‖ ^ 2)) :=
        (integral_map (by fun_prop) (measurable_id.pow_const k).aestronglyMeasurable).symm
      rw [hmap, standardComplexGaussian_map_norm_sq,
        TauCeti.Probability.integral_pow_expMeasure zero_lt_one k, one_pow, div_one]
    exact hle.trans_eq hcalc
  exact ⟨hD_pos, hint_k, lt_of_le_of_lt hint_val (by linarith)⟩

/-- `ProbabilityTheory.standardComplexGaussian` is invariant under complex conjugation
`star`. -/
theorem standardComplexGaussian_map_star :
    standardComplexGaussian.map (fun z : ℂ ↦ star z) = standardComplexGaussian := by
  let g : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  let μg : Measure ℝ := gaussianReal 0 (1 / 2)
  have hcomp : (fun z : ℂ ↦ star z) ∘ g = g ∘ Prod.map id (fun y : ℝ ↦ -y) := by
    funext ⟨x, y⟩
    simp [g, Complex.conj_ofReal]
  have hprod : (μg.prod μg).map (Prod.map id (fun y : ℝ ↦ -y)) = μg.prod μg := by
    rw [← Measure.map_prod_map μg μg measurable_id measurable_neg, Measure.map_id,
      gaussianReal_map_neg, neg_zero]
  calc
    standardComplexGaussian.map (fun z : ℂ ↦ star z)
        = ((μg.prod μg).map g).map (fun z : ℂ ↦ star z) := by
      rw [← standardComplexGaussian_eq_map_gaussianReal_prod]
    _ = (μg.prod μg).map ((fun z : ℂ ↦ star z) ∘ g) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
    _ = (μg.prod μg).map (g ∘ Prod.map id (fun y : ℝ ↦ -y)) := by rw [hcomp]
    _ = ((μg.prod μg).map (Prod.map id (fun y : ℝ ↦ -y))).map g := by
      rw [← Measure.map_map (by fun_prop) (by fun_prop)]
    _ = standardComplexGaussian := by
      rw [hprod, ← standardComplexGaussian_eq_map_gaussianReal_prod]

/-- The standard isotropic proper complex Gaussian law `CN(0, I_ι)` on `ι → ℂ` equals the
product measure `Measure.pi (fun _ : ι ↦ standardComplexGaussian)`. -/
theorem properComplexGaussianMeasure_zero_one_eq_pi_standardComplexGaussian (ι : Type*)
    [Fintype ι] [DecidableEq ι] :
    TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) 1 =
      Measure.pi (fun _ : ι ↦ standardComplexGaussian) := by
  let ν := TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) 1
  let L : (ι → ℂ) →L[ℝ] (ι → Bool → ℝ) :=
    { toFun := fun z i b ↦ if b then (z i).re else (z i).im
      map_add' := fun x y ↦ by ext i b; cases b <;> simp
      map_smul' := fun c x ↦ by ext i b; cases b <;> simp
      cont := continuous_pi fun i ↦ continuous_pi fun b ↦ by
        cases b <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> fun_prop }
  have hGL : HasGaussianLaw (fun (z : ι → ℂ) (i : ι) (b : Bool) ↦ L z i b) ν :=
    (IsGaussian.hasGaussianLaw_id (μ := ν)).map L
  let idx : ι → Bool → ι ⊕ ι := fun i b ↦ if b then Sum.inl i else Sum.inr i
  have hcov : ∀ i j : ι, i ≠ j → ∀ b₁ b₂ : Bool,
      cov[fun z : ι → ℂ ↦ L z i b₁, fun z : ι → ℂ ↦ L z j b₂; ν] = 0 := by
    intro i j hij b₁ b₂
    have hfac (k : ι) (b : Bool) : (fun z : ι → ℂ ↦ L z k b) =
        (fun w : EuclideanSpace ℝ (ι ⊕ ι) ↦ w.ofLp (idx k b)) ∘
          TauCeti.complexToRealEuclidean ι := by
      funext z
      cases b <;> simp [L, idx]
    rw [hfac i b₁, hfac j b₂, ← covariance_map (by fun_prop) (by fun_prop) (by fun_prop),
      TauCeti.Probability.map_complexToRealEuclidean_properComplexGaussianMeasure,
      covariance_eval_multivariateGaussian
        ((TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff _).2
          Matrix.PosDef.one.posSemidef)]
    cases b₁ <;> cases b₂ <;> simp [idx, hij]
  have hind_bool : iIndepFun (fun (i : ι) (z : ι → ℂ) (b : Bool) ↦ L z i b) ν :=
    hGL.iIndepFun_of_covariance_eval hcov
  have hind : iIndepFun (fun (i : ι) (z : ι → ℂ) ↦ z i) ν := by
    let pack : (Bool → ℝ) → ℂ := fun f ↦ (f true : ℂ) + (f false : ℂ) * Complex.I
    have hpack_meas : Measurable pack :=
      (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply true)).add
        ((Complex.continuous_ofReal.measurable.comp (measurable_pi_apply false)).mul_const _)
    have hcomp : (fun (i : ι) (z : ι → ℂ) ↦ z i) = fun i z ↦ pack (L z i) := by
      funext i z
      exact (Complex.re_add_im (z i)).symm
    rw [hcomp]
    exact hind_bool.comp (fun _ ↦ pack) (fun _ ↦ hpack_meas)
  have hm_eq : ∀ i : ι, ν.map (fun z : ι → ℂ ↦ z i) = standardComplexGaussian := by
    intro i
    have hreim := TauCeti.Probability.map_re_im_sub_eval_properComplexGaussianMeasure
      (0 : ι → ℂ) Matrix.PosDef.one.posSemidef i
    have hv : ((1 : ℝ) / 2).toNNReal = (1 / 2 : ℝ≥0) := by ext; simp
    simp only [Pi.zero_apply, Complex.zero_re, Complex.zero_im, sub_zero,
      Matrix.one_apply_eq, Complex.one_re, hv] at hreim
    have hpack : (fun z : ι → ℂ ↦ z i) =
        (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ∘
          (fun z : ι → ℂ ↦ ((z i).re, (z i).im)) := by
      funext z
      exact (Complex.re_add_im (z i)).symm
    rw [hpack, ← Measure.map_map (by fun_prop) (by fun_prop), hreim,
      ← standardComplexGaussian_eq_map_gaussianReal_prod]
  have hpi :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (measurable_pi_apply i).aemeasurable)).1 hind
  simp_rw [hm_eq] at hpi
  change ν.map id = _ at hpi
  rwa [Measure.map_id] at hpi

/-- Pushing `ProbabilityTheory.stdComplexGaussianMatrix n n` forward by the entry-extraction
map `X ↦ fun (ij : Fin n × Fin n) ↦ X ij.1 ij.2` yields the product measure
`Measure.pi (fun _ : Fin n × Fin n ↦ standardComplexGaussian)`. -/
theorem map_uncurry_stdComplexGaussianMatrix (n : ℕ) :
    (stdComplexGaussianMatrix n n).map
        (fun X : Matrix (Fin n) (Fin n) ℂ ↦ fun ij : Fin n × Fin n ↦ X ij.1 ij.2) =
      Measure.pi (fun _ : Fin n × Fin n ↦ standardComplexGaussian) := by
  let Φ_star : (Fin n × Fin n → ℂ) → (Fin n × Fin n → ℂ) := fun w ij ↦ star (w ij)
  have hcomp : (fun X : Matrix (Fin n) (Fin n) ℂ ↦ fun ij : Fin n × Fin n ↦ X ij.1 ij.2) =
      Φ_star ∘ (fun X : Matrix (Fin n) (Fin n) ℂ ↦ (Xᴴ).vec) := by
    funext X ⟨i, j⟩
    simp [Φ_star, Matrix.vec]
  have hvec_meas : Measurable (fun X : Matrix (Fin n) (Fin n) ℂ ↦ (Xᴴ).vec) :=
    Measurable.of_eval fun ⟨j, i⟩ ↦ continuous_star.measurable.comp Matrix.measurable_apply
  have hstar_meas : Measurable Φ_star :=
    Measurable.of_eval fun ij ↦ continuous_star.measurable.comp (measurable_pi_apply ij)
  rw [hcomp, ← Measure.map_map hstar_meas hvec_meas,
    map_vec_conjTranspose_stdComplexGaussianMatrix n n,
    properComplexGaussianMeasure_zero_one_eq_pi_standardComplexGaussian (Fin n × Fin n),
    Measure.pi_map_pi (fun _ ↦ continuous_star.measurable.aemeasurable)]
  simp only [standardComplexGaussian_map_star]

/-- The entries `(i, j)` of `ProbabilityTheory.stdComplexGaussianMatrix n n` are mutually
independent. -/
theorem iIndepFun_stdComplexGaussianMatrix (n : ℕ) :
    iIndepFun (fun (ij : Fin n × Fin n) (X : Matrix (Fin n) (Fin n) ℂ) ↦ X ij.1 ij.2)
      (stdComplexGaussianMatrix n n) := by
  have hm : ∀ ij : Fin n × Fin n,
      AEMeasurable (fun X : Matrix (Fin n) (Fin n) ℂ ↦ X ij.1 ij.2)
        (stdComplexGaussianMatrix n n) :=
    fun _ ↦ Matrix.measurable_apply.aemeasurable
  rw [iIndepFun_iff_map_fun_eq_pi_map hm, map_uncurry_stdComplexGaussianMatrix n]
  congr 1
  funext ij
  have heval : (fun X : Matrix (Fin n) (Fin n) ℂ ↦ X ij.1 ij.2) =
      Function.eval ij ∘
        (fun X : Matrix (Fin n) (Fin n) ℂ ↦ fun pq : Fin n × Fin n ↦ X pq.1 pq.2) := rfl
  rw [heval, ← Measure.map_map (measurable_pi_apply ij)
      (Measurable.of_eval fun _ ↦ Matrix.measurable_apply),
    map_uncurry_stdComplexGaussianMatrix n,
    (measurePreserving_eval (fun _ : Fin n × Fin n ↦ standardComplexGaussian) ij).map_eq]

/-- Each entry `X ↦ X i j` of `ProbabilityTheory.stdComplexGaussianMatrix n n` has law
`ProbabilityTheory.standardComplexGaussian`. -/
theorem hasLaw_apply_stdComplexGaussianMatrix (n : ℕ) (i j : Fin n) :
    HasLaw (fun X : Matrix (Fin n) (Fin n) ℂ ↦ X i j) standardComplexGaussian
      (stdComplexGaussianMatrix n n) := by
  refine ⟨Matrix.measurable_apply.aemeasurable, ?_⟩
  have heval : (fun X : Matrix (Fin n) (Fin n) ℂ ↦ X i j) =
      Function.eval (i, j) ∘
        (fun X : Matrix (Fin n) (Fin n) ℂ ↦ fun pq : Fin n × Fin n ↦ X pq.1 pq.2) := rfl
  rw [heval, ← Measure.map_map (measurable_pi_apply (i, j))
      (Measurable.of_eval fun _ ↦ Matrix.measurable_apply),
    map_uncurry_stdComplexGaussianMatrix n,
    (measurePreserving_eval (fun _ : Fin n × Fin n ↦ standardComplexGaussian) (i, j)).map_eq]

/-- The standard `n × n` proper complex Gaussian random matrix `stdComplexGaussianMatrix n n`
satisfies all Girko ensemble hypotheses with `D₀ = π⁻¹`, `c₀ = 1 / 2`, and
`D k = (k! : ℝ) + 2`. -/
theorem isGirkoEnsemble_stdComplexGaussianMatrix (n : ℕ) :
    IsGirkoEnsemble n Real.pi⁻¹ (1 / 2) (fun k : ℕ ↦ (k.factorial : ℝ) + 2)
      (stdComplexGaussianMatrix n n) id := by
  refine ⟨standardComplexGaussian, inferInstance, iIndepFun_stdComplexGaussianMatrix n,
    fun ij ↦ hasLaw_apply_stdComplexGaussianMatrix n ij.1 ij.2,
    hasBoundedComplexDensity_standardComplexGaussian,
    hasFourthMomentMatching_standardComplexGaussian n (by norm_num),
    hasUniformFiniteMoments_standardComplexGaussian⟩

/-- Concrete `2 × 2` non-vacuity witness showing joint satisfiability of `0 < n` and all Girko
ensemble hypotheses on `ProbabilityTheory.stdComplexGaussianMatrix 2 2`. -/
theorem exists_girkoEnsemble_witness :
    ∃ (n : ℕ) (D₀ c₀ : ℝ) (D : ℕ → ℝ),
      0 < n ∧ 0 < D₀ ∧ 0 < c₀ ∧
        HasBoundedComplexDensity standardComplexGaussian D₀ ∧
        HasFourthMomentMatching n c₀ standardComplexGaussian ∧
        HasUniformFiniteMoments D standardComplexGaussian ∧
        IsGirkoEnsemble n D₀ c₀ D (stdComplexGaussianMatrix n n) id :=
  ⟨2, Real.pi⁻¹, 1 / 2, fun k ↦ (k.factorial : ℝ) + 2, by norm_num, inv_pos.mpr Real.pi_pos,
    by norm_num, hasBoundedComplexDensity_standardComplexGaussian,
    hasFourthMomentMatching_standardComplexGaussian 2 (by norm_num),
    hasUniformFiniteMoments_standardComplexGaussian,
    isGirkoEnsemble_stdComplexGaussianMatrix 2⟩

end StandardComplexGaussianGirko

end ProbabilityTheory
