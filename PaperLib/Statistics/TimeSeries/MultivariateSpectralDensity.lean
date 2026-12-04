module

public import PaperLib.Probability.Process.SpectralRepresentation.SpectralDensity
public import PaperLib.Statistics.TimeSeries.Autocovariance
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Multivariate Weakly Stationary Time Series, Periodogram Matrix, and Spectral Density

This module develops the finite-sample and population frequency-domain framework for
discrete-time multivariate weakly stationary real processes
$X : \mathbb{Z} \to \Omega \to (\mathrm{Fin}\, p \to \mathbb{R})$ under standard Lean axioms:

1. **Multivariate weak stationarity and cross-autocovariance matrices
   (`IsMultivariateWeaklyStationary`, `crossAutocovMatrix`)**:
   each coordinate lies in $L^2(\mu)$, has time-invariant expectation, and has shift-invariant
   cross-covariance $\mathrm{Cov}_\mu(X_{t,i}, X_{s,j}) = \Gamma(t - s)_{i,j}$. We establish the
   lag-reversal transpose symmetry $\Gamma(-h) = \Gamma(h)^\top$, symmetry and positive
   semidefiniteness of $\Gamma(0)$, and coordinatewise univariate weak stationarity.
2. **Sample cross-autocovariance, finite Fourier transform, and periodogram matrix
   (`sampleCrossAutocovMatrix`, `finiteFourierTransform`, `periodogramMatrix`)**:
   establishes transpose symmetry $\widehat{\Gamma}_n(-h) = \widehat{\Gamma}_n(h)^\top$,
   vanishing for $|h| \ge n$, $2\pi$-periodicity and conjugate symmetry of the finite Fourier
   transform and periodogram matrix, Hermitian positive semidefiniteness of the periodogram
   matrix, and the exact finite-sample Fourier expansion
   $I_n(\omega) = (2\pi)^{-1} \sum_{|k| < n} \widehat{\Gamma}_n(k) e^{-i \omega k}$.
3. **Finite-sample DFT covariance matrix and exact expectation identity
   (`dftCovMatrix`, `integral_periodogramMatrix_eq_dftCovMatrix`)**:
   proves $2\pi$-periodicity, conjugate symmetry, Hermitian symmetry of the Bartlett-tapered
   population DFT covariance matrix, and the exact unbiasedness-up-to-Fejér-taper identity
   $\mathbb{E}[I_n(\lambda)] = \Sigma_n(\lambda)$ for every zero-mean multivariate weakly
   stationary process and sample size $n > 0$.
4. **Bridge to `PaperLib.ProbabilityTheory.discreteSpectralDensity` and nontriviality witness**:
   proves Hermitian symmetry and (under $\ell^1(\mathbb{Z})$ summability on a finite measure
   space) positive semidefiniteness of `discreteSpectralDensity` applied to the complexified
   cross-autocovariance sequence, together with an explicit two-dimensional zero-mean Rademacher
   stationary witness having $\Gamma(0) = I_2 \ne 0$.

## Main declarations

* `ProbabilityTheory.IsMultivariateWeaklyStationary`,
  `ProbabilityTheory.isMultivariateWeaklyStationary_def`,
  `ProbabilityTheory.isMultivariateWeaklyStationary_iff`,
  `ProbabilityTheory.IsMultivariateWeaklyStationary.isWeaklyStationary_coord`,
  `ProbabilityTheory.IsMultivariateWeaklyStationary.memLp_coord`,
  `ProbabilityTheory.IsMultivariateWeaklyStationary.integral_coord_eq`,
  `ProbabilityTheory.IsMultivariateWeaklyStationary.cov_coord_eq`.
* `ProbabilityTheory.crossAutocovMatrix`,
  `ProbabilityTheory.crossAutocovMatrix_def`,
  `ProbabilityTheory.crossAutocovMatrix_apply`,
  `ProbabilityTheory.crossAutocovMatrix_neg_eq_transpose`,
  `ProbabilityTheory.crossAutocovMatrix_zero_isSymm`,
  `ProbabilityTheory.crossAutocovMatrix_zero_posSemidef`.
* `ProbabilityTheory.sampleCrossAutocovMatrix`,
  `ProbabilityTheory.sampleCrossAutocovMatrix_def`,
  `ProbabilityTheory.sampleCrossAutocovMatrix_apply`,
  `ProbabilityTheory.sampleCrossAutocovMatrix_neg_eq_transpose`,
  `ProbabilityTheory.sampleCrossAutocovMatrix_eq_zero_of_le_natAbs`.
* `ProbabilityTheory.finiteFourierTransform`,
  `ProbabilityTheory.finiteFourierTransform_def`,
  `ProbabilityTheory.finiteFourierTransform_apply`,
  `ProbabilityTheory.finiteFourierTransform_periodic`,
  `ProbabilityTheory.finiteFourierTransform_neg_eq_conj`.
* `ProbabilityTheory.periodogramMatrix`,
  `ProbabilityTheory.periodogramMatrix_def`,
  `ProbabilityTheory.periodogramMatrix_apply`,
  `ProbabilityTheory.periodogramMatrix_isHermitian`,
  `ProbabilityTheory.periodogramMatrix_posSemidef`,
  `ProbabilityTheory.periodogramMatrix_periodic`,
  `ProbabilityTheory.periodogramMatrix_neg_eq_conj`,
  `ProbabilityTheory.periodogramMatrix_eq_sum_sampleCrossAutocovMatrix`.
* `ProbabilityTheory.dftCovMatrix`,
  `ProbabilityTheory.dftCovMatrix_def`,
  `ProbabilityTheory.dftCovMatrix_apply`,
  `ProbabilityTheory.dftCovMatrix_periodic`,
  `ProbabilityTheory.dftCovMatrix_isHermitian`,
  `ProbabilityTheory.dftCovMatrix_neg_eq_conj`.
* `ProbabilityTheory.integral_sampleCrossAutocovMatrix`,
  `ProbabilityTheory.integral_periodogramMatrix_eq_dftCovMatrix`.
* `ProbabilityTheory.isHermitian_discreteSpectralDensity_crossAutocov`,
  `ProbabilityTheory.posSemidef_discreteSpectralDensity_crossAutocov`,
  `ProbabilityTheory.exists_nontrivial_isMultivariateWeaklyStationary_two_dim`.
-/

public section

open Complex ComplexConjugate Finset MeasureTheory
open scoped ComplexOrder ENNReal Matrix

namespace ProbabilityTheory

/-! ### Multivariate weak stationarity and cross-autocovariance matrices -/

section MultivariateStationarity

variable {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}

/-- A discrete-time $\mathbb{R}^p$-valued stochastic process
$X : \mathbb{Z} \to \Omega \to (\mathrm{Fin}\, p \to \mathbb{R})$ is multivariate weakly
stationary with respect to a measure $\mu$ if every coordinate $X_{t,i}$ lies in $L^2(\mu)$, has
time-invariant expectation $\int X_{t,i}\, d\mu = \int X_{0,i}\, d\mu$, and satisfies
$\mathrm{Cov}_\mu(X_{t,i}, X_{s,j}) = \mathrm{Cov}_\mu(X_{t - s, i}, X_{0, j})$ for all
$t, s \in \mathbb{Z}$ and $i, j \in \mathrm{Fin}\, p$. -/
def IsMultivariateWeaklyStationary (X : ℤ → Ω → (Fin p → ℝ)) (μ : Measure Ω) : Prop :=
  (∀ (t : ℤ) (i : Fin p), MemLp (fun ω ↦ X t ω i) 2 μ) ∧
    (∀ (t : ℤ) (i : Fin p), ∫ ω, X t ω i ∂μ = ∫ ω, X 0 ω i ∂μ) ∧
    (∀ (t s : ℤ) (i j : Fin p),
      cov[fun ω ↦ X t ω i, fun ω ↦ X s ω j; μ] =
        cov[fun ω ↦ X (t - s) ω i, fun ω ↦ X 0 ω j; μ])

/-- Definitional equality for `ProbabilityTheory.IsMultivariateWeaklyStationary`. -/
theorem isMultivariateWeaklyStationary_def (X : ℤ → Ω → (Fin p → ℝ)) (μ : Measure Ω) :
    IsMultivariateWeaklyStationary X μ =
      ((∀ (t : ℤ) (i : Fin p), MemLp (fun ω ↦ X t ω i) 2 μ) ∧
        (∀ (t : ℤ) (i : Fin p), ∫ ω, X t ω i ∂μ = ∫ ω, X 0 ω i ∂μ) ∧
        (∀ (t s : ℤ) (i j : Fin p),
          cov[fun ω ↦ X t ω i, fun ω ↦ X s ω j; μ] =
            cov[fun ω ↦ X (t - s) ω i, fun ω ↦ X 0 ω j; μ])) := by rfl

/-- Unfolding equivalence characterizing `ProbabilityTheory.IsMultivariateWeaklyStationary`. -/
@[simp, grind =]
theorem isMultivariateWeaklyStationary_iff {X : ℤ → Ω → (Fin p → ℝ)} {μ : Measure Ω} :
    IsMultivariateWeaklyStationary X μ ↔
      (∀ (t : ℤ) (i : Fin p), MemLp (fun ω ↦ X t ω i) 2 μ) ∧
        (∀ (t : ℤ) (i : Fin p), ∫ ω, X t ω i ∂μ = ∫ ω, X 0 ω i ∂μ) ∧
        (∀ (t s : ℤ) (i j : Fin p),
          cov[fun ω ↦ X t ω i, fun ω ↦ X s ω j; μ] =
            cov[fun ω ↦ X (t - s) ω i, fun ω ↦ X 0 ω j; μ]) := Iff.rfl

/-- Every coordinate of a multivariate weakly stationary process belongs to $L^2(\mu)$. -/
theorem IsMultivariateWeaklyStationary.memLp_coord {X : ℤ → Ω → (Fin p → ℝ)} {μ : Measure Ω}
    (hX : IsMultivariateWeaklyStationary X μ) (t : ℤ) (i : Fin p) :
    MemLp (fun ω ↦ X t ω i) 2 μ :=
  hX.1 t i

/-- Every coordinate of a multivariate weakly stationary process has constant expectation. -/
theorem IsMultivariateWeaklyStationary.integral_coord_eq {X : ℤ → Ω → (Fin p → ℝ)} {μ : Measure Ω}
    (hX : IsMultivariateWeaklyStationary X μ) (t : ℤ) (i : Fin p) :
    ∫ ω, X t ω i ∂μ = ∫ ω, X 0 ω i ∂μ :=
  hX.2.1 t i

/-- Shift invariance of cross-covariances for a multivariate weakly stationary process. -/
theorem IsMultivariateWeaklyStationary.cov_coord_eq {X : ℤ → Ω → (Fin p → ℝ)} {μ : Measure Ω}
    (hX : IsMultivariateWeaklyStationary X μ) (t s : ℤ) (i j : Fin p) :
    cov[fun ω ↦ X t ω i, fun ω ↦ X s ω j; μ] =
      cov[fun ω ↦ X (t - s) ω i, fun ω ↦ X 0 ω j; μ] :=
  hX.2.2 t s i j

/-- Each coordinate process $t \mapsto X_{t, i}$ of a multivariate weakly stationary process is
univariate weakly stationary. -/
theorem IsMultivariateWeaklyStationary.isWeaklyStationary_coord {X : ℤ → Ω → (Fin p → ℝ)}
    {μ : Measure Ω} (hX : IsMultivariateWeaklyStationary X μ) (i : Fin p) :
    IsWeaklyStationary (fun t ω ↦ X t ω i) μ := by
  rw [isWeaklyStationary_iff]
  exact ⟨fun t ↦ hX.memLp_coord t i, fun t ↦ hX.integral_coord_eq t i,
    fun t s ↦ hX.cov_coord_eq t s i i⟩

/-- The lag-$h$ cross-autocovariance matrix
$\Gamma(h)_{i, j} = \mathrm{Cov}_\mu(X_{h, i}, X_{0, j})$ of a discrete-time $\mathbb{R}^p$-valued
process $X : \mathbb{Z} \to \Omega \to (\mathrm{Fin}\, p \to \mathbb{R})$. -/
noncomputable def crossAutocovMatrix (X : ℤ → Ω → (Fin p → ℝ)) (μ : Measure Ω) (h : ℤ) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ cov[fun ω ↦ X h ω i, fun ω ↦ X 0 ω j; μ]

/-- Definitional equality for `ProbabilityTheory.crossAutocovMatrix`. -/
theorem crossAutocovMatrix_def (X : ℤ → Ω → (Fin p → ℝ)) (μ : Measure Ω) (h : ℤ) :
    crossAutocovMatrix X μ h =
      Matrix.of fun i j ↦ cov[fun ω ↦ X h ω i, fun ω ↦ X 0 ω j; μ] := by rfl

/-- Entrywise evaluation of `ProbabilityTheory.crossAutocovMatrix`. -/
@[simp, grind =]
theorem crossAutocovMatrix_apply (X : ℤ → Ω → (Fin p → ℝ)) (μ : Measure Ω) (h : ℤ) (i j : Fin p) :
    crossAutocovMatrix X μ h i j = cov[fun ω ↦ X h ω i, fun ω ↦ X 0 ω j; μ] := by rfl

/-- For a multivariate weakly stationary process,
$\mathrm{Cov}_\mu(X_{t, i}, X_{s, j}) = \Gamma(t - s)_{i, j}$. -/
theorem IsMultivariateWeaklyStationary.cov_eq_crossAutocovMatrix {X : ℤ → Ω → (Fin p → ℝ)}
    {μ : Measure Ω} (hX : IsMultivariateWeaklyStationary X μ) (t s : ℤ) (i j : Fin p) :
    cov[fun ω ↦ X t ω i, fun ω ↦ X s ω j; μ] = crossAutocovMatrix X μ (t - s) i j :=
  hX.cov_coord_eq t s i j

/-- Lag-reversal transpose symmetry $\Gamma(-h) = \Gamma(h)^\top$ for a multivariate weakly
stationary process. -/
theorem crossAutocovMatrix_neg_eq_transpose {X : ℤ → Ω → (Fin p → ℝ)} {μ : Measure Ω}
    (hX : IsMultivariateWeaklyStationary X μ) (h : ℤ) :
    crossAutocovMatrix X μ (-h) = (crossAutocovMatrix X μ h)ᵀ := by
  ext i j
  calc crossAutocovMatrix X μ (-h) i j
      = crossAutocovMatrix X μ (0 - h) i j := by rw [zero_sub]
    _ = cov[fun ω ↦ X 0 ω i, fun ω ↦ X h ω j; μ] := (hX.cov_eq_crossAutocovMatrix 0 h i j).symm
    _ = cov[fun ω ↦ X h ω j, fun ω ↦ X 0 ω i; μ] := covariance_comm _ _
    _ = (crossAutocovMatrix X μ h)ᵀ i j := rfl

/-- The lag-$0$ cross-autocovariance matrix $\Gamma(0)$ is symmetric. -/
theorem crossAutocovMatrix_zero_isSymm (X : ℤ → Ω → (Fin p → ℝ)) (μ : Measure Ω) :
    (crossAutocovMatrix X μ 0).IsSymm := by
  ext i j
  exact covariance_comm _ _

/-- The lag-$0$ cross-autocovariance matrix $\Gamma(0)$ of an $L^2(\mu)$ vector at time $0$ on a
finite measure space is positive semidefinite. -/
theorem crossAutocovMatrix_zero_posSemidef {X : ℤ → Ω → (Fin p → ℝ)} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hX : ∀ i : Fin p, MemLp (fun ω ↦ X 0 ω i) 2 μ) :
    (crossAutocovMatrix X μ 0).PosSemidef := by
  have hherm : (crossAutocovMatrix X μ 0).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, crossAutocovMatrix_apply]
    exact covariance_comm _ _
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x ↦ ?_
  have hquad :
      star x ⬝ᵥ (crossAutocovMatrix X μ 0 *ᵥ x) =
        Var[∑ i : Fin p, fun ω ↦ x i * X 0 ω i; μ] := by
    rw [variance_sum (fun i ↦ (hX i).const_mul (x i))]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right, crossAutocovMatrix_apply]
    ring
  rw [hquad]
  exact variance_nonneg _ _

end MultivariateStationarity

/-! ### Sample cross-autocovariance, finite Fourier transform, and periodogram matrix -/

section SampleSpectrum

/-- The uncentered lag-$h$ sample cross-autocovariance matrix
$\widehat{\Gamma}_n(h)_{i, j} = n^{-1} \sum_{t - s = h} X_{t, i} X_{s, j}$ of a finite
$\mathbb{R}^p$-valued sample $X : \mathrm{Fin}\, n \to (\mathrm{Fin}\, p \to \mathbb{R})$. -/
noncomputable def sampleCrossAutocovMatrix {n p : ℕ} (X : Fin n → (Fin p → ℝ)) (h : ℤ) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦
    (n : ℝ)⁻¹ * ∑ q ∈ (Finset.univ ×ˢ Finset.univ).filter
      (fun q : Fin n × Fin n ↦ (q.1 : ℤ) - (q.2 : ℤ) = h), X q.1 i * X q.2 j

/-- Definitional equality for `ProbabilityTheory.sampleCrossAutocovMatrix`. -/
theorem sampleCrossAutocovMatrix_def {n p : ℕ} (X : Fin n → (Fin p → ℝ)) (h : ℤ) :
    sampleCrossAutocovMatrix X h =
      Matrix.of fun i j ↦
        (n : ℝ)⁻¹ * ∑ q ∈ (Finset.univ ×ˢ Finset.univ).filter
          (fun q : Fin n × Fin n ↦ (q.1 : ℤ) - (q.2 : ℤ) = h), X q.1 i * X q.2 j := by rfl

/-- Entrywise evaluation of `ProbabilityTheory.sampleCrossAutocovMatrix`. -/
@[simp, grind =]
theorem sampleCrossAutocovMatrix_apply {n p : ℕ} (X : Fin n → (Fin p → ℝ)) (h : ℤ)
    (i j : Fin p) :
    sampleCrossAutocovMatrix X h i j =
      (n : ℝ)⁻¹ * ∑ q ∈ (Finset.univ ×ˢ Finset.univ).filter
        (fun q : Fin n × Fin n ↦ (q.1 : ℤ) - (q.2 : ℤ) = h), X q.1 i * X q.2 j := by rfl

/-- Lag-reversal transpose symmetry $\widehat{\Gamma}_n(-h) = \widehat{\Gamma}_n(h)^\top$. -/
theorem sampleCrossAutocovMatrix_neg_eq_transpose {n p : ℕ} (X : Fin n → (Fin p → ℝ)) (h : ℤ) :
    sampleCrossAutocovMatrix X (-h) = (sampleCrossAutocovMatrix X h)ᵀ := by
  ext i j
  simp only [sampleCrossAutocovMatrix_apply, Matrix.transpose_apply]
  congr 1
  refine Finset.sum_bij (fun q _ ↦ q.swap) (fun q hq ↦ ?_)
    (fun a _ b _ hab ↦ Prod.swap_injective hab)
    (fun q hq ↦ ⟨q.swap, ?_, Prod.swap_swap q⟩)
    (fun q _ ↦ by simp only [Prod.fst_swap, Prod.snd_swap]; exact mul_comm _ _)
  · simp only [mem_filter, mem_product, mem_univ, true_and, Prod.fst_swap, Prod.snd_swap] at hq ⊢
    omega
  · simp only [mem_filter, mem_product, mem_univ, true_and, Prod.fst_swap, Prod.snd_swap] at hq ⊢
    omega

/-- The sample cross-autocovariance matrix vanishes for lags satisfying $n \le |h|$. -/
theorem sampleCrossAutocovMatrix_eq_zero_of_le_natAbs {n p : ℕ} (X : Fin n → (Fin p → ℝ))
    {h : ℤ} (hh : n ≤ h.natAbs) :
    sampleCrossAutocovMatrix X h = 0 := by
  ext i j
  simp only [sampleCrossAutocovMatrix_apply, Matrix.zero_apply]
  have hfilter :
      (Finset.univ ×ˢ Finset.univ).filter
        (fun q : Fin n × Fin n ↦ (q.1 : ℤ) - (q.2 : ℤ) = h) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro q _ hsub
    have hq1 : q.1.1 < n := q.1.isLt
    have hq2 : q.2.1 < n := q.2.isLt
    omega
  rw [hfilter, Finset.sum_empty, mul_zero]

/-- The finite Fourier transform (discrete Fourier transform with $1$-indexed time)
$Z_n(\omega)_i = (2\pi n)^{-1/2} \sum_{t = 0}^{n - 1} X_{t, i} e^{-i \omega (t + 1)}$ of a finite
$\mathbb{R}^p$-valued sample $X : \mathrm{Fin}\, n \to (\mathrm{Fin}\, p \to \mathbb{R})$. -/
noncomputable def finiteFourierTransform {n p : ℕ} (X : Fin n → (Fin p → ℝ)) (ω : ℝ) :
    Fin p → ℂ :=
  fun i ↦
    (Real.sqrt (2 * Real.pi * (n : ℝ)) : ℂ)⁻¹ *
      ∑ t : Fin n, (X t i : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * ((t.1 + 1 : ℕ) : ℂ))

/-- Definitional equality for `ProbabilityTheory.finiteFourierTransform`. -/
theorem finiteFourierTransform_def {n p : ℕ} (X : Fin n → (Fin p → ℝ)) (ω : ℝ) :
    finiteFourierTransform X ω =
      fun i ↦
        (Real.sqrt (2 * Real.pi * (n : ℝ)) : ℂ)⁻¹ *
          ∑ t : Fin n,
            (X t i : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * ((t.1 + 1 : ℕ) : ℂ)) := by rfl

/-- Coordinatewise evaluation of `ProbabilityTheory.finiteFourierTransform`. -/
@[simp, grind =]
theorem finiteFourierTransform_apply {n p : ℕ} (X : Fin n → (Fin p → ℝ)) (ω : ℝ) (i : Fin p) :
    finiteFourierTransform X ω i =
      (Real.sqrt (2 * Real.pi * (n : ℝ)) : ℂ)⁻¹ *
        ∑ t : Fin n,
          (X t i : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * ((t.1 + 1 : ℕ) : ℂ)) := by rfl

private theorem exp_neg_I_add_two_pi (ω : ℝ) (k : ℤ) :
    Complex.exp (-Complex.I * ((ω + 2 * Real.pi : ℝ) : ℂ) * (k : ℂ)) =
      Complex.exp (-Complex.I * (ω : ℂ) * (k : ℂ)) := by
  have hsplit : -Complex.I * ((ω + 2 * Real.pi : ℝ) : ℂ) * (k : ℂ) =
      (-Complex.I * (ω : ℂ) * (k : ℂ)) + ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I (-k), mul_one]

private theorem conj_exp_neg_I_mul_int (ω : ℝ) (k : ℤ) :
    starRingEnd ℂ (Complex.exp (-Complex.I * (ω : ℂ) * (k : ℂ))) =
      Complex.exp (-Complex.I * ((-ω : ℝ) : ℂ) * (k : ℂ)) := by
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_neg, conj_I, conj_ofReal, map_intCast]
  push_cast
  ring

/-- The finite Fourier transform is $2\pi$-periodic in the angular frequency $\omega$. -/
theorem finiteFourierTransform_periodic {n p : ℕ} (X : Fin n → (Fin p → ℝ)) :
    Function.Periodic (finiteFourierTransform X) (2 * Real.pi) := by
  intro ω
  ext i
  simp only [finiteFourierTransform_apply]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  congr 1
  simpa using exp_neg_I_add_two_pi ω (t.1 + 1 : ℕ)

/-- Conjugate symmetry of the finite Fourier transform:
$Z_n(-\omega) = \overline{Z_n(\omega)}$. -/
theorem finiteFourierTransform_neg_eq_conj {n p : ℕ} (X : Fin n → (Fin p → ℝ)) (ω : ℝ) :
    finiteFourierTransform X (-ω) = fun i ↦ starRingEnd ℂ (finiteFourierTransform X ω i) := by
  ext i
  simp only [finiteFourierTransform_apply, map_mul, map_inv₀, conj_ofReal, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  congr 1
  simpa using (conj_exp_neg_I_mul_int ω (t.1 + 1 : ℕ)).symm

/-- The multivariate periodogram matrix $I_n(\omega) = Z_n(\omega) Z_n(\omega)^H$ of a finite
$\mathbb{R}^p$-valued sample $X : \mathrm{Fin}\, n \to (\mathrm{Fin}\, p \to \mathbb{R})$. -/
noncomputable def periodogramMatrix {n p : ℕ} (X : Fin n → (Fin p → ℝ)) (ω : ℝ) :
    Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun i j ↦
    finiteFourierTransform X ω i * starRingEnd ℂ (finiteFourierTransform X ω j)

/-- Definitional equality for `ProbabilityTheory.periodogramMatrix`. -/
theorem periodogramMatrix_def {n p : ℕ} (X : Fin n → (Fin p → ℝ)) (ω : ℝ) :
    periodogramMatrix X ω =
      Matrix.of fun i j ↦
        finiteFourierTransform X ω i * starRingEnd ℂ (finiteFourierTransform X ω j) := by rfl

/-- Entrywise evaluation of `ProbabilityTheory.periodogramMatrix`. -/
@[simp, grind =]
theorem periodogramMatrix_apply {n p : ℕ} (X : Fin n → (Fin p → ℝ)) (ω : ℝ) (i j : Fin p) :
    periodogramMatrix X ω i j =
      finiteFourierTransform X ω i * starRingEnd ℂ (finiteFourierTransform X ω j) := by rfl

/-- The periodogram matrix $I_n(\omega)$ is Hermitian at every angular frequency $\omega$. -/
theorem periodogramMatrix_isHermitian {n p : ℕ} (X : Fin n → (Fin p → ℝ)) (ω : ℝ) :
    (periodogramMatrix X ω).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, RCLike.star_def, periodogramMatrix_apply, map_mul,
    conj_conj, mul_comm]

/-- The periodogram matrix $I_n(\omega)$ is positive semidefinite at every angular frequency
$\omega$. -/
theorem periodogramMatrix_posSemidef {n p : ℕ} (X : Fin n → (Fin p → ℝ)) (ω : ℝ) :
    (periodogramMatrix X ω).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (periodogramMatrix_isHermitian X ω)
    fun v ↦ ?_
  set z : Fin p → ℂ := finiteFourierTransform X ω
  set s : ℂ := ∑ i : Fin p, starRingEnd ℂ (v i) * z i
  have hquad : star v ⬝ᵥ (periodogramMatrix X ω *ᵥ v) = s * starRingEnd ℂ s := by
    have hconj : starRingEnd ℂ s = ∑ j : Fin p, v j * starRingEnd ℂ (z j) := by
      simp only [s, map_sum, map_mul, conj_conj]
    rw [hconj, Finset.sum_mul]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, periodogramMatrix_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hquad, Complex.mul_conj]
  exact Complex.zero_le_real.mpr (Complex.normSq_nonneg s)

/-- The periodogram matrix is $2\pi$-periodic in the angular frequency $\omega$. -/
theorem periodogramMatrix_periodic {n p : ℕ} (X : Fin n → (Fin p → ℝ)) :
    Function.Periodic (periodogramMatrix X) (2 * Real.pi) := by
  intro ω
  ext i j
  simp only [periodogramMatrix_apply, finiteFourierTransform_periodic X ω]

/-- Conjugate symmetry of the periodogram matrix:
$I_n(-\omega) = \overline{I_n(\omega)}$. -/
theorem periodogramMatrix_neg_eq_conj {n p : ℕ} (X : Fin n → (Fin p → ℝ)) (ω : ℝ) :
    periodogramMatrix X (-ω) = (periodogramMatrix X ω).map (starRingEnd ℂ) := by
  ext i j
  simp only [periodogramMatrix_apply, Matrix.map_apply, finiteFourierTransform_neg_eq_conj,
    map_mul]

/-- Exact finite-sample Fourier expansion of the periodogram matrix in terms of the sample
cross-autocovariance matrices:
$I_n(\omega)_{i, j} = (2\pi)^{-1} \sum_{k = -(n - 1)}^{n - 1} \widehat{\Gamma}_n(k)_{i, j}
e^{-i \omega k}$. -/
theorem periodogramMatrix_eq_sum_sampleCrossAutocovMatrix {n p : ℕ} (X : Fin n → (Fin p → ℝ))
    (ω : ℝ) (i j : Fin p) :
    periodogramMatrix X ω i j =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∑ k ∈ Finset.Icc (-(n - 1 : ℤ)) (n - 1 : ℤ),
          (sampleCrossAutocovMatrix X k i j : ℂ) *
            Complex.exp (-Complex.I * (ω : ℂ) * (k : ℂ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [periodogramMatrix_apply, finiteFourierTransform_apply]
  · have hnonneg : 0 ≤ 2 * Real.pi * (n : ℝ) := by positivity
    have hsqrt_sq :
        (Real.sqrt (2 * Real.pi * (n : ℝ)) : ℂ)⁻¹ * (Real.sqrt (2 * Real.pi * (n : ℝ)) : ℂ)⁻¹ =
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((n : ℝ) : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hnonneg, Complex.ofReal_mul,
        mul_inv]
    have hpair :
        periodogramMatrix X ω i j =
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((n : ℝ) : ℂ)⁻¹ *
            ∑ q ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)),
              ((X q.1 i * X q.2 j : ℝ) : ℂ) *
                Complex.exp (-Complex.I * (ω : ℂ) * (((q.1 : ℤ) - (q.2 : ℤ) : ℤ) : ℂ)) := by
      simp only [periodogramMatrix_apply, finiteFourierTransform_apply, map_mul, map_inv₀,
        conj_ofReal, map_sum]
      calc (Real.sqrt (2 * Real.pi * (n : ℝ)) : ℂ)⁻¹ *
              (∑ t : Fin n,
                (X t i : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * ((t.1 + 1 : ℕ) : ℂ))) *
              ((Real.sqrt (2 * Real.pi * (n : ℝ)) : ℂ)⁻¹ *
                ∑ s : Fin n,
                  (X s j : ℂ) *
                    starRingEnd ℂ (Complex.exp (-Complex.I * (ω : ℂ) * ((s.1 + 1 : ℕ) : ℂ))))
          = ((Real.sqrt (2 * Real.pi * (n : ℝ)) : ℂ)⁻¹ *
              (Real.sqrt (2 * Real.pi * (n : ℝ)) : ℂ)⁻¹) *
              ((∑ t : Fin n,
                  (X t i : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * ((t.1 + 1 : ℕ) : ℂ))) *
                (∑ s : Fin n,
                  (X s j : ℂ) *
                    starRingEnd ℂ
                      (Complex.exp (-Complex.I * (ω : ℂ) * ((s.1 + 1 : ℕ) : ℂ))))) := by ring
        _ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((n : ℝ) : ℂ)⁻¹ *
              ∑ q ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)),
                ((X q.1 i * X q.2 j : ℝ) : ℂ) *
                  Complex.exp (-Complex.I * (ω : ℂ) * (((q.1 : ℤ) - (q.2 : ℤ) : ℤ) : ℂ)) := by
          rw [hsqrt_sq, Finset.sum_mul_sum, ← Finset.sum_product']
          congr 1
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          have hconj_s :
              starRingEnd ℂ (Complex.exp (-Complex.I * (ω : ℂ) * ((q.2.1 + 1 : ℕ) : ℂ))) =
                Complex.exp (Complex.I * (ω : ℂ) * ((q.2.1 + 1 : ℕ) : ℂ)) := by
            rw [← Complex.exp_conj]
            congr 1
            simp only [map_mul, map_neg, conj_I, conj_ofReal, map_natCast]
            ring
          rw [hconj_s]
          have hexp :
              Complex.exp (-Complex.I * (ω : ℂ) * ((q.1.1 + 1 : ℕ) : ℂ)) *
                  Complex.exp (Complex.I * (ω : ℂ) * ((q.2.1 + 1 : ℕ) : ℂ)) =
                Complex.exp (-Complex.I * (ω : ℂ) * (((q.1 : ℤ) - (q.2 : ℤ) : ℤ) : ℂ)) := by
            rw [← Complex.exp_add]
            congr 1
            push_cast
            ring
          rw [Complex.ofReal_mul]
          calc (X q.1 i : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * ((q.1.1 + 1 : ℕ) : ℂ)) *
                  ((X q.2 j : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * ((q.2.1 + 1 : ℕ) : ℂ)))
              = (X q.1 i : ℂ) * (X q.2 j : ℂ) *
                  (Complex.exp (-Complex.I * (ω : ℂ) * ((q.1.1 + 1 : ℕ) : ℂ)) *
                    Complex.exp (Complex.I * (ω : ℂ) * ((q.2.1 + 1 : ℕ) : ℂ))) := by ring
            _ = (X q.1 i : ℂ) * (X q.2 j : ℂ) *
                  Complex.exp (-Complex.I * (ω : ℂ) * (((q.1 : ℤ) - (q.2 : ℤ) : ℤ) : ℂ)) := by
              rw [hexp]
    rw [hpair]
    have hmaps :
        ∀ q ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)),
          (q.1 : ℤ) - (q.2 : ℤ) ∈ Finset.Icc (-(n - 1 : ℤ)) (n - 1 : ℤ) := by
      intro q _
      have hq1 : q.1.1 < n := q.1.isLt
      have hq2 : q.2.1 < n := q.2.isLt
      simp only [mem_Icc]
      omega
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun q : Fin n × Fin n ↦ (q.1 : ℤ) - (q.2 : ℤ)) hmaps, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [sampleCrossAutocovMatrix_apply, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_natCast, Complex.ofReal_sum]
    rw [mul_assoc ((n : ℂ)⁻¹), Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hk : (q.1 : ℤ) - (q.2 : ℤ) = k := (Finset.mem_filter.mp hq).2
    rw [hk]

end SampleSpectrum

/-! ### Finite-sample DFT covariance matrix and expectation of the periodogram -/

section DftCovariance

/-- The finite-sample Bartlett-tapered population DFT covariance matrix
$\Sigma_n(\omega)_{i, j} = (2\pi)^{-1} \sum_{k = -(n - 1)}^{n - 1}
(1 - |k| / n) \Gamma(k)_{i, j} e^{-i \omega k}$. -/
noncomputable def dftCovMatrix {p : ℕ} (Γ : ℤ → Matrix (Fin p) (Fin p) ℝ) (n : ℕ) (ω : ℝ) :
    Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun i j ↦
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∑ k ∈ Finset.Icc (-(n - 1 : ℤ)) (n - 1 : ℤ),
        (((1 - (k.natAbs : ℝ) / (n : ℝ)) * Γ k i j : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (ω : ℂ) * (k : ℂ))

/-- Definitional equality for `ProbabilityTheory.dftCovMatrix`. -/
theorem dftCovMatrix_def {p : ℕ} (Γ : ℤ → Matrix (Fin p) (Fin p) ℝ) (n : ℕ) (ω : ℝ) :
    dftCovMatrix Γ n ω =
      Matrix.of fun i j ↦
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∑ k ∈ Finset.Icc (-(n - 1 : ℤ)) (n - 1 : ℤ),
            (((1 - (k.natAbs : ℝ) / (n : ℝ)) * Γ k i j : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (ω : ℂ) * (k : ℂ)) := by rfl

/-- Entrywise evaluation of `ProbabilityTheory.dftCovMatrix`. -/
@[simp, grind =]
theorem dftCovMatrix_apply {p : ℕ} (Γ : ℤ → Matrix (Fin p) (Fin p) ℝ) (n : ℕ) (ω : ℝ)
    (i j : Fin p) :
    dftCovMatrix Γ n ω i j =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∑ k ∈ Finset.Icc (-(n - 1 : ℤ)) (n - 1 : ℤ),
          (((1 - (k.natAbs : ℝ) / (n : ℝ)) * Γ k i j : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (ω : ℂ) * (k : ℂ)) := by rfl

/-- The finite-sample DFT covariance matrix is $2\pi$-periodic in the angular frequency $\omega$. -/
theorem dftCovMatrix_periodic {p : ℕ} (Γ : ℤ → Matrix (Fin p) (Fin p) ℝ) (n : ℕ) :
    Function.Periodic (dftCovMatrix Γ n) (2 * Real.pi) := by
  intro ω
  ext i j
  simp only [dftCovMatrix_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [exp_neg_I_add_two_pi]

/-- Conjugate symmetry of the finite-sample DFT covariance matrix:
$\Sigma_n(-\omega) = \overline{\Sigma_n(\omega)}$. -/
theorem dftCovMatrix_neg_eq_conj {p : ℕ} (Γ : ℤ → Matrix (Fin p) (Fin p) ℝ) (n : ℕ) (ω : ℝ) :
    dftCovMatrix Γ n (-ω) = (dftCovMatrix Γ n ω).map (starRingEnd ℂ) := by
  ext i j
  simp only [dftCovMatrix_apply, Matrix.map_apply, map_mul, map_inv₀, conj_ofReal, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [conj_exp_neg_I_mul_int]

/-- When the lag sequence satisfies $\Gamma(-k) = \Gamma(k)^\top$, the finite-sample DFT
covariance matrix $\Sigma_n(\omega)$ is Hermitian at every angular frequency $\omega$. -/
theorem dftCovMatrix_isHermitian {p : ℕ} {Γ : ℤ → Matrix (Fin p) (Fin p) ℝ}
    (hΓ : ∀ k : ℤ, Γ (-k) = (Γ k)ᵀ) (n : ℕ) (ω : ℝ) :
    (dftCovMatrix Γ n ω).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, RCLike.star_def, dftCovMatrix_apply, map_mul, map_inv₀,
    conj_ofReal, map_sum]
  congr 1
  refine Finset.sum_bij (fun k _ ↦ -k) (fun k hk ↦ ?_)
    (fun a _ b _ hab ↦ neg_injective hab)
    (fun k hk ↦ ⟨-k, ?_, neg_neg k⟩)
    (fun k _ ↦ ?_)
  · simp only [mem_Icc] at hk ⊢
    omega
  · simp only [mem_Icc] at hk ⊢
    omega
  · have hΓk : Γ (-k) i j = Γ k j i := by
      rw [hΓ k, Matrix.transpose_apply]
    rw [hΓk, Int.natAbs_neg, conj_exp_neg_I_mul_int]
    congr 2
    push_cast
    ring

private lemma card_fin_filter_sub_eq (n : ℕ) (k : ℤ) :
    ((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter
      (fun q : Fin n × Fin n ↦ (q.1 : ℤ) - (q.2 : ℤ) = k)).card = n - k.natAbs := by
  by_cases hle : n ≤ k.natAbs
  · have hemp :
        (Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter
          (fun q : Fin n × Fin n ↦ (q.1 : ℤ) - (q.2 : ℤ) = k) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro q _ hsub
      have hq1 : q.1.1 < n := q.1.isLt
      have hq2 : q.2.1 < n := q.2.isLt
      omega
    rw [hemp, Finset.card_empty, Nat.sub_eq_zero_of_le hle]
  · push Not at hle
    rw [← Finset.card_range (n - k.natAbs)]
    by_cases hk : 0 ≤ k
    · refine Finset.card_bij (fun q _ ↦ q.2.1) (fun q hq ↦ ?_) (fun a ha b hb hab ↦ ?_)
        (fun b hb ↦ ?_)
      · simp only [mem_filter, mem_product, mem_univ, true_and] at hq
        have hq1 : q.1.1 < n := q.1.isLt
        rw [Finset.mem_range]
        omega
      · simp only [mem_filter, mem_product, mem_univ, true_and] at ha hb
        ext
        · omega
        · exact hab
      · rw [Finset.mem_range] at hb
        refine ⟨(⟨b + k.natAbs, by omega⟩, ⟨b, by omega⟩), ?_, rfl⟩
        simp only [mem_filter, mem_product, mem_univ, true_and]
        omega
    · refine Finset.card_bij (fun q _ ↦ q.1.1) (fun q hq ↦ ?_) (fun a ha b hb hab ↦ ?_)
        (fun a ha ↦ ?_)
      · simp only [mem_filter, mem_product, mem_univ, true_and] at hq
        have hq2 : q.2.1 < n := q.2.isLt
        rw [Finset.mem_range]
        omega
      · simp only [mem_filter, mem_product, mem_univ, true_and] at ha hb
        ext
        · exact hab
        · omega
      · rw [Finset.mem_range] at ha
        refine ⟨(⟨a, by omega⟩, ⟨a + k.natAbs, by omega⟩), ?_, rfl⟩
        simp only [mem_filter, mem_product, mem_univ, true_and]
        omega

/-- Exact expectation of the sample cross-autocovariance matrix for a zero-mean multivariate
weakly stationary process: for every $n > 0$ and $|k| < n$,
$\int \widehat{\Gamma}_n(k)_{i, j}\, d\mu = (1 - |k| / n) \Gamma(k)_{i, j}$. -/
theorem integral_sampleCrossAutocovMatrix {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    {X : ℤ → Ω → (Fin p → ℝ)} {μ : Measure Ω}
    (hX : IsMultivariateWeaklyStationary X μ)
    (hzero : ∀ (t : ℤ) (i : Fin p), ∫ ω, X t ω i ∂μ = 0)
    {n : ℕ} (hn : 0 < n) {k : ℤ} (hk : k ∈ Finset.Icc (-(n - 1 : ℤ)) (n - 1 : ℤ))
    (i j : Fin p) :
    ∫ ω, sampleCrossAutocovMatrix (fun t : Fin n ↦ X (t.1 + 1 : ℤ) ω) k i j ∂μ =
      (1 - (k.natAbs : ℝ) / (n : ℝ)) * crossAutocovMatrix X μ k i j := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hle : k.natAbs ≤ n := by
    simp only [mem_Icc] at hk
    omega
  simp only [sampleCrossAutocovMatrix_apply]
  rw [integral_const_mul, integral_finsetSum]
  · have hterm :
        ∀ q ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter
            (fun q : Fin n × Fin n ↦ (q.1 : ℤ) - (q.2 : ℤ) = k),
          ∫ ω, X (q.1.1 + 1 : ℤ) ω i * X (q.2.1 + 1 : ℤ) ω j ∂μ =
            crossAutocovMatrix X μ k i j := by
      intro q hq
      have hsub : (q.1 : ℤ) - (q.2 : ℤ) = k := (Finset.mem_filter.mp hq).2
      have hcov :
          ∫ ω, X (q.1.1 + 1 : ℤ) ω i * X (q.2.1 + 1 : ℤ) ω j ∂μ =
            cov[fun ω ↦ X (q.1.1 + 1 : ℤ) ω i, fun ω ↦ X (q.2.1 + 1 : ℤ) ω j; μ] := by
        rw [covariance]
        simp only [hzero, sub_zero]
      rw [hcov, hX.cov_eq_crossAutocovMatrix]
      have hlag : ((q.1.1 + 1 : ℤ) - (q.2.1 + 1 : ℤ)) = k := by omega
      rw [hlag]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_fin_filter_sub_eq, nsmul_eq_mul,
      Nat.cast_sub hle, ← mul_assoc, mul_sub, inv_mul_cancel₀ hn0, inv_mul_eq_div]
  · intro q _
    exact (hX.memLp_coord (q.1.1 + 1 : ℤ) i).integrable_mul (hX.memLp_coord (q.2.1 + 1 : ℤ) j)

/-- **Exact expectation of the multivariate periodogram matrix.** For any zero-mean multivariate
weakly stationary process $X : \mathbb{Z} \to \Omega \to (\mathrm{Fin}\, p \to \mathbb{R})$ and
every sample size $n > 0$,
$\int I_n(\lambda)_{i, j}\, d\mu = \Sigma_n(\lambda)_{i, j}$. -/
theorem integral_periodogramMatrix_eq_dftCovMatrix {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    {X : ℤ → Ω → (Fin p → ℝ)} {μ : Measure Ω}
    (hX : IsMultivariateWeaklyStationary X μ)
    (hzero : ∀ (t : ℤ) (i : Fin p), ∫ ω, X t ω i ∂μ = 0)
    {n : ℕ} (hn : 0 < n) (lam : ℝ) (i j : Fin p) :
    ∫ ω, periodogramMatrix (fun t : Fin n ↦ X (t.1 + 1 : ℤ) ω) lam i j ∂μ =
      dftCovMatrix (crossAutocovMatrix X μ) n lam i j := by
  have hint_sample :
      ∀ k : ℤ, Integrable
        (fun ω ↦ sampleCrossAutocovMatrix (fun t : Fin n ↦ X (t.1 + 1 : ℤ) ω) k i j) μ := by
    intro k
    simp only [sampleCrossAutocovMatrix_apply]
    refine Integrable.const_mul (integrable_finsetSum _ fun q _ ↦ ?_) _
    exact (hX.memLp_coord (q.1.1 + 1 : ℤ) i).integrable_mul (hX.memLp_coord (q.2.1 + 1 : ℤ) j)
  have hrew :
      (fun ω ↦ periodogramMatrix (fun t : Fin n ↦ X (t.1 + 1 : ℤ) ω) lam i j) =
        fun ω ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∑ k ∈ Finset.Icc (-(n - 1 : ℤ)) (n - 1 : ℤ),
            (sampleCrossAutocovMatrix (fun t : Fin n ↦ X (t.1 + 1 : ℤ) ω) k i j : ℂ) *
              Complex.exp (-Complex.I * (lam : ℂ) * (k : ℂ)) := by
    funext ω
    exact periodogramMatrix_eq_sum_sampleCrossAutocovMatrix
      (fun t : Fin n ↦ X (t.1 + 1 : ℤ) ω) lam i j
  rw [hrew, integral_const_mul, integral_finsetSum]
  · rw [dftCovMatrix_apply]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [integral_mul_const, integral_complex_ofReal,
      integral_sampleCrossAutocovMatrix hX hzero hn hk i j]
  · intro k _
    exact (Complex.ofRealCLM.integrable_comp (hint_sample k)).mul_const _

end DftCovariance

/-! ### Bridge to `PaperLib.ProbabilityTheory.discreteSpectralDensity` -/

section SpectralDensityBridge

open PaperLib.ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}

/-- **Hermitian symmetry of the discrete spectral density of a multivariate weakly stationary
process.** For any multivariate weakly stationary process $X$, the spectral density matrix
associated with the complexified cross-autocovariance sequence is Hermitian at every frequency
$\omega \in \mathbb{R}$. -/
theorem isHermitian_discreteSpectralDensity_crossAutocov
    {X : ℤ → Ω → (Fin p → ℝ)} {μ : Measure Ω}
    (hX : IsMultivariateWeaklyStationary X μ) (ω : ℝ) :
    (discreteSpectralDensity
      (fun h ↦ (crossAutocovMatrix X μ h).map Complex.ofReal) ω).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, RCLike.star_def, discreteSpectralDensity_apply,
    Matrix.map_apply, map_mul, conj_ofReal]
  congr 1
  have htsum_conj :
      starRingEnd ℂ
        (∑' h : ℤ, (crossAutocovMatrix X μ h j i : ℂ) *
          Complex.exp (-Complex.I * (ω : ℂ) * (h : ℂ))) =
        ∑' h : ℤ, starRingEnd ℂ
          ((crossAutocovMatrix X μ h j i : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (h : ℂ))) :=
    Complex.conjCLE.map_tsum
  rw [htsum_conj, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun h ↦ ?_
  have hsym : crossAutocovMatrix X μ (-h) j i = crossAutocovMatrix X μ h i j := by
    rw [crossAutocovMatrix_neg_eq_transpose hX h, Matrix.transpose_apply]
  rw [Equiv.neg_apply, map_mul, conj_ofReal, hsym, conj_exp_neg_I_mul_int]
  congr 2
  push_cast
  ring

private lemma isMultiWideSenseStationarySeq_centeredComplex
    {X : ℤ → Ω → (Fin p → ℝ)} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hX : IsMultivariateWeaklyStationary X μ) :
    IsMultiWideSenseStationarySeq
      (fun (i : Fin p) (t : ℤ) (ω : Ω) ↦ ((X t ω i - ∫ ω', X 0 ω' i ∂μ : ℝ) : ℂ)) μ := by
  have hreal :
      IsMultiWideSenseStationarySeqReal
        (fun (i : Fin p) (t : ℤ) (ω : Ω) ↦ X t ω i - ∫ ω', X 0 ω' i ∂μ) μ := by
    rw [isMultiWideSenseStationarySeqReal_iff]
    refine ⟨fun i t ↦ (hX.memLp_coord t i).sub (memLp_const _), fun i t τ ↦ ?_,
      fun i j t τ ↦ ?_⟩
    · have hint1 : Integrable (fun ω ↦ X (t + τ) ω i) μ :=
        (hX.memLp_coord (t + τ) i).integrable one_le_two
      have hint2 : Integrable (fun ω ↦ X t ω i) μ :=
        (hX.memLp_coord t i).integrable one_le_two
      rw [integral_sub hint1 (integrable_const _), integral_sub hint2 (integrable_const _),
        hX.integral_coord_eq (t + τ) i, hX.integral_coord_eq t i]
    · have hcov1 :
          ∫ ω, (X (t + τ) ω i - ∫ ω', X 0 ω' i ∂μ) * (X t ω j - ∫ ω', X 0 ω' j ∂μ) ∂μ =
            cov[fun ω ↦ X (t + τ) ω i, fun ω ↦ X t ω j; μ] := by
        rw [covariance]
        simp only [hX.integral_coord_eq (t + τ) i, hX.integral_coord_eq t j]
      have hcov2 :
          ∫ ω, (X τ ω i - ∫ ω', X 0 ω' i ∂μ) * (X 0 ω j - ∫ ω', X 0 ω' j ∂μ) ∂μ =
            cov[fun ω ↦ X τ ω i, fun ω ↦ X 0 ω j; μ] := by
        rw [covariance]
        simp only [hX.integral_coord_eq τ i]
      rw [hcov1, hcov2, hX.cov_coord_eq (t + τ) t i j, add_sub_cancel_left]
  exact hreal.toComplex

private lemma stationaryCorrMatrix_centeredComplex_eq
    {X : ℤ → Ω → (Fin p → ℝ)} {μ : Measure Ω}
    (hX : IsMultivariateWeaklyStationary X μ) (h : ℤ) :
    stationaryCorrMatrix
      (fun (i : Fin p) (t : ℤ) (ω : Ω) ↦ ((X t ω i - ∫ ω', X 0 ω' i ∂μ : ℝ) : ℂ)) μ h =
      (crossAutocovMatrix X μ h).map Complex.ofReal := by
  ext i j
  simp only [stationaryCorrMatrix_apply, Matrix.map_apply, crossAutocovMatrix_apply, conj_ofReal]
  have hmul :
      (fun ω ↦ ((X h ω i - ∫ ω', X 0 ω' i ∂μ : ℝ) : ℂ) *
          ((X 0 ω j - ∫ ω', X 0 ω' j ∂μ : ℝ) : ℂ)) =
        fun ω ↦ (((X h ω i - ∫ ω', X 0 ω' i ∂μ) * (X 0 ω j - ∫ ω', X 0 ω' j ∂μ) : ℝ) : ℂ) := by
    funext ω
    exact (Complex.ofReal_mul _ _).symm
  rw [hmul, integral_complex_ofReal, covariance]
  congr 1
  simp only [hX.integral_coord_eq h i]

/-- **Positive semidefiniteness of the discrete spectral density of a multivariate weakly
stationary process.** On a finite measure space, if the cross-autocovariance matrices are
entrywise summable over $\mathbb{Z}$, then `discreteSpectralDensity` applied to the complexified
cross-autocovariance sequence is positive semidefinite at every frequency
$\omega \in \mathbb{R}$. -/
theorem posSemidef_discreteSpectralDensity_crossAutocov
    {X : ℤ → Ω → (Fin p → ℝ)} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hX : IsMultivariateWeaklyStationary X μ)
    (hsum : ∀ i j : Fin p, Summable fun h : ℤ ↦ crossAutocovMatrix X μ h i j) (ω : ℝ) :
    (discreteSpectralDensity
      (fun h ↦ (crossAutocovMatrix X μ h).map Complex.ofReal) ω).PosSemidef := by
  let η : Fin p → ℤ → Ω → ℂ :=
    fun i t ω ↦ ((X t ω i - ∫ ω', X 0 ω' i ∂μ : ℝ) : ℂ)
  have hη : IsMultiWideSenseStationarySeq η μ :=
    isMultiWideSenseStationarySeq_centeredComplex hX
  have hcorr : stationaryCorrMatrix η μ = fun h ↦ (crossAutocovMatrix X μ h).map Complex.ofReal :=
    funext fun h ↦ stationaryCorrMatrix_centeredComplex_eq hX h
  have hsum' : ∀ i j : Fin p, Summable fun h : ℤ ↦ stationaryCorrMatrix η μ h i j := by
    intro i j
    rw [hcorr]
    exact (Complex.ofRealCLM.hasSum (hsum i j).hasSum).summable
  rw [← hcorr]
  exact posSemidef_discreteSpectralDensity hη hsum' ω

end SpectralDensityBridge

/-! ### Nontrivial two-dimensional stationary witness -/

section NonVacuityWitness

private noncomputable def twoBitUniformMeasure : Measure (Bool × Bool) :=
  (4⁻¹ : ℝ≥0∞) • Measure.dirac (true, true) +
    (4⁻¹ : ℝ≥0∞) • Measure.dirac (true, false) +
    (4⁻¹ : ℝ≥0∞) • Measure.dirac (false, true) +
    (4⁻¹ : ℝ≥0∞) • Measure.dirac (false, false)

private instance instIsProbabilityMeasureTwoBitUniform :
    IsProbabilityMeasure twoBitUniformMeasure := by
  constructor
  simp only [twoBitUniformMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  have h4 : (4 : ℝ≥0∞) ≠ 0 := by norm_num
  have h4top : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  calc (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹
      = 4 * (4 : ℝ≥0∞)⁻¹ := by ring
    _ = 1 := ENNReal.mul_inv_cancel h4 h4top

private lemma memLp_twoBitUniformMeasure (f : Bool × Bool → ℝ) :
    MemLp f 2 twoBitUniformMeasure := by
  refine MemLp.of_bound (Measurable.of_discrete.aestronglyMeasurable)
    (max (max |f (true, true)| |f (true, false)|) (max |f (false, true)| |f (false, false)|))
    (Filter.Eventually.of_forall fun p ↦ ?_)
  rcases p with ⟨b₁, b₂⟩
  cases b₁ <;> cases b₂ <;> simp [Real.norm_eq_abs, le_max_iff]

private lemma integral_twoBitUniformMeasure (f : Bool × Bool → ℝ) :
    ∫ p, f p ∂twoBitUniformMeasure =
      (f (true, true) + f (true, false) + f (false, true) + f (false, false)) / 4 := by
  have hint_d (q : Bool × Bool) : Integrable f ((4⁻¹ : ℝ≥0∞) • Measure.dirac q) :=
    (integrable_dirac (eNorm_lt_top)).smul_measure (ENNReal.inv_ne_top.mpr (by norm_num))
  have h12 : Integrable f
      ((4⁻¹ : ℝ≥0∞) • Measure.dirac (true, true) + (4⁻¹ : ℝ≥0∞) • Measure.dirac (true, false)) :=
    (hint_d _).add_measure (hint_d _)
  have h123 : Integrable f
      ((4⁻¹ : ℝ≥0∞) • Measure.dirac (true, true) + (4⁻¹ : ℝ≥0∞) • Measure.dirac (true, false) +
        (4⁻¹ : ℝ≥0∞) • Measure.dirac (false, true)) :=
    h12.add_measure (hint_d _)
  rw [twoBitUniformMeasure, integral_add_measure h123 (hint_d _),
    integral_add_measure h12 (hint_d _), integral_add_measure (hint_d _) (hint_d _),
    integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

private def rademacherCoord : Fin 2 → Bool × Bool → ℝ
  | ⟨0, _⟩, p => if p.1 then 1 else -1
  | ⟨1, _⟩, p => if p.2 then 1 else -1

/-- **Nontrivial two-dimensional stationary witness.** There exists a nontrivial probability space
$(\Omega, \mu)$ and a zero-mean multivariate weakly stationary process
$X : \mathbb{Z} \to \Omega \to (\mathrm{Fin}\, 2 \to \mathbb{R})$ whose lag-$0$
cross-autocovariance matrix is the identity matrix $I_2 \ne 0$. -/
theorem exists_nontrivial_isMultivariateWeaklyStationary_two_dim :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (X : ℤ → Ω → (Fin 2 → ℝ)),
      Nontrivial Ω ∧ @IsProbabilityMeasure Ω mΩ μ ∧
        IsMultivariateWeaklyStationary X μ ∧
        (∀ (t : ℤ) (i : Fin 2), ∫ ω, X t ω i ∂μ = 0) ∧
        crossAutocovMatrix X μ 0 = 1 ∧ crossAutocovMatrix X μ 0 ≠ 0 := by
  let X : ℤ → (Bool × Bool) → (Fin 2 → ℝ) := fun _ p i ↦ rademacherCoord i p
  have hzero : ∀ (t : ℤ) (i : Fin 2), ∫ p, X t p i ∂twoBitUniformMeasure = 0 := by
    intro _ i
    fin_cases i <;>
      · rw [integral_twoBitUniformMeasure]
        norm_num [X, rademacherCoord]
  have hcov0 : crossAutocovMatrix X twoBitUniformMeasure 0 = 1 := by
    ext i j
    rw [crossAutocovMatrix_apply, covariance]
    simp only [hzero, sub_zero]
    fin_cases i <;> fin_cases j <;>
      · rw [integral_twoBitUniformMeasure]
        norm_num [X, rademacherCoord]
  refine ⟨Bool × Bool, inferInstance, twoBitUniformMeasure, X, inferInstance, inferInstance,
    ⟨fun t i ↦ memLp_twoBitUniformMeasure _, fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩,
    hzero, hcov0, ?_⟩
  rw [hcov0]
  exact one_ne_zero

end NonVacuityWitness

end ProbabilityTheory
