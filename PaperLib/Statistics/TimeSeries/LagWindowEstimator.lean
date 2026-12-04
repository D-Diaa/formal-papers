module

public import PaperLib.Statistics.TimeSeries.MultivariateSpectralDensity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Multivariate Lag-Window Spectral Density Estimator and Discrete Aliasing

This module develops the multivariate lag-window spectral density estimator, its discrete
smoothed periodogram counterpart on the $n$-point Fourier frequency grid, and canonical
lag-window kernels under standard Lean axioms:

1. **Fourier frequencies (`fourierFreq`)**:
   $\lambda_{n, k} = 2\pi k / n$, with zero, period-shift, and positivity identities.
2. **Discrete lag-window spectral kernel (`lagWindowSpectralKernel`)**:
   $W_{K, n, M}(\omega) = M^{-1} \sum_{|u| < n} K(u / M) e^{-i u \omega}$, proving
   $2\pi$-periodicity and, for even kernels $K$, evenness and reality
   ($\overline{W_{K, n, M}(\omega)} = W_{K, n, M}(\omega)$ and
   $\mathrm{Im}\, W_{K, n, M}(\omega) = 0$).
3. **Multivariate lag-window spectral density estimator (`lagWindowEstimator`)**:
   $\widehat{f}_{K, M}(\omega) = (2\pi)^{-1} \sum_{|u| < n} K(u / M) e^{-i u \omega}
   \widehat{\Gamma}_n(u)$, proving $2\pi$-periodicity, conjugate symmetry
   $\widehat{f}_{K, M}(-\omega) = \overline{\widehat{f}_{K, M}(\omega)}$, and, for even kernels
   $K$, transpose symmetry $\widehat{f}_{K, M}(-\omega) = \widehat{f}_{K, M}(\omega)^\top$ and
   Hermitian symmetry.
4. **Discrete smoothed periodogram (`smoothedPeriodogram`)**:
   $\widetilde{f}_{K, M}(\omega) = (M / n) \sum_{k = 0}^{n - 1}
   W_{K, n, M}(\omega - \lambda_{n, k + 1}) I_n(\lambda_{n, k + 1})$, proving $2\pi$-periodicity
   and Hermitian symmetry for even kernels $K$.
5. **Exact continuous convolution and discrete aliasing identities
   (`integral_lagWindowSpectralKernel_mul_periodogramMatrix`,
   `smoothedPeriodogram_eq_lagWindowEstimator_add_aliasing`,
   `exists_smoothedPeriodogram_ne_lagWindowEstimator`)**:
   proves that the continuous frequency convolution of $W_{K, n, M}$ with the periodogram matrix
   recovers $\widehat{f}_{K, M}(\omega)$ identically, whereas the $n$-point Fourier grid sum
   $\widetilde{f}_{K, M}(\omega)$ equals $\widehat{f}_{K, M}(\omega)$ plus an explicit
   lag-aliasing remainder supported on lags $u \pm n$, together with an explicit $n = 2$ witness
   showing the aliasing remainder is genuinely nonzero.
6. **Exact expectation of the lag-window estimator (`integral_lagWindowEstimator`)**:
   computes $\mathbb{E}[\widehat{f}_{K, M}(\omega)]$ for any zero-mean multivariate weakly
   stationary process and sample size $n > 0$.
7. **Lag-window kernels and $L^2$ constant (`lagWindowKernelL2Const`, `uniformLagKernel`,
   `bartlettLagKernel`, `IsLagWindowKernel`)**:
   defines the canonical kernel class on $[-1, 1]$ and verifies the rectangular (uniform) and
   Bartlett kernels with exact $L^2$ constants $2$ and $2 / 3 < 1$.

## Main declarations

* `ProbabilityTheory.fourierFreq`, `ProbabilityTheory.fourierFreq_def`,
  `ProbabilityTheory.fourierFreq_zero`, `ProbabilityTheory.fourierFreq_add_nat`,
  `ProbabilityTheory.fourierFreq_pos`.
* `ProbabilityTheory.lagWindowSpectralKernel`, `ProbabilityTheory.lagWindowSpectralKernel_def`,
  `ProbabilityTheory.lagWindowSpectralKernel_periodic`,
  `ProbabilityTheory.lagWindowSpectralKernel_neg_of_even`,
  `ProbabilityTheory.lagWindowSpectralKernel_conj_of_even`,
  `ProbabilityTheory.lagWindowSpectralKernel_im_eq_zero_of_even`.
* `ProbabilityTheory.lagWindowEstimator`, `ProbabilityTheory.lagWindowEstimator_def`,
  `ProbabilityTheory.lagWindowEstimator_apply`, `ProbabilityTheory.lagWindowEstimator_periodic`,
  `ProbabilityTheory.lagWindowEstimator_neg_eq_conj`,
  `ProbabilityTheory.lagWindowEstimator_neg_eq_transpose_of_even`,
  `ProbabilityTheory.lagWindowEstimator_isHermitian_of_even`.
* `ProbabilityTheory.smoothedPeriodogram`, `ProbabilityTheory.smoothedPeriodogram_def`,
  `ProbabilityTheory.smoothedPeriodogram_apply`, `ProbabilityTheory.smoothedPeriodogram_periodic`,
  `ProbabilityTheory.smoothedPeriodogram_isHermitian_of_even`.
* `ProbabilityTheory.integral_lagWindowSpectralKernel_mul_periodogramMatrix`,
  `ProbabilityTheory.smoothedPeriodogram_eq_lagWindowEstimator_add_aliasing`.
* `ProbabilityTheory.integral_lagWindowEstimator`.
* `ProbabilityTheory.lagWindowKernelL2Const`, `ProbabilityTheory.lagWindowKernelL2Const_def`,
  `ProbabilityTheory.lagWindowKernelL2Const_nonneg`, `ProbabilityTheory.uniformLagKernel`,
  `ProbabilityTheory.uniformLagKernel_def`, `ProbabilityTheory.uniformLagKernel_apply`,
  `ProbabilityTheory.uniformLagKernel_even`, `ProbabilityTheory.uniformLagKernel_zero`,
  `ProbabilityTheory.lagWindowKernelL2Const_uniformLagKernel`,
  `ProbabilityTheory.bartlettLagKernel`, `ProbabilityTheory.bartlettLagKernel_def`,
  `ProbabilityTheory.bartlettLagKernel_apply`, `ProbabilityTheory.bartlettLagKernel_even`,
  `ProbabilityTheory.bartlettLagKernel_zero`, `ProbabilityTheory.bartlettLagKernel_nonneg`,
  `ProbabilityTheory.lipschitzWith_bartlettLagKernel`,
  `ProbabilityTheory.lagWindowKernelL2Const_bartlettLagKernel`,
  `ProbabilityTheory.IsLagWindowKernel`, `ProbabilityTheory.isLagWindowKernel_def`,
  `ProbabilityTheory.isLagWindowKernel_iff`,
  `ProbabilityTheory.isLagWindowKernel_bartlettLagKernel`,
  `ProbabilityTheory.isLagWindowKernel_uniformLagKernel`,
  `ProbabilityTheory.exists_isLagWindowKernel_l2Const_lt_one`,
  `ProbabilityTheory.exists_smoothedPeriodogram_ne_lagWindowEstimator`.
-/

public section

open Complex ComplexConjugate Finset MeasureTheory
open scoped Matrix NNReal

namespace ProbabilityTheory

private theorem exp_neg_I_int_add_two_pi (u : ℤ) (ω : ℝ) :
    Complex.exp (-Complex.I * (u : ℂ) * ((ω + 2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (u : ℂ) * (ω : ℂ)) := by
  have hsplit : -Complex.I * (u : ℂ) * ((ω + 2 * Real.pi : ℝ) : ℂ) =
      (-Complex.I * (u : ℂ) * (ω : ℂ)) + ((-u : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I (-u), mul_one]

private theorem conj_exp_neg_I_int_mul (u : ℤ) (ω : ℝ) :
    starRingEnd ℂ (Complex.exp (-Complex.I * (u : ℂ) * (ω : ℂ))) =
      Complex.exp (-Complex.I * (u : ℂ) * ((-ω : ℝ) : ℂ)) := by
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_neg, conj_I, conj_ofReal, map_intCast]
  push_cast
  ring

/-! ### Fourier frequencies -/

section FourierFrequencies

/-- The $k$-th Fourier angular frequency $\lambda_{n, k} = 2\pi k / n$ for sample size $n$ and
integer index $k$. -/
noncomputable def fourierFreq (n : ℕ) (k : ℤ) : ℝ :=
  2 * Real.pi * (k : ℝ) / (n : ℝ)

/-- Definitional equality for `ProbabilityTheory.fourierFreq`. -/
theorem fourierFreq_def (n : ℕ) (k : ℤ) :
    fourierFreq n k = 2 * Real.pi * (k : ℝ) / (n : ℝ) := by rfl

/-- The zeroth Fourier frequency vanishes. -/
@[simp, grind =]
theorem fourierFreq_zero (n : ℕ) : fourierFreq n 0 = 0 := by
  simp [fourierFreq_def]

/-- Shifting the frequency index by the sample size $n \ne 0$ shifts the Fourier frequency by
$2\pi$. -/
theorem fourierFreq_add_nat {n : ℕ} (hn : n ≠ 0) (k : ℤ) :
    fourierFreq n (k + (n : ℤ)) = fourierFreq n k + 2 * Real.pi := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [fourierFreq_def, fourierFreq_def]
  push_cast
  field_simp [hn0]

/-- Every positive integer index yields a strictly positive Fourier frequency when $n > 0$. -/
theorem fourierFreq_pos {n : ℕ} (hn : 0 < n) {k : ℤ} (hk : 0 < k) :
    0 < fourierFreq n k := by
  rw [fourierFreq_def]
  have hk' : (0 : ℝ) < (k : ℝ) := Int.cast_pos.mpr hk
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  positivity

end FourierFrequencies

/-! ### Discrete lag-window spectral kernel -/

section SpectralKernel

/-- The discrete lag-window spectral kernel
$W_{K, n, M}(\omega) = M^{-1} \sum_{u = -(n - 1)}^{n - 1} K(u / M) e^{-i u \omega}$. -/
noncomputable def lagWindowSpectralKernel (K : ℝ → ℝ) (n : ℕ) (M : ℝ) (ω : ℝ) : ℂ :=
  (M : ℂ)⁻¹ *
    ∑ u ∈ Finset.Icc (-(n - 1 : ℤ)) (n - 1 : ℤ),
      (K ((u : ℝ) / M) : ℂ) * Complex.exp (-Complex.I * (u : ℂ) * (ω : ℂ))

/-- Definitional equality for `ProbabilityTheory.lagWindowSpectralKernel`. -/
theorem lagWindowSpectralKernel_def (K : ℝ → ℝ) (n : ℕ) (M : ℝ) (ω : ℝ) :
    lagWindowSpectralKernel K n M ω =
      (M : ℂ)⁻¹ *
        ∑ u ∈ Finset.Icc (-(n - 1 : ℤ)) (n - 1 : ℤ),
          (K ((u : ℝ) / M) : ℂ) * Complex.exp (-Complex.I * (u : ℂ) * (ω : ℂ)) := by rfl

/-- The discrete lag-window spectral kernel is $2\pi$-periodic in the angular frequency $\omega$. -/
theorem lagWindowSpectralKernel_periodic (K : ℝ → ℝ) (n : ℕ) (M : ℝ) :
    Function.Periodic (lagWindowSpectralKernel K n M) (2 * Real.pi) := by
  intro ω
  rw [lagWindowSpectralKernel_def, lagWindowSpectralKernel_def]
  congr 1
  exact Finset.sum_congr rfl fun u _ ↦ by rw [exp_neg_I_int_add_two_pi]

/-- When the lag window $K$ is even, the discrete spectral kernel is even in $\omega$. -/
theorem lagWindowSpectralKernel_neg_of_even {K : ℝ → ℝ} (hK : ∀ x, K (-x) = K x)
    (n : ℕ) (M ω : ℝ) :
    lagWindowSpectralKernel K n M (-ω) = lagWindowSpectralKernel K n M ω := by
  rw [lagWindowSpectralKernel_def, lagWindowSpectralKernel_def]
  congr 1
  refine Finset.sum_bij (fun u _ ↦ -u) (fun u hu ↦ by simp only [mem_Icc] at hu ⊢; omega)
    (fun _ _ _ _ hab ↦ neg_injective hab)
    (fun u hu ↦ ⟨-u, by simp only [mem_Icc] at hu ⊢; omega, neg_neg u⟩) (fun u _ ↦ ?_)
  have hKu : K (((-u : ℤ) : ℝ) / M) = K ((u : ℝ) / M) := by rw [Int.cast_neg, neg_div, hK]
  rw [hKu]
  congr 2
  push_cast
  ring

/-- When the lag window $K$ is even, the discrete spectral kernel equals its complex conjugate. -/
theorem lagWindowSpectralKernel_conj_of_even {K : ℝ → ℝ} (hK : ∀ x, K (-x) = K x)
    (n : ℕ) (M ω : ℝ) :
    starRingEnd ℂ (lagWindowSpectralKernel K n M ω) = lagWindowSpectralKernel K n M ω := by
  calc starRingEnd ℂ (lagWindowSpectralKernel K n M ω)
      = lagWindowSpectralKernel K n M (-ω) := by
        rw [lagWindowSpectralKernel_def, lagWindowSpectralKernel_def]
        simp only [map_mul, map_inv₀, conj_ofReal, map_sum]
        congr 1
        exact Finset.sum_congr rfl fun u _ ↦ by rw [conj_exp_neg_I_int_mul]
    _ = lagWindowSpectralKernel K n M ω :=
        lagWindowSpectralKernel_neg_of_even hK n M ω

/-- When the lag window $K$ is even, the discrete spectral kernel is real-valued. -/
theorem lagWindowSpectralKernel_im_eq_zero_of_even {K : ℝ → ℝ} (hK : ∀ x, K (-x) = K x)
    (n : ℕ) (M ω : ℝ) :
    (lagWindowSpectralKernel K n M ω).im = 0 :=
  Complex.conj_eq_iff_im.mp (lagWindowSpectralKernel_conj_of_even hK n M ω)

end SpectralKernel

/-! ### Multivariate lag-window spectral density estimator -/

section LagWindowEstimatorDef

/-- The multivariate lag-window spectral density estimator
$\widehat{f}_{K, M}(\omega) = (2\pi)^{-1} \sum_{u = -(n - 1)}^{n - 1}
K(u / M) e^{-i u \omega} \widehat{\Gamma}_n(u)$
for a finite $\mathbb{R}^p$-valued sample
$X : \mathrm{Fin}\, n \to (\mathrm{Fin}\, p \to \mathbb{R})$. -/
noncomputable def lagWindowEstimator {n p : ℕ} (K : ℝ → ℝ) (M : ℝ)
    (X : Fin n → (Fin p → ℝ)) (ω : ℝ) : Matrix (Fin p) (Fin p) ℂ :=
  (2 * Real.pi : ℂ)⁻¹ •
    ∑ u ∈ Finset.Icc (-(n - 1 : ℤ)) (n - 1 : ℤ),
      ((K ((u : ℝ) / M) : ℂ) * Complex.exp (-Complex.I * (u : ℂ) * (ω : ℂ))) •
        (sampleCrossAutocovMatrix X u).map Complex.ofReal

/-- Definitional equality for `ProbabilityTheory.lagWindowEstimator`. -/
theorem lagWindowEstimator_def {n p : ℕ} (K : ℝ → ℝ) (M : ℝ)
    (X : Fin n → (Fin p → ℝ)) (ω : ℝ) :
    lagWindowEstimator K M X ω =
      (2 * Real.pi : ℂ)⁻¹ •
        ∑ u ∈ Finset.Icc (-(n - 1 : ℤ)) (n - 1 : ℤ),
          ((K ((u : ℝ) / M) : ℂ) * Complex.exp (-Complex.I * (u : ℂ) * (ω : ℂ))) •
            (sampleCrossAutocovMatrix X u).map Complex.ofReal := by rfl

/-- Entrywise evaluation of `ProbabilityTheory.lagWindowEstimator`. -/
@[simp, grind =]
theorem lagWindowEstimator_apply {n p : ℕ} (K : ℝ → ℝ) (M : ℝ)
    (X : Fin n → (Fin p → ℝ)) (ω : ℝ) (i j : Fin p) :
    lagWindowEstimator K M X ω i j =
      (2 * Real.pi : ℂ)⁻¹ *
        ∑ u ∈ Finset.Icc (-(n - 1 : ℤ)) (n - 1 : ℤ),
          (K ((u : ℝ) / M) : ℂ) * Complex.exp (-Complex.I * (u : ℂ) * (ω : ℂ)) *
            (sampleCrossAutocovMatrix X u i j : ℂ) := by
  rw [lagWindowEstimator_def]
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.map_apply, smul_eq_mul]

/-- The lag-window spectral density estimator is $2\pi$-periodic in the angular frequency
$\omega$. -/
theorem lagWindowEstimator_periodic {n p : ℕ} (K : ℝ → ℝ) (M : ℝ)
    (X : Fin n → (Fin p → ℝ)) :
    Function.Periodic (lagWindowEstimator K M X) (2 * Real.pi) := by
  intro ω
  ext i j
  simp only [lagWindowEstimator_apply]
  congr 1
  exact Finset.sum_congr rfl fun u _ ↦ by rw [exp_neg_I_int_add_two_pi]

/-- Conjugate symmetry of the lag-window spectral density estimator:
$\widehat{f}_{K, M}(-\omega) = \overline{\widehat{f}_{K, M}(\omega)}$. -/
theorem lagWindowEstimator_neg_eq_conj {n p : ℕ} (K : ℝ → ℝ) (M : ℝ)
    (X : Fin n → (Fin p → ℝ)) (ω : ℝ) :
    lagWindowEstimator K M X (-ω) = (lagWindowEstimator K M X ω).map (starRingEnd ℂ) := by
  ext i j
  simp only [lagWindowEstimator_apply, Matrix.map_apply, map_mul, map_inv₀, map_ofNat,
    conj_ofReal, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun u _ ↦ by rw [conj_exp_neg_I_int_mul]

/-- When the lag window $K$ is even, the lag-window spectral density estimator is Hermitian at
every angular frequency $\omega$. -/
theorem lagWindowEstimator_isHermitian_of_even {n p : ℕ} {K : ℝ → ℝ}
    (hK : ∀ x, K (-x) = K x) (M : ℝ) (X : Fin n → (Fin p → ℝ)) (ω : ℝ) :
    (lagWindowEstimator K M X ω).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, RCLike.star_def, lagWindowEstimator_apply, map_mul,
    map_inv₀, map_ofNat, conj_ofReal, map_sum]
  congr 1
  refine Finset.sum_bij (fun u _ ↦ -u) (fun u hu ↦ by simp only [mem_Icc] at hu ⊢; omega)
    (fun _ _ _ _ hab ↦ neg_injective hab)
    (fun u hu ↦ ⟨-u, by simp only [mem_Icc] at hu ⊢; omega, neg_neg u⟩) (fun u _ ↦ ?_)
  have hKu : K (((-u : ℤ) : ℝ) / M) = K ((u : ℝ) / M) := by rw [Int.cast_neg, neg_div, hK]
  have hΓu : sampleCrossAutocovMatrix X (-u) i j = sampleCrossAutocovMatrix X u j i := by
    rw [sampleCrossAutocovMatrix_neg_eq_transpose, Matrix.transpose_apply]
  rw [hKu, hΓu, conj_exp_neg_I_int_mul]
  congr 3
  push_cast
  ring

/-- When the lag window $K$ is even, reversing the frequency transposes the lag-window spectral
density estimator: $\widehat{f}_{K, M}(-\omega) = \widehat{f}_{K, M}(\omega)^\top$. -/
theorem lagWindowEstimator_neg_eq_transpose_of_even {n p : ℕ} {K : ℝ → ℝ}
    (hK : ∀ x, K (-x) = K x) (M : ℝ) (X : Fin n → (Fin p → ℝ)) (ω : ℝ) :
    lagWindowEstimator K M X (-ω) = (lagWindowEstimator K M X ω)ᵀ := by
  have hherm := lagWindowEstimator_isHermitian_of_even hK M X ω
  rw [lagWindowEstimator_neg_eq_conj]
  ext i j
  have hji := congr_fun (congr_fun hherm j) i
  simp only [Matrix.conjTranspose_apply, RCLike.star_def] at hji
  simpa [Matrix.map_apply, Matrix.transpose_apply] using hji

end LagWindowEstimatorDef

/-! ### Discrete smoothed periodogram -/

section SmoothedPeriodogram

/-- The discrete smoothed periodogram on the $n$-point Fourier frequency grid:
$\widetilde{f}_{K, M}(\omega) = (M / n) \sum_{k = 0}^{n - 1}
W_{K, n, M}(\omega - \lambda_{n, k + 1}) I_n(\lambda_{n, k + 1})$. -/
noncomputable def smoothedPeriodogram {n p : ℕ} (K : ℝ → ℝ) (M : ℝ)
    (X : Fin n → (Fin p → ℝ)) (ω : ℝ) : Matrix (Fin p) (Fin p) ℂ :=
  ((M / (n : ℝ) : ℝ) : ℂ) •
    ∑ k ∈ Finset.range n,
      lagWindowSpectralKernel K n M (ω - fourierFreq n ((k : ℤ) + 1)) •
        periodogramMatrix X (fourierFreq n ((k : ℤ) + 1))

/-- Definitional equality for `ProbabilityTheory.smoothedPeriodogram`. -/
theorem smoothedPeriodogram_def {n p : ℕ} (K : ℝ → ℝ) (M : ℝ)
    (X : Fin n → (Fin p → ℝ)) (ω : ℝ) :
    smoothedPeriodogram K M X ω =
      ((M / (n : ℝ) : ℝ) : ℂ) •
        ∑ k ∈ Finset.range n,
          lagWindowSpectralKernel K n M (ω - fourierFreq n ((k : ℤ) + 1)) •
            periodogramMatrix X (fourierFreq n ((k : ℤ) + 1)) := by rfl

/-- Entrywise evaluation of `ProbabilityTheory.smoothedPeriodogram`. -/
@[simp, grind =]
theorem smoothedPeriodogram_apply {n p : ℕ} (K : ℝ → ℝ) (M : ℝ)
    (X : Fin n → (Fin p → ℝ)) (ω : ℝ) (i j : Fin p) :
    smoothedPeriodogram K M X ω i j =
      ((M / (n : ℝ) : ℝ) : ℂ) *
        ∑ k ∈ Finset.range n,
          lagWindowSpectralKernel K n M (ω - fourierFreq n ((k : ℤ) + 1)) *
            periodogramMatrix X (fourierFreq n ((k : ℤ) + 1)) i j := by
  rw [smoothedPeriodogram_def]
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]

/-- The discrete smoothed periodogram is $2\pi$-periodic in the angular frequency $\omega$. -/
theorem smoothedPeriodogram_periodic {n p : ℕ} (K : ℝ → ℝ) (M : ℝ)
    (X : Fin n → (Fin p → ℝ)) :
    Function.Periodic (smoothedPeriodogram K M X) (2 * Real.pi) := by
  intro ω
  ext i j
  simp only [smoothedPeriodogram_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hshift : ω + 2 * Real.pi - fourierFreq n ((k : ℤ) + 1) =
      (ω - fourierFreq n ((k : ℤ) + 1)) + 2 * Real.pi := by ring
  rw [hshift, lagWindowSpectralKernel_periodic K n M]

/-- When the lag window $K$ is even, the discrete smoothed periodogram is Hermitian at every
angular frequency $\omega$. -/
theorem smoothedPeriodogram_isHermitian_of_even {n p : ℕ} {K : ℝ → ℝ}
    (hK : ∀ x, K (-x) = K x) (M : ℝ) (X : Fin n → (Fin p → ℝ)) (ω : ℝ) :
    (smoothedPeriodogram K M X ω).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, RCLike.star_def, smoothedPeriodogram_apply, map_mul,
    conj_ofReal, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [lagWindowSpectralKernel_conj_of_even hK]
  have hper := congr_fun (congr_fun (periodogramMatrix_isHermitian X
    (fourierFreq n ((k : ℤ) + 1))) i) j
  simp only [Matrix.conjTranspose_apply, RCLike.star_def] at hper
  rw [hper]

end SmoothedPeriodogram

/-! ### Exact continuous convolution and discrete aliasing identities -/

section ConvolutionAndAliasing

private lemma lagWindowSpectralKernel_mul_periodogramMatrix {n p : ℕ} (K : ℝ → ℝ) (M : ℝ)
    (X : Fin n → (Fin p → ℝ)) (ω lam : ℝ) (i j : Fin p) :
    lagWindowSpectralKernel K n M (ω - lam) * periodogramMatrix X lam i j =
      (M : ℂ)⁻¹ * ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∑ u ∈ Finset.Icc (-(n - 1 : ℤ)) (n - 1 : ℤ),
          ∑ v ∈ Finset.Icc (-(n - 1 : ℤ)) (n - 1 : ℤ),
            (K ((u : ℝ) / M) : ℂ) * Complex.exp (-Complex.I * (u : ℂ) * (ω : ℂ)) *
              (sampleCrossAutocovMatrix X v i j : ℂ) *
              Complex.exp (Complex.I * ((u - v : ℤ) : ℂ) * (lam : ℂ)) := by
  rw [lagWindowSpectralKernel_def, periodogramMatrix_eq_sum_sampleCrossAutocovMatrix]
  rw [mul_mul_mul_comm, Finset.sum_mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  have hexp :
      Complex.exp (-Complex.I * (u : ℂ) * ((ω - lam : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * (lam : ℂ) * (v : ℂ)) =
        Complex.exp (-Complex.I * (u : ℂ) * (ω : ℂ)) *
          Complex.exp (Complex.I * ((u - v : ℤ) : ℂ) * (lam : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc (K ((u : ℝ) / M) : ℂ) * Complex.exp (-Complex.I * (u : ℂ) * ((ω - lam : ℝ) : ℂ)) *
          ((sampleCrossAutocovMatrix X v i j : ℂ) *
            Complex.exp (-Complex.I * (lam : ℂ) * (v : ℂ)))
      = (K ((u : ℝ) / M) : ℂ) * (sampleCrossAutocovMatrix X v i j : ℂ) *
          (Complex.exp (-Complex.I * (u : ℂ) * ((ω - lam : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * (lam : ℂ) * (v : ℂ))) := by ring
    _ = (K ((u : ℝ) / M) : ℂ) * (sampleCrossAutocovMatrix X v i j : ℂ) *
          (Complex.exp (-Complex.I * (u : ℂ) * (ω : ℂ)) *
            Complex.exp (Complex.I * ((u - v : ℤ) : ℂ) * (lam : ℂ))) := by rw [hexp]
    _ = _ := by ring

private lemma integral_exp_I_int_mul (m : ℤ) :
    ∫ lam in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (m : ℂ) * (lam : ℂ)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp [intervalIntegral.integral_const]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
    have hc : Complex.I * (m : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    rw [integral_exp_mul_complex hc]
    have hexp : Complex.exp (Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have harg : Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
          (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast
        ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [hexp, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]

private lemma discrete_fourier_orthogonality {n : ℕ} (hn : 1 ≤ n) (m : ℤ) :
    (n : ℂ)⁻¹ *
      ∑ k ∈ Finset.range n,
        Complex.exp (Complex.I * (m : ℂ) * (fourierFreq n ((k : ℤ) + 1) : ℂ)) =
      if (n : ℤ) ∣ m then 1 else 0 := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (n : ℂ)) with hζ_def
  have hsum :
      ∑ k ∈ Finset.range n,
          Complex.exp (Complex.I * (m : ℂ) * (fourierFreq n ((k : ℤ) + 1) : ℂ)) =
        ζ * ∑ k ∈ Finset.range n, ζ ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← pow_succ', hζ_def, ← Complex.exp_nat_mul, fourierFreq_def]
    congr 1
    push_cast
    ring
  rw [hsum]
  by_cases hdvd : (n : ℤ) ∣ m
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdvd h]
    rcases hdvd with ⟨q, rfl⟩
    have hζ1 : ζ = 1 := by
      rw [hζ_def]
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (((n : ℤ) * q : ℤ) : ℂ) / (n : ℂ) =
          (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast
        field_simp [hnC]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hζ1, inv_mul_cancel₀ hnC]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdvd]
    have hζ_ne : ζ ≠ 1 := by
      intro hζ1
      rw [hζ_def, Complex.exp_eq_one_iff] at hζ1
      rcases hζ1 with ⟨q, hq⟩
      have h2piI : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hdiv : (m : ℂ) / (n : ℂ) = (q : ℂ) := by
        refine mul_left_cancel₀ h2piI ?_
        calc (2 * (Real.pi : ℂ) * Complex.I) * ((m : ℂ) / (n : ℂ))
            = 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (n : ℂ) := by ring
          _ = (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hq
          _ = (2 * (Real.pi : ℂ) * Complex.I) * (q : ℂ) := by ring
      have hmulC : (m : ℂ) = (((n : ℤ) * q : ℤ) : ℂ) := by
        push_cast
        rw [← hdiv]
        field_simp [hnC]
      exact hdvd ⟨q, Int.cast_injective hmulC⟩
    have hζn : ζ ^ n = 1 := by
      rw [hζ_def, ← Complex.exp_nat_mul]
      have harg : (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (n : ℂ)) =
          (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by field_simp [hnC]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hζ_ne n, hζn, sub_self, zero_div, mul_zero, mul_zero]

/-- **Exact continuous frequency convolution identity.** For any lag window $K$, nonzero bandwidth
$M \ne 0$, finite sample $X : \mathrm{Fin}\, n \to (\mathrm{Fin}\, p \to \mathbb{R})$, and
angular frequency $\omega \in \mathbb{R}$,
\[
  \frac{M}{2\pi} \int_0^{2\pi} W_{K, n, M}(\omega - \lambda) I_n(\lambda)_{i, j}\, d\lambda
  = \widehat{f}_{K, M}(\omega)_{i, j}.
\] -/
theorem integral_lagWindowSpectralKernel_mul_periodogramMatrix {n p : ℕ}
    (K : ℝ → ℝ) {M : ℝ} (hM : M ≠ 0) (X : Fin n → (Fin p → ℝ)) (ω : ℝ) (i j : Fin p) :
    ((M / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ lam in (0 : ℝ)..(2 * Real.pi),
        lagWindowSpectralKernel K n M (ω - lam) * periodogramMatrix X lam i j =
      lagWindowEstimator K M X ω i j := by
  have hMC : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  set S : Finset ℤ := Finset.Icc (-(n - 1 : ℤ)) (n - 1 : ℤ)
  have hcont_term : ∀ (u k : ℤ), Continuous (fun lam : ℝ ↦
      (K ((u : ℝ) / M) : ℂ) * Complex.exp (-Complex.I * (u : ℂ) * (ω : ℂ)) *
        (sampleCrossAutocovMatrix X k i j : ℂ) *
        Complex.exp (Complex.I * ((u - k : ℤ) : ℂ) * (lam : ℂ))) := fun u k ↦
    continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hint_inner : ∀ u : ℤ, IntervalIntegrable (fun lam : ℝ ↦
      ∑ k ∈ S, (K ((u : ℝ) / M) : ℂ) * Complex.exp (-Complex.I * (u : ℂ) * (ω : ℂ)) *
        (sampleCrossAutocovMatrix X k i j : ℂ) *
        Complex.exp (Complex.I * ((u - k : ℤ) : ℂ) * (lam : ℂ)))
      MeasureTheory.volume 0 (2 * Real.pi) := fun u ↦
    (continuous_finsetSum S fun k _ ↦ hcont_term u k).intervalIntegrable _ _
  have hfun : (fun lam : ℝ ↦ lagWindowSpectralKernel K n M (ω - lam) *
        periodogramMatrix X lam i j) =
      fun lam : ℝ ↦ (M : ℂ)⁻¹ * ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∑ u ∈ S, ∑ k ∈ S,
          (K ((u : ℝ) / M) : ℂ) * Complex.exp (-Complex.I * (u : ℂ) * (ω : ℂ)) *
            (sampleCrossAutocovMatrix X k i j : ℂ) *
            Complex.exp (Complex.I * ((u - k : ℤ) : ℂ) * (lam : ℂ)) :=
    funext fun lam ↦ lagWindowSpectralKernel_mul_periodogramMatrix K M X ω lam i j
  rw [hfun, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum fun u _ ↦ hint_inner u]
  have heval :
      ∑ u ∈ S, ∫ lam in (0 : ℝ)..(2 * Real.pi),
          ∑ k ∈ S, (K ((u : ℝ) / M) : ℂ) * Complex.exp (-Complex.I * (u : ℂ) * (ω : ℂ)) *
            (sampleCrossAutocovMatrix X k i j : ℂ) *
            Complex.exp (Complex.I * ((u - k : ℤ) : ℂ) * (lam : ℂ)) =
        (2 * Real.pi : ℂ) *
          ∑ u ∈ S, (K ((u : ℝ) / M) : ℂ) * Complex.exp (-Complex.I * (u : ℂ) * (ω : ℂ)) *
            (sampleCrossAutocovMatrix X u i j : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun k _ ↦
      (hcont_term u k).intervalIntegrable (μ := MeasureTheory.volume) _ _]
    have hinner :
        ∑ k ∈ S, ∫ lam in (0 : ℝ)..(2 * Real.pi),
            (K ((u : ℝ) / M) : ℂ) * Complex.exp (-Complex.I * (u : ℂ) * (ω : ℂ)) *
              (sampleCrossAutocovMatrix X k i j : ℂ) *
              Complex.exp (Complex.I * ((u - k : ℤ) : ℂ) * (lam : ℂ)) =
          ∑ k ∈ S, if k = u then
            (2 * Real.pi : ℂ) *
              ((K ((u : ℝ) / M) : ℂ) * Complex.exp (-Complex.I * (u : ℂ) * (ω : ℂ)) *
                (sampleCrossAutocovMatrix X k i j : ℂ))
          else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, integral_exp_I_int_mul]
      by_cases hku : k = u
      · subst hku
        simp [mul_comm]
      · have hne : u - k ≠ 0 := sub_ne_zero.mpr (Ne.symm hku)
        simp [hku, hne]
    rw [hinner, Finset.sum_ite_eq' _ u, ite_eq_left_iff.mpr fun h ↦ absurd hu h]
  rw [heval, lagWindowEstimator_apply]
  have hcoeff :
      ((M / (2 * Real.pi) : ℝ) : ℂ) * ((M : ℂ)⁻¹ * ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (2 * Real.pi : ℂ)) = (2 * Real.pi : ℂ)⁻¹ := by
    push_cast
    field_simp [hMC, h2pi]
  rw [← mul_assoc, ← mul_assoc, mul_assoc ((M / (2 * Real.pi) : ℝ) : ℂ), hcoeff]

private lemma sum_dvd_sub_Icc {n : ℕ} (hn : 1 ≤ n) {u : ℤ}
    (hu : u ∈ Finset.Icc (-(n - 1 : ℤ)) (n - 1 : ℤ)) (f : ℤ → ℂ) :
    ∑ v ∈ Finset.Icc (-(n - 1 : ℤ)) (n - 1 : ℤ), (if (n : ℤ) ∣ (u - v) then f v else 0) =
      f u + (if 1 ≤ u then f (u - (n : ℤ)) else 0) +
        (if u ≤ -1 then f (u + (n : ℤ)) else 0) := by
  simp only [mem_Icc] at hu
  have hsplit : ∀ v ∈ Finset.Icc (-(n - 1 : ℤ)) (n - 1 : ℤ),
      (if (n : ℤ) ∣ (u - v) then f v else 0) =
        (if v = u then f v else 0) +
        (if v = u - (n : ℤ) then f v else 0) +
        (if v = u + (n : ℤ) then f v else 0) := by
    intro v hv
    simp only [mem_Icc] at hv
    by_cases h1 : v = u
    · rcases h1 with rfl
      have h2 : ¬ v = v - (n : ℤ) := by omega
      have h3 : ¬ v = v + (n : ℤ) := by omega
      simp [h2, h3]
    · by_cases h2 : v = u - (n : ℤ)
      · rcases h2 with rfl
        have h3 : ¬ u - (n : ℤ) = u + (n : ℤ) := by omega
        simp [h1, h3]
      · by_cases h3 : v = u + (n : ℤ)
        · rcases h3 with rfl
          simp [h1, h2]
        · have hnd : ¬ (n : ℤ) ∣ (u - v) := by
            rintro ⟨q, hq⟩
            have hq_range : q = -1 ∨ q = 0 ∨ q = 1 := by
              by_contra hnot
              push Not at hnot
              rcases hnot with ⟨hqm1, hq0, hq1⟩
              have hq_ge : 2 ≤ q ∨ q ≤ -2 := by omega
              rcases hq_ge with hge | hle
              · have : (n : ℤ) * 2 ≤ (n : ℤ) * q :=
                  mul_le_mul_of_nonneg_left hge (by omega)
                omega
              · have : (n : ℤ) * q ≤ (n : ℤ) * (-2) :=
                  mul_le_mul_of_nonneg_left hle (by omega)
                omega
            rcases hq_range with rfl | rfl | rfl <;> omega
          simp [h1, h2, h3, hnd]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq']
  have hu_mem : u ∈ Finset.Icc (-(n - 1 : ℤ)) (n - 1 : ℤ) := by simp only [mem_Icc]; omega
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hu_mem h]
  have hsub_iff : u - (n : ℤ) ∈ Finset.Icc (-(n - 1 : ℤ)) (n - 1 : ℤ) ↔ 1 ≤ u := by
    simp only [mem_Icc]; omega
  have hadd_iff : u + (n : ℤ) ∈ Finset.Icc (-(n - 1 : ℤ)) (n - 1 : ℤ) ↔ u ≤ -1 := by
    simp only [mem_Icc]; omega
  simp only [hsub_iff, hadd_iff]

/-- **Exact discrete $n$-point Fourier grid aliasing decomposition.** For sample size $n \ge 1$,
nonzero bandwidth $M \ne 0$, lag window $K$, sample $X$, and frequency $\omega \in \mathbb{R}$,
the discrete smoothed periodogram equals the lag-window estimator plus an explicit lag-aliasing
remainder supported on wrapped lags $u \pm n$. -/
theorem smoothedPeriodogram_eq_lagWindowEstimator_add_aliasing {n p : ℕ}
    (hn : 1 ≤ n) (K : ℝ → ℝ) {M : ℝ} (hM : M ≠ 0)
    (X : Fin n → (Fin p → ℝ)) (ω : ℝ) (i j : Fin p) :
    smoothedPeriodogram K M X ω i j =
      lagWindowEstimator K M X ω i j +
        (2 * Real.pi : ℂ)⁻¹ *
          (∑ u ∈ Finset.Icc (1 : ℤ) (n - 1 : ℤ),
             (K ((u : ℝ) / M) : ℂ) * Complex.exp (-Complex.I * (u : ℂ) * (ω : ℂ)) *
               (sampleCrossAutocovMatrix X (u - (n : ℤ)) i j : ℂ) +
           ∑ u ∈ Finset.Icc (-(n - 1 : ℤ)) (-1 : ℤ),
             (K ((u : ℝ) / M) : ℂ) * Complex.exp (-Complex.I * (u : ℂ) * (ω : ℂ)) *
               (sampleCrossAutocovMatrix X (u + (n : ℤ)) i j : ℂ)) := by
  have hMC : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set S : Finset ℤ := Finset.Icc (-(n - 1 : ℤ)) (n - 1 : ℤ)
  rw [smoothedPeriodogram_apply]
  have hsum_swap :
      ((M / (n : ℝ) : ℝ) : ℂ) *
          ∑ k ∈ Finset.range n,
            lagWindowSpectralKernel K n M (ω - fourierFreq n ((k : ℤ) + 1)) *
              periodogramMatrix X (fourierFreq n ((k : ℤ) + 1)) i j =
        (2 * Real.pi : ℂ)⁻¹ *
          ∑ u ∈ S,
            (K ((u : ℝ) / M) : ℂ) * Complex.exp (-Complex.I * (u : ℂ) * (ω : ℂ)) *
              ∑ v ∈ S,
                if (n : ℤ) ∣ (u - v) then (sampleCrossAutocovMatrix X v i j : ℂ) else 0 := by
    have hcoeff : ((M / (n : ℝ) : ℝ) : ℂ) * ((M : ℂ)⁻¹ * ((2 * Real.pi : ℝ) : ℂ)⁻¹) =
        (2 * Real.pi : ℂ)⁻¹ * (n : ℂ)⁻¹ := by
      push_cast
      field_simp [hMC, hnC]
    have hstep1 :
        ((M / (n : ℝ) : ℝ) : ℂ) *
            ∑ k ∈ Finset.range n,
              lagWindowSpectralKernel K n M (ω - fourierFreq n ((k : ℤ) + 1)) *
                periodogramMatrix X (fourierFreq n ((k : ℤ) + 1)) i j =
          (2 * Real.pi : ℂ)⁻¹ *
            ((n : ℂ)⁻¹ *
              ∑ u ∈ S, ∑ v ∈ S, ∑ k ∈ Finset.range n,
                (K ((u : ℝ) / M) : ℂ) * Complex.exp (-Complex.I * (u : ℂ) * (ω : ℂ)) *
                  (sampleCrossAutocovMatrix X v i j : ℂ) *
                  Complex.exp (Complex.I * ((u - v : ℤ) : ℂ) *
                    (fourierFreq n ((k : ℤ) + 1) : ℂ))) := by
      have hexp :
          ∑ k ∈ Finset.range n,
              lagWindowSpectralKernel K n M (ω - fourierFreq n ((k : ℤ) + 1)) *
                periodogramMatrix X (fourierFreq n ((k : ℤ) + 1)) i j =
            ((M : ℂ)⁻¹ * ((2 * Real.pi : ℝ) : ℂ)⁻¹) *
              ∑ k ∈ Finset.range n, ∑ u ∈ S, ∑ v ∈ S,
                (K ((u : ℝ) / M) : ℂ) * Complex.exp (-Complex.I * (u : ℂ) * (ω : ℂ)) *
                  (sampleCrossAutocovMatrix X v i j : ℂ) *
                  Complex.exp (Complex.I * ((u - v : ℤ) : ℂ) *
                    (fourierFreq n ((k : ℤ) + 1) : ℂ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦
          lagWindowSpectralKernel_mul_periodogramMatrix K M X ω
            (fourierFreq n ((k : ℤ) + 1)) i j
      rw [hexp, ← mul_assoc, hcoeff, mul_assoc]
      congr 2
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hstep1]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.mul_sum]
    have horth := discrete_fourier_orthogonality hn (u - v)
    calc (n : ℂ)⁻¹ *
            ((K ((u : ℝ) / M) : ℂ) * Complex.exp (-Complex.I * (u : ℂ) * (ω : ℂ)) *
              (sampleCrossAutocovMatrix X v i j : ℂ) *
              ∑ k ∈ Finset.range n,
                Complex.exp (Complex.I * ((u - v : ℤ) : ℂ) *
                  (fourierFreq n ((k : ℤ) + 1) : ℂ)))
        = (K ((u : ℝ) / M) : ℂ) * Complex.exp (-Complex.I * (u : ℂ) * (ω : ℂ)) *
            ((sampleCrossAutocovMatrix X v i j : ℂ) *
              ((n : ℂ)⁻¹ * ∑ k ∈ Finset.range n,
                Complex.exp (Complex.I * ((u - v : ℤ) : ℂ) *
                  (fourierFreq n ((k : ℤ) + 1) : ℂ)))) := by ring
      _ = (K ((u : ℝ) / M) : ℂ) * Complex.exp (-Complex.I * (u : ℂ) * (ω : ℂ)) *
            ((sampleCrossAutocovMatrix X v i j : ℂ) *
              (if (n : ℤ) ∣ (u - v) then 1 else 0)) := by rw [horth]
      _ = _ := by split_ifs <;> simp
  rw [hsum_swap]
  have hinner :
      ∑ u ∈ S, (K ((u : ℝ) / M) : ℂ) * Complex.exp (-Complex.I * (u : ℂ) * (ω : ℂ)) *
          ∑ v ∈ S, (if (n : ℤ) ∣ (u - v) then (sampleCrossAutocovMatrix X v i j : ℂ) else 0) =
        ∑ u ∈ S, (K ((u : ℝ) / M) : ℂ) * Complex.exp (-Complex.I * (u : ℂ) * (ω : ℂ)) *
            (sampleCrossAutocovMatrix X u i j : ℂ) +
        (∑ u ∈ Finset.Icc (1 : ℤ) (n - 1 : ℤ),
          (K ((u : ℝ) / M) : ℂ) * Complex.exp (-Complex.I * (u : ℂ) * (ω : ℂ)) *
            (sampleCrossAutocovMatrix X (u - (n : ℤ)) i j : ℂ) +
         ∑ u ∈ Finset.Icc (-(n - 1 : ℤ)) (-1 : ℤ),
          (K ((u : ℝ) / M) : ℂ) * Complex.exp (-Complex.I * (u : ℂ) * (ω : ℂ)) *
            (sampleCrossAutocovMatrix X (u + (n : ℤ)) i j : ℂ)) := by
    have hrew :
        ∑ u ∈ S, (K ((u : ℝ) / M) : ℂ) * Complex.exp (-Complex.I * (u : ℂ) * (ω : ℂ)) *
            ∑ v ∈ S,
              (if (n : ℤ) ∣ (u - v) then (sampleCrossAutocovMatrix X v i j : ℂ) else 0) =
          ∑ u ∈ S,
            ((K ((u : ℝ) / M) : ℂ) * Complex.exp (-Complex.I * (u : ℂ) * (ω : ℂ)) *
                (sampleCrossAutocovMatrix X u i j : ℂ) +
              ((if 1 ≤ u then
                  (K ((u : ℝ) / M) : ℂ) * Complex.exp (-Complex.I * (u : ℂ) * (ω : ℂ)) *
                    (sampleCrossAutocovMatrix X (u - (n : ℤ)) i j : ℂ)
                else 0) +
               (if u ≤ -1 then
                  (K ((u : ℝ) / M) : ℂ) * Complex.exp (-Complex.I * (u : ℂ) * (ω : ℂ)) *
                    (sampleCrossAutocovMatrix X (u + (n : ℤ)) i j : ℂ)
                else 0))) := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [sum_dvd_sub_Icc hn hu (fun v ↦ (sampleCrossAutocovMatrix X v i j : ℂ))]
      split_ifs <;> ring
    rw [hrew, Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    congr 1
    · rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext u; simp only [S, mem_filter, mem_Icc]; omega
    · rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext u; simp only [S, mem_filter, mem_Icc]; omega
  rw [hinner, mul_add, ← lagWindowEstimator_apply]

end ConvolutionAndAliasing

/-! ### Expectation of the lag-window estimator -/

section Expectation

/-- **Exact expectation of the multivariate lag-window spectral density estimator.** For any
zero-mean multivariate weakly stationary process $X$ and sample size $n > 0$,
\[
  \int_\Omega \widehat{f}_{K, M}(\omega; X_1, \dots, X_n)_{i, j}\, d\mu
  = \frac{1}{2\pi} \sum_{u = -(n - 1)}^{n - 1}
      K(u / M) e^{-i u \omega} \left(1 - \frac{|u|}{n}\right) \Gamma(u)_{i, j}.
\] -/
theorem integral_lagWindowEstimator {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    {X : ℤ → Ω → (Fin p → ℝ)} {μ : Measure Ω}
    (hX : IsMultivariateWeaklyStationary X μ)
    (hzero : ∀ (t : ℤ) (i : Fin p), ∫ ω, X t ω i ∂μ = 0)
    (K : ℝ → ℝ) (M : ℝ) {n : ℕ} (hn : 0 < n) (ω : ℝ) (i j : Fin p) :
    ∫ ξ, lagWindowEstimator K M (fun t : Fin n ↦ X (t.1 + 1 : ℤ) ξ) ω i j ∂μ =
      (2 * Real.pi : ℂ)⁻¹ *
        ∑ u ∈ Finset.Icc (-(n - 1 : ℤ)) (n - 1 : ℤ),
          (K ((u : ℝ) / M) : ℂ) * Complex.exp (-Complex.I * (u : ℂ) * (ω : ℂ)) *
            (((1 - (u.natAbs : ℝ) / (n : ℝ)) * crossAutocovMatrix X μ u i j : ℝ) : ℂ) := by
  have hint_sample :
      ∀ u : ℤ, Integrable
        (fun ξ ↦ sampleCrossAutocovMatrix (fun t : Fin n ↦ X (t.1 + 1 : ℤ) ξ) u i j) μ := by
    intro u
    simp only [sampleCrossAutocovMatrix_apply]
    refine Integrable.const_mul (integrable_finsetSum _ fun q _ ↦ ?_) _
    exact (hX.memLp_coord (q.1.1 + 1 : ℤ) i).integrable_mul (hX.memLp_coord (q.2.1 + 1 : ℤ) j)
  have hrew :
      (fun ξ ↦ lagWindowEstimator K M (fun t : Fin n ↦ X (t.1 + 1 : ℤ) ξ) ω i j) =
        fun ξ ↦ (2 * Real.pi : ℂ)⁻¹ *
          ∑ u ∈ Finset.Icc (-(n - 1 : ℤ)) (n - 1 : ℤ),
            (K ((u : ℝ) / M) : ℂ) * Complex.exp (-Complex.I * (u : ℂ) * (ω : ℂ)) *
              (sampleCrossAutocovMatrix (fun t : Fin n ↦ X (t.1 + 1 : ℤ) ξ) u i j : ℂ) :=
    funext fun ξ ↦ lagWindowEstimator_apply K M (fun t : Fin n ↦ X (t.1 + 1 : ℤ) ξ) ω i j
  rw [hrew, integral_const_mul, integral_finsetSum]
  · congr 1
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [integral_const_mul, integral_complex_ofReal,
      integral_sampleCrossAutocovMatrix hX hzero hn hu i j]
  · intro u _
    exact (Complex.ofRealCLM.integrable_comp (hint_sample u)).const_mul _

end Expectation

/-! ### Lag-window kernels and $L^2$ constant -/

section LagWindowKernels

/-- The $L^2$ energy constant $\int_{-1}^1 K(u)^2\, du$ of a lag-window kernel $K$. -/
noncomputable def lagWindowKernelL2Const (K : ℝ → ℝ) : ℝ :=
  ∫ u in (-1 : ℝ)..1, (K u) ^ 2

/-- Definitional equality for `ProbabilityTheory.lagWindowKernelL2Const`. -/
theorem lagWindowKernelL2Const_def (K : ℝ → ℝ) :
    lagWindowKernelL2Const K = ∫ u in (-1 : ℝ)..1, (K u) ^ 2 := by rfl

/-- The $L^2$ energy constant of any lag-window kernel is nonnegative. -/
theorem lagWindowKernelL2Const_nonneg (K : ℝ → ℝ) : 0 ≤ lagWindowKernelL2Const K := by
  rw [lagWindowKernelL2Const_def]
  exact intervalIntegral.integral_nonneg (by norm_num) fun u _ ↦ sq_nonneg (K u)

/-- The rectangular (truncated uniform) lag-window kernel $K(u) = \mathbf{1}_{|u| \le 1}$. -/
noncomputable def uniformLagKernel (u : ℝ) : ℝ :=
  if |u| ≤ 1 then 1 else 0

/-- Definitional equality for `ProbabilityTheory.uniformLagKernel`. -/
theorem uniformLagKernel_def :
    uniformLagKernel = fun u : ℝ ↦ if |u| ≤ 1 then 1 else 0 := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.uniformLagKernel`. -/
@[simp, grind =]
theorem uniformLagKernel_apply (u : ℝ) :
    uniformLagKernel u = if |u| ≤ 1 then 1 else 0 := by rfl

/-- The uniform lag-window kernel is even. -/
theorem uniformLagKernel_even (u : ℝ) : uniformLagKernel (-u) = uniformLagKernel u := by
  simp [uniformLagKernel_apply, abs_neg]

/-- The uniform lag-window kernel takes value $1$ at $0$. -/
theorem uniformLagKernel_zero : uniformLagKernel 0 = 1 := by
  simp [uniformLagKernel_apply]

/-- The $L^2$ constant of the uniform lag-window kernel equals $2$. -/
theorem lagWindowKernelL2Const_uniformLagKernel :
    lagWindowKernelL2Const uniformLagKernel = 2 := by
  rw [lagWindowKernelL2Const_def]
  have hcongr :
      ∫ u in (-1 : ℝ)..1, (uniformLagKernel u) ^ 2 = ∫ _u in (-1 : ℝ)..1, (1 : ℝ) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
    have habs : |u| ≤ 1 := abs_le.mpr hu
    simp [uniformLagKernel_apply, habs]
  rw [hcongr, intervalIntegral.integral_const]
  norm_num

/-- The Bartlett (triangular) lag-window kernel $K(u) = \max(1 - |u|, 0)$. -/
noncomputable def bartlettLagKernel (u : ℝ) : ℝ :=
  if |u| ≤ 1 then 1 - |u| else 0

/-- Definitional equality for `ProbabilityTheory.bartlettLagKernel`. -/
theorem bartlettLagKernel_def :
    bartlettLagKernel = fun u : ℝ ↦ if |u| ≤ 1 then 1 - |u| else 0 := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.bartlettLagKernel`. -/
@[simp, grind =]
theorem bartlettLagKernel_apply (u : ℝ) :
    bartlettLagKernel u = if |u| ≤ 1 then 1 - |u| else 0 := by rfl

/-- The Bartlett lag-window kernel is even. -/
theorem bartlettLagKernel_even (u : ℝ) : bartlettLagKernel (-u) = bartlettLagKernel u := by
  simp [bartlettLagKernel_apply, abs_neg]

/-- The Bartlett lag-window kernel takes value $1$ at $0$. -/
theorem bartlettLagKernel_zero : bartlettLagKernel 0 = 1 := by
  simp [bartlettLagKernel_apply]

/-- The Bartlett lag-window kernel is everywhere nonnegative. -/
theorem bartlettLagKernel_nonneg (u : ℝ) : 0 ≤ bartlettLagKernel u := by
  rw [bartlettLagKernel_apply]
  split_ifs with h
  · linarith
  · exact le_rfl

/-- The Bartlett lag-window kernel is $1$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_bartlettLagKernel : LipschitzWith 1 bartlettLagKernel := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hmax : ∀ u : ℝ, bartlettLagKernel u = max (1 - |u|) 0 := by
    intro u
    rw [bartlettLagKernel_apply]
    split_ifs with h
    · exact (max_eq_left (by linarith)).symm
    · exact (max_eq_right (by linarith)).symm
  rw [hmax x, hmax y, NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  have hstep1 : |max (1 - |x|) 0 - max (1 - |y|) 0| ≤ |(1 - |x|) - (1 - |y|)| := by
    simpa [abs_sub_comm] using abs_max_sub_max_le_abs (1 - |x|) (1 - |y|) 0
  have hstep2 : |(1 - |x|) - (1 - |y|)| = |(|x| - |y|)| := by
    rw [show (1 - |x|) - (1 - |y|) = -(|x| - |y|) by ring, abs_neg]
  exact hstep1.trans (hstep2.le.trans (abs_abs_sub_abs_le_abs_sub x y))

/-- The $L^2$ constant of the Bartlett lag-window kernel equals $2 / 3$. -/
theorem lagWindowKernelL2Const_bartlettLagKernel :
    lagWindowKernelL2Const bartlettLagKernel = 2 / 3 := by
  rw [lagWindowKernelL2Const_def]
  have hcont : Continuous (fun u : ℝ ↦ (bartlettLagKernel u) ^ 2) :=
    lipschitzWith_bartlettLagKernel.continuous.pow 2
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-1) 0) (hcont.intervalIntegrable 0 1)]
  have hleft : ∫ u in (-1 : ℝ)..0, (bartlettLagKernel u) ^ 2 = 1 / 3 := by
    have hcongr :
        ∫ u in (-1 : ℝ)..0, (bartlettLagKernel u) ^ 2 = ∫ u in (-1 : ℝ)..0, (1 + u) ^ 2 := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hu
      have habs : |u| = -u := abs_of_nonpos hu.2
      have hle : |u| ≤ 1 := by linarith [hu.1]
      rw [bartlettLagKernel_apply, ite_eq_left_iff.mpr fun h ↦ absurd hle h, habs]
      ring
    rw [hcongr]
    have hderiv : ∀ u ∈ Set.uIcc (-1 : ℝ) 0,
        HasDerivAt (fun x : ℝ ↦ (1 + x) ^ 3 / 3) ((1 + u) ^ 2) u := fun u _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 u := (hasDerivAt_id u).const_add 1
      convert (h1.pow 3).div_const 3 using 1
      ring
    have hint : IntervalIntegrable (fun u : ℝ ↦ (1 + u) ^ 2) MeasureTheory.volume (-1) 0 :=
      (Continuous.pow (continuous_const.add continuous_id) 2).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    norm_num
  have hright : ∫ u in (0 : ℝ)..1, (bartlettLagKernel u) ^ 2 = 1 / 3 := by
    have hcongr :
        ∫ u in (0 : ℝ)..1, (bartlettLagKernel u) ^ 2 = ∫ u in (0 : ℝ)..1, (1 - u) ^ 2 := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
      have habs : |u| = u := abs_of_nonneg hu.1
      have hle : |u| ≤ 1 := by linarith [hu.2]
      rw [bartlettLagKernel_apply, ite_eq_left_iff.mpr fun h ↦ absurd hle h, habs]
    rw [hcongr]
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ -((1 - x) ^ 3 / 3)) ((1 - u) ^ 2) u := fun u _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := (hasDerivAt_id u).const_sub 1
      convert ((h1.pow 3).div_const 3).neg using 1
      ring
    have hint : IntervalIntegrable (fun u : ℝ ↦ (1 - u) ^ 2) MeasureTheory.volume 0 1 :=
      (Continuous.pow (continuous_const.sub continuous_id) 2).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    norm_num
  rw [hleft, hright]
  norm_num

/-- Standard regularity class for compactly supported lag-window kernels on $[-1, 1]$: even,
globally bounded, vanishing for $|u| > 1$, normalized by $K(0) = 1$, Lipschitz continuous on
$[-1, 1]$, and square-integrable on $[-1, 1]$. -/
def IsLagWindowKernel (K : ℝ → ℝ) : Prop :=
  (∀ u : ℝ, K (-u) = K u) ∧
    (∃ B : ℝ, ∀ u : ℝ, |K u| ≤ B) ∧
    (∀ u : ℝ, 1 < |u| → K u = 0) ∧
    K 0 = 1 ∧
    (∃ L : ℝ≥0, LipschitzOnWith L K (Set.Icc (-1) 1)) ∧
    IntervalIntegrable (fun u ↦ (K u) ^ 2) MeasureTheory.volume (-1) 1

/-- Definitional equality for `ProbabilityTheory.IsLagWindowKernel`. -/
theorem isLagWindowKernel_def (K : ℝ → ℝ) :
    IsLagWindowKernel K =
      ((∀ u : ℝ, K (-u) = K u) ∧
        (∃ B : ℝ, ∀ u : ℝ, |K u| ≤ B) ∧
        (∀ u : ℝ, 1 < |u| → K u = 0) ∧
        K 0 = 1 ∧
        (∃ L : ℝ≥0, LipschitzOnWith L K (Set.Icc (-1) 1)) ∧
        IntervalIntegrable (fun u ↦ (K u) ^ 2) MeasureTheory.volume (-1) 1) := by rfl

/-- Unfolding equivalence characterizing `ProbabilityTheory.IsLagWindowKernel`. -/
@[simp, grind =]
theorem isLagWindowKernel_iff {K : ℝ → ℝ} :
    IsLagWindowKernel K ↔
      (∀ u : ℝ, K (-u) = K u) ∧
        (∃ B : ℝ, ∀ u : ℝ, |K u| ≤ B) ∧
        (∀ u : ℝ, 1 < |u| → K u = 0) ∧
        K 0 = 1 ∧
        (∃ L : ℝ≥0, LipschitzOnWith L K (Set.Icc (-1) 1)) ∧
        IntervalIntegrable (fun u ↦ (K u) ^ 2) MeasureTheory.volume (-1) 1 := Iff.rfl

/-- The Bartlett lag-window kernel belongs to `ProbabilityTheory.IsLagWindowKernel`. -/
theorem isLagWindowKernel_bartlettLagKernel : IsLagWindowKernel bartlettLagKernel := by
  rw [isLagWindowKernel_iff]
  refine ⟨bartlettLagKernel_even, ⟨1, fun u ↦ ?_⟩, fun u hu ↦ ?_, bartlettLagKernel_zero,
    ⟨1, lipschitzWith_bartlettLagKernel.lipschitzOnWith⟩,
    (lipschitzWith_bartlettLagKernel.continuous.pow 2).intervalIntegrable (-1) 1⟩
  · rw [abs_of_nonneg (bartlettLagKernel_nonneg u), bartlettLagKernel_apply]
    split_ifs with h
    · linarith [abs_nonneg u]
    · norm_num
  · rw [bartlettLagKernel_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hu)]

/-- The uniform lag-window kernel belongs to `ProbabilityTheory.IsLagWindowKernel`. -/
theorem isLagWindowKernel_uniformLagKernel : IsLagWindowKernel uniformLagKernel := by
  rw [isLagWindowKernel_iff]
  refine ⟨uniformLagKernel_even, ⟨1, fun u ↦ ?_⟩, fun u hu ↦ ?_, uniformLagKernel_zero,
    ⟨0, ?_⟩, ?_⟩
  · rw [uniformLagKernel_apply]
    split_ifs <;> norm_num
  · rw [uniformLagKernel_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hu)]
  · intro x hx y hy
    have hxu : uniformLagKernel x = 1 := by
      rw [uniformLagKernel_apply, ite_eq_left_iff.mpr fun h ↦ absurd (abs_le.mpr hx) h]
    have hyu : uniformLagKernel y = 1 := by
      rw [uniformLagKernel_apply, ite_eq_left_iff.mpr fun h ↦ absurd (abs_le.mpr hy) h]
    rw [hxu, hyu]
    simp
  · refine (intervalIntegrable_const (c := (1 : ℝ))).congr fun u hu ↦ ?_
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
    have habs : |u| ≤ 1 := abs_le.mpr ⟨hu.1.le, hu.2⟩
    simp [uniformLagKernel_apply, habs]

/-- There exists a regular lag-window kernel whose $L^2$ constant is strictly less than $1$
(witnessed by the Bartlett kernel with constant $2 / 3$). -/
theorem exists_isLagWindowKernel_l2Const_lt_one :
    ∃ K : ℝ → ℝ, IsLagWindowKernel K ∧ lagWindowKernelL2Const K < 1 := by
  refine ⟨bartlettLagKernel, isLagWindowKernel_bartlettLagKernel, ?_⟩
  rw [lagWindowKernelL2Const_bartlettLagKernel]
  norm_num

/-- **Explicit $n = 2$ non-zero discrete aliasing witness.** On the two-point constant scalar
sample $X = (1, 1)$ with bandwidth $M = 1$, uniform lag kernel, and angular frequency
$\omega = 0$, the discrete smoothed periodogram strictly differs from the lag-window estimator
by $(2\pi)^{-1} \ne 0$. -/
theorem exists_smoothedPeriodogram_ne_lagWindowEstimator :
    ∃ (n p : ℕ) (K : ℝ → ℝ) (M : ℝ) (X : Fin n → (Fin p → ℝ)) (ω : ℝ),
      1 ≤ n ∧ M ≠ 0 ∧ IsLagWindowKernel K ∧
        smoothedPeriodogram K M X ω ≠ lagWindowEstimator K M X ω := by
  let X : Fin 2 → (Fin 1 → ℝ) := ![![1], ![1]]
  refine ⟨2, 1, uniformLagKernel, 1, X, 0, by omega, one_ne_zero,
    isLagWindowKernel_uniformLagKernel, ?_⟩
  intro heq
  have h00 := congr_fun (congr_fun heq 0) 0
  rw [smoothedPeriodogram_eq_lagWindowEstimator_add_aliasing (by omega) uniformLagKernel
    one_ne_zero X 0 0 0] at h00
  have hrem_zero :
      (2 * Real.pi : ℂ)⁻¹ *
        (∑ u ∈ Finset.Icc (1 : ℤ) ((2 : ℕ) - 1 : ℤ),
           (uniformLagKernel ((u : ℝ) / 1) : ℂ) *
             Complex.exp (-Complex.I * (u : ℂ) * ((0 : ℝ) : ℂ)) *
             (sampleCrossAutocovMatrix X (u - (2 : ℕ)) 0 0 : ℂ) +
         ∑ u ∈ Finset.Icc (-((2 : ℕ) - 1 : ℤ)) (-1 : ℤ),
           (uniformLagKernel ((u : ℝ) / 1) : ℂ) *
             Complex.exp (-Complex.I * (u : ℂ) * ((0 : ℝ) : ℂ)) *
             (sampleCrossAutocovMatrix X (u + (2 : ℕ)) 0 0 : ℂ)) = 0 :=
    add_left_cancel (h00.trans (add_zero _).symm)
  have hcov_neg1 : sampleCrossAutocovMatrix X (-1) 0 0 = (2 : ℝ)⁻¹ := by
    rw [sampleCrossAutocovMatrix_apply]
    have hfilt :
        ((Finset.univ ×ˢ Finset.univ : Finset (Fin 2 × Fin 2)).filter
          (fun q : Fin 2 × Fin 2 ↦ (q.1 : ℤ) - (q.2 : ℤ) = -1)) = {(0, 1)} := by decide
    rw [hfilt]
    simp [X]
  have hcov_pos1 : sampleCrossAutocovMatrix X 1 0 0 = (2 : ℝ)⁻¹ := by
    rw [sampleCrossAutocovMatrix_apply]
    have hfilt :
        ((Finset.univ ×ˢ Finset.univ : Finset (Fin 2 × Fin 2)).filter
          (fun q : Fin 2 × Fin 2 ↦ (q.1 : ℤ) - (q.2 : ℤ) = 1)) = {(1, 0)} := by decide
    rw [hfilt]
    simp [X]
  have hIcc1 : Finset.Icc (1 : ℤ) ((2 : ℕ) - 1 : ℤ) = {1} := by decide
  have hIccNeg1 : Finset.Icc (-((2 : ℕ) - 1 : ℤ)) (-1 : ℤ) = {-1} := by decide
  rw [hIcc1, hIccNeg1] at hrem_zero
  simp only [Finset.sum_singleton, Int.cast_one, Int.cast_neg, div_one, uniformLagKernel_apply,
    abs_one, abs_neg, le_refl, ↓reduceIte, Complex.ofReal_one, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, mul_one, one_mul] at hrem_zero
  rw [show (1 : ℤ) - (2 : ℕ) = -1 by omega, show (-1 : ℤ) + (2 : ℕ) = 1 by omega,
    hcov_neg1, hcov_pos1] at hrem_zero
  have hhalf : (((2 : ℝ)⁻¹ : ℝ) : ℂ) + (((2 : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by push_cast; ring
  rw [hhalf, mul_one] at hrem_zero
  exact inv_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hrem_zero

end LagWindowKernels

end ProbabilityTheory
