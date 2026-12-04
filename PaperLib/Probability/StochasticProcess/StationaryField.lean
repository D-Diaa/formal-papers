module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Probability.UniformOn

/-!
# Weakly Stationary Multivariate Random Fields, Spatial Filtering, and Spectral MSE

This module develops the $L^2$ second-order theory of multivariate complex-valued weakly
stationary random fields, Bochner spatial linear convolution filtering, and exact spectral
mean-squared prediction error identities:

1. **Multivariate Complex Weakly Stationary Random Fields**:
   `ProbabilityTheory.IsWeaklyStationaryField` on $(\Omega, P)$, additive commutative group $G$,
   and component index $\iota$: Hermitian reflection symmetry $C(-h) = C(h)^{\mathsf{H}}$,
   nonnegative diagonal variances, multivariate positive semidefiniteness of the covariance
   quadratic form, linear coregionalization $B Z$, and shift-rescale bivariate closure.
2. **Bochner Spatial Convolution Filtering**:
   `ProbabilityTheory.spatialFilter`, `ProbabilityTheory.spatialFilterRev`, and the unnormalized
   angular-frequency response `ProbabilityTheory.kernelFreqResponse` on a finite-dimensional real
   inner product space $E$ with Lebesgue volume. For jointly measurable weakly stationary fields
   and $L^1$ kernels, we prove $L^2$ integrability, mean-zero preservation, time-domain marginal
   and cross-covariance convolution formulas, spectral transfer identities, real-even kernel
   specializations, and the bivariate moving-average spectral density factorization
   $f_{kl}(\xi) = f_W(\xi) F_{g_k}(\xi) F_{g_l}(\xi)$.
3. **Exact $L^2$ Linear Prediction MSE Spectral Quadratic Form**:
   For a bivariate centered weakly stationary field $(Z_0, Z_1)$ with integrable spectral density
   matrix $f : E \to M_2(\mathbb{C})$ and any kernel $K \in L^1(E; \mathbb{C})$, we establish the
   exact spectral quadratic-form MSE identity, its completing-the-square Schur decomposition when
   $f(\xi) \succeq 0$ and $\mathrm{Re}\, f_{11}(\xi) > 0$, and the universal Wiener–Kolmogorov
   lower bound with equality at $F_K(\xi) = f_{01}(\xi) / f_{11}(\xi)$.
4. **Concrete `[Nontrivial]` Witnesses**:
   A fair Rademacher harmonic plane wave on `Bool` satisfying `IsWeaklyStationaryField`, and a
   norm-modulated Rademacher field failing weak stationarity for every mean and covariance.

## Main declarations

* `ProbabilityTheory.IsWeaklyStationaryField`, `ProbabilityTheory.isWeaklyStationaryField_iff`,
  `ProbabilityTheory.IsWeaklyStationaryField.cov_eq_of_zero`,
  `ProbabilityTheory.IsWeaklyStationaryField.cov_sub_of_zero`,
  `ProbabilityTheory.IsWeaklyStationaryField.cov_neg_apply`,
  `ProbabilityTheory.IsWeaklyStationaryField.cov_neg`,
  `ProbabilityTheory.IsWeaklyStationaryField.cov_zero_diag_re_nonneg`,
  `ProbabilityTheory.IsWeaklyStationaryField.cov_zero_diag_im`,
  `ProbabilityTheory.IsWeaklyStationaryField.integral_norm_sq_eq`,
  `ProbabilityTheory.IsWeaklyStationaryField.quadForm_nonneg`,
  `ProbabilityTheory.IsWeaklyStationaryField.linearMix`,
  `ProbabilityTheory.IsWeaklyStationaryField.shiftScalePair`.
* `ProbabilityTheory.spatialFilter`, `ProbabilityTheory.spatialFilter_def`,
  `ProbabilityTheory.spatialFilter_apply`, `ProbabilityTheory.spatialFilterRev`,
  `ProbabilityTheory.spatialFilterRev_def`, `ProbabilityTheory.spatialFilterRev_apply`,
  `ProbabilityTheory.spatialFilterRev_eq_spatialFilter_neg`,
  `ProbabilityTheory.spatialFilterRev_eq_spatialFilter_of_even`,
  `ProbabilityTheory.kernelFreqResponse`, `ProbabilityTheory.kernelFreqResponse_def`,
  `ProbabilityTheory.kernelFreqResponse_apply`, `ProbabilityTheory.kernelFreqResponse_im_eq_zero`,
  `ProbabilityTheory.kernelFreqResponse_eq_integral_neg_exp`.
* `ProbabilityTheory.IsWeaklyStationaryField.spatialFilter_memLp_two`,
  `ProbabilityTheory.IsWeaklyStationaryField.spatialFilter_integral_eq_zero`,
  `ProbabilityTheory.IsWeaklyStationaryField.spatialFilter_pair_cov_eq`,
  `ProbabilityTheory.IsWeaklyStationaryField.spatialFilter_cov_eq`,
  `ProbabilityTheory.IsWeaklyStationaryField.spatialFilterRev_cov_eq`,
  `ProbabilityTheory.IsWeaklyStationaryField.spatialFilter_cov_eq_of_real_even`,
  `ProbabilityTheory.IsWeaklyStationaryField.spatialFilter_cross_cov_eq`,
  `ProbabilityTheory.IsWeaklyStationaryField.spatialFilterRev_cross_cov_eq`,
  `ProbabilityTheory.IsWeaklyStationaryField.spatialFilter_cross_cov_eq_of_real`,
  `ProbabilityTheory.IsWeaklyStationaryField.spatialFilterRev_pair_cov_spectral`,
  `ProbabilityTheory.IsWeaklyStationaryField.spatialFilterRev_cov_spectral`,
  `ProbabilityTheory.IsWeaklyStationaryField.spatialFilter_cov_spectral`,
  `ProbabilityTheory.IsWeaklyStationaryField.spatialFilter_cov_spectral_of_real_even`,
  `ProbabilityTheory.IsWeaklyStationaryField.spatialFilterRev_cross_cov_spectral`,
  `ProbabilityTheory.IsWeaklyStationaryField.spatialFilter_cross_cov_spectral`,
  `ProbabilityTheory.IsWeaklyStationaryField.spatialFilter_cross_cov_spectral_of_real_even`,
  `ProbabilityTheory.IsWeaklyStationaryField.spatialFilterRev_movingAverage_pair`.
* `ProbabilityTheory.IsWeaklyStationaryField.predictionMSE_eq_spectral`,
  `ProbabilityTheory.IsWeaklyStationaryField.hermitian_quadForm_complete_sq`,
  `ProbabilityTheory.IsWeaklyStationaryField.schur_nonneg_of_posSemidef`,
  `ProbabilityTheory.IsWeaklyStationaryField.predictionMSE_eq_schur_add_sq`,
  `ProbabilityTheory.IsWeaklyStationaryField.predictionMSE_ge_schur`,
  `ProbabilityTheory.IsWeaklyStationaryField.predictionMSE_eq_schur_of_ae_eq`.
* `ProbabilityTheory.complexRademacherSign`, `ProbabilityTheory.rademacherHarmonicField`,
  `ProbabilityTheory.isWeaklyStationaryField_rademacherHarmonicField`,
  `ProbabilityTheory.not_isWeaklyStationaryField_normRademacherField`.
-/

@[expose] public section

open Complex Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate ComplexOrder ENNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Multivariate complex weakly stationary random fields -/

section WeaklyStationaryField

variable {Ω G ι : Type*} [MeasurableSpace Ω] [AddCommGroup G]

/-- A multivariate complex-valued random field `Z : ι → G → Ω → ℂ` on `(Ω, P)` indexed by an
additive commutative group `G` and component set `ι` is **weakly stationary** with mean vector
`μ : ι → ℂ` and matrix-valued covariance function `C : G → Matrix ι ι ℂ` if every coordinate
`Z i s` belongs to `L²(P)`, has expectation `μ i`, and satisfies
`∫ ω, (Z i (s + h) ω - μ i) * conj (Z j s ω - μ j) ∂P = C h i j` for all `i, j, s, h`. -/
structure IsWeaklyStationaryField (P : Measure Ω) (Z : ι → G → Ω → ℂ) (μ : ι → ℂ)
    (C : G → Matrix ι ι ℂ) : Prop where
  /-- Every component and spatial evaluation belongs to `L²(P)`. -/
  memLp_two : ∀ i s, MemLp (Z i s) 2 P
  /-- The mean vector is spatially invariant. -/
  integral_eq : ∀ i s, ∫ ω, Z i s ω ∂P = μ i
  /-- The cross-covariance depends only on the spatial lag `h`. -/
  cov_eq : ∀ i j s h, ∫ ω, (Z i (s + h) ω - μ i) * conj (Z j s ω - μ j) ∂P = C h i j

/-- Equivalence characterization of `IsWeaklyStationaryField`. -/
theorem isWeaklyStationaryField_iff {P : Measure Ω} {Z : ι → G → Ω → ℂ} {μ : ι → ℂ}
    {C : G → Matrix ι ι ℂ} :
    IsWeaklyStationaryField P Z μ C ↔
      (∀ i s, MemLp (Z i s) 2 P) ∧
      (∀ i s, ∫ ω, Z i s ω ∂P = μ i) ∧
      (∀ i j s h, ∫ ω, (Z i (s + h) ω - μ i) * conj (Z j s ω - μ j) ∂P = C h i j) :=
  ⟨fun h ↦ ⟨h.memLp_two, h.integral_eq, h.cov_eq⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

namespace IsWeaklyStationaryField

variable {P : Measure Ω} {Z : ι → G → Ω → ℂ} {μ : ι → ℂ} {C : G → Matrix ι ι ℂ}

/-- For a mean-zero weakly stationary field, `∫ ω, Z i (s + h) ω * conj (Z j s ω) ∂P = C h i j`. -/
theorem cov_eq_of_zero (hZ : IsWeaklyStationaryField P Z 0 C) (i j : ι) (s h : G) :
    ∫ ω, Z i (s + h) ω * conj (Z j s ω) ∂P = C h i j := by
  simpa using hZ.cov_eq i j s h

/-- For a mean-zero weakly stationary field, `∫ ω, Z i s ω * conj (Z j t ω) ∂P = C (s - t) i j`. -/
theorem cov_sub_of_zero (hZ : IsWeaklyStationaryField P Z 0 C) (i j : ι) (s t : G) :
    ∫ ω, Z i s ω * conj (Z j t ω) ∂P = C (s - t) i j := by
  have h := hZ.cov_eq_of_zero i j t (s - t); rwa [add_sub_cancel] at h

/-- Centered components of a weakly stationary field belong to `L²(P)` on a finite measure space. -/
theorem memLp_two_sub [IsFiniteMeasure P] (hZ : IsWeaklyStationaryField P Z μ C) (i : ι) (s : G) :
    MemLp (fun ω ↦ Z i s ω - μ i) 2 P :=
  (hZ.memLp_two i s).sub (memLp_const (μ i))

/-- Entrywise Hermitian reflection symmetry `C (-h) i j = conj (C h j i)`. -/
theorem cov_neg_apply (hZ : IsWeaklyStationaryField P Z μ C) (h : G) (i j : ι) :
    C (-h) i j = conj (C h j i) := by
  have h1 := hZ.cov_eq i j 0 (-h); have h2 := hZ.cov_eq j i (-h) h
  rw [zero_add] at h1; rw [neg_add_cancel] at h2
  rw [← h1, ← h2, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only; rw [map_mul, Complex.conj_conj, mul_comm]

/-- Matrix-valued Hermitian reflection symmetry `C (-h) = (C h)ᴴ`. -/
theorem cov_neg (hZ : IsWeaklyStationaryField P Z μ C) (h : G) : C (-h) = (C h)ᴴ := by
  ext i j; simp only [Matrix.conjTranspose_apply, RCLike.star_def, hZ.cov_neg_apply h i j]

/-- Diagonal lag-zero entries equal the mean squared centered norm. -/
theorem cov_zero_diag_eq_integral_norm_sq (hZ : IsWeaklyStationaryField P Z μ C) (i : ι) (s : G) :
    C 0 i i = ((∫ ω, ‖Z i s ω - μ i‖ ^ 2 ∂P : ℝ) : ℂ) := by
  have h := hZ.cov_eq i i s 0; rw [add_zero] at h
  rw [← h, ← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- For a mean-zero weakly stationary field, `∫ ω, ‖Z i s ω‖ ^ 2 ∂P = (C 0 i i).re`. -/
theorem integral_norm_sq_eq (hZ : IsWeaklyStationaryField P Z 0 C) (i : ι) (s : G) :
    ∫ ω, ‖Z i s ω‖ ^ 2 ∂P = (C 0 i i).re := by
  have h := hZ.cov_zero_diag_eq_integral_norm_sq i s
  simp only [Pi.zero_apply, sub_zero] at h; rw [h, Complex.ofReal_re]

/-- Lag-zero diagonal covariance entries have nonnegative real part. -/
theorem cov_zero_diag_re_nonneg (hZ : IsWeaklyStationaryField P Z μ C) (i : ι) :
    0 ≤ (C 0 i i).re := by
  rw [hZ.cov_zero_diag_eq_integral_norm_sq i 0, Complex.ofReal_re]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Lag-zero diagonal covariance entries are purely real (zero imaginary part). -/
theorem cov_zero_diag_im (hZ : IsWeaklyStationaryField P Z μ C) (i : ι) : (C 0 i i).im = 0 := by
  rw [hZ.cov_zero_diag_eq_integral_norm_sq i 0, Complex.ofReal_im]

private theorem integrable_centered_mul [IsFiniteMeasure P] (hZ : IsWeaklyStationaryField P Z μ C)
    (i j : ι) (s t : G) :
    Integrable (fun ω ↦ (Z i s ω - μ i) * conj (Z j t ω - μ j)) P :=
  (hZ.memLp_two_sub i s).integrable_mul
    (Complex.conjCLE.toContinuousLinearMap.comp_memLp' (hZ.memLp_two_sub j t))

private theorem integral_norm_mul_le_avg_var [IsFiniteMeasure P]
    (hZ : IsWeaklyStationaryField P Z 0 C) (i j : ι) (s t : G) :
    ∫ ω, ‖Z i s ω * conj (Z j t ω)‖ ∂P ≤ ((C 0 i i).re + (C 0 j j).re) / 2 := by
  have hmul : Integrable (fun ω ↦ Z i s ω * conj (Z j t ω)) P := by
    simpa using hZ.integrable_centered_mul i j s t
  have hi := (hZ.memLp_two i s).norm.integrable_sq
  have hj := (hZ.memLp_two j t).norm.integrable_sq
  calc
    ∫ ω, ‖Z i s ω * conj (Z j t ω)‖ ∂P ≤ ∫ ω, (‖Z i s ω‖ ^ 2 + ‖Z j t ω‖ ^ 2) / 2 ∂P :=
      integral_mono hmul.norm ((hi.add hj).div_const 2) fun ω ↦ by
        rw [norm_mul, RCLike.norm_conj]; nlinarith [sq_nonneg (‖Z i s ω‖ - ‖Z j t ω‖)]
    _ = ((C 0 i i).re + (C 0 j j).re) / 2 := by
      rw [integral_div, integral_add hi hj, hZ.integral_norm_sq_eq i s, hZ.integral_norm_sq_eq j t]

private theorem integral_norm_le_sqrt [IsProbabilityMeasure P]
    (hZ : IsWeaklyStationaryField P Z 0 C) (i : ι) (s : G) :
    ∫ ω, ‖Z i s ω‖ ∂P ≤ Real.sqrt (C 0 i i).re := by
  have h1 := (hZ.memLp_two i s).norm.integrable one_le_two
  have h2 := (hZ.memLp_two i s).norm.integrable_sq
  set m := ∫ ω', ‖Z i s ω'‖ ∂P
  have hvar : 0 ≤ ∫ ω, (‖Z i s ω‖ - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hvar' : ∫ ω, (‖Z i s ω‖ - m) ^ 2 ∂P = (C 0 i i).re - m ^ 2 := by
    have hsub : Integrable (fun ω ↦ ‖Z i s ω‖ ^ 2 - (2 * m) * ‖Z i s ω‖) P :=
      h2.sub (h1.const_mul (2 * m))
    calc
      ∫ ω, (‖Z i s ω‖ - m) ^ 2 ∂P
          = ∫ ω, ((‖Z i s ω‖ ^ 2 - (2 * m) * ‖Z i s ω‖) + m ^ 2) ∂P :=
        integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
      _ = (∫ ω, (‖Z i s ω‖ ^ 2 - (2 * m) * ‖Z i s ω‖) ∂P) + ∫ _ : Ω, m ^ 2 ∂P :=
        integral_add hsub (integrable_const _)
      _ = (C 0 i i).re - m ^ 2 := by
        rw [integral_sub h2 (h1.const_mul (2 * m)), integral_const, probReal_univ, one_smul,
          integral_const_mul, hZ.integral_norm_sq_eq i s]; ring
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- **Multivariate positive semidefiniteness**: for every finite collection of spatial locations
`s : Fin n → G` and complex weight matrix `a : ι → Fin n → ℂ` (with `[Fintype ι]`), the
Hermitian covariance quadratic form is real and nonnegative. -/
theorem quadForm_nonneg [IsFiniteMeasure P] [Fintype ι] (hZ : IsWeaklyStationaryField P Z μ C)
    (n : ℕ) (a : ι → Fin n → ℂ) (s : Fin n → G) :
    0 ≤ ∑ i : ι, ∑ j : ι, ∑ k : Fin n, ∑ l : Fin n,
      a i k * conj (a j l) * C (s k - s l) i j := by
  have hterm : ∀ i j k l, Integrable (fun ω ↦ a i k * conj (a j l) *
      ((Z i (s k) ω - μ i) * conj (Z j (s l) ω - μ j))) P := fun i j k l ↦
    (hZ.integrable_centered_mul i j (s k) (s l)).const_mul _
  have hcov : ∀ i j k l, a i k * conj (a j l) * C (s k - s l) i j =
      ∫ ω, a i k * conj (a j l) * ((Z i (s k) ω - μ i) * conj (Z j (s l) ω - μ j)) ∂P := by
    intro i j k l; have hc := hZ.cov_eq i j (s l) (s k - s l)
    rw [add_sub_cancel] at hc; rw [integral_const_mul, hc]
  have hsum_eq :
      (∑ i : ι, ∑ j : ι, ∑ k : Fin n, ∑ l : Fin n, a i k * conj (a j l) * C (s k - s l) i j) =
      ((∫ ω, ‖∑ i : ι, ∑ k : Fin n, a i k * (Z i (s k) ω - μ i)‖ ^ 2 ∂P : ℝ) : ℂ) := by
    have hswap : (∑ i : ι, ∑ j : ι, ∑ k : Fin n, ∑ l : Fin n,
        a i k * conj (a j l) * C (s k - s l) i j) =
        ∫ ω, ∑ i : ι, ∑ j : ι, ∑ k : Fin n, ∑ l : Fin n,
          a i k * conj (a j l) * ((Z i (s k) ω - μ i) * conj (Z j (s l) ω - μ j)) ∂P := by
      simp_rw [hcov]; symm
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hterm i j k l]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
        integrable_finsetSum _ fun l _ ↦ hterm i j k l]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hterm i j k l]
      refine Finset.sum_congr rfl fun k _ ↦ integral_finsetSum _ fun l _ ↦ hterm i j k l
    rw [hswap, ← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by rw [map_mul]; ring
  rw [hsum_eq, Complex.zero_le_real]; exact integral_nonneg fun _ ↦ sq_nonneg _

/-- **Linear mixing / coregionalization**: multiplying a weakly stationary random field by a
constant complex matrix `B : Matrix κ ι ℂ` yields a weakly stationary random field with mean
`B *ᵥ μ` and covariance matrix function `h ↦ B * C h * Bᴴ`. -/
theorem linearMix [IsFiniteMeasure P] [Fintype ι] {κ : Type*}
    (hZ : IsWeaklyStationaryField P Z μ C) (B : Matrix κ ι ℂ) :
    IsWeaklyStationaryField P
      (fun k s ω ↦ ∑ i : ι, B k i * Z i s ω) (B.mulVec μ) (fun h ↦ B * C h * Bᴴ) where
  memLp_two k s := memLp_finsetSum Finset.univ fun i _ ↦ (hZ.memLp_two i s).const_mul (B k i)
  integral_eq k s := by
    rw [integral_finsetSum _ fun i _ ↦ ((hZ.memLp_two i s).integrable one_le_two).const_mul _]
    simp only [Matrix.mulVec, dotProduct, integral_const_mul, hZ.integral_eq]
  cov_eq k l s h := by
    have hdiff : ∀ (m : κ) (t : G) (ω : Ω),
        (∑ i : ι, B m i * Z i t ω) - (B.mulVec μ) m = ∑ i : ι, B m i * (Z i t ω - μ i) :=
      fun m t ω ↦ by simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, ← mul_sub]
    have hterm : ∀ i j : ι, Integrable (fun ω ↦ B k i * conj (B l j) *
        ((Z i (s + h) ω - μ i) * conj (Z j s ω - μ j))) P :=
      fun i j ↦ (hZ.integrable_centered_mul i j (s + h) s).const_mul _
    have hexpand : ∀ ω, (∑ i : ι, B k i * (Z i (s + h) ω - μ i)) *
        conj (∑ j : ι, B l j * (Z j s ω - μ j)) =
        ∑ i : ι, ∑ j : ι, B k i * conj (B l j) *
          ((Z i (s + h) ω - μ i) * conj (Z j s ω - μ j)) := fun ω ↦ by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [map_mul]; ring
    simp_rw [hdiff, hexpand]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hterm i j]
    have hstep : ∀ i : ι, ∫ ω, ∑ j : ι, B k i * conj (B l j) *
        ((Z i (s + h) ω - μ i) * conj (Z j s ω - μ j)) ∂P =
        ∑ j : ι, B k i * C h i j * conj (B l j) := fun i ↦ by
      rw [integral_finsetSum _ fun j _ ↦ hterm i j]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, hZ.cov_eq i j s h]; ring
    simp_rw [hstep]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Finset.sum_mul]
    rw [Finset.sum_comm]

/-- **Spatial shift and scalar rescaling**: if `Z₂` is a univariate mean-zero weakly stationary
field with covariance `C₂ : G → ℂ` and `Z₁ s ω = α * Z₂ (s - u) ω`, then the bivariate pair
`(Z₁, Z₂)` is mean-zero weakly stationary with covariance matrix
`[[‖α‖^2 * C₂ h, α * C₂ (h - u)], [conj α * C₂ (h + u), C₂ h]]`. -/
theorem shiftScalePair {Z₂ : G → Ω → ℂ} {C₂ : G → ℂ}
    (hZ₂ : IsWeaklyStationaryField P (fun (_ : Unit) ↦ Z₂) 0 (fun h _ _ ↦ C₂ h))
    (α : ℂ) (u : G) :
    IsWeaklyStationaryField P
      (fun i : Fin 2 ↦ match i with | 0 => fun s ω ↦ α * Z₂ (s - u) ω | 1 => Z₂) 0
      (fun h ↦ Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => ((‖α‖ ^ 2 : ℝ) : ℂ) * C₂ h | 0, 1 => α * C₂ (h - u)
        | 1, 0 => conj α * C₂ (h + u) | 1, 1 => C₂ h) where
  memLp_two i s := by
    fin_cases i
    · exact (hZ₂.memLp_two () (s - u)).const_mul α
    · exact hZ₂.memLp_two () s
  integral_eq i s := by
    fin_cases i
    · simp only [Pi.zero_apply, integral_const_mul, hZ₂.integral_eq () (s - u), mul_zero]
    · exact hZ₂.integral_eq () s
  cov_eq i j s h := by
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Pi.zero_apply, sub_zero, Matrix.of_apply]
    · have hsub : s + h - u = s - u + h := by abel
      have hre : ∀ ω, α * Z₂ (s - u + h) ω * conj (α * Z₂ (s - u) ω) =
          ((‖α‖ ^ 2 : ℝ) : ℂ) * (Z₂ (s - u + h) ω * conj (Z₂ (s - u) ω)) := fun ω ↦ by
        rw [map_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; ring
      simp_rw [hsub, hre, integral_const_mul, hZ₂.cov_eq_of_zero () () (s - u) h]
    · have hsub : s + h - u = s + (h - u) := by abel
      simp_rw [hsub, mul_assoc, integral_const_mul, hZ₂.cov_eq_of_zero () () s (h - u)]
    · have hsub : s + h - (s - u) = h + u := by abel
      have hre : ∀ ω, Z₂ (s + h) ω * conj (α * Z₂ (s - u) ω) =
          conj α * (Z₂ (s + h) ω * conj (Z₂ (s - u) ω)) := fun ω ↦ by rw [map_mul]; ring
      simp_rw [hre, integral_const_mul, hZ₂.cov_sub_of_zero () () (s + h) (s - u), hsub]
    · exact hZ₂.cov_eq_of_zero () () s h

end IsWeaklyStationaryField

end WeaklyStationaryField

/-! ### Bochner spatial linear convolution filtering and frequency response -/

section SpatialFilterDefs

variable {Ω E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Spatial convolution filter** `(K * Z)(s, ω) = ∫ u, K (s - u) * Z u ω`. -/
noncomputable def spatialFilter (K : E → ℂ) (Z : E → Ω → ℂ) (s : E) (ω : Ω) : ℂ :=
  ∫ u : E, K (s - u) * Z u ω

/-- Definitional expansion of `spatialFilter`. -/
theorem spatialFilter_def (K : E → ℂ) (Z : E → Ω → ℂ) :
    spatialFilter K Z = fun s ω ↦ ∫ u : E, K (s - u) * Z u ω := rfl

/-- Pointwise evaluation formula for `spatialFilter`. -/
@[grind =]
theorem spatialFilter_apply (K : E → ℂ) (Z : E → Ω → ℂ) (s : E) (ω : Ω) :
    spatialFilter K Z s ω = ∫ u : E, K (s - u) * Z u ω := rfl

/-- **Reversed-argument spatial convolution filter** `(K ⋆_rev Z)(s, ω) = ∫ u, K (u - s) * Z u ω`,
used in linear kriging / Wiener–Kolmogorov spatial prediction. -/
noncomputable def spatialFilterRev (K : E → ℂ) (Z : E → Ω → ℂ) (s : E) (ω : Ω) : ℂ :=
  ∫ u : E, K (u - s) * Z u ω

/-- Definitional expansion of `spatialFilterRev`. -/
theorem spatialFilterRev_def (K : E → ℂ) (Z : E → Ω → ℂ) :
    spatialFilterRev K Z = fun s ω ↦ ∫ u : E, K (u - s) * Z u ω := rfl

/-- Pointwise evaluation formula for `spatialFilterRev`. -/
@[grind =]
theorem spatialFilterRev_apply (K : E → ℂ) (Z : E → Ω → ℂ) (s : E) (ω : Ω) :
    spatialFilterRev K Z s ω = ∫ u : E, K (u - s) * Z u ω := rfl

/-- `spatialFilterRev` with kernel `K` coincides with `spatialFilter` with `v ↦ K (-v)`. -/
theorem spatialFilterRev_eq_spatialFilter_neg (K : E → ℂ) (Z : E → Ω → ℂ) (s : E) (ω : Ω) :
    spatialFilterRev K Z s ω = spatialFilter (fun v ↦ K (-v)) Z s ω := by
  simp only [spatialFilterRev_apply, spatialFilter_apply, neg_sub]

/-- For an even kernel `K (-v) = K v`, `spatialFilterRev` coincides with `spatialFilter`. -/
theorem spatialFilterRev_eq_spatialFilter_of_even {K : E → ℂ} (hK : ∀ v, K (-v) = K v)
    (Z : E → Ω → ℂ) (s : E) (ω : Ω) :
    spatialFilterRev K Z s ω = spatialFilter K Z s ω := by
  rw [spatialFilterRev_eq_spatialFilter_neg]; simp only [spatialFilter_apply, hK]

@[simp]
theorem spatialFilter_zero_kernel (Z : E → Ω → ℂ) (s : E) (ω : Ω) :
    spatialFilter (0 : E → ℂ) Z s ω = 0 := by simp [spatialFilter_apply]

@[simp]
theorem spatialFilterRev_zero_kernel (Z : E → Ω → ℂ) (s : E) (ω : Ω) :
    spatialFilterRev (0 : E → ℂ) Z s ω = 0 := by simp [spatialFilterRev_apply]

/-- Unnormalized angular-frequency response `kernelFreqResponse K ξ = ∫ v, exp (i ⟪ξ, v⟫) * K v`. -/
noncomputable def kernelFreqResponse (K : E → ℂ) (ξ : E) : ℂ :=
  ∫ v : E, Complex.exp ((inner ℝ ξ v : ℂ) * Complex.I) * K v

/-- Definitional expansion of `kernelFreqResponse`. -/
theorem kernelFreqResponse_def (K : E → ℂ) :
    kernelFreqResponse K = fun ξ ↦
      ∫ v : E, Complex.exp ((inner ℝ ξ v : ℂ) * Complex.I) * K v := rfl

/-- Pointwise evaluation formula for `kernelFreqResponse`. -/
@[grind =]
theorem kernelFreqResponse_apply (K : E → ℂ) (ξ : E) :
    kernelFreqResponse K ξ = ∫ v : E, Complex.exp ((inner ℝ ξ v : ℂ) * Complex.I) * K v := rfl

@[simp]
theorem kernelFreqResponse_zero (ξ : E) :
    kernelFreqResponse (0 : E → ℂ) ξ = 0 := by simp [kernelFreqResponse_apply]

/-- The frequency response of `v ↦ K (-v)` equals `∫ v, exp (-i ⟪ξ, v⟫) * K v`. -/
theorem kernelFreqResponse_neg_kernel (K : E → ℂ) (ξ : E) :
    kernelFreqResponse (fun v ↦ K (-v)) ξ =
      ∫ v : E, Complex.exp (-((inner ℝ ξ v : ℂ) * Complex.I)) * K v := by
  rw [kernelFreqResponse_apply, ← integral_neg_eq_self
    (fun v : E ↦ Complex.exp ((inner ℝ ξ v : ℂ) * Complex.I) * K (-v)) volume]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  simp [inner_neg_right, neg_mul]

/-- The frequency response is bounded by the `L¹` norm of `K`. -/
theorem norm_kernelFreqResponse_le (K : E → ℂ) (ξ : E) :
    ‖kernelFreqResponse K ξ‖ ≤ ∫ v : E, ‖K v‖ := by
  rw [kernelFreqResponse_apply]
  calc
    ‖∫ v : E, Complex.exp ((inner ℝ ξ v : ℂ) * Complex.I) * K v‖
        ≤ ∫ v : E, ‖Complex.exp ((inner ℝ ξ v : ℂ) * Complex.I) * K v‖ :=
      norm_integral_le_integral_norm _
    _ = ∫ v : E, ‖K v‖ := integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by
      dsimp only; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])

/-- For an even kernel `K (-v) = K v`, `kernelFreqResponse K ξ = ∫ v, exp (-i ⟪ξ, v⟫) * K v`. -/
theorem kernelFreqResponse_eq_integral_neg_exp {K : E → ℂ} (hKeven : ∀ v, K (-v) = K v) (ξ : E) :
    kernelFreqResponse K ξ =
      ∫ v : E, Complex.exp (-((inner ℝ ξ v : ℂ) * Complex.I)) * K v := by
  simpa only [hKeven] using kernelFreqResponse_neg_kernel K ξ

/-- Conjugate of the frequency response equals `∫ v, exp (-i ⟪ξ, v⟫) * conj (K v)`. -/
theorem conj_kernelFreqResponse (K : E → ℂ) (ξ : E) :
    conj (kernelFreqResponse K ξ) =
      ∫ v : E, Complex.exp (-((inner ℝ ξ v : ℂ) * Complex.I)) * conj (K v) := by
  rw [kernelFreqResponse_apply, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only
  rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]

/-- For a real-valued even kernel `K`, `kernelFreqResponse K ξ` is self-conjugate. -/
theorem conj_kernelFreqResponse_of_real_even {K : E → ℂ}
    (hKreal : ∀ v, (K v).im = 0) (hKeven : ∀ v, K (-v) = K v) (ξ : E) :
    conj (kernelFreqResponse K ξ) = kernelFreqResponse K ξ := by
  rw [conj_kernelFreqResponse, kernelFreqResponse_eq_integral_neg_exp hKeven]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only; rw [Complex.conj_eq_iff_im.mpr (hKreal v)]

/-- For a real-valued even kernel `K`, `kernelFreqResponse K ξ` is purely real. -/
theorem kernelFreqResponse_im_eq_zero {K : E → ℂ}
    (hKreal : ∀ v, (K v).im = 0) (hKeven : ∀ v, K (-v) = K v) (ξ : E) :
    (kernelFreqResponse K ξ).im = 0 :=
  Complex.conj_eq_iff_im.mp (conj_kernelFreqResponse_of_real_even hKreal hKeven ξ)

end SpatialFilterDefs

/-! ### Second-order moment, covariance, and spectral transfer for spatial filters -/

section SpatialFilterStationary

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace IsWeaklyStationaryField

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem integrable_mul_exp_inner {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [BorelSpace α] {μ : Measure α} {g : α → ℂ} {φ : α → E} {ψ : α → E}
    (hg : Integrable g μ) (hφ : Continuous φ) (hψ : Continuous ψ) :
    Integrable (fun a : α ↦ Complex.exp ((inner ℝ (φ a) (ψ a) : ℂ) * Complex.I) * g a) μ := by
  have hcont : Continuous (fun a : α ↦ Complex.exp ((inner ℝ (φ a) (ψ a) : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_inner.comp (hφ.prodMk hψ))).mul continuous_const)
  refine hg.norm.mono' (hcont.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun a ↦ ?_)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private theorem integrable_kernel_mul_field {K : E → ℂ} {Z : E → Ω → ℂ} {C : E → ℂ}
    (hZ : IsWeaklyStationaryField P (fun (_ : Unit) ↦ Z) 0 (fun h _ _ ↦ C h))
    (hZm : AEStronglyMeasurable (Function.uncurry Z) (volume.prod P))
    (hK : Integrable K) (s : E) :
    Integrable (fun p : E × Ω ↦ K (s - p.1) * Z p.1 p.2) (volume.prod P) := by
  have hKsub : Integrable (fun u : E ↦ K (s - u)) volume := hK.comp_sub_left s
  have hmeas : AEStronglyMeasurable (fun p : E × Ω ↦ K (s - p.1) * Z p.1 p.2) (volume.prod P) :=
    hKsub.aestronglyMeasurable.comp_fst.mul hZm
  rw [integrable_prod_iff hmeas]
  refine ⟨Filter.Eventually.of_forall fun u ↦
      ((hZ.memLp_two () u).integrable one_le_two).const_mul (K (s - u)), ?_⟩
  refine (hKsub.norm.mul_const (Real.sqrt (C 0).re)).mono' hmeas.norm.integral_prod_right'
    (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  simp_rw [norm_mul, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hZ.integral_norm_le_sqrt () u) (norm_nonneg _)

private theorem integrable_double_kernel_mul {ι : Type*} {Z : ι → E → Ω → ℂ}
    {C : E → Matrix ι ι ℂ} (hZ : IsWeaklyStationaryField P Z 0 C) (i j : ι)
    (hZi : AEStronglyMeasurable (Function.uncurry (Z i)) (volume.prod P))
    (hZj : AEStronglyMeasurable (Function.uncurry (Z j)) (volume.prod P))
    {K₁ K₂ : E → ℂ} (hK₁ : Integrable K₁) (hK₂ : Integrable K₂) (s t : E) :
    Integrable (fun p : (E × E) × Ω ↦
        K₁ (s - p.1.1) * conj (K₂ (t - p.1.2)) * (Z i p.1.1 p.2 * conj (Z j p.1.2 p.2)))
      ((volume.prod volume).prod P) := by
  have hKprod : Integrable (fun q : E × E ↦ K₁ (s - q.1) * conj (K₂ (t - q.2)))
      (volume.prod volume) :=
    (hK₁.comp_sub_left s).mul_prod
      (Complex.conjCLE.toContinuousLinearMap.integrable_comp (hK₂.comp_sub_left t))
  have hZi_m : AEStronglyMeasurable (fun p : (E × E) × Ω ↦ Z i p.1.1 p.2)
      ((volume.prod volume).prod P) :=
    hZi.comp_quasiMeasurePreserving
      ((Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E)) (ν := volume)).prodMap
        (QuasiMeasurePreserving.id P))
  have hZj_m : AEStronglyMeasurable (fun p : (E × E) × Ω ↦ conj (Z j p.1.2 p.2))
      ((volume.prod volume).prod P) :=
    Complex.conjCLE.continuous.comp_aestronglyMeasurable
      (hZj.comp_quasiMeasurePreserving
        ((Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E)) (ν := volume)).prodMap
          (QuasiMeasurePreserving.id P)))
  have hmeas : AEStronglyMeasurable (fun p : (E × E) × Ω ↦
      K₁ (s - p.1.1) * conj (K₂ (t - p.1.2)) * (Z i p.1.1 p.2 * conj (Z j p.1.2 p.2)))
      ((volume.prod volume).prod P) :=
    hKprod.aestronglyMeasurable.comp_fst.mul (hZi_m.mul hZj_m)
  rw [integrable_prod_iff hmeas]
  refine ⟨Filter.Eventually.of_forall fun q ↦
      (by simpa using hZ.integrable_centered_mul i j q.1 q.2 :
        Integrable (fun ω ↦ Z i q.1 ω * conj (Z j q.2 ω)) P).const_mul
        (K₁ (s - q.1) * conj (K₂ (t - q.2))), ?_⟩
  refine (hKprod.norm.mul_const (((C 0 i i).re + (C 0 j j).re) / 2)).mono'
    hmeas.norm.integral_prod_right' (Filter.Eventually.of_forall fun q ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  simp_rw [norm_mul (K₁ (s - q.1) * conj (K₂ (t - q.2))), integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hZ.integral_norm_mul_le_avg_var i j q.1 q.2) (norm_nonneg _)

private theorem integrable_single_kernel_cross {ι : Type*} {Z : ι → E → Ω → ℂ}
    {C : E → Matrix ι ι ℂ} (hZ : IsWeaklyStationaryField P Z 0 C) (i j : ι) (s : E)
    {g : E → ℂ} (hg : Integrable g) (hmeas : AEStronglyMeasurable
      (fun p : E × Ω ↦ g p.1 * (Z i p.1 p.2 * conj (Z j s p.2))) (volume.prod P)) :
    Integrable (fun p : E × Ω ↦ g p.1 * (Z i p.1 p.2 * conj (Z j s p.2))) (volume.prod P) := by
  rw [integrable_prod_iff hmeas]
  refine ⟨Filter.Eventually.of_forall fun u ↦
      (by simpa using hZ.integrable_centered_mul i j u s :
        Integrable (fun ω ↦ Z i u ω * conj (Z j s ω)) P).const_mul (g u), ?_⟩
  refine (hg.norm.mul_const (((C 0 i i).re + (C 0 j j).re) / 2)).mono'
    hmeas.norm.integral_prod_right' (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  simp_rw [norm_mul (g u), integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hZ.integral_norm_mul_le_avg_var i j u s) (norm_nonneg _)

/-- **Bochner spatial filter belongs to `L²(P)`**: for a jointly measurable mean-zero weakly
stationary field `Z` and an integrable kernel `K ∈ L¹(E; ℂ)`, `spatialFilter K Z s` lies in
`L²(P)` for every `s : E`. -/
theorem spatialFilter_memLp_two {K : E → ℂ} {Z : E → Ω → ℂ} {C : E → ℂ}
    (hZ : IsWeaklyStationaryField P (fun (_ : Unit) ↦ Z) 0 (fun h _ _ ↦ C h))
    (hZm : AEStronglyMeasurable (Function.uncurry Z) (volume.prod P))
    (hK : Integrable K) (s : E) :
    MemLp (spatialFilter K Z s) 2 P := by
  have hint := hZ.integrable_kernel_mul_field hZm hK s
  have hmeas : AEStronglyMeasurable (spatialFilter K Z s) P := by
    simpa [spatialFilter_def] using hint.aestronglyMeasurable.prod_swap.integral_prod_right'
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  refine (hZ.integrable_double_kernel_mul () () hZm hZm hK hK s s).integral_norm_prod_right.mono'
    (hmeas.norm.pow 2) ?_
  filter_upwards [hint.prod_left_ae] with ω _
  rw [Real.norm_of_nonneg (sq_nonneg _), spatialFilter_apply]
  calc
    ‖∫ u : E, K (s - u) * Z u ω‖ ^ 2 ≤ (∫ u : E, ‖K (s - u) * Z u ω‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2
    _ = ∫ q : E × E, ‖K (s - q.1) * conj (K (s - q.2)) * (Z q.1 ω * conj (Z q.2 ω))‖
          ∂(volume.prod volume) := by
      rw [sq, ← integral_prod_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
      dsimp only; simp only [norm_mul, RCLike.norm_conj]; ring

/-- **Mean-zero preservation**: applying an `L¹` spatial filter to a jointly measurable mean-zero
weakly stationary field yields a mean-zero random variable at every location `s`. -/
theorem spatialFilter_integral_eq_zero {K : E → ℂ} {Z : E → Ω → ℂ} {C : E → ℂ}
    (hZ : IsWeaklyStationaryField P (fun (_ : Unit) ↦ Z) 0 (fun h _ _ ↦ C h))
    (hZm : AEStronglyMeasurable (Function.uncurry Z) (volume.prod P))
    (hK : Integrable K) (s : E) :
    ∫ ω, spatialFilter K Z s ω ∂P = 0 := by
  have hint := hZ.integrable_kernel_mul_field hZm hK s
  simp_rw [spatialFilter_apply]; rw [← integral_integral_swap hint]
  have hzero : ∀ u : E, ∫ ω, K (s - u) * Z u ω ∂P = 0 := fun u ↦ by
    rw [integral_const_mul, hZ.integral_eq () u, Pi.zero_apply, mul_zero]
  simp_rw [hzero, integral_zero]

/-- **General two-filter cross-covariance convolution formula**:
`∫ ω, spatialFilter K₁ (Z i) (s + h) ω * conj (spatialFilter K₂ (Z j) s ω) ∂P =
  ∫ u, ∫ v, K₁ (h + v - u) * conj (K₂ v) * C u i j`. -/
theorem spatialFilter_pair_cov_eq {ι : Type*} {Z : ι → E → Ω → ℂ} {C : E → Matrix ι ι ℂ}
    (hZ : IsWeaklyStationaryField P Z 0 C) (i j : ι)
    (hZi : AEStronglyMeasurable (Function.uncurry (Z i)) (volume.prod P))
    (hZj : AEStronglyMeasurable (Function.uncurry (Z j)) (volume.prod P))
    {K₁ K₂ : E → ℂ} (hK₁ : Integrable K₁) (hK₂ : Integrable K₂) (s h : E) :
    ∫ ω, spatialFilter K₁ (Z i) (s + h) ω * conj (spatialFilter K₂ (Z j) s ω) ∂P =
      ∫ u : E, ∫ v : E, K₁ (h + v - u) * conj (K₂ v) * C u i j := by
  have hdbl := hZ.integrable_double_kernel_mul i j hZi hZj hK₁ hK₂ (s + h) s
  have h1 : ∀ ω, spatialFilter K₁ (Z i) (s + h) ω * conj (spatialFilter K₂ (Z j) s ω) =
      ∫ q : E × E, K₁ (s + h - q.1) * conj (K₂ (s - q.2)) * (Z i q.1 ω * conj (Z j q.2 ω))
        ∂(volume.prod volume) := fun ω ↦ by
    rw [spatialFilter_apply, spatialFilter_apply, ← integral_conj, ← integral_prod_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
    dsimp only; rw [map_mul]; ring
  have hinner : ∀ q : E × E,
      ∫ ω, K₁ (s + h - q.1) * conj (K₂ (s - q.2)) * (Z i q.1 ω * conj (Z j q.2 ω)) ∂P =
      K₁ (s + h - q.1) * conj (K₂ (s - q.2)) * C (q.1 - q.2) i j :=
    fun q ↦ by rw [integral_const_mul, hZ.cov_sub_of_zero i j q.1 q.2]
  simp_rw [h1]; rw [← integral_integral_swap hdbl]; simp_rw [hinner]
  have hint_q : Integrable
      (fun q : E × E ↦ K₁ (s + h - q.1) * conj (K₂ (s - q.2)) * C (q.1 - q.2) i j)
      (volume.prod volume) := hdbl.integral_prod_left.congr (Filter.Eventually.of_forall hinner)
  rw [integral_prod _ hint_q, integral_integral_swap hint_q]
  have hstep1 : ∀ y : E, (∫ x : E, K₁ (s + h - x) * conj (K₂ (s - y)) * C (x - y) i j) =
      ∫ u : E, K₁ (h + (s - y) - u) * conj (K₂ (s - y)) * C u i j := fun y ↦ by
    rw [← integral_add_right_eq_self
      (fun u : E ↦ K₁ (s + h - u) * conj (K₂ (s - y)) * C (u - y) i j) y]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    have e1 : s + h - (u + y) = h + (s - y) - u := by abel
    have e2 : u + y - y = u := by abel
    rw [e1, e2]
  simp_rw [hstep1]
  rw [integral_sub_left_eq_self
    (fun v : E ↦ ∫ u : E, K₁ (h + v - u) * conj (K₂ v) * C u i j) volume s]
  have hint_vu : Integrable (fun p : E × E ↦ K₁ (h + p.1 - p.2) * conj (K₂ p.1) * C p.2 i j)
      (volume.prod volume) := by
    have hmp : MeasurePreserving (fun p : E × E ↦ (s - p.1 + p.2, s - p.1))
        (volume.prod volume) (volume.prod volume) := by
      have hm1 : MeasurePreserving (fun v : E ↦ s - v) volume volume := by
        simpa [Function.comp_def, sub_eq_add_neg] using
          (measurePreserving_add_left (volume : Measure E) s).comp
            (Measure.measurePreserving_neg (volume : Measure E))
      have hm2 : MeasurePreserving (fun p : E × E ↦ (p.2 + p.1, p.1))
          (volume.prod volume) (volume.prod volume) := by
        have hswap := Measure.measurePreserving_swap (μ := (volume : Measure E))
          (ν := (volume : Measure E))
        have hadd := measurePreserving_add_prod (volume : Measure E) (volume : Measure E)
        simpa [Function.comp_def] using hadd.comp hswap
      have hprod := hm1.prod (MeasurePreserving.id (volume : Measure E))
      simpa [Function.comp_def, add_comm] using hm2.comp hprod
    refine (hmp.integrable_comp_of_integrable hint_q).congr (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.comp_apply]
    have e1 : s + h - (s - p.1 + p.2) = h + p.1 - p.2 := by abel
    have e2 : s - (s - p.1) = p.1 := by abel
    have e3 : s - p.1 + p.2 - (s - p.1) = p.2 := by abel
    rw [e1, e2, e3]
  exact integral_integral_swap hint_vu

/-- **Filtered marginal covariance formula**:
`∫ ω, spatialFilter K Z (s + h) ω * conj (spatialFilter K Z s ω) ∂P =
  ∫ u, ∫ v, K (h + v - u) * conj (K v) * C₁ u`. -/
theorem spatialFilter_cov_eq {K : E → ℂ} {Z : E → Ω → ℂ} {C₁ : E → ℂ}
    (hZ : IsWeaklyStationaryField P (fun (_ : Unit) ↦ Z) 0 (fun h _ _ ↦ C₁ h))
    (hZm : AEStronglyMeasurable (Function.uncurry Z) (volume.prod P))
    (hK : Integrable K) (s h : E) :
    ∫ ω, spatialFilter K Z (s + h) ω * conj (spatialFilter K Z s ω) ∂P =
      ∫ u : E, ∫ v : E, K (h + v - u) * conj (K v) * C₁ u :=
  hZ.spatialFilter_pair_cov_eq () () hZm hZm hK hK s h

/-- **Filtered marginal covariance formula with `spatialFilterRev`**:
`∫ ω, spatialFilterRev K Z (s + h) ω * conj (spatialFilterRev K Z s ω) ∂P =
  ∫ u, ∫ v, K (u + v - h) * conj (K v) * C₁ u`. -/
theorem spatialFilterRev_cov_eq {K : E → ℂ} {Z : E → Ω → ℂ} {C₁ : E → ℂ}
    (hZ : IsWeaklyStationaryField P (fun (_ : Unit) ↦ Z) 0 (fun h _ _ ↦ C₁ h))
    (hZm : AEStronglyMeasurable (Function.uncurry Z) (volume.prod P))
    (hK : Integrable K) (s h : E) :
    ∫ ω, spatialFilterRev K Z (s + h) ω * conj (spatialFilterRev K Z s ω) ∂P =
      ∫ u : E, ∫ v : E, K (u + v - h) * conj (K v) * C₁ u := by
  simp_rw [spatialFilterRev_eq_spatialFilter_neg]
  rw [hZ.spatialFilter_cov_eq hZm hK.comp_neg s h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [← integral_neg_eq_self (fun v : E ↦ K (-(h + v - u)) * conj (K (-v)) * C₁ u) volume]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only
  have heq : -(h + -v - u) = u + v - h := by abel
  rw [heq, neg_neg]

/-- **Filtered marginal covariance for a real-valued even kernel `K`**:
`∫ ω, spatialFilter K Z (s + h) ω * conj (spatialFilter K Z s ω) ∂P =
  ∫ u, ∫ v, K (u + v - h) * K v * C₁ u`. -/
theorem spatialFilter_cov_eq_of_real_even {K : E → ℂ} {Z : E → Ω → ℂ} {C₁ : E → ℂ}
    (hZ : IsWeaklyStationaryField P (fun (_ : Unit) ↦ Z) 0 (fun h _ _ ↦ C₁ h))
    (hZm : AEStronglyMeasurable (Function.uncurry Z) (volume.prod P))
    (hK : Integrable K) (hKreal : ∀ v, (K v).im = 0) (hKeven : ∀ v, K (-v) = K v) (s h : E) :
    ∫ ω, spatialFilter K Z (s + h) ω * conj (spatialFilter K Z s ω) ∂P =
      ∫ u : E, ∫ v : E, K (u + v - h) * K v * C₁ u := by
  have heq : ∀ s' ω, spatialFilter K Z s' ω = spatialFilterRev K Z s' ω :=
    fun s' ω ↦ (spatialFilterRev_eq_spatialFilter_of_even hKeven Z s' ω).symm
  simp_rw [heq]; rw [hZ.spatialFilterRev_cov_eq hZm hK s h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦
    integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_))
  dsimp only; rw [Complex.conj_eq_iff_im.mpr (hKreal v)]

/-- **Cross-covariance between a field and a filtered component**:
`∫ ω, Z i (s + h) ω * conj (spatialFilter K (Z j) s ω) ∂P = ∫ u, conj (K (u - h)) * C u i j`. -/
theorem spatialFilter_cross_cov_eq {ι : Type*} {Z : ι → E → Ω → ℂ} {C : E → Matrix ι ι ℂ}
    (hZ : IsWeaklyStationaryField P Z 0 C) (i j : ι)
    (hZj : AEStronglyMeasurable (Function.uncurry (Z j)) (volume.prod P))
    {K : E → ℂ} (hK : Integrable K) (s h : E) :
    ∫ ω, Z i (s + h) ω * conj (spatialFilter K (Z j) s ω) ∂P =
      ∫ u : E, conj (K (u - h)) * C u i j := by
  have hint : Integrable
      (fun p : E × Ω ↦ conj (K (s - p.1)) * (Z i (s + h) p.2 * conj (Z j p.1 p.2)))
      (volume.prod P) := by
    have hKs : Integrable (fun u : E ↦ K (s - u)) volume := hK.comp_sub_left s
    have hmeas_conj : AEStronglyMeasurable
        (fun p : E × Ω ↦ K (s - p.1) * (Z j p.1 p.2 * conj (Z i (s + h) p.2)))
        (volume.prod P) :=
      hKs.aestronglyMeasurable.comp_fst.mul
        (hZj.mul ((Complex.conjCLE.continuous.comp_aestronglyMeasurable
          (hZ.memLp_two i (s + h)).aestronglyMeasurable).comp_snd (μ := (volume : Measure E))))
    have hconj_p := hZ.integrable_single_kernel_cross j i (s + h) hKs hmeas_conj
    refine (Complex.conjCLE.toContinuousLinearMap.integrable_comp hconj_p).congr
      (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply]
    rw [map_mul, map_mul, Complex.conj_conj, mul_comm (conj (Z j p.1 p.2))]
  have heq_w : ∀ ω, Z i (s + h) ω * conj (spatialFilter K (Z j) s ω) =
      ∫ u : E, conj (K (s - u)) * (Z i (s + h) ω * conj (Z j u ω)) := fun ω ↦ by
    rw [spatialFilter_apply, ← integral_conj, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only; rw [map_mul]; ring
  simp_rw [heq_w]; rw [← integral_integral_swap hint]
  have hinner : ∀ u : E, ∫ ω, conj (K (s - u)) * (Z i (s + h) ω * conj (Z j u ω)) ∂P =
      conj (K (s - u)) * C (s + h - u) i j :=
    fun u ↦ by rw [integral_const_mul, hZ.cov_sub_of_zero i j (s + h) u]
  simp_rw [hinner]
  rw [← integral_sub_left_eq_self (fun u : E ↦ conj (K (u - h)) * C u i j) volume (s + h)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  have hsub : s + h - u - h = s - u := by abel
  rw [hsub]

/-- **Cross-covariance for a real-valued kernel `K`**:
`∫ ω, Z i (s + h) ω * conj (spatialFilter K (Z j) s ω) ∂P = ∫ u, K (u - h) * C u i j`. -/
theorem spatialFilter_cross_cov_eq_of_real {ι : Type*} {Z : ι → E → Ω → ℂ} {C : E → Matrix ι ι ℂ}
    (hZ : IsWeaklyStationaryField P Z 0 C) (i j : ι)
    (hZj : AEStronglyMeasurable (Function.uncurry (Z j)) (volume.prod P))
    {K : E → ℂ} (hK : Integrable K) (hKreal : ∀ v, (K v).im = 0) (s h : E) :
    ∫ ω, Z i (s + h) ω * conj (spatialFilter K (Z j) s ω) ∂P =
      ∫ u : E, K (u - h) * C u i j := by
  rw [hZ.spatialFilter_cross_cov_eq i j hZj hK s h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only; rw [Complex.conj_eq_iff_im.mpr (hKreal (u - h))]

/-- **Cross-covariance with `spatialFilterRev`**:
`∫ ω, Z i (s + h) ω * conj (spatialFilterRev K (Z j) s ω) ∂P =
  ∫ u, conj (K (h - u)) * C u i j`. -/
theorem spatialFilterRev_cross_cov_eq {ι : Type*} {Z : ι → E → Ω → ℂ} {C : E → Matrix ι ι ℂ}
    (hZ : IsWeaklyStationaryField P Z 0 C) (i j : ι)
    (hZj : AEStronglyMeasurable (Function.uncurry (Z j)) (volume.prod P))
    {K : E → ℂ} (hK : Integrable K) (s h : E) :
    ∫ ω, Z i (s + h) ω * conj (spatialFilterRev K (Z j) s ω) ∂P =
      ∫ u : E, conj (K (h - u)) * C u i j := by
  simp_rw [spatialFilterRev_eq_spatialFilter_neg]
  rw [hZ.spatialFilter_cross_cov_eq i j hZj hK.comp_neg s h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only; rw [neg_sub]

/-- **Spectral transfer identity for two spatially filtered fields**: if
`C u i j = ∫ ξ, exp (i ⟪ξ, u⟫) * f ξ i j` with `f (·) i j ∈ L¹(E; ℂ)` and `K₁, K₂ ∈ L¹(E; ℂ)`,
then `∫ ω, spatialFilterRev K₁ (Z i) (s + h) ω * conj (spatialFilterRev K₂ (Z j) s ω) ∂P =
  ∫ ξ, exp (i ⟪ξ, h⟫) * (f ξ i j * kernelFreqResponse K₁ ξ * conj (kernelFreqResponse K₂ ξ))`. -/
theorem spatialFilterRev_pair_cov_spectral {ι : Type*} {Z : ι → E → Ω → ℂ}
    {C f : E → Matrix ι ι ℂ} (hZ : IsWeaklyStationaryField P Z 0 C) (i j : ι)
    (hZi : AEStronglyMeasurable (Function.uncurry (Z i)) (volume.prod P))
    (hZj : AEStronglyMeasurable (Function.uncurry (Z j)) (volume.prod P))
    (hf : Integrable (fun ξ : E ↦ f ξ i j))
    (hrep : ∀ u : E, C u i j = ∫ ξ : E, Complex.exp ((inner ℝ ξ u : ℂ) * Complex.I) * f ξ i j)
    {K₁ K₂ : E → ℂ} (hK₁ : Integrable K₁) (hK₂ : Integrable K₂) (s h : E) :
    ∫ ω, spatialFilterRev K₁ (Z i) (s + h) ω * conj (spatialFilterRev K₂ (Z j) s ω) ∂P =
      ∫ ξ : E, Complex.exp ((inner ℝ ξ h : ℂ) * Complex.I) *
        (f ξ i j * kernelFreqResponse K₁ ξ * conj (kernelFreqResponse K₂ ξ)) := by
  simp_rw [spatialFilterRev_eq_spatialFilter_neg]
  rw [hZ.spatialFilter_pair_cov_eq i j hZi hZj hK₁.comp_neg hK₂.comp_neg s h]
  have h1 : ∀ u : E, (∫ v : E, K₁ (-(h + v - u)) * conj (K₂ (-v)) * C u i j) =
      ∫ v : E, K₁ (u + v - h) * conj (K₂ v) * C u i j := fun u ↦ by
    rw [← integral_neg_eq_self (fun v : E ↦ K₁ (-(h + v - u)) * conj (K₂ (-v)) * C u i j) volume]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only
    have heq : -(h + -v - u) = u + v - h := by abel
    rw [heq, neg_neg]
  simp_rw [h1]
  have hK₂_conj : Integrable (fun v : E ↦ conj (K₂ v)) volume :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hK₂
  have htrip : Integrable (fun p : (E × E) × E ↦ K₁ p.1.1 * conj (K₂ p.1.2) *
      (Complex.exp ((inner ℝ p.2 (p.1.1 - p.1.2 + h) : ℂ) * Complex.I) * f p.2 i j))
      ((volume.prod volume).prod volume) := by
    have h1 := integrable_mul_exp_inner ((hK₁.mul_prod hK₂_conj).mul_prod hf)
      (φ := fun p : (E × E) × E ↦ p.2) (ψ := fun p : (E × E) × E ↦ p.1.1 - p.1.2 + h)
      continuous_snd (((continuous_fst.comp continuous_fst).sub
        (continuous_snd.comp continuous_fst)).add continuous_const)
    refine h1.congr (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)
  have hlhs_eq : (∫ u : E, ∫ v : E, K₁ (u + v - h) * conj (K₂ v) * C u i j) =
      ∫ q : E × E, K₁ q.1 * conj (K₂ q.2) * C (q.1 - q.2 + h) i j ∂(volume.prod volume) := by
    have hq_int : Integrable (fun q : E × E ↦ K₁ q.1 * conj (K₂ q.2) * C (q.1 - q.2 + h) i j)
        (volume.prod volume) :=
      htrip.integral_prod_left.congr (Filter.Eventually.of_forall fun q ↦ by
        dsimp only; rw [integral_const_mul, ← hrep (q.1 - q.2 + h)])
    have hshift : ∀ v : E, (∫ u : E, K₁ (u + v - h) * conj (K₂ v) * C u i j) =
        ∫ w : E, K₁ w * conj (K₂ v) * C (w - v + h) i j := fun v ↦ by
      rw [← integral_add_right_eq_self
        (fun w : E ↦ K₁ w * conj (K₂ v) * C (w - v + h) i j) (v - h)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      dsimp only
      have e1 : u + (v - h) = u + v - h := by abel
      have e2 : u + v - h - v + h = u := by abel
      rw [e1, e2]
    have huv_int : Integrable (fun p : E × E ↦ K₁ (p.1 + p.2 - h) * conj (K₂ p.2) * C p.1 i j)
        (volume.prod volume) := by
      have hmp : MeasurePreserving (fun p : E × E ↦ (p.1 + p.2 - h, p.2))
          (volume.prod volume) (volume.prod volume) := by
        have hsub := (measurePreserving_sub_right (volume : Measure E) h).prod
          (MeasurePreserving.id (volume : Measure E))
        have h2 : MeasurePreserving (fun p : E × E ↦ (p.1 + p.2, p.2))
            ((volume : Measure E).prod volume) ((volume : Measure E).prod volume) :=
          measurePreserving_add_prod (volume : Measure E) (volume : Measure E)
        simpa [Function.comp_def] using hsub.comp h2
      refine (hmp.integrable_comp_of_integrable hq_int).congr
        (Filter.Eventually.of_forall fun p ↦ ?_)
      dsimp only [Function.comp_apply]
      have heq : p.1 + p.2 - h - p.2 + h = p.1 := by abel
      rw [heq]
    rw [integral_integral_swap huv_int]; simp_rw [hshift]
    rw [← integral_integral_swap hq_int, ← integral_prod _ hq_int]
  rw [hlhs_eq]
  have hrep_q : ∀ q : E × E, K₁ q.1 * conj (K₂ q.2) * C (q.1 - q.2 + h) i j =
      ∫ ξ : E, K₁ q.1 * conj (K₂ q.2) *
        (Complex.exp ((inner ℝ ξ (q.1 - q.2 + h) : ℂ) * Complex.I) * f ξ i j) :=
    fun q ↦ by rw [integral_const_mul, hrep (q.1 - q.2 + h)]
  simp_rw [hrep_q]; rw [integral_integral_swap htrip]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  have hfactor : ∀ q : E × E, K₁ q.1 * conj (K₂ q.2) *
      (Complex.exp ((inner ℝ ξ (q.1 - q.2 + h) : ℂ) * Complex.I) * f ξ i j) =
      (Complex.exp ((inner ℝ ξ h : ℂ) * Complex.I) * f ξ i j) *
        ((Complex.exp ((inner ℝ ξ q.1 : ℂ) * Complex.I) * K₁ q.1) *
          (Complex.exp (-((inner ℝ ξ q.2 : ℂ) * Complex.I)) * conj (K₂ q.2))) := fun q ↦ by
    have hlin : inner ℝ ξ (q.1 - q.2 + h) = inner ℝ ξ q.1 - inner ℝ ξ q.2 + inner ℝ ξ h := by
      rw [inner_add_right, inner_sub_right]
    rw [hlin, Complex.ofReal_add, Complex.ofReal_sub, add_mul, sub_mul,
      Complex.exp_add, Complex.exp_sub, div_eq_mul_inv, ← Complex.exp_neg]; ring
  simp_rw [hfactor]
  have hmul := integral_prod_mul (μ := (volume : Measure E)) (ν := (volume : Measure E))
    (fun u : E ↦ Complex.exp ((inner ℝ ξ u : ℂ) * Complex.I) * K₁ u)
    (fun v : E ↦ Complex.exp (-((inner ℝ ξ v : ℂ) * Complex.I)) * conj (K₂ v))
  rw [integral_const_mul, hmul, ← kernelFreqResponse_apply K₁ ξ, ← conj_kernelFreqResponse K₂ ξ]
  ring

/-- **Spectral density transfer for `spatialFilterRev`**:
`C₂ h = ∫ ξ, exp (i ⟪ξ, h⟫) * (f₁ ξ * ‖kernelFreqResponse K ξ‖ ^ 2)`. -/
theorem spatialFilterRev_cov_spectral {K : E → ℂ} {Z : E → Ω → ℂ} {C₁ f₁ : E → ℂ}
    (hZ : IsWeaklyStationaryField P (fun (_ : Unit) ↦ Z) 0 (fun h _ _ ↦ C₁ h))
    (hZm : AEStronglyMeasurable (Function.uncurry Z) (volume.prod P))
    (hf₁ : Integrable f₁)
    (hrep : ∀ u : E, C₁ u = ∫ ξ : E, Complex.exp ((inner ℝ ξ u : ℂ) * Complex.I) * f₁ ξ)
    (hK : Integrable K) (s h : E) :
    ∫ ω, spatialFilterRev K Z (s + h) ω * conj (spatialFilterRev K Z s ω) ∂P =
      ∫ ξ : E, Complex.exp ((inner ℝ ξ h : ℂ) * Complex.I) *
        (f₁ ξ * ((‖kernelFreqResponse K ξ‖ ^ 2 : ℝ) : ℂ)) := by
  rw [hZ.spatialFilterRev_pair_cov_spectral (f := fun ξ _ _ ↦ f₁ ξ) () () hZm hZm hf₁ hrep
    hK hK s h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only; rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- **Spectral density transfer for `spatialFilter`** with a real-valued integrable kernel `K`:
`∫ ω, spatialFilter K Z (s + h) ω * conj (spatialFilter K Z s ω) ∂P =
  ∫ ξ, exp (i ⟪ξ, h⟫) * (f₁ ξ * ‖kernelFreqResponse K ξ‖ ^ 2)`. -/
theorem spatialFilter_cov_spectral {K : E → ℂ} {Z : E → Ω → ℂ} {C₁ f₁ : E → ℂ}
    (hZ : IsWeaklyStationaryField P (fun (_ : Unit) ↦ Z) 0 (fun h _ _ ↦ C₁ h))
    (hZm : AEStronglyMeasurable (Function.uncurry Z) (volume.prod P))
    (hf₁ : Integrable f₁)
    (hrep : ∀ u : E, C₁ u = ∫ ξ : E, Complex.exp ((inner ℝ ξ u : ℂ) * Complex.I) * f₁ ξ)
    (hK : Integrable K) (hKreal : ∀ v, (K v).im = 0) (s h : E) :
    ∫ ω, spatialFilter K Z (s + h) ω * conj (spatialFilter K Z s ω) ∂P =
      ∫ ξ : E, Complex.exp ((inner ℝ ξ h : ℂ) * Complex.I) *
        (f₁ ξ * ((‖kernelFreqResponse K ξ‖ ^ 2 : ℝ) : ℂ)) := by
  have heq : ∀ s' ω, spatialFilter K Z s' ω = spatialFilterRev (fun v ↦ K (-v)) Z s' ω :=
    fun s' ω ↦ by
      rw [spatialFilterRev_eq_spatialFilter_neg]; simp only [spatialFilter_apply, neg_neg]
  simp_rw [heq]; rw [hZ.spatialFilterRev_cov_spectral hZm hf₁ hrep hK.comp_neg s h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  have hc : kernelFreqResponse (fun v ↦ K (-v)) ξ = conj (kernelFreqResponse K ξ) := by
    rw [kernelFreqResponse_neg_kernel, conj_kernelFreqResponse]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only; rw [Complex.conj_eq_iff_im.mpr (hKreal v)]
  rw [hc, RCLike.norm_conj]

/-- **Spectral density transfer for `spatialFilter`** with a real-valued even kernel `K`:
`∫ ω, spatialFilter K Z (s + h) ω * conj (spatialFilter K Z s ω) ∂P =
  ∫ ξ, exp (i ⟪ξ, h⟫) * (f₁ ξ * kernelFreqResponse K ξ ^ 2)`. -/
theorem spatialFilter_cov_spectral_of_real_even {K : E → ℂ} {Z : E → Ω → ℂ} {C₁ f₁ : E → ℂ}
    (hZ : IsWeaklyStationaryField P (fun (_ : Unit) ↦ Z) 0 (fun h _ _ ↦ C₁ h))
    (hZm : AEStronglyMeasurable (Function.uncurry Z) (volume.prod P))
    (hf₁ : Integrable f₁)
    (hrep : ∀ u : E, C₁ u = ∫ ξ : E, Complex.exp ((inner ℝ ξ u : ℂ) * Complex.I) * f₁ ξ)
    (hK : Integrable K) (hKreal : ∀ v, (K v).im = 0) (hKeven : ∀ v, K (-v) = K v) (s h : E) :
    ∫ ω, spatialFilter K Z (s + h) ω * conj (spatialFilter K Z s ω) ∂P =
      ∫ ξ : E, Complex.exp ((inner ℝ ξ h : ℂ) * Complex.I) *
        (f₁ ξ * kernelFreqResponse K ξ ^ 2) := by
  rw [hZ.spatialFilter_cov_spectral hZm hf₁ hrep hK hKreal s h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
    conj_kernelFreqResponse_of_real_even hKreal hKeven ξ, sq]

/-- **Spectral cross-covariance transfer for `spatialFilterRev`**:
`∫ ω, Z i (s + h) ω * conj (spatialFilterRev K (Z j) s ω) ∂P =
  ∫ ξ, exp (i ⟪ξ, h⟫) * (f ξ i j * conj (kernelFreqResponse K ξ))`. -/
theorem spatialFilterRev_cross_cov_spectral {ι : Type*} {Z : ι → E → Ω → ℂ}
    {C f : E → Matrix ι ι ℂ} (hZ : IsWeaklyStationaryField P Z 0 C) (i j : ι)
    (hZj : AEStronglyMeasurable (Function.uncurry (Z j)) (volume.prod P))
    (hf : Integrable (fun ξ : E ↦ f ξ i j))
    (hrep : ∀ u : E, C u i j = ∫ ξ : E, Complex.exp ((inner ℝ ξ u : ℂ) * Complex.I) * f ξ i j)
    {K : E → ℂ} (hK : Integrable K) (s h : E) :
    ∫ ω, Z i (s + h) ω * conj (spatialFilterRev K (Z j) s ω) ∂P =
      ∫ ξ : E, Complex.exp ((inner ℝ ξ h : ℂ) * Complex.I) *
        (f ξ i j * conj (kernelFreqResponse K ξ)) := by
  rw [hZ.spatialFilterRev_cross_cov_eq i j hZj hK s h]
  have htr : (∫ u : E, conj (K (h - u)) * C u i j) = ∫ v : E, conj (K v) * C (h - v) i j := by
    rw [← integral_sub_left_eq_self (fun v : E ↦ conj (K v) * C (h - v) i j) volume h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    have heq : h - (h - u) = u := by abel
    rw [heq]
  rw [htr]
  have hKconj : Integrable (fun v : E ↦ conj (K v)) volume :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hK
  have hprod : Integrable (fun p : E × E ↦ conj (K p.1) *
      (Complex.exp ((inner ℝ p.2 (h - p.1) : ℂ) * Complex.I) * f p.2 i j))
      (volume.prod volume) := by
    have h1 := integrable_mul_exp_inner (hKconj.mul_prod hf)
      (φ := fun p : E × E ↦ p.2) (ψ := fun p : E × E ↦ h - p.1)
      continuous_snd (continuous_const.sub continuous_fst)
    refine h1.congr (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)
  have hrep_v : ∀ v : E, conj (K v) * C (h - v) i j =
      ∫ ξ : E, conj (K v) * (Complex.exp ((inner ℝ ξ (h - v) : ℂ) * Complex.I) * f ξ i j) :=
    fun v ↦ by rw [integral_const_mul, hrep (h - v)]
  simp_rw [hrep_v]; rw [integral_integral_swap hprod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  have hfac : ∀ v : E, conj (K v) * (Complex.exp ((inner ℝ ξ (h - v) : ℂ) * Complex.I) * f ξ i j) =
      (Complex.exp ((inner ℝ ξ h : ℂ) * Complex.I) * f ξ i j) *
        (Complex.exp (-((inner ℝ ξ v : ℂ) * Complex.I)) * conj (K v)) := fun v ↦ by
    rw [inner_sub_right, Complex.ofReal_sub, sub_mul, Complex.exp_sub, div_eq_mul_inv,
      ← Complex.exp_neg]; ring
  simp_rw [hfac]; rw [integral_const_mul, ← conj_kernelFreqResponse K ξ]; ring

/-- **Spectral cross-covariance transfer for `spatialFilter`** with an even kernel `K`. -/
theorem spatialFilter_cross_cov_spectral {ι : Type*} {Z : ι → E → Ω → ℂ}
    {C f : E → Matrix ι ι ℂ} (hZ : IsWeaklyStationaryField P Z 0 C) (i j : ι)
    (hZj : AEStronglyMeasurable (Function.uncurry (Z j)) (volume.prod P))
    (hf : Integrable (fun ξ : E ↦ f ξ i j))
    (hrep : ∀ u : E, C u i j = ∫ ξ : E, Complex.exp ((inner ℝ ξ u : ℂ) * Complex.I) * f ξ i j)
    {K : E → ℂ} (hK : Integrable K) (hKeven : ∀ v, K (-v) = K v) (s h : E) :
    ∫ ω, Z i (s + h) ω * conj (spatialFilter K (Z j) s ω) ∂P =
      ∫ ξ : E, Complex.exp ((inner ℝ ξ h : ℂ) * Complex.I) *
        (f ξ i j * conj (kernelFreqResponse K ξ)) := by
  have heq : ∀ ω, spatialFilter K (Z j) s ω = spatialFilterRev K (Z j) s ω :=
    fun ω ↦ (spatialFilterRev_eq_spatialFilter_of_even hKeven (Z j) s ω).symm
  simp_rw [heq]; exact hZ.spatialFilterRev_cross_cov_spectral i j hZj hf hrep hK s h

/-- **Spectral cross-covariance transfer for `spatialFilter`** with a real-valued even kernel `K`:
`∫ ω, Z i (s + h) ω * conj (spatialFilter K (Z j) s ω) ∂P =
  ∫ ξ, exp (i ⟪ξ, h⟫) * (f ξ i j * kernelFreqResponse K ξ)`. -/
theorem spatialFilter_cross_cov_spectral_of_real_even {ι : Type*} {Z : ι → E → Ω → ℂ}
    {C f : E → Matrix ι ι ℂ} (hZ : IsWeaklyStationaryField P Z 0 C) (i j : ι)
    (hZj : AEStronglyMeasurable (Function.uncurry (Z j)) (volume.prod P))
    (hf : Integrable (fun ξ : E ↦ f ξ i j))
    (hrep : ∀ u : E, C u i j = ∫ ξ : E, Complex.exp ((inner ℝ ξ u : ℂ) * Complex.I) * f ξ i j)
    {K : E → ℂ} (hK : Integrable K) (hKreal : ∀ v, (K v).im = 0)
    (hKeven : ∀ v, K (-v) = K v) (s h : E) :
    ∫ ω, Z i (s + h) ω * conj (spatialFilter K (Z j) s ω) ∂P =
      ∫ ξ : E, Complex.exp ((inner ℝ ξ h : ℂ) * Complex.I) *
        (f ξ i j * kernelFreqResponse K ξ) := by
  rw [hZ.spatialFilter_cross_cov_spectral i j hZj hf hrep hK hKeven s h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only; rw [conj_kernelFreqResponse_of_real_even hKreal hKeven ξ]

/-- **Bivariate moving-average spatial filtering**: filtering a single jointly measurable mean-zero
weakly stationary field `W` (with spectral density `fW ∈ L¹(E; ℂ)`) by two real-valued even
integrable kernels `g 0, g 1` yields a bivariate mean-zero weakly stationary field
`i ↦ spatialFilterRev (g i) W` whose covariance matrix has spectral density matrix
`f_{kl}(ξ) = fW ξ * kernelFreqResponse (g k) ξ * kernelFreqResponse (g l) ξ`. -/
theorem spatialFilterRev_movingAverage_pair {W : E → Ω → ℂ} {CW fW : E → ℂ}
    (hW : IsWeaklyStationaryField P (fun (_ : Unit) ↦ W) 0 (fun h _ _ ↦ CW h))
    (hWm : AEStronglyMeasurable (Function.uncurry W) (volume.prod P))
    (hfW : Integrable fW)
    (hrep : ∀ u : E, CW u = ∫ ξ : E, Complex.exp ((inner ℝ ξ u : ℂ) * Complex.I) * fW ξ)
    (g : Fin 2 → E → ℂ) (hg_int : ∀ k, Integrable (g k))
    (hg_real : ∀ k v, (g k v).im = 0) (hg_even : ∀ k v, g k (-v) = g k v) :
    IsWeaklyStationaryField P (fun k ↦ spatialFilterRev (g k) W) 0
      (fun h ↦ Matrix.of fun k l : Fin 2 ↦
        ∫ ξ : E, Complex.exp ((inner ℝ ξ h : ℂ) * Complex.I) *
          (fW ξ * kernelFreqResponse (g k) ξ * kernelFreqResponse (g l) ξ)) where
  memLp_two k s := by
    have heq : spatialFilterRev (g k) W s = spatialFilter (g k) W s := by
      ext ω; exact spatialFilterRev_eq_spatialFilter_of_even (hg_even k) W s ω
    rw [heq]; exact hW.spatialFilter_memLp_two hWm (hg_int k) s
  integral_eq k s := by
    have heq : spatialFilterRev (g k) W s = spatialFilter (g k) W s := by
      ext ω; exact spatialFilterRev_eq_spatialFilter_of_even (hg_even k) W s ω
    rw [heq]; exact hW.spatialFilter_integral_eq_zero hWm (hg_int k) s
  cov_eq k l s h := by
    simp only [Pi.zero_apply, sub_zero, Matrix.of_apply]
    rw [hW.spatialFilterRev_pair_cov_spectral (f := fun ξ _ _ ↦ fW ξ) () () hWm hWm
      hfW hrep (hg_int k) (hg_int l) s h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only; rw [conj_kernelFreqResponse_of_real_even (hg_real l) (hg_even l) ξ]

/-! ### Exact $L^2$ linear prediction MSE spectral quadratic form -/

private theorem spatialFilterRev_left_cross_cov_spectral {Z : Fin 2 → E → Ω → ℂ}
    {C f : E → Matrix (Fin 2) (Fin 2) ℂ} (hZ : IsWeaklyStationaryField P Z 0 C)
    (hZ1m : AEStronglyMeasurable (Function.uncurry (Z 1)) (volume.prod P))
    (hf10 : Integrable (fun ξ : E ↦ f ξ 1 0))
    (hrep10 : ∀ u : E, C u 1 0 = ∫ ξ : E, Complex.exp ((inner ℝ ξ u : ℂ) * Complex.I) * f ξ 1 0)
    {K : E → ℂ} (hK : Integrable K) (s₀ : E) :
    ∫ ω, spatialFilterRev K (Z 1) s₀ ω * conj (Z 0 s₀ ω) ∂P =
      ∫ ξ : E, f ξ 1 0 * kernelFreqResponse K ξ := by
  have hZ0_conj : MemLp (fun ω ↦ conj (Z 0 s₀ ω)) 2 P :=
    Complex.conjCLE.toContinuousLinearMap.comp_memLp' (hZ.memLp_two 0 s₀)
  have hK_int : Integrable (fun u : E ↦ K (u - s₀)) volume := hK.comp_sub_right s₀
  have hmeas : AEStronglyMeasurable
      (fun p : E × Ω ↦ K (p.1 - s₀) * (Z 1 p.1 p.2 * conj (Z 0 s₀ p.2))) (volume.prod P) :=
    hK_int.aestronglyMeasurable.comp_fst.mul
      (hZ1m.mul (hZ0_conj.aestronglyMeasurable.comp_snd (μ := (volume : Measure E))))
  have hint_p := hZ.integrable_single_kernel_cross 1 0 s₀ hK_int hmeas
  have hrew : ∀ ω, spatialFilterRev K (Z 1) s₀ ω * conj (Z 0 s₀ ω) =
      ∫ u : E, K (u - s₀) * (Z 1 u ω * conj (Z 0 s₀ ω)) := fun ω ↦ by
    rw [spatialFilterRev_apply, ← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  simp_rw [hrew]; rw [← integral_integral_swap hint_p]
  have hcov_u : ∀ u : E, ∫ ω, K (u - s₀) * (Z 1 u ω * conj (Z 0 s₀ ω)) ∂P =
      K (u - s₀) * C (u - s₀) 1 0 :=
    fun u ↦ by rw [integral_const_mul, hZ.cov_sub_of_zero 1 0 u s₀]
  simp_rw [hcov_u]; rw [integral_sub_right_eq_self (fun v : E ↦ K v * C v 1 0) s₀]
  have hprod10 : Integrable (fun p : E × E ↦
      K p.1 * (Complex.exp ((inner ℝ p.2 p.1 : ℂ) * Complex.I) * f p.2 1 0))
      (volume.prod volume) := by
    have h1 := integrable_mul_exp_inner (hK.mul_prod hf10)
      (φ := fun p : E × E ↦ p.2) (ψ := fun p : E × E ↦ p.1) continuous_snd continuous_fst
    refine h1.congr (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)
  have hrep_v : ∀ v : E, K v * C v 1 0 =
      ∫ ξ : E, K v * (Complex.exp ((inner ℝ ξ v : ℂ) * Complex.I) * f ξ 1 0) :=
    fun v ↦ by rw [integral_const_mul, hrep10 v]
  simp_rw [hrep_v]; rw [integral_integral_swap hprod10]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  have hfac : ∀ v : E, K v * (Complex.exp ((inner ℝ ξ v : ℂ) * Complex.I) * f ξ 1 0) =
      f ξ 1 0 * (Complex.exp ((inner ℝ ξ v : ℂ) * Complex.I) * K v) := fun _ ↦ by ring
  simp_rw [hfac]; rw [integral_const_mul, ← kernelFreqResponse_apply K ξ]

private theorem integrable_spectral_quadForm {f : E → Matrix (Fin 2) (Fin 2) ℂ}
    (hf : ∀ i j : Fin 2, Integrable (fun ξ : E ↦ f ξ i j)) {K : E → ℂ} (hK : Integrable K) :
    Integrable (fun ξ : E ↦ f ξ 0 1 * conj (kernelFreqResponse K ξ)) ∧
    Integrable (fun ξ : E ↦ f ξ 1 0 * kernelFreqResponse K ξ) ∧
    Integrable (fun ξ : E ↦ ((‖kernelFreqResponse K ξ‖ ^ 2 : ℝ) : ℂ) * f ξ 1 1) := by
  have hFK_meas : AEStronglyMeasurable (kernelFreqResponse K) volume := by
    have hprod_K : AEStronglyMeasurable
        (fun p : E × E ↦ Complex.exp ((inner ℝ p.1 p.2 : ℂ) * Complex.I) * K p.2)
        (volume.prod volume) :=
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_inner).mul
          continuous_const)).aestronglyMeasurable.mul hK.aestronglyMeasurable.comp_snd
    simpa [kernelFreqResponse_def] using hprod_K.integral_prod_right'
  set M := ∫ v : E, ‖K v‖
  refine ⟨?_, ?_, ?_⟩
  · refine ((hf 0 1).norm.mul_const M).mono'
      ((hf 0 1).aestronglyMeasurable.mul
        (Complex.conjCLE.continuous.comp_aestronglyMeasurable hFK_meas))
      (Filter.Eventually.of_forall fun ξ ↦ by
        rw [norm_mul, RCLike.norm_conj]
        exact mul_le_mul_of_nonneg_left (norm_kernelFreqResponse_le K ξ) (norm_nonneg _))
  · refine ((hf 1 0).norm.mul_const M).mono' ((hf 1 0).aestronglyMeasurable.mul hFK_meas)
      (Filter.Eventually.of_forall fun ξ ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_kernelFreqResponse_le K ξ) (norm_nonneg _))
  · refine ((hf 1 1).norm.const_mul (M ^ 2)).mono'
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable (hFK_meas.norm.pow 2)).mul
        (hf 1 1).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ξ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (norm_kernelFreqResponse_le K ξ) 2) (norm_nonneg _))

/-- **Exact spectral quadratic-form identity for linear prediction MSE**: for a bivariate mean-zero
weakly stationary field `Z : Fin 2 → E → Ω → ℂ` with jointly measurable predictor component `Z 1`,
entrywise integrable spectral density matrix `f : E → Matrix (Fin 2) (Fin 2) ℂ` representing `C`,
and any kernel `K ∈ L¹(E; ℂ)`,
`∫ ω, ‖Z 0 s₀ ω - spatialFilterRev K (Z 1) s₀ ω‖ ^ 2 ∂P =
  ∫ ξ, (f ξ 0 0 - f ξ 0 1 * conj (kernelFreqResponse K ξ) -
    f ξ 1 0 * kernelFreqResponse K ξ + ((‖kernelFreqResponse K ξ‖ ^ 2 : ℝ) : ℂ) * f ξ 1 1).re`. -/
theorem predictionMSE_eq_spectral {Z : Fin 2 → E → Ω → ℂ} {C f : E → Matrix (Fin 2) (Fin 2) ℂ}
    (hZ : IsWeaklyStationaryField P Z 0 C)
    (hZ1m : AEStronglyMeasurable (Function.uncurry (Z 1)) (volume.prod P))
    (hf : ∀ i j : Fin 2, Integrable (fun ξ : E ↦ f ξ i j))
    (hrep : ∀ i j : Fin 2, ∀ u : E,
      C u i j = ∫ ξ : E, Complex.exp ((inner ℝ ξ u : ℂ) * Complex.I) * f ξ i j)
    {K : E → ℂ} (hK : Integrable K) (s₀ : E) :
    ∫ ω, ‖Z 0 s₀ ω - spatialFilterRev K (Z 1) s₀ ω‖ ^ 2 ∂P =
      ∫ ξ : E, (f ξ 0 0 - f ξ 0 1 * conj (kernelFreqResponse K ξ) -
        f ξ 1 0 * kernelFreqResponse K ξ +
        ((‖kernelFreqResponse K ξ‖ ^ 2 : ℝ) : ℂ) * f ξ 1 1).re := by
  have hZ1_stat : IsWeaklyStationaryField P (fun (_ : Unit) ↦ Z 1) 0 (fun h _ _ ↦ C h 1 1) :=
    ⟨fun _ s ↦ hZ.memLp_two 1 s, fun _ s ↦ hZ.integral_eq 1 s, fun _ _ s h ↦ hZ.cov_eq 1 1 s h⟩
  have hF_mem : MemLp (spatialFilterRev K (Z 1) s₀) 2 P := by
    have heq : spatialFilterRev K (Z 1) s₀ = spatialFilter (fun v ↦ K (-v)) (Z 1) s₀ := by
      ext ω; exact spatialFilterRev_eq_spatialFilter_neg K (Z 1) s₀ ω
    rw [heq]; exact hZ1_stat.spatialFilter_memLp_two hZ1m hK.comp_neg s₀
  have hZ0_mem := hZ.memLp_two 0 s₀
  have hF_conj : MemLp (fun ω ↦ conj (spatialFilterRev K (Z 1) s₀ ω)) 2 P :=
    Complex.conjCLE.toContinuousLinearMap.comp_memLp' hF_mem
  have hZ0_conj : MemLp (fun ω ↦ conj (Z 0 s₀ ω)) 2 P :=
    Complex.conjCLE.toContinuousLinearMap.comp_memLp' hZ0_mem
  have hint00 : Integrable (fun ω ↦ Z 0 s₀ ω * conj (Z 0 s₀ ω)) P := hZ0_mem.integrable_mul hZ0_conj
  have hint01 : Integrable (fun ω ↦ Z 0 s₀ ω * conj (spatialFilterRev K (Z 1) s₀ ω)) P :=
    hZ0_mem.integrable_mul hF_conj
  have hint10 : Integrable (fun ω ↦ spatialFilterRev K (Z 1) s₀ ω * conj (Z 0 s₀ ω)) P :=
    hF_mem.integrable_mul hZ0_conj
  have hint11 : Integrable (fun ω ↦ spatialFilterRev K (Z 1) s₀ ω *
      conj (spatialFilterRev K (Z 1) s₀ ω)) P := hF_mem.integrable_mul hF_conj
  have h00 := hZ.cov_eq_of_zero 0 0 s₀ 0; rw [add_zero] at h00
  have h01 : Integrable (fun ω ↦ Z 0 s₀ ω * conj (Z 0 s₀ ω) -
      Z 0 s₀ ω * conj (spatialFilterRev K (Z 1) s₀ ω)) P := hint00.sub hint01
  have h012 : Integrable (fun ω ↦ (Z 0 s₀ ω * conj (Z 0 s₀ ω) -
      Z 0 s₀ ω * conj (spatialFilterRev K (Z 1) s₀ ω)) -
      spatialFilterRev K (Z 1) s₀ ω * conj (Z 0 s₀ ω)) P := h01.sub hint10
  have hlhs_c : ((∫ ω, ‖Z 0 s₀ ω - spatialFilterRev K (Z 1) s₀ ω‖ ^ 2 ∂P : ℝ) : ℂ) =
      C 0 0 0 - ∫ ω, Z 0 s₀ ω * conj (spatialFilterRev K (Z 1) s₀ ω) ∂P -
      ∫ ω, spatialFilterRev K (Z 1) s₀ ω * conj (Z 0 s₀ ω) ∂P +
      ∫ ω, spatialFilterRev K (Z 1) s₀ ω * conj (spatialFilterRev K (Z 1) s₀ ω) ∂P := by
    rw [← integral_complex_ofReal]
    have hrew : (fun ω ↦ ((‖Z 0 s₀ ω - spatialFilterRev K (Z 1) s₀ ω‖ ^ 2 : ℝ) : ℂ)) =
        fun ω ↦ ((Z 0 s₀ ω * conj (Z 0 s₀ ω) -
          Z 0 s₀ ω * conj (spatialFilterRev K (Z 1) s₀ ω)) -
          spatialFilterRev K (Z 1) s₀ ω * conj (Z 0 s₀ ω)) +
          spatialFilterRev K (Z 1) s₀ ω * conj (spatialFilterRev K (Z 1) s₀ ω) := by
      ext ω; rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sub]; ring
    rw [hrew, integral_add h012 hint11, integral_sub h01 hint10, integral_sub hint00 hint01, h00]
  have ht00 : C 0 0 0 = ∫ ξ : E, f ξ 0 0 := by simpa [inner_zero_right] using hrep 0 0 0
  have ht01 : ∫ ω, Z 0 s₀ ω * conj (spatialFilterRev K (Z 1) s₀ ω) ∂P =
      ∫ ξ : E, f ξ 0 1 * conj (kernelFreqResponse K ξ) := by
    simpa [add_zero, inner_zero_right] using
      hZ.spatialFilterRev_cross_cov_spectral (f := f) 0 1 hZ1m (hf 0 1) (hrep 0 1) hK s₀ 0
  have ht10 := hZ.spatialFilterRev_left_cross_cov_spectral hZ1m (hf 1 0) (hrep 1 0) hK s₀
  have ht11 : ∫ ω, spatialFilterRev K (Z 1) s₀ ω * conj (spatialFilterRev K (Z 1) s₀ ω) ∂P =
      ∫ ξ : E, ((‖kernelFreqResponse K ξ‖ ^ 2 : ℝ) : ℂ) * f ξ 1 1 := by
    have h := hZ1_stat.spatialFilterRev_cov_spectral hZ1m (hf 1 1) (hrep 1 1) hK s₀ 0
    simp only [add_zero, inner_zero_right, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      one_mul] at h
    rw [h]; exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  obtain ⟨hsf01, hsf10, hsf11⟩ := integrable_spectral_quadForm hf hK
  have hs01 : Integrable (fun ξ : E ↦ f ξ 0 0 - f ξ 0 1 * conj (kernelFreqResponse K ξ)) :=
    (hf 0 0).sub hsf01
  have hs012 : Integrable (fun ξ : E ↦ (f ξ 0 0 - f ξ 0 1 * conj (kernelFreqResponse K ξ)) -
      f ξ 1 0 * kernelFreqResponse K ξ) := hs01.sub hsf10
  have hcomb : ((∫ ω, ‖Z 0 s₀ ω - spatialFilterRev K (Z 1) s₀ ω‖ ^ 2 ∂P : ℝ) : ℂ) =
      ∫ ξ : E, ((f ξ 0 0 - f ξ 0 1 * conj (kernelFreqResponse K ξ)) -
        f ξ 1 0 * kernelFreqResponse K ξ +
        ((‖kernelFreqResponse K ξ‖ ^ 2 : ℝ) : ℂ) * f ξ 1 1) := by
    rw [hlhs_c, ht00, ht01, ht10, ht11, integral_add hs012 hsf11, integral_sub hs01 hsf10,
      integral_sub (hf 0 0) hsf01]
  have hre := congrArg Complex.re hcomb
  rw [Complex.ofReal_re] at hre; rw [hre]
  exact (Complex.reCLM.integral_comp_comm (hs012.add hsf11)).symm

/-- Pointwise completing-the-square identity for a Hermitian `2 × 2` complex matrix `M` with
`0 < (M 1 1).re`. -/
theorem hermitian_quadForm_complete_sq {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hH : M.IsHermitian) (h11_pos : 0 < (M 1 1).re) (w : ℂ) :
    (M 0 0 - M 0 1 * conj w - M 1 0 * w + ((‖w‖ ^ 2 : ℝ) : ℂ) * M 1 1).re =
      ((M 0 0).re - ‖M 0 1‖ ^ 2 / (M 1 1).re) + (M 1 1).re * ‖w - M 0 1 / M 1 1‖ ^ 2 := by
  have h10 : M 1 0 = conj (M 0 1) := by simpa [RCLike.star_def] using (hH.apply 1 0).symm
  have h11_im : (M 1 1).im = 0 :=
    Complex.conj_eq_iff_im.mp (by simpa [RCLike.star_def] using hH.apply 1 1)
  have h11_eq : M 1 1 = ((M 1 1).re : ℂ) := Complex.ext rfl (by simp [h11_im])
  have h11_ne : (M 1 1).re ≠ 0 := ne_of_gt h11_pos
  have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [h10, h11_eq]
  simp only [Complex.add_re, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofReal_re,
    Complex.div_ofReal_im, hnorm_sq]
  field_simp [h11_ne]; ring

/-- **Completing-the-square Schur decomposition of the linear prediction MSE**: when `f ξ` is
positive semidefinite with `0 < (f ξ 1 1).re` for all `ξ : E`,
`∫ ω, ‖Z 0 s₀ ω - spatialFilterRev K (Z 1) s₀ ω‖ ^ 2 ∂P =
  ∫ ξ, (((f ξ 0 0).re - ‖f ξ 0 1‖ ^ 2 / (f ξ 1 1).re) +
    (f ξ 1 1).re * ‖kernelFreqResponse K ξ - f ξ 0 1 / f ξ 1 1‖ ^ 2)`. -/
theorem predictionMSE_eq_schur_add_sq {Z : Fin 2 → E → Ω → ℂ}
    {C f : E → Matrix (Fin 2) (Fin 2) ℂ} (hZ : IsWeaklyStationaryField P Z 0 C)
    (hZ1m : AEStronglyMeasurable (Function.uncurry (Z 1)) (volume.prod P))
    (hf : ∀ i j : Fin 2, Integrable (fun ξ : E ↦ f ξ i j))
    (hrep : ∀ i j : Fin 2, ∀ u : E,
      C u i j = ∫ ξ : E, Complex.exp ((inner ℝ ξ u : ℂ) * Complex.I) * f ξ i j)
    (hpsd : ∀ ξ : E, (f ξ).PosSemidef) (hf11_pos : ∀ ξ : E, 0 < (f ξ 1 1).re)
    {K : E → ℂ} (hK : Integrable K) (s₀ : E) :
    ∫ ω, ‖Z 0 s₀ ω - spatialFilterRev K (Z 1) s₀ ω‖ ^ 2 ∂P =
      ∫ ξ : E, (((f ξ 0 0).re - ‖f ξ 0 1‖ ^ 2 / (f ξ 1 1).re) +
        (f ξ 1 1).re * ‖kernelFreqResponse K ξ - f ξ 0 1 / f ξ 1 1‖ ^ 2) := by
  rw [hZ.predictionMSE_eq_spectral hZ1m hf hrep hK s₀]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦
    hermitian_quadForm_complete_sq (hpsd ξ).isHermitian (hf11_pos ξ) (kernelFreqResponse K ξ))

/-- Pointwise nonnegativity of the Schur complement `(M 0 0).re - ‖M 0 1‖^2 / (M 1 1).re` for a
positive semidefinite `2 × 2` complex matrix `M` with `0 < (M 1 1).re`. -/
theorem schur_nonneg_of_posSemidef {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M.PosSemidef) (h11_pos : 0 < (M 1 1).re) :
    0 ≤ (M 0 0).re - ‖M 0 1‖ ^ 2 / (M 1 1).re := by
  let c : ℂ := M 0 1 / M 1 1
  let v : Fin 2 → ℂ := ![1, -conj c]
  have hre : 0 ≤ (star v ⬝ᵥ M.mulVec v).re :=
    (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg v)).1
  have hcomp : star v ⬝ᵥ M.mulVec v =
      M 0 0 - M 0 1 * conj c - M 1 0 * c + ((‖c‖ ^ 2 : ℝ) : ℂ) * M 1 1 := by
    have hsq : ((‖c‖ ^ 2 : ℝ) : ℂ) = c * conj c := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def, v,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_one, map_neg, Complex.conj_conj]
    rw [hsq]; ring
  have hcalc : (star v ⬝ᵥ M.mulVec v).re = (M 0 0).re - ‖M 0 1‖ ^ 2 / (M 1 1).re := by
    rw [hcomp, hermitian_quadForm_complete_sq hM.isHermitian h11_pos c,
      sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
  linarith

/-- **Universal Wiener–Kolmogorov lower bound on linear prediction MSE**: under positive
semidefiniteness of `f ξ` with `0 < (f ξ 1 1).re`,
`∫ ξ, ((f ξ 0 0).re - ‖f ξ 0 1‖ ^ 2 / (f ξ 1 1).re) ≤
  ∫ ω, ‖Z 0 s₀ ω - spatialFilterRev K (Z 1) s₀ ω‖ ^ 2 ∂P`. -/
theorem predictionMSE_ge_schur {Z : Fin 2 → E → Ω → ℂ} {C f : E → Matrix (Fin 2) (Fin 2) ℂ}
    (hZ : IsWeaklyStationaryField P Z 0 C)
    (hZ1m : AEStronglyMeasurable (Function.uncurry (Z 1)) (volume.prod P))
    (hf : ∀ i j : Fin 2, Integrable (fun ξ : E ↦ f ξ i j))
    (hrep : ∀ i j : Fin 2, ∀ u : E,
      C u i j = ∫ ξ : E, Complex.exp ((inner ℝ ξ u : ℂ) * Complex.I) * f ξ i j)
    (hpsd : ∀ ξ : E, (f ξ).PosSemidef) (hf11_pos : ∀ ξ : E, 0 < (f ξ 1 1).re)
    {K : E → ℂ} (hK : Integrable K) (s₀ : E) :
    ∫ ξ : E, ((f ξ 0 0).re - ‖f ξ 0 1‖ ^ 2 / (f ξ 1 1).re) ≤
      ∫ ω, ‖Z 0 s₀ ω - spatialFilterRev K (Z 1) s₀ ω‖ ^ 2 ∂P := by
  rw [hZ.predictionMSE_eq_schur_add_sq hZ1m hf hrep hpsd hf11_pos hK s₀]
  have hschur_int : Integrable (fun ξ : E ↦ (f ξ 0 0).re - ‖f ξ 0 1‖ ^ 2 / (f ξ 1 1).re) := by
    have hf00_re := Complex.reCLM.integrable_comp (hf 0 0)
    have hf11_m := (Complex.reCLM.integrable_comp (hf 1 1)).aestronglyMeasurable.aemeasurable
    refine hf00_re.mono'
      (hf00_re.aestronglyMeasurable.sub
        (((hf 0 1).aestronglyMeasurable.norm.pow 2).mul hf11_m.inv.aestronglyMeasurable))
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (schur_nonneg_of_posSemidef (hpsd ξ) (hf11_pos ξ))]
    exact sub_le_self _ (div_nonneg (sq_nonneg _) (le_of_lt (hf11_pos ξ)))
  obtain ⟨hsf01, hsf10, hsf11⟩ := integrable_spectral_quadForm hf hK
  have hrhs_int : Integrable (fun ξ : E ↦
      ((f ξ 0 0).re - ‖f ξ 0 1‖ ^ 2 / (f ξ 1 1).re) +
        (f ξ 1 1).re * ‖kernelFreqResponse K ξ - f ξ 0 1 / f ξ 1 1‖ ^ 2) :=
    (Complex.reCLM.integrable_comp ((((hf 0 0).sub hsf01).sub hsf10).add hsf11)).congr
      (Filter.Eventually.of_forall fun ξ ↦
        hermitian_quadForm_complete_sq (hpsd ξ).isHermitian (hf11_pos ξ) (kernelFreqResponse K ξ))
  refine integral_mono hschur_int hrhs_int fun ξ ↦ ?_
  have hnn : 0 ≤ (f ξ 1 1).re * ‖kernelFreqResponse K ξ - f ξ 0 1 / f ξ 1 1‖ ^ 2 :=
    mul_nonneg (le_of_lt (hf11_pos ξ)) (sq_nonneg _)
  linarith

/-- **Optimal Wiener–Kolmogorov filter equality**: whenever
`kernelFreqResponse K ξ = f ξ 0 1 / f ξ 1 1` almost everywhere, the linear prediction MSE attains
the Schur complement lower bound exactly. -/
theorem predictionMSE_eq_schur_of_ae_eq {Z : Fin 2 → E → Ω → ℂ}
    {C f : E → Matrix (Fin 2) (Fin 2) ℂ} (hZ : IsWeaklyStationaryField P Z 0 C)
    (hZ1m : AEStronglyMeasurable (Function.uncurry (Z 1)) (volume.prod P))
    (hf : ∀ i j : Fin 2, Integrable (fun ξ : E ↦ f ξ i j))
    (hrep : ∀ i j : Fin 2, ∀ u : E,
      C u i j = ∫ ξ : E, Complex.exp ((inner ℝ ξ u : ℂ) * Complex.I) * f ξ i j)
    (hpsd : ∀ ξ : E, (f ξ).PosSemidef) (hf11_pos : ∀ ξ : E, 0 < (f ξ 1 1).re)
    {K : E → ℂ} (hK : Integrable K)
    (hopt : ∀ᵐ ξ : E, kernelFreqResponse K ξ = f ξ 0 1 / f ξ 1 1) (s₀ : E) :
    ∫ ω, ‖Z 0 s₀ ω - spatialFilterRev K (Z 1) s₀ ω‖ ^ 2 ∂P =
      ∫ ξ : E, ((f ξ 0 0).re - ‖f ξ 0 1‖ ^ 2 / (f ξ 1 1).re) := by
  rw [hZ.predictionMSE_eq_schur_add_sq hZ1m hf hrep hpsd hf11_pos hK s₀]
  refine integral_congr_ae ?_
  filter_upwards [hopt] with ξ hξ
  rw [hξ, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]

end IsWeaklyStationaryField

end SpatialFilterStationary

/-! ### Concrete `[Nontrivial]` witnesses -/

section Witnesses

/-- Fair Rademacher sign on `Bool`: `+1` on `true` and `-1` on `false`. -/
def complexRademacherSign (b : Bool) : ℂ := if b then 1 else -1

/-- Definitional expansion of `complexRademacherSign`. -/
theorem complexRademacherSign_def :
    complexRademacherSign = fun b : Bool ↦ if b then (1 : ℂ) else -1 := rfl

@[simp]
theorem complexRademacherSign_true : complexRademacherSign true = 1 := rfl

@[simp]
theorem complexRademacherSign_false : complexRademacherSign false = -1 := rfl

private theorem uniformOn_univ_bool_real_singleton (b : Bool) :
    (uniformOn (Set.univ : Set Bool)).real {b} = 1 / 2 := by
  rw [Measure.real, ← Finset.coe_univ, ← Finset.coe_singleton, uniformOn_apply_finset]; simp

/-- Fair Rademacher harmonic plane-wave field on `E` at angular frequency `ξ₀ : E`:
`Z () s b = complexRademacherSign b * exp (i ⟪ξ₀, s⟫)`. -/
noncomputable def rademacherHarmonicField {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ξ₀ : E) : Unit → E → Bool → ℂ :=
  fun _ s b ↦ complexRademacherSign b * Complex.exp ((inner ℝ ξ₀ s : ℂ) * Complex.I)

/-- Definitional expansion of `rademacherHarmonicField`. -/
theorem rademacherHarmonicField_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ξ₀ : E) :
    rademacherHarmonicField ξ₀ =
      fun _ s b ↦ complexRademacherSign b * Complex.exp ((inner ℝ ξ₀ s : ℂ) * Complex.I) := rfl

/-- **Positive `[Nontrivial]` witness**: under `uniformOn Set.univ` on `Bool`,
`rademacherHarmonicField ξ₀` is a centered weakly stationary random field with covariance
`C h = exp (i ⟪ξ₀, h⟫)`. -/
theorem isWeaklyStationaryField_rademacherHarmonicField {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ξ₀ : E) :
    IsWeaklyStationaryField (uniformOn (Set.univ : Set Bool))
      (rademacherHarmonicField ξ₀) 0
      (fun h _ _ ↦ Complex.exp ((inner ℝ ξ₀ h : ℂ) * Complex.I)) where
  memLp_two _ s := by
    have : IsProbabilityMeasure (uniformOn (Set.univ : Set Bool)) :=
      isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
    exact MemLp.of_bound (Measurable.aestronglyMeasurable (measurable_of_finite _)) 1
      (Filter.Eventually.of_forall fun b ↦ by
        simp only [rademacherHarmonicField, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
        cases b <;> simp)
  integral_eq _ s := by
    have : IsProbabilityMeasure (uniformOn (Set.univ : Set Bool)) :=
      isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp only [rademacherHarmonicField, complexRademacherSign_true, complexRademacherSign_false,
      one_mul, neg_mul, uniformOn_univ_bool_real_singleton, smul_neg, add_neg_cancel, Pi.zero_apply]
  cov_eq _ _ s h := by
    have : IsProbabilityMeasure (uniformOn (Set.univ : Set Bool)) :=
      isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp only [Pi.zero_apply, sub_zero, rademacherHarmonicField, complexRademacherSign_true,
      complexRademacherSign_false, one_mul, neg_mul, map_neg, mul_neg, neg_neg,
      uniformOn_univ_bool_real_singleton, Complex.real_smul, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    have hexp : Complex.exp ((inner ℝ ξ₀ (s + h) : ℂ) * Complex.I) *
        conj (Complex.exp ((inner ℝ ξ₀ s : ℂ) * Complex.I)) =
        Complex.exp ((inner ℝ ξ₀ h : ℂ) * Complex.I) := by
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
        ← Complex.exp_add, inner_add_right, Complex.ofReal_add]
      congr 1; ring
    rw [hexp]; ring

/-- **Negative `[Nontrivial]` witness**: the spatially inhomogeneous norm-modulated Rademacher
field `Z () s b = (‖s‖ : ℂ) * complexRademacherSign b` on any nontrivial normed group `E`
fails `IsWeaklyStationaryField` for every mean vector `μ` and covariance matrix function `C`. -/
theorem not_isWeaklyStationaryField_normRademacherField {E : Type*} [NormedAddCommGroup E]
    [Nontrivial E] (μ : Unit → ℂ) (C : E → Matrix Unit Unit ℂ) :
    ¬ IsWeaklyStationaryField (uniformOn (Set.univ : Set Bool))
      (fun (_ : Unit) (s : E) (b : Bool) ↦ (‖s‖ : ℂ) * complexRademacherSign b) μ C := by
  intro hstat
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set Bool)) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  obtain ⟨s₀, hs₀⟩ := exists_ne (0 : E)
  have hμ0 : μ () = 0 := by
    have h0 := hstat.integral_eq () 0
    simp only [norm_zero, Complex.ofReal_zero, zero_mul, integral_zero] at h0; exact h0.symm
  have hvar0 := hstat.cov_zero_diag_eq_integral_norm_sq () 0
  have hvars := hstat.cov_zero_diag_eq_integral_norm_sq () s₀
  simp only [hμ0, sub_zero, norm_zero, Complex.ofReal_zero, zero_mul, sq, zero_mul,
    integral_zero] at hvar0
  simp only [hμ0, sub_zero] at hvars
  have hvars_pos :
      ∫ b : Bool, ‖(‖s₀‖ : ℂ) * complexRademacherSign b‖ ^ 2 ∂uniformOn Set.univ = ‖s₀‖ ^ 2 := by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp only [uniformOn_univ_bool_real_singleton, complexRademacherSign_true,
      complexRademacherSign_false, mul_one, mul_neg_one, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), smul_eq_mul]
    ring
  rw [hvars_pos] at hvars
  have h0 : (‖s₀‖ ^ 2 : ℝ) = 0 := Complex.ofReal_eq_zero.mp (by rw [← hvars, hvar0])
  exact hs₀ (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))

end Witnesses

end ProbabilityTheory
