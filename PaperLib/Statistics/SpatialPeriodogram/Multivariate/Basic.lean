module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Multivariate Continuous-Coordinate Spatial Periodograms and Aliasing Limits

Multivariate continuous-coordinate spatial periodograms on rectangular lattices in
`EuclideanSpace ℝ (Fin d)`, positive semidefiniteness and squared coherence bounds,
kernel-smoothed periodogram matrices, and multidimensional mixed-domain Dirichlet and Fejér
aliasing limits.

## Main declarations

* `ProbabilityTheory.latticeGridPoint`, `ProbabilityTheory.spatialGridDFT`,
  `ProbabilityTheory.spatialPeriodogramMatrix`,
  `ProbabilityTheory.posSemidef_spatialPeriodogramMatrix`,
  `ProbabilityTheory.spatialPeriodogramMatrix_mul_swap`, `ProbabilityTheory.squaredCoherence`,
  `ProbabilityTheory.squaredCoherence_of_pos`, `ProbabilityTheory.squaredCoherence_nonneg`,
  `ProbabilityTheory.squaredCoherence_mem_Icc_of_posSemidef`,
  `ProbabilityTheory.smoothedPeriodogramMatrix`,
  `ProbabilityTheory.posSemidef_smoothedPeriodogramMatrix`,
  `ProbabilityTheory.finsetSmoothedPeriodogramMatrix`,
  `ProbabilityTheory.posSemidef_finsetSmoothedPeriodogramMatrix`
* `ProbabilityTheory.dirichletSum1D`, `ProbabilityTheory.fejerKernel1D`,
  `ProbabilityTheory.integral_fejerKernel1D_Icc`, `ProbabilityTheory.norm_dirichletSum1D_le_pi_div`,
  `ProbabilityTheory.fejerKernel1D_le_pi_div`,
  `ProbabilityTheory.tendsto_integral_prod_fejerKernel1D_mul`,
  `ProbabilityTheory.tendsto_integral_prod_dirichletSum1D_mul_conj_mul`
-/

public section
noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate ComplexOrder ENNReal Finset InnerProductSpace Matrix Topology

namespace ProbabilityTheory

/-! ### 1. Rectangular lattice, multivariate DFT, periodogram matrix, and kernel smoothing -/

section SpatialPeriodogramMatrix

variable {d : ℕ} {ι : Type*}

/-- Continuous-coordinate rectangular lattice point `(x_r)_i = δ_i r_i` in `ℝ^d`. -/
def latticeGridPoint (δ : Fin d → ℝ) (n : Fin d → ℕ) (r : ∀ i : Fin d, Fin (n i)) :
    EuclideanSpace ℝ (Fin d) := (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ δ i * (r i : ℝ)

/-- Definitional unfolding of `latticeGridPoint`. -/
theorem latticeGridPoint_def (δ : Fin d → ℝ) (n : Fin d → ℕ) (r : ∀ i : Fin d, Fin (n i)) :
    latticeGridPoint δ n r = (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ δ i * (r i : ℝ) := by rfl

/-- Coordinate evaluation of `latticeGridPoint`. -/
@[simp, grind =] theorem latticeGridPoint_apply (δ : Fin d → ℝ) (n : Fin d → ℕ)
    (r : ∀ i : Fin d, Fin (n i)) (i : Fin d) : latticeGridPoint δ n r i = δ i * (r i : ℝ) := by rfl

/-- Euclidean inner product of `latticeGridPoint δ n r` with `ξ`. -/
theorem inner_latticeGridPoint_eq_sum (δ : Fin d → ℝ) (n : Fin d → ℕ)
    (r : ∀ i : Fin d, Fin (n i)) (ξ : EuclideanSpace ℝ (Fin d)) :
    ⟪latticeGridPoint δ n r, ξ⟫_ℝ = ∑ i : Fin d, δ i * (r i : ℝ) * ξ i := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [RCLike.inner_apply, mul_comm]

/-- Discrete spatial Fourier transform `J(ξ) = ∑_r z(x_r) exp(-i ⟪x_r, ξ⟫)`. -/
def spatialGridDFT (δ : Fin d → ℝ) (n : Fin d → ℕ) (z : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ r : ∀ i, Fin (n i),
    z (latticeGridPoint δ n r) * Complex.exp (-(⟪latticeGridPoint δ n r, ξ⟫_ℝ : ℂ) * Complex.I)

/-- Definitional unfolding of `spatialGridDFT`. -/
theorem spatialGridDFT_def (δ : Fin d → ℝ) (n : Fin d → ℕ) (z : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) : spatialGridDFT δ n z ξ = ∑ r : ∀ i, Fin (n i),
      z (latticeGridPoint δ n r) * Complex.exp (-(⟪latticeGridPoint δ n r, ξ⟫_ℝ : ℂ) *
        Complex.I) := by rfl

/-- The zero field has identically zero discrete spatial Fourier transform. -/
@[simp, grind =] theorem spatialGridDFT_zero_right (δ : Fin d → ℝ) (n : Fin d → ℕ)
    (ξ : EuclideanSpace ℝ (Fin d)) : spatialGridDFT δ n 0 ξ = 0 := by simp [spatialGridDFT_def]

/-- For a real-valued field, conjugation of `spatialGridDFT` negates the frequency `ξ`. -/
theorem conj_spatialGridDFT_ofReal (δ : Fin d → ℝ) (n : Fin d → ℕ)
    (z : EuclideanSpace ℝ (Fin d) → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    conj (spatialGridDFT δ n (fun s ↦ (z s : ℂ)) ξ) =
      spatialGridDFT δ n (fun s ↦ (z s : ℂ)) (-ξ) := by
  rw [spatialGridDFT_def, spatialGridDFT_def, map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal,
      Complex.conj_I, inner_neg_right, Complex.ofReal_neg]; ring_nf

/-- Multivariate spatial periodogram matrix
`I_{k,l}(ξ) = ((∏_i δ_i) / ((2π)^d ∏_i n_i)) J_k(ξ) conj(J_l(ξ))`. -/
def spatialPeriodogramMatrix (δ : Fin d → ℝ) (n : Fin d → ℕ)
    (Z : ι → EuclideanSpace ℝ (Fin d) → ℂ) (ξ : EuclideanSpace ℝ (Fin d)) : Matrix ι ι ℂ :=
  Matrix.of fun k l ↦ (((∏ i, δ i) / ((2 * Real.pi) ^ d * ∏ i, (n i : ℝ)) : ℝ) : ℂ) *
    spatialGridDFT δ n (Z k) ξ * conj (spatialGridDFT δ n (Z l) ξ)

/-- Definitional unfolding of `spatialPeriodogramMatrix`. -/
theorem spatialPeriodogramMatrix_def (δ : Fin d → ℝ) (n : Fin d → ℕ)
    (Z : ι → EuclideanSpace ℝ (Fin d) → ℂ) (ξ : EuclideanSpace ℝ (Fin d)) :
    spatialPeriodogramMatrix δ n Z ξ = Matrix.of fun k l ↦
      (((∏ i, δ i) / ((2 * Real.pi) ^ d * ∏ i, (n i : ℝ)) : ℝ) : ℂ) *
        spatialGridDFT δ n (Z k) ξ * conj (spatialGridDFT δ n (Z l) ξ) := by rfl

/-- Entrywise evaluation of `spatialPeriodogramMatrix`. -/
@[simp, grind =] theorem spatialPeriodogramMatrix_apply (δ : Fin d → ℝ) (n : Fin d → ℕ)
    (Z : ι → EuclideanSpace ℝ (Fin d) → ℂ) (ξ : EuclideanSpace ℝ (Fin d)) (k l : ι) :
    spatialPeriodogramMatrix δ n Z ξ k l =
      (((∏ i, δ i) / ((2 * Real.pi) ^ d * ∏ i, (n i : ℝ)) : ℝ) : ℂ) *
        spatialGridDFT δ n (Z k) ξ * conj (spatialGridDFT δ n (Z l) ξ) := by rfl

/-- `spatialPeriodogramMatrix` is Hermitian symmetric at every frequency `ξ`. -/
@[simp, grind =] theorem spatialPeriodogramMatrix_conjTranspose (δ : Fin d → ℝ) (n : Fin d → ℕ)
    (Z : ι → EuclideanSpace ℝ (Fin d) → ℂ) (ξ : EuclideanSpace ℝ (Fin d)) :
    (spatialPeriodogramMatrix δ n Z ξ)ᴴ = spatialPeriodogramMatrix δ n Z ξ := by
  ext k l; simp only [Matrix.conjTranspose_apply, spatialPeriodogramMatrix_apply,
    Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_conj]; ring

/-- `spatialPeriodogramMatrix` is positive semidefinite whenever `∀ i, 0 ≤ δ i`. -/
theorem posSemidef_spatialPeriodogramMatrix {δ : Fin d → ℝ} (hδ : ∀ i, 0 ≤ δ i) (n : Fin d → ℕ)
    (Z : ι → EuclideanSpace ℝ (Fin d) → ℂ) (ξ : EuclideanSpace ℝ (Fin d)) :
    (spatialPeriodogramMatrix δ n Z ξ).PosSemidef := by
  refine ⟨spatialPeriodogramMatrix_conjTranspose δ n Z ξ, fun x ↦ ?_⟩
  set c : ℝ := (∏ i, δ i) / ((2 * Real.pi) ^ d * ∏ i, (n i : ℝ))
  set w : ℂ := x.sum fun k xk ↦ star xk * spatialGridDFT δ n (Z k) ξ
  rw [show (x.sum fun k xk ↦ x.sum fun l xl ↦ star xk * spatialPeriodogramMatrix δ n Z ξ k l * xl) =
      ((c * ‖w‖ ^ 2 : ℝ) : ℂ) by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj']
    simp only [w, Finsupp.sum, spatialPeriodogramMatrix_apply, map_sum, map_mul, Complex.star_def,
      Complex.conj_conj]
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [c]; ring,
    Complex.nonneg_iff]
  exact ⟨mul_nonneg (div_nonneg (Finset.prod_nonneg fun i _ ↦ hδ i)
    (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)))
    (sq_nonneg _), rfl⟩

/-- Raw periodogram rank-1 degeneracy: `I_{k,l}(ξ) * I_{l,k}(ξ) = I_{k,k}(ξ) * I_{l,l}(ξ)`. -/
theorem spatialPeriodogramMatrix_mul_swap (δ : Fin d → ℝ) (n : Fin d → ℕ)
    (Z : ι → EuclideanSpace ℝ (Fin d) → ℂ) (ξ : EuclideanSpace ℝ (Fin d)) (k l : ι) :
    spatialPeriodogramMatrix δ n Z ξ k l * spatialPeriodogramMatrix δ n Z ξ l k =
      spatialPeriodogramMatrix δ n Z ξ k k * spatialPeriodogramMatrix δ n Z ξ l l := by
  simp only [spatialPeriodogramMatrix_apply]; ring

/-- Raw periodogram off-diagonal norm squared equals the product of real diagonal entries. -/
theorem norm_sq_spatialPeriodogramMatrix (δ : Fin d → ℝ) (n : Fin d → ℕ)
    (Z : ι → EuclideanSpace ℝ (Fin d) → ℂ) (ξ : EuclideanSpace ℝ (Fin d)) (k l : ι) :
    ‖spatialPeriodogramMatrix δ n Z ξ k l‖ ^ 2 =
      (spatialPeriodogramMatrix δ n Z ξ k k).re * (spatialPeriodogramMatrix δ n Z ξ l l).re := by
  have hdiag (m : ι) : (spatialPeriodogramMatrix δ n Z ξ m m).re =
      ((∏ i, δ i) / ((2 * Real.pi) ^ d * ∏ i, (n i : ℝ))) * ‖spatialGridDFT δ n (Z m) ξ‖ ^ 2 := by
    rw [spatialPeriodogramMatrix_apply, mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hdiag k, hdiag l, spatialPeriodogramMatrix_apply, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, RCLike.norm_conj, mul_pow, mul_pow, sq_abs]; ring

/-- Squared coherence `|M_{k,l}|^2 / (Re(M_{k,k}) * Re(M_{l,l}))` of a spectral matrix `M`,
guarded to `0` unless both diagonal real parts are strictly positive. -/
def squaredCoherence (M : Matrix ι ι ℂ) (k l : ι) : ℝ :=
  if 0 < (M k k).re ∧ 0 < (M l l).re then ‖M k l‖ ^ 2 / ((M k k).re * (M l l).re) else 0

/-- Definitional unfolding of `squaredCoherence`. -/
theorem squaredCoherence_def (M : Matrix ι ι ℂ) (k l : ι) :
    squaredCoherence M k l =
      if 0 < (M k k).re ∧ 0 < (M l l).re then ‖M k l‖ ^ 2 / ((M k k).re * (M l l).re) else 0 := by
  rfl

/-- Evaluation of `squaredCoherence` when both diagonal real parts are strictly positive. -/
@[simp, grind =] theorem squaredCoherence_of_pos {M : Matrix ι ι ℂ} {k l : ι}
    (hk : 0 < (M k k).re) (hl : 0 < (M l l).re) :
    squaredCoherence M k l = ‖M k l‖ ^ 2 / ((M k k).re * (M l l).re) := by
  simp [squaredCoherence_def, hk, hl]

/-- Guarded vanishing of `squaredCoherence` when the `k`-th diagonal real part is nonpositive. -/
@[simp, grind =] theorem squaredCoherence_of_re_le_zero_left {M : Matrix ι ι ℂ} {k l : ι}
    (hk : (M k k).re ≤ 0) : squaredCoherence M k l = 0 := by
  simp [squaredCoherence_def, hk.not_gt]

/-- Guarded vanishing of `squaredCoherence` when the `l`-th diagonal real part is nonpositive. -/
@[simp, grind =] theorem squaredCoherence_of_re_le_zero_right {M : Matrix ι ι ℂ} {k l : ι}
    (hl : (M l l).re ≤ 0) : squaredCoherence M k l = 0 := by
  simp [squaredCoherence_def, hl.not_gt]

/-- `squaredCoherence` is always nonnegative. -/
@[simp] theorem squaredCoherence_nonneg (M : Matrix ι ι ℂ) (k l : ι) :
    0 ≤ squaredCoherence M k l := by
  rw [squaredCoherence_def]
  split_ifs with h
  · exact div_nonneg (sq_nonneg _) (mul_pos h.1 h.2).le
  · exact le_rfl

private theorem norm_sq_le_re_mul_re_of_posSemidef {M : Matrix ι ι ℂ} (hM : M.PosSemidef)
    (k l : ι) : ‖M k l‖ ^ 2 ≤ (M k k).re * (M l l).re := by
  have hdet := (Complex.nonneg_iff.mp (hM.submatrix ![k, l]).det_nonneg).1
  have hdiag (m : ι) : M m m = ((M m m).re : ℂ) :=
    Complex.ext rfl (Complex.nonneg_iff.mp hM.diag_nonneg).2.symm
  have hlk : M l k = conj (M k l) := by
    simpa [Matrix.conjTranspose_apply, Complex.star_def] using (congr_fun (congr_fun hM.1 l) k).symm
  simp only [Matrix.det_fin_two, Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    hlk, Complex.mul_conj', ← Complex.ofReal_pow] at hdet
  rw [hdiag k, hdiag l, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re] at hdet
  linarith

/-- For any positive semidefinite complex matrix `M`, the squared coherence lies in `[0, 1]`. -/
theorem squaredCoherence_mem_Icc_of_posSemidef {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (k l : ι) :
    squaredCoherence M k l ∈ Set.Icc 0 1 := by
  refine ⟨squaredCoherence_nonneg M k l, ?_⟩
  by_cases h : 0 < (M k k).re ∧ 0 < (M l l).re
  · rw [squaredCoherence_of_pos h.1 h.2]
    exact (div_le_one (mul_pos h.1 h.2)).mpr (norm_sq_le_re_mul_re_of_posSemidef hM k l)
  · simp [squaredCoherence_def, h]

/-- For nonzero DFTs and positive spacings/dimensions, raw periodogram squared coherence is `1`. -/
theorem squaredCoherence_spatialPeriodogramMatrix_eq_one {δ : Fin d → ℝ} (hδ : ∀ i, 0 < δ i)
    {n : Fin d → ℕ} (hn : ∀ i, 0 < n i) (Z : ι → EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) {k l : ι}
    (hk : spatialGridDFT δ n (Z k) ξ ≠ 0) (hl : spatialGridDFT δ n (Z l) ξ ≠ 0) :
    squaredCoherence (spatialPeriodogramMatrix δ n Z ξ) k l = 1 := by
  have hdiag (m : ι) (hm : spatialGridDFT δ n (Z m) ξ ≠ 0) :
      0 < (spatialPeriodogramMatrix δ n Z ξ m m).re := by
    rw [spatialPeriodogramMatrix_apply, mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_pos (div_pos (Finset.prod_pos fun i _ ↦ hδ i)
      (mul_pos (by positivity) (Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hn i))))
      (sq_pos_of_pos (norm_pos_iff.mpr hm))
  rw [squaredCoherence_of_pos (hdiag k hk) (hdiag l hl), norm_sq_spatialPeriodogramMatrix]
  exact div_self (mul_pos (hdiag k hk) (hdiag l hl)).ne'

/-- Kernel-smoothed periodogram matrix `f̂(ξ₀) = ∫ K(ξ - ξ₀) I(ξ) dμ(ξ)`. -/
def smoothedPeriodogramMatrix (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (I : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℂ)
    (ξ₀ : EuclideanSpace ℝ (Fin d)) : Matrix ι ι ℂ :=
  Matrix.of fun k l ↦ ∫ ξ, (K (ξ - ξ₀) : ℂ) * I ξ k l ∂μ

/-- Definitional unfolding of `smoothedPeriodogramMatrix`. -/
theorem smoothedPeriodogramMatrix_def (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (I : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℂ)
    (ξ₀ : EuclideanSpace ℝ (Fin d)) : smoothedPeriodogramMatrix K μ I ξ₀ =
      Matrix.of fun k l ↦ ∫ ξ, (K (ξ - ξ₀) : ℂ) * I ξ k l ∂μ := by rfl

/-- Entrywise evaluation of `smoothedPeriodogramMatrix`. -/
@[simp, grind =] theorem smoothedPeriodogramMatrix_apply (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (I : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℂ)
    (ξ₀ : EuclideanSpace ℝ (Fin d)) (k l : ι) :
    smoothedPeriodogramMatrix K μ I ξ₀ k l = ∫ ξ, (K (ξ - ξ₀) : ℂ) * I ξ k l ∂μ := by rfl

/-- `smoothedPeriodogramMatrix` is Hermitian symmetric whenever `I ξ` is Hermitian for all `ξ`. -/
theorem smoothedPeriodogramMatrix_conjTranspose (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) {I : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℂ}
    (hI : ∀ ξ, (I ξ).IsHermitian) (ξ₀ : EuclideanSpace ℝ (Fin d)) :
    (smoothedPeriodogramMatrix K μ I ξ₀)ᴴ = smoothedPeriodogramMatrix K μ I ξ₀ := by
  ext k l; simp only [Matrix.conjTranspose_apply, smoothedPeriodogramMatrix_apply,
    Complex.star_def, ← integral_conj]
  exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by
    dsimp only; rw [map_mul, Complex.conj_ofReal, show conj (I ξ l k) = I ξ k l by
      simpa [Matrix.conjTranspose_apply, Complex.star_def] using congr_fun (congr_fun (hI ξ) k) l])

/-- `smoothedPeriodogramMatrix` is PSD when `K ≥ 0`, `I ξ` is PSD, and entries are integrable. -/
theorem posSemidef_smoothedPeriodogramMatrix {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : ∀ ξ, 0 ≤ K ξ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    {I : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℂ} (hI : ∀ ξ, (I ξ).PosSemidef)
    {ξ₀ : EuclideanSpace ℝ (Fin d)}
    (hint : ∀ k l, Integrable (fun ξ ↦ (K (ξ - ξ₀) : ℂ) * I ξ k l) μ) :
    (smoothedPeriodogramMatrix K μ I ξ₀).PosSemidef := by
  refine ⟨smoothedPeriodogramMatrix_conjTranspose K μ (fun ξ ↦ (hI ξ).isHermitian) ξ₀, fun x ↦ ?_⟩
  have hterm (k l : ι) := ((hint k l).const_mul (star (x k))).mul_const (x l)
  set q := fun ξ ↦ x.sum fun k xk ↦ x.sum fun l xl ↦ star xk * I ξ k l * xl
  have hq_eq (ξ) : (K (ξ - ξ₀) : ℂ) * q ξ =
      ∑ k ∈ x.support, ∑ l ∈ x.support, star (x k) * ((K (ξ - ξ₀) : ℂ) * I ξ k l) * x l := by
    simp only [q, Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hq_nn (ξ) := Complex.nonneg_iff.mp ((hI ξ).2 x)
  have hpt (ξ) : (K (ξ - ξ₀) : ℂ) * q ξ = ((K (ξ - ξ₀) * (q ξ).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul]; exact congrArg _ (Complex.ext rfl (hq_nn ξ).2.symm)
  have hint_r : Integrable (fun ξ ↦ K (ξ - ξ₀) * (q ξ).re) μ :=
    (Complex.reCLM.integrable_comp (funext hq_eq ▸ integrable_finsetSum _ fun k _ ↦
      integrable_finsetSum _ fun l _ ↦ hterm k l)).congr (Eventually.of_forall fun ξ ↦ by
        simp only [Complex.reCLM_apply, hpt ξ, Complex.ofReal_re])
  rw [show (x.sum fun k xk ↦ x.sum fun l xl ↦ star xk * smoothedPeriodogramMatrix K μ I ξ₀ k l *
        xl) = ∫ ξ, (K (ξ - ξ₀) : ℂ) * q ξ ∂μ by
    simp only [smoothedPeriodogramMatrix_apply, Finsupp.sum, ← integral_const_mul,
      ← integral_mul_const, ← integral_finsetSum _ fun _ _ ↦ hterm _ _,
      ← integral_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦ hterm _ _]
    exact integral_congr_ae (Eventually.of_forall fun ξ ↦ (hq_eq ξ).symm),
    (integral_congr_ae (Eventually.of_forall hpt)).trans
      (Complex.ofRealCLM.integral_comp_comm hint_r), Complex.nonneg_iff]
  exact ⟨integral_nonneg fun ξ ↦ mul_nonneg (hK (ξ - ξ₀)) (hq_nn ξ).1, rfl⟩

/-- Plug-in squared coherence of `smoothedPeriodogramMatrix` lies in `[0, 1]`. -/
theorem squaredCoherence_smoothedPeriodogramMatrix_mem_Icc {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : ∀ ξ, 0 ≤ K ξ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    {I : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℂ} (hI : ∀ ξ, (I ξ).PosSemidef)
    {ξ₀ : EuclideanSpace ℝ (Fin d)}
    (hint : ∀ k l, Integrable (fun ξ ↦ (K (ξ - ξ₀) : ℂ) * I ξ k l) μ) (k l : ι) :
    squaredCoherence (smoothedPeriodogramMatrix K μ I ξ₀) k l ∈ Set.Icc 0 1 :=
  squaredCoherence_mem_Icc_of_posSemidef (posSemidef_smoothedPeriodogramMatrix hK μ hI hint) k l

/-- Finite-sum kernel-smoothed periodogram matrix `f̂_s(ξ₀) = ∑_{ξ ∈ s} K(ξ - ξ₀) I(ξ)`. -/
def finsetSmoothedPeriodogramMatrix (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : Finset (EuclideanSpace ℝ (Fin d))) (I : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℂ)
    (ξ₀ : EuclideanSpace ℝ (Fin d)) : Matrix ι ι ℂ :=
  Matrix.of fun k l ↦ ∑ ξ ∈ s, (K (ξ - ξ₀) : ℂ) * I ξ k l

/-- Definitional unfolding of `finsetSmoothedPeriodogramMatrix`. -/
theorem finsetSmoothedPeriodogramMatrix_def (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : Finset (EuclideanSpace ℝ (Fin d))) (I : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℂ)
    (ξ₀ : EuclideanSpace ℝ (Fin d)) : finsetSmoothedPeriodogramMatrix K s I ξ₀ =
      Matrix.of fun k l ↦ ∑ ξ ∈ s, (K (ξ - ξ₀) : ℂ) * I ξ k l := by rfl

/-- Entrywise evaluation of `finsetSmoothedPeriodogramMatrix`. -/
@[simp, grind =] theorem finsetSmoothedPeriodogramMatrix_apply (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : Finset (EuclideanSpace ℝ (Fin d))) (I : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℂ)
    (ξ₀ : EuclideanSpace ℝ (Fin d)) (k l : ι) :
    finsetSmoothedPeriodogramMatrix K s I ξ₀ k l = ∑ ξ ∈ s, (K (ξ - ξ₀) : ℂ) * I ξ k l := by rfl

/-- `finsetSmoothedPeriodogramMatrix` equals `smoothedPeriodogramMatrix` for `∑ ξ ∈ s, dirac ξ`. -/
theorem finsetSmoothedPeriodogramMatrix_eq_smoothedPeriodogramMatrix
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (s : Finset (EuclideanSpace ℝ (Fin d)))
    (I : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℂ) (ξ₀ : EuclideanSpace ℝ (Fin d)) :
    finsetSmoothedPeriodogramMatrix K s I ξ₀ =
      smoothedPeriodogramMatrix K (∑ ξ ∈ s, Measure.dirac ξ) I ξ₀ := by
  ext k l; rw [finsetSmoothedPeriodogramMatrix_apply, smoothedPeriodogramMatrix_apply,
    integral_finsetSum_measure fun _ _ ↦ integrable_dirac eNorm_lt_top]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [integral_dirac]

/-- `finsetSmoothedPeriodogramMatrix` is PSD when `K ≥ 0` on `s - ξ₀` and `I ξ` is PSD on `s`. -/
theorem posSemidef_finsetSmoothedPeriodogramMatrix {K : EuclideanSpace ℝ (Fin d) → ℝ}
    {s : Finset (EuclideanSpace ℝ (Fin d))} {I : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℂ}
    {ξ₀ : EuclideanSpace ℝ (Fin d)} (hK : ∀ ξ ∈ s, 0 ≤ K (ξ - ξ₀))
    (hI : ∀ ξ ∈ s, (I ξ).PosSemidef) :
    (finsetSmoothedPeriodogramMatrix K s I ξ₀).PosSemidef := by
  rw [show finsetSmoothedPeriodogramMatrix K s I ξ₀ =
      ∑ ξ ∈ s, ((K (ξ - ξ₀) : ℝ) : ℂ) • I ξ by ext k l; simp [Matrix.sum_apply]]
  exact Matrix.posSemidef_sum s fun ξ hξ ↦ (hI ξ hξ).smul (Complex.nonneg_iff.mpr ⟨hK ξ hξ, rfl⟩)

/-- Plug-in squared coherence of `finsetSmoothedPeriodogramMatrix` lies in `[0, 1]`. -/
theorem squaredCoherence_finsetSmoothedPeriodogramMatrix_mem_Icc
    {K : EuclideanSpace ℝ (Fin d) → ℝ} {s : Finset (EuclideanSpace ℝ (Fin d))}
    {I : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℂ} {ξ₀ : EuclideanSpace ℝ (Fin d)}
    (hK : ∀ ξ ∈ s, 0 ≤ K (ξ - ξ₀)) (hI : ∀ ξ ∈ s, (I ξ).PosSemidef) (k l : ι) :
    squaredCoherence (finsetSmoothedPeriodogramMatrix K s I ξ₀) k l ∈ Set.Icc 0 1 :=
  squaredCoherence_mem_Icc_of_posSemidef (posSemidef_finsetSmoothedPeriodogramMatrix hK hI) k l

end SpatialPeriodogramMatrix

/-! ### 2. Continuous-frequency 1D Dirichlet/Fejér kernels and mixed-domain limits -/

section ContinuousFejer1D

/-- **1D continuous-frequency Dirichlet sum** `D_{n, δ}(η) = ∑_{r=0}^{n-1} exp(i r δ η)`. -/
def dirichletSum1D (n : ℕ) (δ η : ℝ) : ℂ :=
  ∑ r : Fin n, Complex.exp (((r : ℝ) * δ * η : ℝ) * Complex.I)

/-- Definitional unfolding of `dirichletSum1D`. -/
theorem dirichletSum1D_def (n : ℕ) (δ η : ℝ) :
    dirichletSum1D n δ η = ∑ r : Fin n, Complex.exp (((r : ℝ) * δ * η : ℝ) * Complex.I) := by rfl

/-- `dirichletSum1D` vanishes when `n = 0`. -/
@[simp, grind =] theorem dirichletSum1D_zero_left (δ η : ℝ) : dirichletSum1D 0 δ η = 0 := by
  simp [dirichletSum1D_def]

/-- Conjugating `dirichletSum1D` negates the frequency `η`. -/
theorem conj_dirichletSum1D (n : ℕ) (δ η : ℝ) :
    conj (dirichletSum1D n δ η) = dirichletSum1D n δ (-η) := by
  rw [dirichletSum1D_def, dirichletSum1D_def, map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]; congr 1; push_cast; ring

/-- Uniform triangle-inequality upper bound `‖dirichletSum1D n δ η‖ ≤ n`. -/
theorem norm_dirichletSum1D_le (n : ℕ) (δ η : ℝ) : ‖dirichletSum1D n δ η‖ ≤ n :=
  (norm_sum_le _ _).trans_eq (by simp_rw [Complex.norm_exp_ofReal_mul_I]; simp)

/-- `dirichletSum1D` is continuous in the frequency `η`. -/
@[fun_prop] theorem continuous_dirichletSum1D (n : ℕ) (δ : ℝ) :
    Continuous (dirichletSum1D n δ) := by
  rw [show dirichletSum1D n δ = _ from funext (dirichletSum1D_def n δ)]; fun_prop

/-- Integer-period shift invariance of `dirichletSum1D` by `k * (2π / δ)`. -/
theorem dirichletSum1D_add_int_mul (n : ℕ) {δ : ℝ} (hδ : δ ≠ 0) (η : ℝ) (k : ℤ) :
    dirichletSum1D n δ (η + (k : ℝ) * (2 * Real.pi / δ)) = dirichletSum1D n δ η := by
  rw [dirichletSum1D_def, dirichletSum1D_def]; exact Finset.sum_congr rfl fun r _ ↦ by
    have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ
    rw [show (((r : ℝ) * δ * (η + (k : ℝ) * (2 * Real.pi / δ)) : ℝ) : ℂ) * Complex.I =
        (((r : ℝ) * δ * η : ℝ) : ℂ) * Complex.I +
          (((r : ℤ) * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hδc],
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `dirichletSum1D n δ` is `2π / δ`-periodic whenever `δ ≠ 0`. -/
theorem dirichletSum1D_periodic (n : ℕ) {δ : ℝ} (hδ : δ ≠ 0) :
    Function.Periodic (dirichletSum1D n δ) (2 * Real.pi / δ) := fun η ↦ by
  simpa using dirichletSum1D_add_int_mul n hδ η 1

/-- **1D continuous-frequency Fejér kernel** `F_{n, δ}(η) = (δ / (2π n)) |D_{n, δ}(η)|^2`. -/
def fejerKernel1D (n : ℕ) (δ η : ℝ) : ℝ := (δ / (2 * Real.pi * n)) * ‖dirichletSum1D n δ η‖ ^ 2

/-- Definitional unfolding of `fejerKernel1D`. -/
theorem fejerKernel1D_def (n : ℕ) (δ η : ℝ) :
    fejerKernel1D n δ η = (δ / (2 * Real.pi * n)) * ‖dirichletSum1D n δ η‖ ^ 2 := by rfl

/-- `fejerKernel1D` vanishes when `n = 0`. -/
@[simp, grind =] theorem fejerKernel1D_zero_left (δ η : ℝ) : fejerKernel1D 0 δ η = 0 := by
  simp [fejerKernel1D_def]

/-- `fejerKernel1D` is nonnegative whenever `0 ≤ δ`. -/
theorem fejerKernel1D_nonneg (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (η : ℝ) : 0 ≤ fejerKernel1D n δ η :=
  mul_nonneg (div_nonneg hδ (by positivity)) (sq_nonneg _)

/-- `fejerKernel1D` is an even function of `η`. -/
@[simp, grind =] theorem fejerKernel1D_neg (n : ℕ) (δ η : ℝ) :
    fejerKernel1D n δ (-η) = fejerKernel1D n δ η := by
  rw [fejerKernel1D_def, fejerKernel1D_def, ← conj_dirichletSum1D, RCLike.norm_conj]

/-- Uniform upper bound `fejerKernel1D n δ η ≤ δ * n / (2π)` whenever `0 ≤ δ`. -/
theorem fejerKernel1D_le (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (η : ℝ) :
    fejerKernel1D n δ η ≤ δ * n / (2 * Real.pi) := by
  rw [fejerKernel1D_def]; rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [norm_nonneg (dirichletSum1D n δ η)])
      (norm_dirichletSum1D_le n δ η)) (div_nonneg hδ (by positivity))).trans_eq
      (by field_simp [Real.pi_ne_zero, hn'.ne'])

/-- `fejerKernel1D` is continuous in the frequency `η`. -/
@[fun_prop] theorem continuous_fejerKernel1D (n : ℕ) (δ : ℝ) : Continuous (fejerKernel1D n δ) := by
  rw [show fejerKernel1D n δ = _ from funext (fejerKernel1D_def n δ)]; fun_prop

/-- `fejerKernel1D n δ` is `2π / δ`-periodic whenever `δ ≠ 0`. -/
theorem fejerKernel1D_periodic (n : ℕ) {δ : ℝ} (hδ : δ ≠ 0) :
    Function.Periodic (fejerKernel1D n δ) (2 * Real.pi / δ) := fun η ↦ by
  rw [fejerKernel1D_def, fejerKernel1D_def, dirichletSum1D_periodic n hδ η]

/-- Exact unit integral of `fejerKernel1D n δ` over the Nyquist interval `[-π / δ, π / δ]`. -/
theorem integral_fejerKernel1D_Icc {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    ∫ η in Set.Icc (-Real.pi / δ) (Real.pi / δ), fejerKernel1D n δ η = 1 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by rw [neg_div]; linarith [div_pos Real.pi_pos hδ])]
  let e (r s : Fin n) (η : ℝ) : ℂ :=
    Complex.exp ((((((r : ℤ) - (s : ℤ)) : ℝ) * δ : ℝ) : ℂ) * Complex.I * (η : ℂ))
  have hint_term (r s : Fin n) : ∫ η in (-Real.pi / δ)..(Real.pi / δ), e r s η =
      if r = s then ((2 * Real.pi / δ : ℝ) : ℂ) else 0 := by
    dsimp only [e]; split_ifs with hrs
    · subst hrs; simp only [sub_self, zero_mul, Complex.ofReal_zero, Complex.exp_zero,
        intervalIntegral.integral_const, Complex.real_smul, mul_one]; congr 1; ring
    · have hne : ((r : ℤ) - (s : ℤ) : ℝ) ≠ 0 := fun h0 ↦ hrs (Fin.ext (by
        have h1 : (r : ℤ) = (s : ℤ) := sub_eq_zero.mp (by exact_mod_cast h0); exact_mod_cast h1))
      have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
      rw [integral_exp_mul_complex (mul_ne_zero
          (Complex.ofReal_ne_zero.mpr (mul_ne_zero hne hδ.ne')) Complex.I_ne_zero),
        show (((((r : ℤ) - (s : ℤ)) : ℝ) * δ : ℝ) : ℂ) * Complex.I * ((Real.pi / δ : ℝ) : ℂ) =
          (((((r : ℤ) - (s : ℤ)) : ℝ) * δ : ℝ) : ℂ) * Complex.I * ((-Real.pi / δ : ℝ) : ℂ) +
            (((r : ℤ) - (s : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
          push_cast; field_simp [hδc]; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_div]
  have hint_sq : ∫ η in (-Real.pi / δ)..(Real.pi / δ), ‖dirichletSum1D n δ η‖ ^ 2 =
      (n : ℝ) * (2 * Real.pi / δ) := Complex.ofReal_injective <| by
    rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.intervalIntegral_comp_comm
      ((by fun_prop : Continuous fun η ↦ ‖dirichletSum1D n δ η‖ ^ 2).intervalIntegrable _ _)]
    simp_rw [Complex.ofRealCLM_apply, show ∀ η, ((‖dirichletSum1D n δ η‖ ^ 2 : ℝ) : ℂ) =
        ∑ r : Fin n, ∑ s : Fin n, e r s η from fun η ↦ by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', dirichletSum1D_def, map_sum, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
        dsimp only [e]; congr 1; push_cast; ring]
    rw [intervalIntegral.integral_finsetSum (f := fun r η ↦ ∑ s : Fin n, e r s η)
      fun _ _ ↦ (by dsimp only [e]; fun_prop : Continuous _).intervalIntegrable _ _]
    trans ∑ r : Fin n, ∑ s : Fin n, ∫ η in (-Real.pi / δ)..(Real.pi / δ), e r s η
    · exact Finset.sum_congr rfl fun r _ ↦ intervalIntegral.integral_finsetSum (f := e r)
        fun _ _ ↦ (by dsimp only [e]; fun_prop : Continuous _).intervalIntegrable _ _
    simp_rw [hint_term]; simp [Finset.sum_const, nsmul_eq_mul]
  simp_rw [fejerKernel1D_def]; rw [intervalIntegral.integral_const_mul, hint_sq]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  field_simp [Real.pi_ne_zero, hn'.ne', hδ.ne']

/-- Exact unit integral of `fejerKernel1D n δ` over any shifted period `(a, a + 2π / δ]`. -/
theorem integral_fejerKernel1D_shift_Ioc {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) (a ω : ℝ) :
    ∫ η in Set.Ioc a (a + 2 * Real.pi / δ), fejerKernel1D n δ (η - ω) = 1 := by
  rw [← intervalIntegral.integral_of_le (by linarith [show 0 < 2 * Real.pi / δ by positivity]),
    intervalIntegral.integral_comp_sub_right (fejerKernel1D n δ) ω,
    show a + 2 * Real.pi / δ - ω = (a - ω) + 2 * Real.pi / δ by ring,
    (fejerKernel1D_periodic n hδ.ne').intervalIntegral_add_eq (a - ω) (-Real.pi / δ),
    show -Real.pi / δ + 2 * Real.pi / δ = Real.pi / δ by ring,
    intervalIntegral.integral_of_le (by rw [neg_div]; linarith [div_pos Real.pi_pos hδ]),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  exact integral_fejerKernel1D_Icc hn hδ

/-- Elementary chord lower bound `2 * |θ| / π ≤ ‖exp(i θ) - 1‖` for `|θ| ≤ π`. -/
theorem norm_cexp_mul_I_sub_one_ge {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    2 * |θ| / Real.pi ≤ ‖Complex.exp ((θ : ℝ) * Complex.I) - 1‖ := by
  set z : ℂ := Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)
  rw [show Complex.exp ((θ : ℝ) * Complex.I) - 1 = z * (2 * Complex.I * (Real.sin (θ / 2) : ℂ)) by
      rw [Complex.ofReal_sin, Complex.sin, show Complex.exp ((θ : ℝ) * Complex.I) = z * z by
          dsimp only [z]; rw [← Complex.exp_add]; congr 1; push_cast; ring,
        show (1 : ℂ) = z * Complex.exp (-((θ / 2 : ℝ) : ℂ) * Complex.I) by
          dsimp only [z]; rw [← Complex.exp_add]; simp, ← mul_sub]
      congr 1; dsimp only [z]; ring_nf; rw [Complex.I_sq]; ring,
    norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hhalf : |θ / 2| = |θ| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsin := Real.mul_abs_le_abs_sin (show |θ / 2| ≤ Real.pi / 2 by rw [hhalf]; linarith)
  rw [hhalf] at hsin; linarith [show 2 * |θ| / Real.pi = 2 * (2 / Real.pi * (|θ| / 2)) by ring]

/-- Geometric-series upper bound `‖dirichletSum1D n δ η‖ ≤ 2 / ‖exp(i δ η) - 1‖`. -/
theorem norm_dirichletSum1D_le_two_div (n : ℕ) (δ η : ℝ)
    (hne : Complex.exp (((δ * η : ℝ) : ℂ) * Complex.I) ≠ 1) :
    ‖dirichletSum1D n δ η‖ ≤ 2 / ‖Complex.exp (((δ * η : ℝ) : ℂ) * Complex.I) - 1‖ := by
  set z : ℂ := Complex.exp (((δ * η : ℝ) : ℂ) * Complex.I)
  rw [le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne)), ← norm_mul,
    show dirichletSum1D n δ η * (z - 1) = z ^ n - 1 by
      rw [dirichletSum1D_def, Fin.sum_univ_eq_sum_range (fun r : ℕ ↦
        Complex.exp (((r : ℝ) * δ * η : ℝ) * Complex.I)) n,
        show ∑ r ∈ Finset.range n, Complex.exp (((r : ℝ) * δ * η : ℝ) * Complex.I) =
          ∑ r ∈ Finset.range n, z ^ r from Finset.sum_congr rfl fun _ _ ↦ by
            dsimp only [z]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring, geom_sum_mul]]
  exact (norm_sub_le _ _).trans_eq (by
    rw [norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow, norm_one]; norm_num)

/-- Inverse-linear decay bound `‖dirichletSum1D n δ η‖ ≤ π / (δ * |η|)` on `0 < |η| ≤ π / δ`. -/
theorem norm_dirichletSum1D_le_pi_div (n : ℕ) {δ η : ℝ} (hδ : 0 < δ) (hη0 : 0 < |η|)
    (hη : |η| ≤ Real.pi / δ) : ‖dirichletSum1D n δ η‖ ≤ Real.pi / (δ * |η|) := by
  have hchord := norm_cexp_mul_I_sub_one_ge (show |δ * η| ≤ Real.pi by
    rw [abs_mul, abs_of_pos hδ]
    exact (mul_le_mul_of_nonneg_left hη hδ.le).trans_eq (mul_div_cancel₀ _ hδ.ne'))
  rw [abs_mul, abs_of_pos hδ] at hchord
  have hne : Complex.exp (((δ * η : ℝ) : ℂ) * Complex.I) ≠ 1 := fun heq ↦ by
    rw [heq, sub_self, norm_zero] at hchord
    linarith [show 0 < 2 * (δ * |η|) / Real.pi by positivity]
  exact (norm_dirichletSum1D_le_two_div n δ η hne).trans
    ((div_le_div_of_nonneg_left zero_le_two (by positivity) hchord).trans_eq
      (by field_simp [Real.pi_ne_zero, hδ.ne', hη0.ne']))

/-- Quadratic decay bound `fejerKernel1D n δ η ≤ π / (2 * n * δ * η^2)` on `0 < |η| ≤ π / δ`. -/
theorem fejerKernel1D_le_pi_div {n : ℕ} (hn : 0 < n) {δ η : ℝ} (hδ : 0 < δ) (hη0 : 0 < |η|)
    (hη : |η| ≤ Real.pi / δ) : fejerKernel1D n δ η ≤ Real.pi / (2 * n * δ * η ^ 2) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine (show fejerKernel1D n δ η ≤ (δ / (2 * Real.pi * n)) * (Real.pi / (δ * |η|)) ^ 2 by
    rw [fejerKernel1D_def]; gcongr; exact norm_dirichletSum1D_le_pi_div n hδ hη0 hη).trans_eq ?_
  rw [div_pow, mul_pow, sq_abs]; field_simp [Real.pi_ne_zero, hn'.ne', hδ.ne', (abs_pos.mp hη0)]

private lemma integral_fejerKernel1D_tail_le {n : ℕ} (hn : 0 < n) {δ ρ : ℝ} (hδ : 0 < δ)
    (hρ : 0 < ρ) (hρle : ρ ≤ Real.pi / δ) :
    ∫ η in Set.Icc (-Real.pi / δ) (Real.pi / δ) \ Set.Icc (-ρ) ρ, fejerKernel1D n δ η ≤
      Real.pi / (n * δ * ρ) := by
  have hpos_bd : ∫ η in Set.Ioc ρ (Real.pi / δ), fejerKernel1D n δ η ≤
      Real.pi / (2 * n * δ * ρ) := by
    rw [← intervalIntegral.integral_of_le hρle]
    have hcont : ContinuousOn (fun η : ℝ ↦ Real.pi / (2 * n * δ) * η ^ (-2 : ℤ))
        (Set.uIcc ρ (Real.pi / δ)) := continuousOn_const.mul (continuousOn_id.zpow₀ _ fun _ hx ↦
      Or.inl (lt_of_lt_of_le hρ (Set.uIcc_of_le hρle ▸ hx).1).ne')
    refine (intervalIntegral.integral_mono_on hρle
      ((continuous_fejerKernel1D n δ).intervalIntegrable _ _) hcont.intervalIntegrable fun η hη ↦ by
      have hη0 : 0 < η := lt_of_lt_of_le hρ hη.1
      refine (fejerKernel1D_le_pi_div hn hδ (by rwa [abs_of_pos hη0])
        (by rw [abs_of_pos hη0]; exact hη.2)).trans_eq ?_
      rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast,
        ← div_eq_mul_inv, div_div]).trans ?_
    rw [intervalIntegral.integral_const_mul,
      integral_zpow (Or.inr ⟨by norm_num, Set.notMem_uIcc_of_lt hρ (lt_of_lt_of_le hρ hρle)⟩)]
    have hval : ((Real.pi / δ) ^ (-2 + 1 : ℤ) - ρ ^ (-2 + 1 : ℤ)) / ((-2 : ℤ) + 1 : ℝ) ≤ ρ⁻¹ := by
      norm_num; linarith [div_nonneg hδ.le Real.pi_pos.le]
    exact (mul_le_mul_of_nonneg_left hval (by positivity)).trans_eq
      (by rw [← div_eq_mul_inv, div_div])
  have hF_Icc : IntegrableOn (fejerKernel1D n δ) (Set.Icc (-Real.pi / δ) (Real.pi / δ)) :=
    (continuous_fejerKernel1D n δ).continuousOn.integrableOn_Icc
  rw [show Set.Icc (-Real.pi / δ) (Real.pi / δ) \ Set.Icc (-ρ) ρ =
        Set.Ico (-Real.pi / δ) (-ρ) ∪ Set.Ioc ρ (Real.pi / δ) by
      ext η; simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_union, Set.mem_Ico, Set.mem_Ioc]
      exact ⟨fun ⟨⟨h1, h2⟩, hn⟩ ↦ (lt_or_ge η (-ρ)).imp (⟨h1, ·⟩) fun h ↦
          ⟨by by_contra hle; exact hn ⟨h, not_lt.mp hle⟩, h2⟩,
        Or.rec (fun ⟨h1, h2⟩ ↦ ⟨⟨h1, by linarith⟩, fun h ↦ by linarith [h.1]⟩)
          fun ⟨h1, h2⟩ ↦ ⟨⟨by rw [neg_div]; linarith, h2⟩, fun h ↦ by linarith [h.2]⟩⟩,
    setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1])
      measurableSet_Ioc
      (hF_Icc.mono_set (s := Set.Ico (-Real.pi / δ) (-ρ)) fun _ h ↦ ⟨h.1, by linarith [h.2]⟩)
      (hF_Icc.mono_set (s := Set.Ioc ρ (Real.pi / δ)) fun _ h ↦
        ⟨by rw [neg_div]; linarith [h.1], h.2⟩),
    show ∫ η in Set.Ico (-Real.pi / δ) (-ρ), fejerKernel1D n δ η =
        ∫ η in Set.Ioc ρ (Real.pi / δ), fejerKernel1D n δ η by
      rw [MeasureTheory.integral_Ico_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by rw [neg_div]; linarith), neg_div,
        ← intervalIntegral.integral_comp_neg (f := fejerKernel1D n δ)]
      simp only [fejerKernel1D_neg]; rw [intervalIntegral.integral_of_le hρle]]
  linarith [show 2 * (Real.pi / (2 * n * δ * ρ)) = Real.pi / (n * δ * ρ) by ring]

private lemma norm_dirichlet_cross_le (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (u v : ℝ) {t : ℝ} (ht : 0 < t) :
    (δ / (2 * Real.pi * n)) * ‖dirichletSum1D n δ u‖ * ‖dirichletSum1D n δ v‖ ≤
      (t * fejerKernel1D n δ u + t⁻¹ * fejerKernel1D n δ v) / 2 := by
  simp only [fejerKernel1D_def]
  have hamgm : ‖dirichletSum1D n δ u‖ * ‖dirichletSum1D n δ v‖ ≤
      (t * ‖dirichletSum1D n δ u‖ ^ 2 + t⁻¹ * ‖dirichletSum1D n δ v‖ ^ 2) / 2 := by
    linarith [div_nonneg (sq_nonneg (t * ‖dirichletSum1D n δ u‖ - ‖dirichletSum1D n δ v‖))
        (by positivity : 0 ≤ 2 * t),
      show (t * ‖dirichletSum1D n δ u‖ - ‖dirichletSum1D n δ v‖) ^ 2 / (2 * t) =
        (t * ‖dirichletSum1D n δ u‖ ^ 2 + t⁻¹ * ‖dirichletSum1D n δ v‖ ^ 2) / 2 -
          ‖dirichletSum1D n δ u‖ * ‖dirichletSum1D n δ v‖ by field_simp [ht.ne']; ring]
  linarith [mul_le_mul_of_nonneg_left hamgm
    (div_nonneg hδ (by positivity) : 0 ≤ δ / (2 * Real.pi * n))]

private lemma integral_dirichlet_cross_Ioc_le_one {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    (a ω₁ ω₂ : ℝ) : ∫ η in Set.Ioc a (a + 2 * Real.pi / δ),
      (δ / (2 * Real.pi * n)) * ‖dirichletSum1D n δ (η - ω₁)‖ *
        ‖dirichletSum1D n δ (η - ω₂)‖ ≤ 1 := by
  have hF (ω : ℝ) : IntegrableOn (fun η ↦ fejerKernel1D n δ (η - ω))
      (Set.Ioc a (a + 2 * Real.pi / δ)) :=
    ((by fun_prop : Continuous _).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  refine (setIntegral_mono_on (g := fun η ↦ (fejerKernel1D n δ (η - ω₁) +
      fejerKernel1D n δ (η - ω₂)) / 2)
    (((by fun_prop : Continuous _).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
    (((hF ω₁).add (hF ω₂)).div_const 2) measurableSet_Ioc fun η _ ↦ by
      simpa using norm_dirichlet_cross_le n hδ.le (η - ω₁) (η - ω₂) zero_lt_one).trans_eq ?_
  rw [integral_div, integral_add (hF ω₁) (hF ω₂), integral_fejerKernel1D_shift_Ioc hn hδ a,
    integral_fejerKernel1D_shift_Ioc hn hδ a]; norm_num

private lemma integral_dirichlet_cross_primary_le {n : ℕ} (hn : 0 < n) {δ ω₁ ω₂ : ℝ} (hδ : 0 < δ)
    (hne : ω₁ ≠ ω₂) (hsep : 3 * |ω₁ - ω₂| / 2 ≤ Real.pi / δ) :
    ∫ η in Set.Ioc (ω₁ - Real.pi / δ) (ω₁ + Real.pi / δ),
      (δ / (2 * Real.pi * n)) * ‖dirichletSum1D n δ (η - ω₁)‖ *
        ‖dirichletSum1D n δ (η - ω₂)‖ ≤
      2 * Real.sqrt (Real.pi / (n * δ * (|ω₁ - ω₂| / 2))) := by
  set a := ω₁ - ω₂; set ρ := |a| / 2; set ε := Real.pi / (n * δ * ρ); set s := Real.sqrt ε
  have hρ : 0 < ρ := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  have hρle : ρ ≤ Real.pi / δ := by dsimp only [ρ]; linarith [abs_nonneg a]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  let g (u : ℝ) : ℝ :=
    (δ / (2 * Real.pi * n)) * ‖dirichletSum1D n δ u‖ * ‖dirichletSum1D n δ (u + a)‖
  rw [← intervalIntegral.integral_of_le (by linarith [div_pos Real.pi_pos hδ]),
    show (fun η ↦ (δ / (2 * Real.pi * n)) * ‖dirichletSum1D n δ (η - ω₁)‖ *
        ‖dirichletSum1D n δ (η - ω₂)‖) = fun η ↦ g (η - ω₁) by
      ext η; dsimp only [g, a]; congr 3; ring,
    intervalIntegral.integral_comp_sub_right g ω₁,
    show ω₁ - Real.pi / δ - ω₁ = -Real.pi / δ by ring,
    show ω₁ + Real.pi / δ - ω₁ = Real.pi / δ by ring,
    intervalIntegral.integral_of_le (by rw [neg_div]; linarith [div_pos Real.pi_pos hδ]),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  set P : Set ℝ := Set.Icc (-Real.pi / δ) (Real.pi / δ); set Q : Set ℝ := Set.Icc (-ρ) ρ
  have hQsub : Q ⊆ P := fun u hu ↦ ⟨by rw [neg_div]; linarith [hu.1], by linarith [hu.2]⟩
  have hg_int : IntegrableOn g P :=
    (by dsimp only [g]; fun_prop : Continuous g).continuousOn.integrableOn_Icc
  have hF_int (c : ℝ) : IntegrableOn (fun u ↦ fejerKernel1D n δ (u + c)) P :=
    (by fun_prop : Continuous _).continuousOn.integrableOn_Icc
  have hF_le1 (c : ℝ) (S : Set ℝ) (hSP : S ⊆ P) : ∫ u in S, fejerKernel1D n δ (u + c) ≤ 1 := by
    refine (setIntegral_mono_set (hF_int c) (Eventually.of_forall fun _ ↦ fejerKernel1D_nonneg n
      hδ.le _) hSP.eventuallySubset).trans_eq ?_
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      show Real.pi / δ = (-Real.pi / δ) + 2 * Real.pi / δ by ring,
      show (fun u ↦ fejerKernel1D n δ (u + c)) = fun u ↦ fejerKernel1D n δ (u - (-c)) by ext; simp]
    exact integral_fejerKernel1D_shift_Ioc hn hδ (-Real.pi / δ) (-c)
  have hamgm (S : Set ℝ) (hSm : MeasurableSet S) (hSP : S ⊆ P) (t : ℝ) (ht : 0 < t) :
      ∫ u in S, g u ≤ (t * (∫ u in S, fejerKernel1D n δ u) +
        t⁻¹ * (∫ u in S, fejerKernel1D n δ (u + a))) / 2 := by
    have h1 : IntegrableOn (fejerKernel1D n δ) S := by simpa using (hF_int 0).mono_set hSP
    have h2 := (hF_int a).mono_set hSP
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (h1.const_mul t) (h2.const_mul t⁻¹), ← integral_div]
    exact setIntegral_mono_on (hg_int.mono_set hSP)
      (((h1.const_mul t).add (h2.const_mul t⁻¹)).div_const 2) hSm fun u _ ↦
        norm_dirichlet_cross_le n hδ.le u (u + a) ht
  have hs_id : (s⁻¹ * ε + s * 1) / 2 = s := by
    dsimp only [s]; rw [inv_mul_eq_div, Real.div_sqrt]; ring
  have hA1 : ∫ u in P \ Q, g u ≤ s := by
    have h1 := integral_fejerKernel1D_tail_le hn hδ hρ hρle
    have h2 := hF_le1 a (P \ Q) Set.sdiff_subset
    have hst := hamgm (P \ Q) (measurableSet_Icc.diff measurableSet_Icc) Set.sdiff_subset s⁻¹
      (inv_pos.mpr hs)
    rw [inv_inv] at hst; exact hst.trans ((by gcongr : _ ≤ (s⁻¹ * ε + s * 1) / 2).trans_eq hs_id)
  have hA2 : ∫ u in Q, g u ≤ s := by
    have hshift_Q : ∫ u in Q, fejerKernel1D n δ (u + a) ≤ ε := by
      refine (setIntegral_mono_on (g := fun _ ↦ Real.pi / (2 * n * δ * ρ ^ 2))
        ((hF_int a).mono_set hQsub) (integrableOn_const (by simp [Q])) measurableSet_Icc
        fun u hu ↦ ?_).trans_eq ?_
      · have habs_u : |u| ≤ ρ := abs_le.mpr hu
        have hlo : ρ ≤ |u + a| := by
          have := abs_sub_abs_le_abs_sub a (-u); rw [sub_neg_eq_add, abs_neg, add_comm] at this
          dsimp only [ρ] at habs_u ⊢; linarith
        have hhi : |u + a| ≤ Real.pi / δ :=
          (abs_add_le u a).trans (by dsimp only [ρ] at habs_u; linarith)
        have hsq : ρ ^ 2 ≤ (u + a) ^ 2 := by
          rw [← sq_abs (u + a)]; exact sq_le_sq' (by linarith) hlo
        exact (fejerKernel1D_le_pi_div hn hδ (lt_of_lt_of_le hρ hlo) hhi).trans
          (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by gcongr))
      · rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
        dsimp only [ε]; field_simp [hn'.ne', hδ.ne', hρ.ne']; ring
    have h1 : ∫ u in Q, fejerKernel1D n δ u ≤ 1 := by simpa using hF_le1 0 Q hQsub
    exact (hamgm Q measurableSet_Icc hQsub s hs).trans
      ((by gcongr : _ ≤ (s * 1 + s⁻¹ * ε) / 2).trans_eq (by rw [add_comm, hs_id]))
  rw [← Set.sdiff_union_of_subset hQsub, setIntegral_union Set.disjoint_sdiff_left measurableSet_Icc
    (hg_int.mono_set Set.sdiff_subset) (hg_int.mono_set hQsub)]; linarith

end ContinuousFejer1D

section MixedDomainLimits

variable {d : ℕ}

private lemma measurableSet_euclidean_pi (S : Fin d → Set ℝ) (hS : ∀ i, MeasurableSet (S i)) :
    MeasurableSet {ξ : EuclideanSpace ℝ (Fin d) | ∀ i, ξ i ∈ S i} := by
  rw [show {ξ : EuclideanSpace ℝ (Fin d) | ∀ i, ξ i ∈ S i} =
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' Set.univ.pi S by ext; simp [Set.mem_pi]]
  exact (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable (MeasurableSet.univ_pi hS)

private lemma integrableOn_euclidean_pi_Ioc {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g)
    (a b : Fin d → ℝ) :
    IntegrableOn g {ξ : EuclideanSpace ℝ (Fin d) | ∀ i, ξ i ∈ Set.Ioc (a i) (b i)} :=
  (hg.continuousOn.integrableOn_compact
    ((EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage.mpr
      (isCompact_univ_pi fun _ ↦ isCompact_Icc))).mono_set fun _ hξ i _ ↦
        Set.Ioc_subset_Icc_self (hξ i)

private lemma setIntegral_euclidean_pi_prod {𝕜 : Type*} [RCLike 𝕜]
    (S : Fin d → Set ℝ) (hS : ∀ i, MeasurableSet (S i)) (g : Fin d → ℝ → 𝕜) :
    ∫ ξ : EuclideanSpace ℝ (Fin d) in {ξ | ∀ i, ξ i ∈ S i}, ∏ i, g i (ξ i) =
      ∏ i, ∫ u in S i, g i u := by
  rw [show {ξ : EuclideanSpace ℝ (Fin d) | ∀ i, ξ i ∈ S i} =
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' Set.univ.pi S by ext; simp [Set.mem_pi]]
  refine ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d))
    |>.setIntegral_preimage_emb (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
    (fun x : Fin d → ℝ ↦ ∏ i, g i (x i)) (Set.univ.pi S)).trans ?_
  rw [← integral_indicator (MeasurableSet.univ_pi hS),
    show (Set.univ.pi S).indicator (fun x : Fin d → ℝ ↦ ∏ i, g i (x i)) =
        fun x ↦ ∏ i, (S i).indicator (g i) (x i) by
      ext x; by_cases hx : x ∈ Set.univ.pi S
      · rw [Set.indicator_of_mem hx]
        exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hx i trivial) _).symm
      · rw [Set.indicator_of_notMem hx]
        rcases not_forall.mp (by simpa [Set.mem_pi] using hx) with ⟨i₀, hi₀⟩
        exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm,
    integral_fintype_prod_volume_eq_prod]
  exact Finset.prod_congr rfl fun i _ ↦ integral_indicator (hS i)

private lemma prod_add_sub_prod_le {α : Type*} (s : Finset α) {a b : α → ℝ}
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) (hb : ∀ i ∈ s, 0 ≤ b i) :
    (∏ i ∈ s, (a i + b i)) - (∏ i ∈ s, a i) ≤ (∏ i ∈ s, (1 + b i)) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.prod_insert hx]
    have hm : ∀ i ∈ s, i ∈ insert x s := fun _ h ↦ Finset.mem_insert_of_mem h
    have hIH := ih (fun i h ↦ ha0 i (hm i h)) (fun i h ↦ ha1 i (hm i h)) (fun i h ↦ hb i (hm i h))
    have h1 : ∏ i ∈ s, a i ≤ ∏ i ∈ s, (a i + b i) :=
      Finset.prod_le_prod₀ (fun i h ↦ ha0 i (hm i h)) fun i h ↦ by linarith [hb i (hm i h)]
    have h2 : ∏ i ∈ s, (a i + b i) ≤ ∏ i ∈ s, (1 + b i) :=
      Finset.prod_le_prod₀ (fun i h ↦ add_nonneg (ha0 i (hm i h)) (hb i (hm i h)))
        fun i h ↦ by linarith [ha1 i (hm i h)]
    nlinarith [ha0 x (Finset.mem_insert_self x s), ha1 x (Finset.mem_insert_self x s),
      hb x (Finset.mem_insert_self x s)]

private lemma integrable_of_power_decay {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : Continuous f)
    {M τ : ℝ} (hM : 0 ≤ M) (hτ : (d : ℝ) < τ) (hdecay : ∀ ξ, ‖f ξ‖ ≤ M / (1 + ‖ξ‖) ^ τ) :
    Integrable f ∧ ∀ ξ, ‖f ξ‖ ≤ M :=
  ⟨((integrable_one_add_norm (by simpa [finrank_euclideanSpace_fin] using hτ)).const_mul M).mono'
    hf.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ (hdecay ξ).trans_eq (by
      rw [Real.rpow_neg (by positivity), div_eq_mul_inv])),
   fun ξ ↦ (hdecay ξ).trans (div_le_self hM (Real.one_le_rpow (by linarith [norm_nonneg ξ])
    (lt_of_le_of_lt (Nat.cast_nonneg d) hτ).le))⟩

private lemma tendsto_pi_div_atTop {δ : ℕ → ℝ} (hpos : ∀ m, 0 < δ m)
    (h0 : Tendsto δ atTop (𝓝 0)) : Tendsto (fun m ↦ Real.pi / δ m) atTop atTop := by
  simpa only [div_eq_mul_inv, Function.comp_def] using Tendsto.const_mul_atTop Real.pi_pos
    (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨h0, Eventually.of_forall hpos⟩))

private lemma eventually_pos_of_tendsto_nat {n : ℕ → Fin d → ℕ}
    (hn : ∀ i, Tendsto (fun m ↦ (n m i : ℝ)) atTop atTop) :
    ∀ᶠ m in atTop, ∀ i : Fin d, 0 < n m i := eventually_all.mpr fun i ↦
  ((tendsto_atTop.mp (hn i)) 1).mono fun m hm ↦ by
    exact_mod_cast (show (0 : ℝ) < (n m i : ℝ) by linarith)

private lemma alias1D_bounds {δ ω s : ℝ} (hδ : 0 < δ) (hs : 1 < s) (hω : 2 * |ω| ≤ Real.pi / δ)
    {K : ℝ → ℝ} (hK_cont : Continuous K) (hK_nonneg : ∀ u, 0 ≤ K u)
    (hK_per : ∀ a, ∫ u in Set.Ioc a (a + 2 * Real.pi / δ), K u ≤ 1) :
    let C₁ : ℝ := ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ (-s))
    Integrable (fun u : ℝ ↦ K u * (1 + |u|) ^ (-s)) ∧
    ∫ u in Set.Ioc (ω - Real.pi / δ) (ω + Real.pi / δ), K u * (1 + |u|) ^ (-s) ≤ 1 ∧
    ∫ u in (Set.Ioc (ω - Real.pi / δ) (ω + Real.pi / δ))ᶜ, K u * (1 + |u|) ^ (-s) ≤
      2 * (Real.pi / (2 * δ)) ^ (-s) * C₁ := by
  intro C₁
  have hIoc_lint (a : ℝ) : ∫⁻ u in Set.Ioc a (a + 2 * Real.pi / δ), ENNReal.ofReal (K u) ≤ 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hK_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (Eventually.of_forall hK_nonneg)]; simpa using ENNReal.ofReal_le_ofReal (hK_per a)
  have hsumm : Summable fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ (-s)) :=
    ((Real.summable_nat_rpow_inv.mpr hs).comp_injective Nat.succ_injective).congr fun k ↦ by
      simpa [Nat.succ_eq_add_one] using (Real.rpow_neg (by positivity) s).symm
  let B (m : ℤ) := Set.Ioc (ω + (2 * (m : ℝ) - 1) * Real.pi / δ)
    (ω + (2 * (m : ℝ) + 1) * Real.pi / δ)
  have hcover : (Set.Ioc (ω - Real.pi / δ) (ω + Real.pi / δ))ᶜ ⊆
      (⋃ k : ℕ, B (-((k + 1 : ℕ) : ℤ))) ∪ (⋃ k : ℕ, B ((k + 1 : ℕ) : ℤ)) := by
    intro u hu; simp only [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at hu
    set x := (u - ω + Real.pi / δ) / (2 * Real.pi / δ); set m : ℤ := ⌈x⌉ - 1
    have h2piδ : 0 < 2 * Real.pi / δ := by positivity
    have hu1 : (m : ℝ) * (2 * Real.pi / δ) < u - ω + Real.pi / δ := (lt_div_iff₀ h2piδ).mp
      (by simpa [m] using (by linarith [Int.ceil_lt_add_one x] : (⌈x⌉ : ℝ) - 1 < x))
    have hu2 : u - ω + Real.pi / δ ≤ ((m : ℝ) + 1) * (2 * Real.pi / δ) := (div_le_iff₀ h2piδ).mp
      (by simpa [m] using Int.le_ceil x)
    have hmem : u ∈ B m := ⟨by ring_nf at hu1 ⊢; linarith, by ring_nf at hu2 ⊢; linarith⟩
    rcases lt_trichotomy m 0 with hm | hm0 | hm
    · exact Or.inl (Set.mem_iUnion.mpr ⟨(-m - 1).toNat, by
        rwa [show -(((-m - 1).toNat + 1 : ℕ) : ℤ) = m by omega]⟩)
    · exfalso; rw [hm0] at hmem; rcases hu with h | h <;>
        (simp only [B, Set.mem_Ioc, Int.cast_zero] at hmem; ring_nf at hmem h; linarith)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨(m - 1).toNat, by
        rwa [show (((m - 1).toNat + 1 : ℕ) : ℤ) = m by omega]⟩)
  have hB_lint (m : ℤ) (k : ℕ) (hmk : (k + 1 : ℝ) ≤ |(m : ℝ)|) :
      ∫⁻ u in B m, ENNReal.ofReal (K u * (1 + |u|) ^ (-s)) ≤
        ENNReal.ofReal ((Real.pi / (2 * δ)) ^ (-s)) *
          ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ (-s)) := by
    have hK1 : ∫⁻ u in B m, ENNReal.ofReal (K u) ≤ 1 := by
      rw [show B m = Set.Ioc (ω + (2 * (m : ℝ) - 1) * Real.pi / δ)
        ((ω + (2 * (m : ℝ) - 1) * Real.pi / δ) + 2 * Real.pi / δ) by dsimp [B]; congr 1; ring]
      exact hIoc_lint _
    refine ((setLIntegral_mono' (g := fun u ↦ ENNReal.ofReal ((Real.pi / (2 * δ)) ^ (-s) *
        ((k + 1 : ℕ) : ℝ) ^ (-s)) * ENNReal.ofReal (K u)) measurableSet_Ioc fun u hu ↦ ?_).trans_eq
      (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)).trans ?_
    · have habs : ((k + 1 : ℕ) : ℝ) * (Real.pi / (2 * δ)) ≤ |u| := by
        have h1 : (2 * (m : ℝ) - 1) * (Real.pi / δ) < u - ω := by
          have := hu.1; ring_nf at this ⊢; linarith
        have h2 : u - ω ≤ (2 * (m : ℝ) + 1) * (Real.pi / δ) := by
          have := hu.2; ring_nf at this ⊢; linarith
        rw [show ((k + 1 : ℕ) : ℝ) * (Real.pi / (2 * δ)) = ((k : ℝ) + 1) * ((Real.pi / δ) / 2)
          by push_cast; ring]
        rcases le_or_gt 0 (m : ℝ) with hm0 | hm0
        · rw [abs_of_nonneg hm0] at hmk
          exact (le_abs_self u).trans' (by nlinarith [neg_abs_le ω, div_pos Real.pi_pos hδ])
        · rw [abs_of_neg hm0] at hmk
          exact (neg_le_abs u).trans' (by nlinarith [le_abs_self ω, div_pos Real.pi_pos hδ])
      rw [← ENNReal.ofReal_mul (by positivity), mul_comm _ (K u)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_nonpos (x := ((k + 1 : ℕ) : ℝ) * (Real.pi / (2 * δ)))
          (by positivity) (by linarith) (by linarith)).trans_eq (by
            rw [Real.mul_rpow (by positivity) (by positivity), mul_comm])) (hK_nonneg u))
    · rw [ENNReal.ofReal_mul (by positivity)]; simpa only [mul_one] using mul_le_mul_right hK1 _
  have hcompl_lint : ∫⁻ u in (Set.Ioc (ω - Real.pi / δ) (ω + Real.pi / δ))ᶜ,
      ENNReal.ofReal (K u * (1 + |u|) ^ (-s)) ≤
        ENNReal.ofReal (2 * (Real.pi / (2 * δ)) ^ (-s) * C₁) := by
    refine ((lintegral_mono_set hcover).trans (lintegral_union_le _ _ _)).trans ((add_le_add
      ((lintegral_iUnion_le _ _).trans (tsum_le_tsum fun k ↦ hB_lint _ k (by
        push_cast; rw [abs_neg, abs_of_pos (by positivity)])))
      ((lintegral_iUnion_le _ _).trans (tsum_le_tsum fun k ↦ hB_lint _ k (by
        push_cast; rw [abs_of_pos (by positivity)])))).trans_eq ?_)
    rw [ENNReal.tsum_mul_left, (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm).symm,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have hprim_lint : ∫⁻ u in Set.Ioc (ω - Real.pi / δ) (ω + Real.pi / δ),
      ENNReal.ofReal (K u * (1 + |u|) ^ (-s)) ≤ 1 := by
    refine (setLIntegral_mono' measurableSet_Ioc fun u _ ↦ ENNReal.ofReal_le_ofReal (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg u]) (by linarith))
        (hK_nonneg u))).trans ?_
    rw [show ω + Real.pi / δ = (ω - Real.pi / δ) + 2 * Real.pi / δ by ring]; exact hIoc_lint _
  have hcont : Continuous fun u : ℝ ↦ K u * (1 + |u|) ^ (-s) :=
    hK_cont.mul ((continuous_const.add continuous_abs).rpow_const fun u ↦
      Or.inl (show (1 : ℝ) + |u| ≠ 0 by linarith [abs_nonneg u]))
  have hnn (u : ℝ) : 0 ≤ K u * (1 + |u|) ^ (-s) := mul_nonneg (hK_nonneg u) (by positivity)
  refine ⟨⟨hcont.aestronglyMeasurable, ?_⟩, ?_, ?_⟩
  · rw [hasFiniteIntegral_iff_eNorm, lintegral_eNorm_of_nonneg hnn,
      ← lintegral_add_compl _ measurableSet_Ioc]
    exact (add_le_add hprim_lint hcompl_lint).trans_lt
      (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩)
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hcont.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top hprim_lint).trans_eq ENNReal.toReal_one
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hcont.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcompl_lint).trans_eq
      (ENNReal.toReal_ofReal (by positivity))

private lemma tendsto_integral_aliased_compl
    {δ : ℕ → Fin d → ℝ} (hδ_pos : ∀ m i, 0 < δ m i)
    (hδ_zero : ∀ i, Tendsto (fun m ↦ δ m i) atTop (𝓝 0))
    {K : ℕ → Fin d → ℝ → ℝ} (hK_cont : ∀ m i, Continuous (K m i))
    (hK_nonneg : ∀ m i u, 0 ≤ K m i u)
    (hK_period : ∀ᶠ m in atTop, ∀ i a, ∫ u in Set.Ioc a (a + 2 * Real.pi / δ m i), K m i u ≤ 1)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf_cont : Continuous f) {M τ : ℝ} (hM : 0 ≤ M)
    (hτ : (d : ℝ) < τ) (hdecay : ∀ ξ, ‖f ξ‖ ≤ M / (1 + ‖ξ‖) ^ τ)
    (ω : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun m ↦ ∫ ξ in {ξ : EuclideanSpace ℝ (Fin d) |
        ∀ i, ξ i ∈ Set.Ioc (ω i - Real.pi / δ m i) (ω i + Real.pi / δ m i)}ᶜ,
      (∏ i : Fin d, K m i (ξ i)) * ‖f ξ‖) atTop (𝓝 0) := by
  by_cases hd : d = 0
  · subst hd; simp_rw [show ∀ m, {ξ : EuclideanSpace ℝ (Fin 0) |
      ∀ i, ξ i ∈ Set.Ioc (ω i - Real.pi / δ m i) (ω i + Real.pi / δ m i)}ᶜ = ∅ from
        fun _ ↦ by ext; simp]; simp
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  set s := τ / d; have hs : 1 < s := (one_lt_div hd_pos).mpr hτ
  have hs0 : 0 < s := lt_trans zero_lt_one hs
  set C₁ : ℝ := ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ (-s))
  have hprod_decay (ξ : EuclideanSpace ℝ (Fin d)) :
      ‖f ξ‖ ≤ M * ∏ i : Fin d, (1 + |ξ i|) ^ (-s) := by
    have hprod_le : ∏ i : Fin d, (1 + |ξ i|) ^ s ≤ (1 + ‖ξ‖) ^ τ :=
      (Finset.prod_le_prod₀ (g := fun _ : Fin d ↦ (1 + ‖ξ‖) ^ s) (fun _ _ ↦ by positivity)
        fun i _ ↦ Real.rpow_le_rpow (by positivity) (by
          have := PiLp.norm_apply_le ξ i; rw [Real.norm_eq_abs] at this; linarith) hs0.le).trans_eq
        (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
              ← Real.rpow_mul (by positivity)]; congr 1; dsimp only [s]; field_simp [hd_pos.ne'])
    exact (hdecay ξ).trans ((div_le_div_of_nonneg_left hM (Finset.prod_pos fun _ _ ↦ by positivity)
      hprod_le).trans_eq (by rw [div_eq_mul_inv, ← Finset.prod_inv_distrib]; congr 1
                             exact Finset.prod_congr rfl fun _ _ ↦
                               (Real.rpow_neg (by positivity) s).symm))
  let b (m : ℕ) (i : Fin d) : ℝ := 2 * (Real.pi / (2 * δ m i)) ^ (-s) * C₁
  refine squeeze_zero' (g := fun m ↦ M * ((∏ i : Fin d, (1 + b m i)) - 1))
    (Eventually.of_forall fun m ↦ setIntegral_nonneg
      (measurableSet_euclidean_pi _ fun _ ↦ measurableSet_Ioc).compl fun ξ _ ↦
        mul_nonneg (Finset.prod_nonneg fun i _ ↦ hK_nonneg m i _) (norm_nonneg _)) ?_ ?_
  · filter_upwards [hK_period, eventually_all.mpr fun i ↦ (tendsto_atTop.mp
      (tendsto_pi_div_atTop (fun m ↦ hδ_pos m i) (hδ_zero i))) (2 * |ω i|)] with m hKp hm
    have h1d (i : Fin d) := alias1D_bounds (hδ_pos m i) hs (hm i) (hK_cont m i)
      (hK_nonneg m i) (hKp i)
    let g (i : Fin d) (u : ℝ) : ℝ := K m i u * (1 + |u|) ^ (-s)
    let G (ξ : EuclideanSpace ℝ (Fin d)) : ℝ := ∏ i, g i (ξ i)
    have hG_int : Integrable G :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integrable_comp_emb
        (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding |>.mpr
        (Integrable.fintype_prod fun i ↦ (h1d i).1)
    let P_set := {ξ : EuclideanSpace ℝ (Fin d) |
      ∀ i, ξ i ∈ Set.Ioc (ω i - Real.pi / δ m i) (ω i + Real.pi / δ m i)}
    have hP_meas : MeasurableSet P_set := measurableSet_euclidean_pi _ fun _ ↦ measurableSet_Ioc
    have hpt (ξ) : (∏ i, K m i (ξ i)) * ‖f ξ‖ ≤ M * G ξ :=
      (mul_le_mul_of_nonneg_left (hprod_decay ξ) (Finset.prod_nonneg fun i _ ↦ hK_nonneg m i _))
        |>.trans_eq (by dsimp only [G, g]; rw [Finset.prod_mul_distrib]; ring)
    refine ((setIntegral_mono_on ((hG_int.const_mul M).integrableOn.mono' (by fun_prop)
      (Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ ↦ hK_nonneg m i _)
          (norm_nonneg _))]; exact hpt ξ))
      (hG_int.const_mul M).integrableOn hP_meas.compl fun ξ _ ↦ hpt ξ).trans_eq
      (integral_const_mul _ _)).trans (mul_le_mul_of_nonneg_left ?_ hM)
    rw [eq_sub_of_add_eq' (integral_add_compl hP_meas hG_int),
      show ∫ ξ, G ξ = ∏ i : Fin d, ∫ u, g i u by
        simpa [Measure.restrict_univ] using setIntegral_euclidean_pi_prod (fun _ ↦ Set.univ)
          (fun _ ↦ MeasurableSet.univ) g,
      setIntegral_euclidean_pi_prod _ (fun _ ↦ measurableSet_Ioc) g,
      Finset.prod_congr rfl fun i _ ↦ (integral_add_compl measurableSet_Ioc (h1d i).1).symm]
    exact (prod_add_sub_prod_le Finset.univ
      (fun i _ ↦ setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ mul_nonneg (hK_nonneg m i _)
        (by positivity)) (fun i _ ↦ (h1d i).2.1)
      (fun i _ ↦ setIntegral_nonneg measurableSet_Ioc.compl fun _ _ ↦ mul_nonneg (hK_nonneg m i _)
        (by positivity))).trans (sub_le_sub_right (Finset.prod_le_prod₀
        (fun i _ ↦ add_nonneg zero_le_one (setIntegral_nonneg measurableSet_Ioc.compl fun _ _ ↦
          mul_nonneg (hK_nonneg m i _) (by positivity)))
        fun i _ ↦ add_le_add le_rfl (h1d i).2.2) 1)
  · have hb0 (i : Fin d) : Tendsto (fun m ↦ b m i) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun m ↦ Real.pi / (2 * δ m i)) atTop atTop := by
        simpa only [div_div, mul_comm (δ _ i) 2] using Tendsto.atTop_div_const zero_lt_two
          (tendsto_pi_div_atTop (fun m ↦ hδ_pos m i) (hδ_zero i))
      simpa [b] using (((tendsto_rpow_neg_atTop hs0).comp hdiv).const_mul 2).mul_const C₁
    simpa using ((tendsto_finsetProd Finset.univ fun i _ ↦
      (tendsto_const_nhds (x := (1 : ℝ))).add (hb0 i)).sub (tendsto_const_nhds (x := (1 : ℝ))))
      |>.const_mul M

/-- **Mixed-domain diagonal Fejér-aliasing convergence**: along any mixed infill and
increasing-domain sequence (`n m i → ∞`, `δ m i → 0+`, `n m i * δ m i → ∞`), the product
continuous-frequency Fejér integral of a continuous power-law-decaying `f` converges to `f ω`. -/
theorem tendsto_integral_prod_fejerKernel1D_mul {n : ℕ → Fin d → ℕ} {δ : ℕ → Fin d → ℝ}
    (hn : ∀ i, Tendsto (fun m ↦ (n m i : ℝ)) atTop atTop) (hδ_pos : ∀ m i, 0 < δ m i)
    (hδ_zero : ∀ i, Tendsto (fun m ↦ δ m i) atTop (𝓝 0))
    (hnδ : ∀ i, Tendsto (fun m ↦ (n m i : ℝ) * δ m i) atTop atTop)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf_cont : Continuous f)
    (hdecay : ∃ M ≥ 0, ∃ τ > (d : ℝ), ∀ ξ, ‖f ξ‖ ≤ M / (1 + ‖ξ‖) ^ τ)
    (ω : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun m ↦ ∫ ξ : EuclideanSpace ℝ (Fin d),
      (∏ i : Fin d, (fejerKernel1D (n m i) (δ m i) (ξ i - ω i) : ℂ)) * f ξ) atTop (𝓝 (f ω)) := by
  rcases hdecay with ⟨M, hM, τ, hτ, hdecay⟩
  obtain ⟨hf_int, hf_le_M⟩ := integrable_of_power_decay hf_cont hM hτ hdecay
  let P (m : ℕ) := {ξ : EuclideanSpace ℝ (Fin d) |
    ∀ i, ξ i ∈ Set.Ioc (ω i - Real.pi / δ m i) (ω i + Real.pi / δ m i)}
  have hP_meas (m : ℕ) : MeasurableSet (P m) :=
    measurableSet_euclidean_pi _ fun _ ↦ measurableSet_Ioc
  have hn_pos := eventually_pos_of_tendsto_nat hn
  have halias := tendsto_integral_aliased_compl (δ := δ) hδ_pos hδ_zero
    (K := fun m i u ↦ fejerKernel1D (n m i) (δ m i) (u - ω i)) (fun _ _ ↦ by fun_prop)
    (fun m i _ ↦ fejerKernel1D_nonneg _ (hδ_pos m i).le _)
    (hn_pos.mono fun m hm i a ↦ (integral_fejerKernel1D_shift_Ioc (hm i) (hδ_pos m i) a (ω i)).le)
    hf_cont hM hτ hdecay ω
  rw [Metric.tendsto_atTop]; intro ε hε
  rcases Metric.continuousAt_iff.mp hf_cont.continuousAt (ε / 3) (by positivity) with ⟨r, hr, hball⟩
  set ρ := r / (Real.sqrt d + 1); have hρ : 0 < ρ := by positivity
  let Q := {ξ : EuclideanSpace ℝ (Fin d) | ∀ i, ξ i ∈ Set.Icc (ω i - ρ) (ω i + ρ)}
  have hQ_meas : MeasurableSet Q := measurableSet_euclidean_pi _ fun _ ↦ measurableSet_Icc
  have hQ_ball (ξ) (hξ : ξ ∈ Q) : ‖f ξ - f ω‖ < ε / 3 := by
    have hsq : ∑ i : Fin d, ‖(ξ - ω) i‖ ^ 2 ≤ d * ρ ^ 2 :=
      (Finset.sum_le_sum fun i _ ↦ by
        simpa [Real.norm_eq_abs] using sq_le_sq.mpr (by
          rw [abs_of_pos hρ, abs_le]; exact ⟨by linarith [(hξ i).1], by linarith [(hξ i).2]⟩))
        |>.trans_eq (by simp [Finset.sum_const])
    simpa [dist_eq_norm] using hball (show dist ξ ω < r by
      rw [dist_eq_norm, EuclideanSpace.norm_eq]
      exact ((Real.sqrt_le_sqrt hsq).trans_eq (by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hρ.le])).trans_lt (by
          dsimp only [ρ]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith [Real.sqrt_nonneg d]))
  have hρ_lt : ∀ᶠ m in atTop, ∀ i : Fin d, ρ < Real.pi / δ m i := eventually_all.mpr fun i ↦
    ((tendsto_atTop.mp (tendsto_pi_div_atTop (fun m ↦ hδ_pos m i) (hδ_zero i))) (ρ + 1)).mono
      fun _ h ↦ by linarith
  let q (m : ℕ) := ∏ i : Fin d, ∫ v in Set.Icc (-ρ) ρ, fejerKernel1D (n m i) (δ m i) v
  have hQ_tendsto : Tendsto q atTop (𝓝 1) := by
    have h1d (i : Fin d) :
        Tendsto (fun m ↦ ∫ v in Set.Icc (-ρ) ρ, fejerKernel1D (n m i) (δ m i) v) atTop (𝓝 1) := by
      have hlow : Tendsto (fun m ↦ 1 - Real.pi / ((n m i : ℝ) * δ m i * ρ)) atTop (𝓝 1) := by
        simpa only [div_eq_mul_inv, Function.comp_def, mul_zero, sub_zero] using
          tendsto_const_nhds.sub
            ((tendsto_inv_atTop_zero.comp (Tendsto.atTop_mul_const hρ (hnδ i))).const_mul Real.pi)
      have hsub : ∀ᶠ m in atTop,
          Set.Icc (-ρ) ρ ⊆ Set.Icc (-Real.pi / δ m i) (Real.pi / δ m i) :=
        hρ_lt.mono fun _ h _ hv ↦ ⟨by rw [neg_div]; linarith [hv.1, h i], by linarith [hv.2, h i]⟩
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
      · filter_upwards [hn_pos, hρ_lt, hsub] with m hnm hρm hsubm
        have hdiff := setIntegral_sdiff measurableSet_Icc
          ((continuous_fejerKernel1D (n m i) (δ m i)).continuousOn.integrableOn_Icc (μ := volume))
          hsubm
        rw [integral_fejerKernel1D_Icc (hnm i) (hδ_pos m i)] at hdiff
        linarith [integral_fejerKernel1D_tail_le (hnm i) (hδ_pos m i) hρ (hρm i).le]
      · filter_upwards [hn_pos, hsub] with m hnm hsubm
        exact (setIntegral_mono_set
          (continuous_fejerKernel1D (n m i) (δ m i)).continuousOn.integrableOn_Icc
          (Eventually.of_forall fun v ↦ fejerKernel1D_nonneg _ (hδ_pos m i).le v)
          hsubm.eventuallySubset).trans_eq (integral_fejerKernel1D_Icc (hnm i) (hδ_pos m i))
    simpa [q] using tendsto_finsetProd Finset.univ fun i _ ↦ h1d i
  have htail_small : ∀ᶠ m in atTop, (2 * M) * (1 - q m) < ε / 3 := (tendsto_order.mp (by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hQ_tendsto).const_mul (2 * M))).2
      (ε / 3) (by positivity)
  rcases eventually_atTop.mp (hn_pos.and (hρ_lt.and (htail_small.and
    ((tendsto_order.mp halias).2 (ε / 3) (by positivity))))) with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun m hm ↦ ?_⟩; rcases hN₀ m hm with ⟨hnm, hρm, htailm, haliasm⟩
  let F (ξ : EuclideanSpace ℝ (Fin d)) : ℝ := ∏ i, fejerKernel1D (n m i) (δ m i) (ξ i - ω i)
  let Fc (ξ : EuclideanSpace ℝ (Fin d)) : ℂ := ∏ i, (fejerKernel1D (n m i) (δ m i) (ξ i - ω i) : ℂ)
  have hF_nn (ξ) : 0 ≤ F ξ := Finset.prod_nonneg fun i _ ↦ fejerKernel1D_nonneg _ (hδ_pos m i).le _
  have hnorm_F (ξ) (z : ℂ) : ‖Fc ξ * z‖ = F ξ * ‖z‖ := by
    rw [norm_mul, norm_prod]; congr 1; exact Finset.prod_congr rfl fun i _ ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (fejerKernel1D_nonneg _ (hδ_pos m i).le _)]
  have hint_prod : Integrable (fun ξ ↦ Fc ξ * f ξ) :=
    (hf_int.norm.const_mul (∏ i : Fin d, δ m i * (n m i : ℝ) / (2 * Real.pi))).mono' (by fun_prop)
      (Eventually.of_forall fun ξ ↦ by
        rw [hnorm_F]; exact mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀
          (fun i _ ↦ fejerKernel1D_nonneg _ (hδ_pos m i).le _)
          fun i _ ↦ fejerKernel1D_le _ (hδ_pos m i).le _) (norm_nonneg _))
  have hP_int_F : IntegrableOn F (P m) := integrableOn_euclidean_pi_Ioc (by fun_prop) _ _
  have hP_one_real : ∫ ξ in P m, F ξ = 1 :=
    (setIntegral_euclidean_pi_prod _ (fun _ ↦ measurableSet_Ioc)
      (fun i u ↦ fejerKernel1D (n m i) (δ m i) (u - ω i))).trans (Finset.prod_eq_one fun i _ ↦ by
        rw [show ω i + Real.pi / δ m i = (ω i - Real.pi / δ m i) + 2 * Real.pi / δ m i by ring]
        exact integral_fejerKernel1D_shift_Ioc (hnm i) (hδ_pos m i) _ _)
  have hQ_sub : Q ⊆ P m := fun ξ hξ i ↦
    ⟨by linarith [(hξ i).1, hρm i], by linarith [(hξ i).2, hρm i]⟩
  have hQ_int_eq : ∫ ξ in Q, F ξ = q m :=
    (setIntegral_euclidean_pi_prod _ (fun _ ↦ measurableSet_Icc)
      (fun i u ↦ fejerKernel1D (n m i) (δ m i) (u - ω i))).trans (Finset.prod_congr rfl fun i _ ↦ by
        rw [show Set.Icc (ω i - ρ) (ω i + ρ) = (fun u ↦ u - ω i) ⁻¹' Set.Icc (-ρ) ρ by
            ext u; simp only [Set.mem_Icc, Set.mem_preimage]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
              fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩,
          (measurePreserving_sub_right volume (ω i)).setIntegral_preimage_emb
            (MeasurableEquiv.subRight (ω i)).measurableEmbedding _ _])
  have hsplit_all : (∫ ξ, Fc ξ * f ξ) - f ω =
      (∫ ξ in P m, Fc ξ * (f ξ - f ω)) + (∫ ξ in (P m)ᶜ, Fc ξ * f ξ) := by
    rw [← integral_add_compl (hP_meas m) hint_prod]
    have hP_one : ∫ ξ in P m, Fc ξ = 1 := by
      simpa only [F, Fc, Complex.ofRealCLM_apply, Complex.ofReal_prod, hP_one_real,
        Complex.ofReal_one] using Complex.ofRealCLM.integral_comp_comm hP_int_F
    have hconst : IntegrableOn (fun ξ ↦ Fc ξ * f ω) (P m) :=
      ((Complex.ofRealCLM.integrable_comp hP_int_F).congr (Eventually.of_forall fun _ ↦ by
        simp [F, Fc, Complex.ofReal_prod])).mul_const (f ω)
    rw [show (∫ ξ in P m, Fc ξ * (f ξ - f ω)) = (∫ ξ in P m, Fc ξ * f ξ) - f ω by
      simp_rw [mul_sub]; rw [integral_sub hint_prod.integrableOn hconst, integral_mul_const,
        hP_one, one_mul]]; ring
  have hint_diff : IntegrableOn (fun ξ ↦ F ξ * ‖f ξ - f ω‖) (P m) :=
    (hP_int_F.mul_const (2 * M)).mono' (by dsimp only [F]; fun_prop)
      (Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hF_nn ξ) (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
          (by linarith [hf_le_M ξ, hf_le_M ω])) (hF_nn ξ))
  have hP_bd : ‖∫ ξ in P m, Fc ξ * (f ξ - f ω)‖ ≤ ε / 3 + (2 * M) * (1 - q m) := by
    have h1 : ∫ ξ in Q, F ξ * ‖f ξ - f ω‖ ≤ ε / 3 := by
      have hQle1 : ∫ ξ in Q, F ξ ≤ 1 := (setIntegral_mono_set hP_int_F (Eventually.of_forall hF_nn)
        hQ_sub.eventuallySubset).trans_eq hP_one_real
      nlinarith [(setIntegral_mono_on (hint_diff.mono_set hQ_sub)
        ((hP_int_F.mono_set hQ_sub).mul_const (ε / 3)) hQ_meas fun ξ hξ ↦
          mul_le_mul_of_nonneg_left (hQ_ball ξ hξ).le (hF_nn ξ)).trans_eq (integral_mul_const _ _)]
    have h2 : ∫ ξ in P m \ Q, F ξ * ‖f ξ - f ω‖ ≤ (2 * M) * (1 - q m) :=
      ((setIntegral_mono_on (hint_diff.mono_set Set.sdiff_subset)
        ((hP_int_F.mono_set Set.sdiff_subset).mul_const (2 * M)) ((hP_meas m).diff hQ_meas)
        fun ξ _ ↦ mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
          (by linarith [hf_le_M ξ, hf_le_M ω])) (hF_nn ξ)).trans_eq
        (integral_mul_const _ _)).trans_eq (by
          rw [setIntegral_sdiff hQ_meas hP_int_F hQ_sub, hP_one_real, hQ_int_eq, mul_comm])
    refine ((norm_integral_le_integral_norm _).trans_eq
      (setIntegral_congr_fun (hP_meas m) fun ξ _ ↦ hnorm_F ξ (f ξ - f ω))).trans ?_
    rw [← Set.union_sdiff_cancel hQ_sub, setIntegral_union disjoint_sdiff_self_right
      ((hP_meas m).diff hQ_meas) (hint_diff.mono_set hQ_sub) (hint_diff.mono_set Set.sdiff_subset)]
    linarith
  have hcompl_bd : ‖∫ ξ in (P m)ᶜ, Fc ξ * f ξ‖ ≤ ∫ ξ in (P m)ᶜ, F ξ * ‖f ξ‖ :=
    (norm_integral_le_integral_norm _).trans_eq
      (setIntegral_congr_fun (hP_meas m).compl fun ξ _ ↦ hnorm_F ξ (f ξ))
  rw [dist_eq_norm, hsplit_all]
  exact (norm_add_le _ _).trans_lt (by linarith [hP_bd, hcompl_bd, htailm, haliasm])

/-- **Mixed-domain off-diagonal Dirichlet-aliasing convergence**: for `ω₁ ≠ ω₂` along any mixed
infill and increasing-domain sequence, the product cross-Dirichlet integral of `f` tends to `0`. -/
theorem tendsto_integral_prod_dirichletSum1D_mul_conj_mul {n : ℕ → Fin d → ℕ} {δ : ℕ → Fin d → ℝ}
    (hn : ∀ i, Tendsto (fun m ↦ (n m i : ℝ)) atTop atTop) (hδ_pos : ∀ m i, 0 < δ m i)
    (hδ_zero : ∀ i, Tendsto (fun m ↦ δ m i) atTop (𝓝 0))
    (hnδ : ∀ i, Tendsto (fun m ↦ (n m i : ℝ) * δ m i) atTop atTop)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf_cont : Continuous f)
    (hdecay : ∃ M ≥ 0, ∃ τ > (d : ℝ), ∀ ξ, ‖f ξ‖ ≤ M / (1 + ‖ξ‖) ^ τ)
    {ω₁ ω₂ : EuclideanSpace ℝ (Fin d)} (hne : ω₁ ≠ ω₂) :
    Tendsto (fun m ↦ ∫ ξ : EuclideanSpace ℝ (Fin d),
      (∏ i : Fin d, (((δ m i / (2 * Real.pi * (n m i : ℝ)) : ℝ) : ℂ) *
        dirichletSum1D (n m i) (δ m i) (ξ i - ω₁ i) *
        conj (dirichletSum1D (n m i) (δ m i) (ξ i - ω₂ i)))) * f ξ) atTop (𝓝 0) := by
  rcases hdecay with ⟨M, hM, τ, hτ, hdecay⟩
  obtain ⟨hf_int, hf_le_M⟩ := integrable_of_power_decay hf_cont hM hτ hdecay
  rcases (not_forall.mp fun hall ↦ hne (by ext i; exact hall i)) with ⟨i₀, hi₀⟩
  let P (m : ℕ) := {ξ : EuclideanSpace ℝ (Fin d) |
    ∀ i, ξ i ∈ Set.Ioc (ω₁ i - Real.pi / δ m i) (ω₁ i + Real.pi / δ m i)}
  have hP_meas (m : ℕ) : MeasurableSet (P m) :=
    measurableSet_euclidean_pi _ fun _ ↦ measurableSet_Ioc
  let K (m : ℕ) (i : Fin d) (u : ℝ) : ℝ :=
    (δ m i / (2 * Real.pi * (n m i : ℝ))) * ‖dirichletSum1D (n m i) (δ m i) (u - ω₁ i)‖ *
      ‖dirichletSum1D (n m i) (δ m i) (u - ω₂ i)‖
  let D (m : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
    ∏ i : Fin d, (((δ m i / (2 * Real.pi * (n m i : ℝ)) : ℝ) : ℂ) *
      dirichletSum1D (n m i) (δ m i) (ξ i - ω₁ i) *
      conj (dirichletSum1D (n m i) (δ m i) (ξ i - ω₂ i)))
  have hK_nn (m : ℕ) (i : Fin d) (u : ℝ) : 0 ≤ K m i u :=
    mul_nonneg (mul_nonneg (div_nonneg (hδ_pos m i).le (by positivity)) (norm_nonneg _))
      (norm_nonneg _)
  have hn_pos := eventually_pos_of_tendsto_nat hn
  have halias := tendsto_integral_aliased_compl (δ := δ) hδ_pos hδ_zero (K := K)
    (fun _ _ ↦ by dsimp only [K]; fun_prop) hK_nn
    (hn_pos.mono fun m hm i a ↦ integral_dirichlet_cross_Ioc_le_one (hm i) (hδ_pos m i) a _ _)
    hf_cont hM hτ hdecay ω₁
  let b (m : ℕ) := M * (2 * Real.sqrt (Real.pi / ((n m i₀ : ℝ) * δ m i₀ * (|ω₁ i₀ - ω₂ i₀| / 2))))
  have hprim_rhs : Tendsto b atTop (𝓝 0) := by
    have hdiv : Tendsto (fun m ↦ Real.pi / ((n m i₀ : ℝ) * δ m i₀ * (|ω₁ i₀ - ω₂ i₀| / 2)))
        atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, Function.comp_def, mul_zero] using
        (tendsto_inv_atTop_zero.comp (Tendsto.atTop_mul_const
          (half_pos (abs_pos.mpr (sub_ne_zero.mpr hi₀))) (hnδ i₀))).const_mul Real.pi
    simpa [b] using (((Real.continuous_sqrt.tendsto 0).comp hdiv).const_mul 2).const_mul M
  refine squeeze_zero_norm' ?_ (by simpa using hprim_rhs.add halias)
  filter_upwards [hn_pos, (tendsto_atTop.mp
    (tendsto_pi_div_atTop (fun m ↦ hδ_pos m i₀) (hδ_zero i₀))) (3 * |ω₁ i₀ - ω₂ i₀| / 2)]
    with m hnm hsepm
  have hnorm_pt (ξ) : ‖D m ξ * f ξ‖ = (∏ i, K m i (ξ i)) * ‖f ξ‖ := by
    rw [norm_mul, norm_prod]; congr 1; exact Finset.prod_congr rfl fun i _ ↦ by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (hδ_pos m i).le (by positivity)), RCLike.norm_conj]
  have hint_cplx : Integrable (fun ξ ↦ D m ξ * f ξ) :=
    (hf_int.norm.const_mul (∏ i : Fin d, δ m i * (n m i : ℝ) / (2 * Real.pi))).mono'
      (by dsimp only [D]; fun_prop) (Eventually.of_forall fun ξ ↦ by
        rw [hnorm_pt]; refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀
          (fun i _ ↦ hK_nn m i _) fun i _ ↦ ?_) (norm_nonneg _)
        have hni : (0 : ℝ) < n m i := Nat.cast_pos.mpr (hnm i)
        exact (mul_le_mul (mul_le_mul_of_nonneg_left (norm_dirichletSum1D_le _ _ _)
          (div_nonneg (hδ_pos m i).le (by positivity))) (norm_dirichletSum1D_le _ _ _)
          (norm_nonneg _) (mul_nonneg (div_nonneg (hδ_pos m i).le (by positivity)) hni.le))
          |>.trans_eq (by field_simp [Real.pi_ne_zero, hni.ne']))
  have hprim_le : ∫ ξ in P m, (∏ i : Fin d, K m i (ξ i)) * ‖f ξ‖ ≤ b m := by
    refine ((setIntegral_mono_on (hint_cplx.norm.integrableOn.congr_fun
      (fun ξ _ ↦ hnorm_pt ξ) (hP_meas m))
      ((integrableOn_euclidean_pi_Ioc (by fun_prop) _ _).mul_const M) (hP_meas m)
      fun ξ _ ↦ mul_le_mul_of_nonneg_left (hf_le_M ξ) (Finset.prod_nonneg fun i _ ↦
        hK_nn m i _)).trans_eq (by rw [integral_mul_const, mul_comm])).trans ?_
    dsimp only [b]; gcongr
    rw [setIntegral_euclidean_pi_prod _ (fun _ ↦ measurableSet_Ioc) _,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    exact (mul_le_of_le_one_right (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ hK_nn m i₀ _)
      ((Finset.prod_le_prod₀ (fun i _ ↦ setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ hK_nn m i _)
        fun i _ ↦ by
          rw [show ω₁ i + Real.pi / δ m i = (ω₁ i - Real.pi / δ m i) + 2 * Real.pi / δ m i by ring]
          exact integral_dirichlet_cross_Ioc_le_one (hnm i) (hδ_pos m i) _ _ _).trans_eq
        Finset.prod_const_one)).trans
      (integral_dirichlet_cross_primary_le (hnm i₀) (hδ_pos m i₀) hi₀ hsepm)
  exact ((norm_integral_le_integral_norm _).trans_eq (integral_congr_ae
    (Eventually.of_forall hnorm_pt))).trans (by
      rw [← integral_add_compl (hP_meas m) (hint_cplx.norm.congr (Eventually.of_forall hnorm_pt))]
      exact add_le_add hprim_le le_rfl)

end MixedDomainLimits

end ProbabilityTheory
