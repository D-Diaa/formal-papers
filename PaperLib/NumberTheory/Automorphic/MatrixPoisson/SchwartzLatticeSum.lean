module

public import Mathlib.Analysis.Fourier.PoissonSummation
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Factorizable Matrix Schwartz Functions and Matrix Lattice Poisson Summation

Archimedean harmonic-analytic foundations for standard matrix zeta integrals on
$\mathrm{GL}_n(\mathbb{R})$ following R. Godement and H. Jacquet (1972, *Zeta Functions of Simple
Algebras*, Springer Lecture Notes in Mathematics 260, Sections 1.3, 3.2, and 12.1), paired 1-to-1:
factorizable matrix Schwartz functions, trace-paired Fourier transform and inversion,
unconditional $M_n(\mathbb{Z})$ lattice Poisson summation with central dilations and origin
boundary splitting, the self-dual $\mathrm{O}(n)$-bi-invariant matrix Gaussian with exponential
theta tail decay, and rank-$2$ witnesses with sharpness of the $\gamma = 0$ polar boundary terms.

## Main declarations

- `Automorphic.AdelicMatrixZeta.tensorMatrixSchwartz`, `Automorphic.AdelicMatrixZeta.matrixTheta`,
  `Automorphic.AdelicMatrixZeta.tensorMatrixFourier`, `Automorphic.AdelicMatrixZeta.intMatrixCast`,
  `Automorphic.AdelicMatrixZeta.integral_trace_pairing_tensorMatrixSchwartz`,
  `Automorphic.AdelicMatrixZeta.tensorMatrixSchwartz_iterated_tensorMatrixFourier`
- `Automorphic.AdelicMatrixZeta.dilateSchwartz`,
  `Automorphic.AdelicMatrixZeta.dilateMatrixSchwartz`,
  `Automorphic.AdelicMatrixZeta.tsum_tensorMatrixSchwartz_add_intMatrixCast`,
  `Automorphic.AdelicMatrixZeta.tsum_tensorMatrixSchwartz_smul_intMatrixCast`,
  `Automorphic.AdelicMatrixZeta.split_zero_intMatrix_poisson`
- `Automorphic.AdelicMatrixZeta.gaussianSchwartz`,
  `Automorphic.AdelicMatrixZeta.hermiteOddSchwartz`,
  `Automorphic.AdelicMatrixZeta.matrixGaussianSchwartz`,
  `Automorphic.AdelicMatrixZeta.matrixGaussianTheta`,
  `Automorphic.AdelicMatrixZeta.matrixGaussianTheta_functional_equation`,
  `Automorphic.AdelicMatrixZeta.norm_matrixGaussianTheta_sub_one_le_exp`
- `Automorphic.AdelicMatrixZeta.hermiteOddMatrixSchwartz`,
  `Automorphic.AdelicMatrixZeta.punctured_poisson_hermiteOddMatrixSchwartz`,
  `Automorphic.AdelicMatrixZeta.matrixGaussianTheta_two_punctured_discrepancy`,
  `Automorphic.AdelicMatrixZeta.not_punctured_poisson_matrixGaussianSchwartz_two`
-/

@[expose] public section

open MeasureTheory Filter Asymptotics
open scoped Real Topology FourierTransform SchwartzMap BigOperators ContDiff Matrix

namespace Automorphic.AdelicMatrixZeta

/-! ### Factorizable Matrix Schwartz Families and Trace-Paired Fourier Transform -/
section FactorizableSchwartz
/-- Factorizable Schwartz function on $M_n(\mathbb{R})$ associated to a matrix
`Φ : Matrix (Fin n) (Fin n) 𝓢(ℝ, ℂ)` of one-dimensional Schwartz functions, defined by
$T_\Phi(X) = \prod_{i, j} \Phi_{i, j}(X_{i, j})$. -/
noncomputable def tensorMatrixSchwartz {n : ℕ}
    (Φ : Matrix (Fin n) (Fin n) 𝓢(ℝ, ℂ)) (X : Matrix (Fin n) (Fin n) ℝ) : ℂ :=
  ∏ i : Fin n, ∏ j : Fin n, Φ i j (X i j)

/-- Unfolding formula for `Automorphic.AdelicMatrixZeta.tensorMatrixSchwartz`. -/
theorem tensorMatrixSchwartz_def {n : ℕ}
    (Φ : Matrix (Fin n) (Fin n) 𝓢(ℝ, ℂ)) (X : Matrix (Fin n) (Fin n) ℝ) :
    tensorMatrixSchwartz Φ X = ∏ i : Fin n, ∏ j : Fin n, Φ i j (X i j) := rfl

/-- Trace-paired matrix Fourier transform of `Φ : Matrix (Fin n) (Fin n) 𝓢(ℝ, ℂ)`, defined by
$(\widehat{\Phi})_{i, j} = \mathcal{F}(\Phi_{j, i})$ for the trace pairing
$\mathrm{tr}(X Y) = \sum_{i, j} X_{i, j} Y_{j, i}$. -/
noncomputable def tensorMatrixFourier {n : ℕ}
    (Φ : Matrix (Fin n) (Fin n) 𝓢(ℝ, ℂ)) : Matrix (Fin n) (Fin n) 𝓢(ℝ, ℂ) :=
  Matrix.of fun i j ↦ FourierTransform.fourier (Φ j i)

/-- Unfolding formula for `Automorphic.AdelicMatrixZeta.tensorMatrixFourier`. -/
theorem tensorMatrixFourier_def {n : ℕ} (Φ : Matrix (Fin n) (Fin n) 𝓢(ℝ, ℂ)) :
    tensorMatrixFourier Φ = Matrix.of fun i j ↦ FourierTransform.fourier (Φ j i) := rfl

/-- Entrywise formula for `Automorphic.AdelicMatrixZeta.tensorMatrixFourier`. -/
@[scoped simp]
theorem tensorMatrixFourier_apply {n : ℕ} (Φ : Matrix (Fin n) (Fin n) 𝓢(ℝ, ℂ)) (i j : Fin n) :
    tensorMatrixFourier Φ i j = FourierTransform.fourier (Φ j i) := Matrix.of_apply _ i j

private theorem one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ x ∈ s, 0 ≤ a x) :
    1 + ∑ x ∈ s, a x ≤ ∏ x ∈ s, (1 + a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hxt ih =>
    have hx : 0 ≤ a x := ha x (Finset.mem_insert_self x t)
    have ht_nonneg : ∀ y ∈ t, 0 ≤ a y := fun y hy ↦ ha y (Finset.mem_insert_of_mem hy)
    have hsum_nonneg : 0 ≤ ∑ y ∈ t, a y := Finset.sum_nonneg ht_nonneg
    have hstep : 1 + ∑ y ∈ t, a y ≤ ∏ y ∈ t, (1 + a y) := ih ht_nonneg
    rw [Finset.sum_insert hxt, Finset.prod_insert hxt]
    calc
      1 + (a x + ∑ y ∈ t, a y) ≤ 1 + a x + ∑ y ∈ t, a y + a x * ∑ y ∈ t, a y := by
            nlinarith [mul_nonneg hx hsum_nonneg]
      _ = (1 + a x) * (1 + ∑ y ∈ t, a y) := by ring
      _ ≤ (1 + a x) * ∏ y ∈ t, (1 + a y) := mul_le_mul_of_nonneg_left hstep (by linarith)

private theorem trace_transpose_mul_eq_sum_sq {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    (Xᵀ * X).trace = ∑ i : Fin n, ∑ j : Fin n, (X i j) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private theorem trace_transpose_mul_le_sum_abs_sq {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    (Xᵀ * X).trace ≤ (∑ i : Fin n, ∑ j : Fin n, |X i j|) ^ 2 := by
  rw [trace_transpose_mul_eq_sum_sq]
  let S : ℝ := ∑ a : Fin n, ∑ b : Fin n, |X a b|
  have hterm : ∀ i j : Fin n, (X i j) ^ 2 ≤ |X i j| * S := by
    intro i j
    have hcol : |X i j| ≤ ∑ b : Fin n, |X i b| :=
      Finset.single_le_sum (fun b _ ↦ abs_nonneg (X i b)) (Finset.mem_univ j)
    have hrow : ∑ b : Fin n, |X i b| ≤ S := Finset.single_le_sum
        (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ abs_nonneg (X a b)) (Finset.mem_univ i)
    calc (X i j) ^ 2 = |X i j| * |X i j| := by rw [← sq_abs, sq]
      _ ≤ |X i j| * S := mul_le_mul_of_nonneg_left (hcol.trans hrow) (abs_nonneg (X i j))
  calc
    ∑ i : Fin n, ∑ j : Fin n, (X i j) ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, |X i j| * S :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
    _ = S ^ 2 := by
          simp only [← Finset.sum_mul, S]
          ring

/-- Continuity of `tensorMatrixSchwartz Φ : Matrix (Fin n) (Fin n) ℝ → ℂ`. -/
theorem continuous_tensorMatrixSchwartz {n : ℕ} (Φ : Matrix (Fin n) (Fin n) 𝓢(ℝ, ℂ)) :
    Continuous (tensorMatrixSchwartz Φ) := by
  unfold tensorMatrixSchwartz
  fun_prop

/-- Uniform $L^\infty$ bound on `tensorMatrixSchwartz Φ` over $M_n(\mathbb{R})$. -/
theorem norm_tensorMatrixSchwartz_le {n : ℕ} (Φ : Matrix (Fin n) (Fin n) 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : Matrix (Fin n) (Fin n) ℝ, ‖tensorMatrixSchwartz Φ X‖ ≤ C := by
  refine ⟨∏ i : Fin n, ∏ j : Fin n, SchwartzMap.seminorm ℝ 0 0 (Φ i j), ?_, ?_⟩
  · exact Finset.prod_nonneg fun i _ ↦
      Finset.prod_nonneg fun j _ ↦ apply_nonneg (SchwartzMap.seminorm ℝ 0 0) (Φ i j)
  · intro X
    rw [tensorMatrixSchwartz_def]
    simp only [Complex.norm_prod]
    gcongr with i _ j _
    exact SchwartzMap.norm_le_seminorm ℝ (Φ i j) (X i j)

/-- Multi-dimensional rapid polynomial decay of `tensorMatrixSchwartz Φ` in the entrywise $\ell^1$
norm $\sum_{i, j} |X_{i, j}|$ on $M_n(\mathbb{R})$. -/
theorem one_add_sum_abs_pow_mul_norm_tensorMatrixSchwartz_le {n : ℕ}
    (Φ : Matrix (Fin n) (Fin n) 𝓢(ℝ, ℂ)) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : Matrix (Fin n) (Fin n) ℝ,
      (1 + ∑ i : Fin n, ∑ j : Fin n, |X i j|) ^ k * ‖tensorMatrixSchwartz Φ X‖ ≤ C := by
  let B : Fin n → Fin n → ℝ := fun i j ↦
    (2 : ℝ) ^ k * ((Finset.Iic (k, 0)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2)) (Φ i j)
  refine ⟨∏ i : Fin n, ∏ j : Fin n, B i j, ?_, ?_⟩
  · exact Finset.prod_nonneg fun i _ ↦
      Finset.prod_nonneg fun j _ ↦ mul_nonneg (by positivity) (apply_nonneg _ (Φ i j))
  · intro X
    have hsum_le_prod :
        1 + ∑ i : Fin n, ∑ j : Fin n, |X i j| ≤ ∏ i : Fin n, ∏ j : Fin n, (1 + |X i j|) := by
      rw [← Fintype.sum_prod_type', ← Fintype.prod_prod_type']
      exact one_add_sum_le_prod_one_add Finset.univ (fun p : Fin n × Fin n ↦ |X p.1 p.2|)
        (fun p _ ↦ abs_nonneg _)
    have hsum_nonneg : 0 ≤ 1 + ∑ i : Fin n, ∑ j : Fin n, |X i j| := by
      have hs : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, |X i j| :=
        Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
      linarith
    have hpow_le : (1 + ∑ i : Fin n, ∑ j : Fin n, |X i j|) ^ k ≤
          ∏ i : Fin n, ∏ j : Fin n, (1 + |X i j|) ^ k := by
      calc (1 + ∑ i : Fin n, ∑ j : Fin n, |X i j|) ^ k
            ≤ (∏ i : Fin n, ∏ j : Fin n, (1 + |X i j|)) ^ k :=
              pow_le_pow_left₀ hsum_nonneg hsum_le_prod k
        _ = ∏ i : Fin n, (∏ j : Fin n, (1 + |X i j|)) ^ k := (Finset.prod_pow _ _ _).symm
        _ = ∏ i : Fin n, ∏ j : Fin n, (1 + |X i j|) ^ k :=
              Finset.prod_congr rfl fun i _ ↦ (Finset.prod_pow _ _ _).symm
    rw [tensorMatrixSchwartz_def]
    simp only [Complex.norm_prod]
    calc (1 + ∑ i : Fin n, ∑ j : Fin n, |X i j|) ^ k * ∏ i : Fin n, ∏ j : Fin n, ‖Φ i j (X i j)‖
          ≤ (∏ i : Fin n, ∏ j : Fin n, (1 + |X i j|) ^ k) *
              ∏ i : Fin n, ∏ j : Fin n, ‖Φ i j (X i j)‖ := mul_le_mul_of_nonneg_right hpow_le
              (Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun j _ ↦ norm_nonneg _)
      _ = ∏ i : Fin n, ∏ j : Fin n, ((1 + |X i j|) ^ k * ‖Φ i j (X i j)‖) := by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun i _ ↦ (Finset.prod_mul_distrib).symm
      _ ≤ ∏ i : Fin n, ∏ j : Fin n, B i j := by
            gcongr with i _ j _
            have h1 := SchwartzMap.one_add_le_sup_seminorm_apply
              (𝕜 := ℝ) (m := (k, 0)) (k := k) (n := 0) le_rfl le_rfl (Φ i j) (X i j)
            simpa only [Real.norm_eq_abs, norm_iteratedFDeriv_zero, B] using h1

/-- Multi-dimensional rapid polynomial decay of `tensorMatrixSchwartz Φ` in the Frobenius quadratic
form $\mathrm{tr}(X^\top X)$ on $M_n(\mathbb{R})$. -/
theorem one_add_trace_transpose_mul_pow_mul_norm_tensorMatrixSchwartz_le {n : ℕ}
    (Φ : Matrix (Fin n) (Fin n) 𝓢(ℝ, ℂ)) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : Matrix (Fin n) (Fin n) ℝ,
      (1 + (Xᵀ * X).trace) ^ k * ‖tensorMatrixSchwartz Φ X‖ ≤ C := by
  obtain ⟨C, hC_nonneg, hC⟩ := one_add_sum_abs_pow_mul_norm_tensorMatrixSchwartz_le Φ (2 * k)
  refine ⟨C, hC_nonneg, fun X ↦ ?_⟩
  have htr_nonneg : 0 ≤ (Xᵀ * X).trace := by
    rw [trace_transpose_mul_eq_sum_sq]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (X i j)
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, |X i j| :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  have hbase : 1 + (Xᵀ * X).trace ≤ (1 + ∑ i : Fin n, ∑ j : Fin n, |X i j|) ^ 2 := by
    nlinarith [trace_transpose_mul_le_sum_abs_sq X]
  have hpow : (1 + (Xᵀ * X).trace) ^ k ≤ (1 + ∑ i : Fin n, ∑ j : Fin n, |X i j|) ^ (2 * k) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by linarith) hbase k
  exact (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans (hC X)

/-- Product evaluation formula for `tensorMatrixSchwartz (tensorMatrixFourier Φ)`. -/
theorem tensorMatrixSchwartz_tensorMatrixFourier_apply {n : ℕ}
    (Φ : Matrix (Fin n) (Fin n) 𝓢(ℝ, ℂ)) (Y : Matrix (Fin n) (Fin n) ℝ) :
    tensorMatrixSchwartz (tensorMatrixFourier Φ) Y =
      ∏ i : Fin n, ∏ j : Fin n, FourierTransform.fourier (Φ j i) (Y i j) := by
  simp only [tensorMatrixSchwartz_def, tensorMatrixFourier_apply]

/-- Multi-dimensional Lebesgue integral identity identifying `tensorMatrixFourier Φ` with the
Fourier integral on $\mathbb{R}^{n \times n}$ against $\exp(-2\pi i\,\mathrm{tr}(X Y))$. -/
theorem integral_trace_pairing_tensorMatrixSchwartz {n : ℕ}
    (Φ : Matrix (Fin n) (Fin n) 𝓢(ℝ, ℂ)) (Y : Matrix (Fin n) (Fin n) ℝ) : (∫ X : Fin n × Fin n → ℝ,
        Complex.exp (-2 * Real.pi * Complex.I * (((Matrix.of fun i j ↦ X (i, j)) * Y).trace : ℂ)) *
          tensorMatrixSchwartz Φ (Matrix.of fun i j ↦ X (i, j))) =
      tensorMatrixSchwartz (tensorMatrixFourier Φ) Y := by
  let F : (Fin n × Fin n) → ℝ → ℂ := fun p x ↦
    Complex.exp (↑(-2 * Real.pi * x * Y p.2 p.1) * Complex.I) * Φ p.1 p.2 x
  have hfactor : ∀ X : Fin n × Fin n → ℝ, Complex.exp (-2 * Real.pi * Complex.I *
          (((Matrix.of fun i j ↦ X (i, j)) * Y).trace : ℂ)) *
          tensorMatrixSchwartz Φ (Matrix.of fun i j ↦ X (i, j)) =
        ∏ p : Fin n × Fin n, F p (X p) := by
    intro X
    have htr : (((Matrix.of fun i j ↦ X (i, j)) * Y).trace : ℂ) =
        ∑ p : Fin n × Fin n, (X p : ℂ) * (Y p.2 p.1 : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
        Complex.ofReal_sum, Complex.ofReal_mul]
      exact (Fintype.sum_prod_type' (fun i j ↦ (X (i, j) : ℂ) * (Y j i : ℂ))).symm
    rw [htr, Finset.mul_sum, Complex.exp_sum, tensorMatrixSchwartz_def]
    simp only [Matrix.of_apply]
    rw [← Fintype.prod_prod_type' (fun i j ↦ Φ i j (X (i, j))), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    dsimp [F]
    congr 2
    push_cast
    ring
  simp_rw [hfactor]
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod (f := F)]
  rw [Fintype.prod_prod_type' (fun i j ↦ ∫ x : ℝ, F (i, j) x)]
  rw [Finset.prod_comm, tensorMatrixSchwartz_tensorMatrixFourier_apply]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul, F]

/-- Transpose invariance of `tensorMatrixSchwartz`: $T_{\Phi^\top}(X^\top) = T_\Phi(X)$. -/
theorem tensorMatrixSchwartz_transpose {n : ℕ}
    (Φ : Matrix (Fin n) (Fin n) 𝓢(ℝ, ℂ)) (X : Matrix (Fin n) (Fin n) ℝ) :
    tensorMatrixSchwartz Φᵀ Xᵀ = tensorMatrixSchwartz Φ X := by
  simp only [tensorMatrixSchwartz_def, Matrix.transpose_apply]
  exact Finset.prod_comm

/-- Transpose equivariance of `tensorMatrixFourier`:
$\widehat{\Phi^\top} = (\widehat{\Phi})^\top$. -/
theorem tensorMatrixFourier_transpose {n : ℕ} (Φ : Matrix (Fin n) (Fin n) 𝓢(ℝ, ℂ)) :
    tensorMatrixFourier Φᵀ = (tensorMatrixFourier Φ)ᵀ := by
  ext i j x
  rfl

private theorem schwartz_fourier_fourier_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    FourierTransform.fourier (FourierTransform.fourier f) x = f (-x) := by
  have hinv : FourierTransformInv.fourierInv (FourierTransform.fourier f) = f :=
    FourierTransform.fourierInv_fourier_eq f
  have hpt : FourierTransformInv.fourierInv (FourierTransform.fourier f) (-x) = f (-x) :=
    congr($hinv (-x))
  rw [← hpt, SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, neg_neg]
  rfl

/-- Entrywise iterated trace-Fourier inversion:
$(\widehat{\widehat{\Phi}})_{i, j}(x) = \Phi_{i, j}(-x)$. -/
theorem tensorMatrixFourier_tensorMatrixFourier_apply {n : ℕ}
    (Φ : Matrix (Fin n) (Fin n) 𝓢(ℝ, ℂ)) (i j : Fin n) (x : ℝ) :
    tensorMatrixFourier (tensorMatrixFourier Φ) i j x = Φ i j (-x) := by
  simp only [tensorMatrixFourier_apply]
  exact schwartz_fourier_fourier_apply (Φ i j) x

/-- Multi-dimensional iterated trace-Fourier inversion on $M_n(\mathbb{R})$:
$T_{\widehat{\widehat{\Phi}}}(X) = T_\Phi(-X)$. -/
theorem tensorMatrixSchwartz_iterated_tensorMatrixFourier {n : ℕ}
    (Φ : Matrix (Fin n) (Fin n) 𝓢(ℝ, ℂ)) (X : Matrix (Fin n) (Fin n) ℝ) :
    tensorMatrixSchwartz (tensorMatrixFourier (tensorMatrixFourier Φ)) X =
      tensorMatrixSchwartz Φ (-X) := by
  simp only [tensorMatrixSchwartz_def, tensorMatrixFourier_tensorMatrixFourier_apply,
    Matrix.neg_apply]

end FactorizableSchwartz

/-! ### Multi-Dimensional Matrix Lattice $M_n(\mathbb{Z})$ Poisson Summation -/
section MatrixLatticePoisson
/-- Canonical lattice embedding $\iota : M_n(\mathbb{Z}) \hookrightarrow M_n(\mathbb{R})$ induced
entrywise by `Int.cast`. -/
def intMatrixCast {n : ℕ} (γ : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  γ.map Int.cast

/-- Unfolding formula for `Automorphic.AdelicMatrixZeta.intMatrixCast`. -/
theorem intMatrixCast_def {n : ℕ} (γ : Matrix (Fin n) (Fin n) ℤ) :
    intMatrixCast γ = γ.map Int.cast := rfl

/-- Entrywise evaluation of `Automorphic.AdelicMatrixZeta.intMatrixCast`. -/
@[scoped simp]
theorem intMatrixCast_apply {n : ℕ} (γ : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    intMatrixCast γ i j = (γ i j : ℝ) := rfl

/-- `intMatrixCast` maps the zero integer matrix to `0`. -/
@[scoped simp]
theorem intMatrixCast_zero {n : ℕ} : intMatrixCast (0 : Matrix (Fin n) (Fin n) ℤ) = 0 := by
  ext i j
  simp

/-- `intMatrixCast` preserves matrix addition. -/
theorem intMatrixCast_add {n : ℕ} (γ₁ γ₂ : Matrix (Fin n) (Fin n) ℤ) :
    intMatrixCast (γ₁ + γ₂) = intMatrixCast γ₁ + intMatrixCast γ₂ := by
  ext i j
  simp

/-- `intMatrixCast` preserves matrix negation. -/
theorem intMatrixCast_neg {n : ℕ} (γ : Matrix (Fin n) (Fin n) ℤ) :
    intMatrixCast (-γ) = -intMatrixCast γ := by
  ext i j
  simp

/-- `intMatrixCast` commutes with matrix transposition. -/
theorem intMatrixCast_transpose {n : ℕ} (γ : Matrix (Fin n) (Fin n) ℤ) :
    intMatrixCast γᵀ = (intMatrixCast γ)ᵀ := rfl

/-- `intMatrixCast` is injective on `Matrix (Fin n) (Fin n) ℤ`. -/
theorem intMatrixCast_injective {n : ℕ} : Function.Injective (@intMatrixCast n) := by
  intro γ₁ γ₂ h
  ext i j
  exact Int.cast_injective congr($h i j)

/-- An integer matrix casts to `0` in $M_n(\mathbb{R})$ iff it is `0` in $M_n(\mathbb{Z})$. -/
theorem intMatrixCast_eq_zero_iff {n : ℕ} {γ : Matrix (Fin n) (Fin n) ℤ} :
    intMatrixCast γ = 0 ↔ γ = 0 := by
  refine ⟨fun h ↦ intMatrixCast_injective ?_, fun h ↦ ?_⟩
  · rw [h, intMatrixCast_zero]
  · rw [h, intMatrixCast_zero]

/-- One-dimensional dilated Schwartz function $(D_t f)(x) = f(t x)$ for $t \ne 0$. -/
noncomputable def dilateSchwartz {t : ℝ} (ht : t ≠ 0) (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    ({ toLinearEquiv :=
         { toFun := fun x ↦ t * x
           invFun := fun x ↦ t⁻¹ * x
           map_add' := fun x y ↦ mul_add t x y
           map_smul' := fun r x ↦ by
             simp only [RingHom.id_apply, smul_eq_mul]
             ring
           left_inv := fun x ↦ inv_mul_cancel_left₀ ht x
           right_inv := fun x ↦ mul_inv_cancel_left₀ ht x }
       continuous_toFun := continuous_const.mul continuous_id
       continuous_invFun := continuous_const.mul continuous_id } : ℝ ≃L[ℝ] ℝ) f

/-- Pointwise evaluation of `Automorphic.AdelicMatrixZeta.dilateSchwartz`. -/
theorem dilateSchwartz_apply {t : ℝ} (ht : t ≠ 0) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    dilateSchwartz ht f x = f (t * x) := by
  simp [dilateSchwartz]

/-- Matrixwise dilated Schwartz family $(D_t \Phi)_{i, j} = D_t(\Phi_{i, j})$ for $t \ne 0$. -/
noncomputable def dilateMatrixSchwartz {n : ℕ} {t : ℝ} (ht : t ≠ 0)
    (Φ : Matrix (Fin n) (Fin n) 𝓢(ℝ, ℂ)) : Matrix (Fin n) (Fin n) 𝓢(ℝ, ℂ) :=
  Matrix.of fun i j ↦ dilateSchwartz ht (Φ i j)

/-- Entrywise evaluation of `Automorphic.AdelicMatrixZeta.dilateMatrixSchwartz`. -/
theorem dilateMatrixSchwartz_apply {n : ℕ} {t : ℝ} (ht : t ≠ 0)
    (Φ : Matrix (Fin n) (Fin n) 𝓢(ℝ, ℂ)) (i j : Fin n) (x : ℝ) :
    dilateMatrixSchwartz ht Φ i j x = Φ i j (t * x) := dilateSchwartz_apply ht (Φ i j) x

/-- Factorizable matrix theta series $\Theta_\Phi(t) = \sum_{\gamma \in M_n(\mathbb{Z})}
T_\Phi(t \cdot \iota(\gamma))$ over $M_n(\mathbb{Z})$. -/
noncomputable def matrixTheta {n : ℕ} (Φ : Matrix (Fin n) (Fin n) 𝓢(ℝ, ℂ)) (t : ℝ) : ℂ :=
  ∑' γ : Matrix (Fin n) (Fin n) ℤ, tensorMatrixSchwartz Φ (t • intMatrixCast γ)

/-- Unfolding formula for `Automorphic.AdelicMatrixZeta.matrixTheta`. -/
theorem matrixTheta_def {n : ℕ} (Φ : Matrix (Fin n) (Fin n) 𝓢(ℝ, ℂ)) (t : ℝ) : matrixTheta Φ t =
      ∑' γ : Matrix (Fin n) (Fin n) ℤ, tensorMatrixSchwartz Φ (t • intMatrixCast γ) := rfl

/-- Compatibility of `tensorMatrixSchwartz` with `dilateMatrixSchwartz`:
$T_{D_t \Phi}(X) = T_\Phi(t \cdot X)$. -/
theorem tensorMatrixSchwartz_dilateMatrixSchwartz {n : ℕ} {t : ℝ} (ht : t ≠ 0)
    (Φ : Matrix (Fin n) (Fin n) 𝓢(ℝ, ℂ)) (X : Matrix (Fin n) (Fin n) ℝ) :
    tensorMatrixSchwartz (dilateMatrixSchwartz ht Φ) X = tensorMatrixSchwartz Φ (t • X) := by
  simp only [tensorMatrixSchwartz_def, dilateMatrixSchwartz_apply, Matrix.smul_apply, smul_eq_mul]

/-- Fourier transform scaling under positive dilation $t > 0$:
$\mathcal{F}(D_t f)(\xi) = t^{-1} (\mathcal{F} f)(t^{-1} \xi)$. -/
theorem fourier_dilateSchwartz_apply {t : ℝ} (ht : 0 < t) (f : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    FourierTransform.fourier (dilateSchwartz ht.ne' f) ξ =
      (t : ℂ)⁻¹ * FourierTransform.fourier f (t⁻¹ * ξ) := by
  change 𝓕 (dilateSchwartz ht.ne' f : ℝ → ℂ) ξ = (t : ℂ)⁻¹ * 𝓕 (f : ℝ → ℂ) (t⁻¹ * ξ)
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  simp only [dilateSchwartz_apply, smul_eq_mul]
  let g : ℝ → ℂ := fun u ↦ Complex.exp (↑(-2 * Real.pi * u * (t⁻¹ * ξ)) * Complex.I) * f u
  have hcomp : (fun v : ℝ ↦ Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) * f (t * v)) =
      fun v : ℝ ↦ g (t * v) := by
    ext v
    dsimp [g]
    congr 3
    field_simp [ht.ne']
  rw [hcomp, MeasureTheory.Measure.integral_comp_mul_left g t]
  rw [abs_of_pos (inv_pos.mpr ht), Complex.real_smul, Complex.ofReal_inv]

/-- Absolute summability of a shifted and positively dilated one-dimensional Schwartz function over
$\mathbb{Z}$. -/
theorem summable_norm_schwartz_add_mul_int (f : 𝓢(ℝ, ℂ)) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    Summable (fun m : ℤ ↦ ‖f (x + t * (m : ℝ))‖) := by
  let g : 𝓢(ℝ, ℂ) := (dilateSchwartz ht.ne' f).compSubConstCLM ℂ (-(t⁻¹ * x))
  have hg_eq : ∀ m : ℤ, f (x + t * (m : ℝ)) = g (m : ℝ) := by
    intro m
    change f (x + t * (m : ℝ)) = dilateSchwartz ht.ne' f ((m : ℝ) - -(t⁻¹ * x))
    rw [dilateSchwartz_apply, sub_neg_eq_add, mul_add, mul_inv_cancel_left₀ ht.ne', add_comm]
  simp_rw [hg_eq]
  have hbigO : (fun u : ℝ ↦ ‖g u‖) =O[cocompact ℝ] (fun u : ℝ ↦ |u| ^ (-2 : ℝ)) := by
    simpa only [Real.norm_eq_abs] using (g.isBigO_cocompact_rpow (-2)).norm_left
  exact summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
    (hbigO.comp_tendsto Int.tendsto_coe_cofinite)

private def finSuccFunEquiv (m : ℕ) : (Fin (m + 1) → ℤ) ≃ ℤ × (Fin m → ℤ) where
  toFun v := (v 0, fun i ↦ v i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv v := Fin.cons_self_tail v
  right_inv p := by
    cases p with
    | mk a w => rfl

private theorem summable_norm_and_tsum_prod_fin : ∀ (m : ℕ) (g : Fin m → ℤ → ℂ),
    (∀ a : Fin m, Summable (fun k : ℤ ↦ ‖g a k‖)) →
      Summable (fun v : Fin m → ℤ ↦ ‖∏ a : Fin m, g a (v a)‖) ∧
        (∑' v : Fin m → ℤ, ∏ a : Fin m, g a (v a)) = ∏ a : Fin m, ∑' k : ℤ, g a k
  | 0, g, _ => by
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    rw [tsum_fintype]
    simp
  | m + 1, g, hg => by
    obtain ⟨hsum_tail, htsum_tail⟩ :=
      summable_norm_and_tsum_prod_fin m (fun i ↦ g i.succ) (fun i ↦ hg i.succ)
    have hsum_head : Summable (fun k : ℤ ↦ ‖g 0 k‖) := hg 0
    let f₂ : (Fin m → ℤ) → ℂ := fun w ↦ ∏ i : Fin m, g i.succ (w i)
    have hprod_succ : ∀ v : Fin (m + 1) → ℤ, (∏ a : Fin (m + 1), g a (v a)) =
          g 0 ((finSuccFunEquiv m v).1) * f₂ ((finSuccFunEquiv m v).2) :=
      fun v ↦ Fin.prod_univ_succ (fun a ↦ g a (v a))
    have hsum_prod_norm : Summable (fun p : ℤ × (Fin m → ℤ) ↦ ‖g 0 p.1 * f₂ p.2‖) := by
      simp_rw [norm_mul]
      exact summable_mul_of_summable_norm hsum_head.norm hsum_tail.norm
    constructor
    · simp_rw [hprod_succ]
      exact (finSuccFunEquiv m).summable_iff.mpr hsum_prod_norm
    · simp_rw [hprod_succ]
      rw [(finSuccFunEquiv m).tsum_eq (fun p : ℤ × (Fin m → ℤ) ↦ g 0 p.1 * f₂ p.2)]
      rw [← tsum_mul_tsum_of_summable_norm hsum_head hsum_tail, htsum_tail, Fin.prod_univ_succ]

private def matrixFinEquiv (n : ℕ) : Matrix (Fin n) (Fin n) ℤ ≃ (Fin (n * n) → ℤ) where
  toFun γ k := γ (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  invFun v := Matrix.of fun i j ↦ v (finProdFinEquiv (i, j))
  left_inv γ := by
    ext i j
    simp [Matrix.of_apply]
  right_inv v := by
    ext k
    exact congrArg v (finProdFinEquiv.apply_symm_apply k)

private theorem summable_norm_and_tsum_matrix_prod {n : ℕ} (g : Fin n → Fin n → ℤ → ℂ)
    (hg : ∀ i j : Fin n, Summable (fun m : ℤ ↦ ‖g i j m‖)) :
    Summable (fun γ : Matrix (Fin n) (Fin n) ℤ ↦ ‖∏ i : Fin n, ∏ j : Fin n, g i j (γ i j)‖) ∧
      (∑' γ : Matrix (Fin n) (Fin n) ℤ, ∏ i : Fin n, ∏ j : Fin n, g i j (γ i j)) =
        ∏ i : Fin n, ∏ j : Fin n, ∑' m : ℤ, g i j m := by
  let gFin : Fin (n * n) → ℤ → ℂ :=
    fun k m ↦ g (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 m
  obtain ⟨hsum, htsum⟩ := summable_norm_and_tsum_prod_fin (n * n) gFin (fun k ↦ hg _ _)
  have hrew : ∀ γ : Matrix (Fin n) (Fin n) ℤ, (∏ i : Fin n, ∏ j : Fin n, g i j (γ i j)) =
        ∏ k : Fin (n * n), gFin k (matrixFinEquiv n γ k) := by
    intro γ
    rw [← Fintype.prod_prod_type' (fun i j ↦ g i j (γ i j))]
    rw [← finProdFinEquiv.prod_comp (fun k ↦ gFin k (matrixFinEquiv n γ k))]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    simp only [gFin, matrixFinEquiv, Equiv.coe_fn_mk, finProdFinEquiv.symm_apply_apply]
  constructor
  · simp_rw [hrew]
    exact (matrixFinEquiv n).summable_iff.mpr hsum
  · simp_rw [hrew]
    rw [(matrixFinEquiv n).tsum_eq (fun v : Fin (n * n) → ℤ ↦ ∏ k : Fin (n * n), gFin k (v k))]
    rw [htsum, ← finProdFinEquiv.prod_comp (fun k ↦ ∑' m : ℤ, gFin k m)]
    rw [← Fintype.prod_prod_type' (fun i j ↦ ∑' m : ℤ, g i j m)]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    simp only [gFin, finProdFinEquiv.symm_apply_apply]

/-- Unconditional absolute summability of `tensorMatrixSchwartz Φ (X + t • intMatrixCast γ)` over
`γ : Matrix (Fin n) (Fin n) ℤ` for every shift `X` and positive dilation `t > 0`. -/
theorem summable_norm_tensorMatrixSchwartz_add_smul_intMatrixCast {n : ℕ}
    (Φ : Matrix (Fin n) (Fin n) 𝓢(ℝ, ℂ)) (X : Matrix (Fin n) (Fin n) ℝ) {t : ℝ} (ht : 0 < t) :
    Summable (fun γ : Matrix (Fin n) (Fin n) ℤ ↦
      ‖tensorMatrixSchwartz Φ (X + t • intMatrixCast γ)‖) := by
  have h := (summable_norm_and_tsum_matrix_prod (fun i j (m : ℤ) ↦ Φ i j (X i j + t * (m : ℝ)))
    (fun i j ↦ summable_norm_schwartz_add_mul_int (Φ i j) (X i j) ht)).1
  simpa only [tensorMatrixSchwartz_def, Matrix.add_apply, Matrix.smul_apply, intMatrixCast_apply,
    smul_eq_mul] using h

/-- Unconditional absolute summability of shifted lattice evaluations
`tensorMatrixSchwartz Φ (X + intMatrixCast γ)` over $M_n(\mathbb{Z})$. -/
theorem summable_norm_tensorMatrixSchwartz_add_intMatrixCast {n : ℕ}
    (Φ : Matrix (Fin n) (Fin n) 𝓢(ℝ, ℂ)) (X : Matrix (Fin n) (Fin n) ℝ) :
    Summable (fun γ : Matrix (Fin n) (Fin n) ℤ ↦
      ‖tensorMatrixSchwartz Φ (X + intMatrixCast γ)‖) := by
  simpa only [one_smul] using
    summable_norm_tensorMatrixSchwartz_add_smul_intMatrixCast Φ X zero_lt_one

/-- Unconditional absolute summability of dilated lattice evaluations
`tensorMatrixSchwartz Φ (t • intMatrixCast γ)` over $M_n(\mathbb{Z})$ for $t > 0$. -/
theorem summable_norm_tensorMatrixSchwartz_smul_intMatrixCast {n : ℕ}
    (Φ : Matrix (Fin n) (Fin n) 𝓢(ℝ, ℂ)) {t : ℝ} (ht : 0 < t) :
    Summable (fun γ : Matrix (Fin n) (Fin n) ℤ ↦
      ‖tensorMatrixSchwartz Φ (t • intMatrixCast γ)‖) := by
  simpa only [zero_add] using
    summable_norm_tensorMatrixSchwartz_add_smul_intMatrixCast Φ 0 ht

/-- Product factorization of the $M_n(\mathbb{Z})$ lattice sum of a factorizable matrix Schwartz
function into $n^2$ one-dimensional $\mathbb{Z}$-sums. -/
theorem tsum_tensorMatrixSchwartz_add_smul_eq_prod {n : ℕ}
    (Φ : Matrix (Fin n) (Fin n) 𝓢(ℝ, ℂ)) (X : Matrix (Fin n) (Fin n) ℝ) {t : ℝ} (ht : 0 < t) :
    (∑' γ : Matrix (Fin n) (Fin n) ℤ, tensorMatrixSchwartz Φ (X + t • intMatrixCast γ)) =
      ∏ i : Fin n, ∏ j : Fin n, ∑' m : ℤ, Φ i j (X i j + t * (m : ℝ)) := by
  have h := (summable_norm_and_tsum_matrix_prod (fun i j (m : ℤ) ↦ Φ i j (X i j + t * (m : ℝ)))
    (fun i j ↦ summable_norm_schwartz_add_mul_int (Φ i j) (X i j) ht)).2
  simpa only [tensorMatrixSchwartz_def, Matrix.add_apply, Matrix.smul_apply, intMatrixCast_apply,
    smul_eq_mul] using h

/-- **Shifted Matrix Lattice Poisson Summation** over $M_n(\mathbb{Z}) \subset M_n(\mathbb{R})$
(Godement--Jacquet §12.1): for every shift $X \in M_n(\mathbb{R})$,
$\sum_{\gamma} T_\Phi(X + \iota(\gamma)) =
\sum_{\gamma} T_{\widehat{\Phi}}(\iota(\gamma)) \exp(2\pi i\,\mathrm{tr}(\iota(\gamma) X))$. -/
theorem tsum_tensorMatrixSchwartz_add_intMatrixCast {n : ℕ}
    (Φ : Matrix (Fin n) (Fin n) 𝓢(ℝ, ℂ)) (X : Matrix (Fin n) (Fin n) ℝ) :
    (∑' γ : Matrix (Fin n) (Fin n) ℤ, tensorMatrixSchwartz Φ (X + intMatrixCast γ)) =
      ∑' γ : Matrix (Fin n) (Fin n) ℤ,
        tensorMatrixSchwartz (tensorMatrixFourier Φ) (intMatrixCast γ) *
          Complex.exp (2 * Real.pi * Complex.I * ((intMatrixCast γ * X).trace : ℂ)) := by
  have hlhs : (∑' γ : Matrix (Fin n) (Fin n) ℤ, tensorMatrixSchwartz Φ (X + intMatrixCast γ)) =
        ∏ i : Fin n, ∏ j : Fin n, ∑' m : ℤ, Φ i j (X i j + (m : ℝ)) := by
    simpa only [one_smul, one_mul] using tsum_tensorMatrixSchwartz_add_smul_eq_prod Φ X zero_lt_one
  rw [hlhs]
  have h1d : ∀ i j : Fin n, (∑' m : ℤ, Φ i j (X i j + (m : ℝ))) =
        ∑' m : ℤ, tensorMatrixFourier Φ j i (m : ℝ) *
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (X i j : ℂ)) := by
    intro i j
    rw [SchwartzMap.tsum_eq_tsum_fourier (Φ i j) (X i j)]
    refine tsum_congr fun m ↦ ?_
    rw [fourier_coe_apply, Complex.ofReal_one, div_one, ← tensorMatrixFourier_apply]
  simp_rw [h1d]
  rw [Finset.prod_comm]
  have hdual_sum : ∀ i j : Fin n, Summable (fun m : ℤ ↦ ‖tensorMatrixFourier Φ i j (m : ℝ) *
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (X j i : ℂ))‖) := by
    intro i j
    have hexp_norm : ∀ m : ℤ,
        ‖Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (X j i : ℂ))‖ = 1 := by
      intro m
      have hre : (2 * Real.pi * Complex.I * (m : ℂ) * (X j i : ℂ)).re = 0 := by
        have hrew : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (X j i : ℂ) =
            ((2 * Real.pi * (m : ℝ) * X j i : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
        rw [hrew, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
      rw [Complex.norm_exp, hre, Real.exp_zero]
    simp_rw [norm_mul, hexp_norm, mul_one]
    simpa only [zero_add, one_mul] using
      summable_norm_schwartz_add_mul_int (tensorMatrixFourier Φ i j) 0 zero_lt_one
  rw [← (summable_norm_and_tsum_matrix_prod (fun i j m ↦ tensorMatrixFourier Φ i j (m : ℝ) *
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (X j i : ℂ))) hdual_sum).2]
  refine tsum_congr fun γ ↦ ?_
  have hsplit_prod : (∏ i : Fin n, ∏ j : Fin n, tensorMatrixFourier Φ i j (γ i j : ℝ) *
            Complex.exp (2 * Real.pi * Complex.I * (γ i j : ℂ) * (X j i : ℂ))) =
        (∏ i : Fin n, ∏ j : Fin n, tensorMatrixFourier Φ i j (intMatrixCast γ i j)) *
          ∏ i : Fin n, ∏ j : Fin n,
            Complex.exp (2 * Real.pi * Complex.I * (γ i j : ℂ) * (X j i : ℂ)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    rfl
  rw [hsplit_prod, ← tensorMatrixSchwartz_def]
  congr 1
  have hexp_prod : (∏ i : Fin n, ∏ j : Fin n,
          Complex.exp (2 * Real.pi * Complex.I * (γ i j : ℂ) * (X j i : ℂ))) =
        Complex.exp (∑ i : Fin n, ∑ j : Fin n,
          2 * Real.pi * Complex.I * (γ i j : ℂ) * (X j i : ℂ)) := by
    rw [Complex.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ (Complex.exp_sum _ _).symm
  rw [hexp_prod]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, intMatrixCast_apply,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Shifted and Dilated Matrix Lattice Poisson Summation** over $M_n(\mathbb{Z})$ for every shift
$X \in M_n(\mathbb{R})$ and positive dilation $t > 0$. -/
theorem tsum_tensorMatrixSchwartz_add_smul_intMatrixCast {n : ℕ}
    (Φ : Matrix (Fin n) (Fin n) 𝓢(ℝ, ℂ)) (X : Matrix (Fin n) (Fin n) ℝ) {t : ℝ} (ht : 0 < t) :
    (∑' γ : Matrix (Fin n) (Fin n) ℤ, tensorMatrixSchwartz Φ (X + t • intMatrixCast γ)) =
      (t : ℂ) ^ (-(n ^ 2 : ℤ)) * ∑' γ : Matrix (Fin n) (Fin n) ℤ,
          tensorMatrixSchwartz (tensorMatrixFourier Φ) (t⁻¹ • intMatrixCast γ) * Complex.exp
              (2 * Real.pi * Complex.I * (((t⁻¹ • intMatrixCast γ) * X).trace : ℂ)) := by
  have hlhs : ∀ γ : Matrix (Fin n) (Fin n) ℤ, tensorMatrixSchwartz Φ (X + t • intMatrixCast γ) =
        tensorMatrixSchwartz (dilateMatrixSchwartz ht.ne' Φ) (t⁻¹ • X + intMatrixCast γ) := by
    intro γ
    rw [tensorMatrixSchwartz_dilateMatrixSchwartz, smul_add, smul_inv_smul₀ ht.ne']
  simp_rw [hlhs]
  rw [tsum_tensorMatrixSchwartz_add_intMatrixCast (dilateMatrixSchwartz ht.ne' Φ) (t⁻¹ • X)]
  have hrhs : ∀ γ : Matrix (Fin n) (Fin n) ℤ,
      tensorMatrixSchwartz (tensorMatrixFourier (dilateMatrixSchwartz ht.ne' Φ))
          (intMatrixCast γ) *
        Complex.exp (2 * Real.pi * Complex.I * ((intMatrixCast γ * (t⁻¹ • X)).trace : ℂ)) =
      (t : ℂ) ^ (-(n ^ 2 : ℤ)) *
        (tensorMatrixSchwartz (tensorMatrixFourier Φ) (t⁻¹ • intMatrixCast γ) * Complex.exp
            (2 * Real.pi * Complex.I * (((t⁻¹ • intMatrixCast γ) * X).trace : ℂ))) := by
    intro γ
    have hf : tensorMatrixSchwartz (tensorMatrixFourier (dilateMatrixSchwartz ht.ne' Φ))
            (intMatrixCast γ) = (t : ℂ) ^ (-(n ^ 2 : ℤ)) *
            tensorMatrixSchwartz (tensorMatrixFourier Φ) (t⁻¹ • intMatrixCast γ) := by
      rw [tensorMatrixSchwartz_def, tensorMatrixSchwartz_def]
      have hentry : ∀ i j : Fin n,
          tensorMatrixFourier (dilateMatrixSchwartz ht.ne' Φ) i j (intMatrixCast γ i j) =
            (t : ℂ)⁻¹ * tensorMatrixFourier Φ i j ((t⁻¹ • intMatrixCast γ) i j) := by
        intro i j
        rw [tensorMatrixFourier_apply, tensorMatrixFourier_apply, dilateMatrixSchwartz,
          Matrix.of_apply, fourier_dilateSchwartz_apply ht, Matrix.smul_apply, smul_eq_mul]
      simp_rw [hentry, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      congr 1
      have hpow_eq : (t : ℂ) ^ ((n : ℤ) ^ 2) = (t : ℂ) ^ (n ^ 2) := by norm_cast
      rw [← pow_mul, ← sq, inv_pow, zpow_neg, hpow_eq]
    have htr : intMatrixCast γ * (t⁻¹ • X) = (t⁻¹ • intMatrixCast γ) * X := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [hf, htr, mul_assoc]
  simp_rw [hrhs, tsum_mul_left]

/-- **Central Dilation Matrix Lattice Poisson Summation** over $M_n(\mathbb{Z})$ for $t > 0$:
$\sum_{\gamma} T_\Phi(t \cdot \iota(\gamma)) =
t^{-n^2} \sum_{\gamma} T_{\widehat{\Phi}}(t^{-1} \cdot \iota(\gamma))$. -/
theorem tsum_tensorMatrixSchwartz_smul_intMatrixCast {n : ℕ}
    (Φ : Matrix (Fin n) (Fin n) 𝓢(ℝ, ℂ)) {t : ℝ} (ht : 0 < t) :
    (∑' γ : Matrix (Fin n) (Fin n) ℤ, tensorMatrixSchwartz Φ (t • intMatrixCast γ)) =
      (t : ℂ) ^ (-(n ^ 2 : ℤ)) * ∑' γ : Matrix (Fin n) (Fin n) ℤ,
          tensorMatrixSchwartz (tensorMatrixFourier Φ) (t⁻¹ • intMatrixCast γ) := by
  simpa only [zero_add, Matrix.mul_zero, Matrix.trace_zero, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, mul_one] using
    tsum_tensorMatrixSchwartz_add_smul_intMatrixCast Φ 0 ht

/-- Functional equation of `matrixTheta Φ` under $t \mapsto t^{-1}$ for $t > 0$. -/
theorem matrixTheta_functional_equation {n : ℕ}
    (Φ : Matrix (Fin n) (Fin n) 𝓢(ℝ, ℂ)) {t : ℝ} (ht : 0 < t) :
    matrixTheta Φ t = (t : ℂ) ^ (-(n ^ 2 : ℤ)) * matrixTheta (tensorMatrixFourier Φ) t⁻¹ :=
  tsum_tensorMatrixSchwartz_smul_intMatrixCast Φ ht

private theorem tsum_punctured_add_zero {α : Type*} [Zero α] {f : α → ℂ} (hf : Summable f) :
    (∑' x : {x : α // x ≠ 0}, f x.1) + f 0 = ∑' x : α, f x := by
  classical
  let s : Set α := {x : α | x ≠ 0}
  have hsub : (∑' x : ↑s, f x.1) = ∑' x : α, ite (x = 0) 0 (f x) := by
    rw [tsum_subtype s f]
    refine tsum_congr fun x ↦ ?_
    by_cases hx : x = 0
    · simp [s, Set.indicator, hx]
    · simp [s, Set.indicator, hx]
  change (∑' x : ↑s, f x.1) + f 0 = ∑' x : α, f x
  rw [hsub, hf.tsum_eq_add_tsum_ite 0, add_comm]

/-- **Origin-Split Matrix Lattice Poisson Summation** separating the $\gamma = 0$ polar boundary
terms on both sides for $t > 0$. -/
theorem split_zero_intMatrix_poisson {n : ℕ}
    (Φ : Matrix (Fin n) (Fin n) 𝓢(ℝ, ℂ)) {t : ℝ} (ht : 0 < t) :
    (∑' γ : {γ : Matrix (Fin n) (Fin n) ℤ // γ ≠ 0},
        tensorMatrixSchwartz Φ (t • intMatrixCast γ.1)) + tensorMatrixSchwartz Φ 0 =
    (t : ℂ) ^ (-(n ^ 2 : ℤ)) * ((∑' γ : {γ : Matrix (Fin n) (Fin n) ℤ // γ ≠ 0},
          tensorMatrixSchwartz (tensorMatrixFourier Φ) (t⁻¹ • intMatrixCast γ.1)) +
        tensorMatrixSchwartz (tensorMatrixFourier Φ) 0) := by
  have hsum₁ : Summable (fun γ : Matrix (Fin n) (Fin n) ℤ ↦
      tensorMatrixSchwartz Φ (t • intMatrixCast γ)) :=
    (summable_norm_tensorMatrixSchwartz_smul_intMatrixCast Φ ht).of_norm
  have hsum₂ : Summable (fun γ : Matrix (Fin n) (Fin n) ℤ ↦
      tensorMatrixSchwartz (tensorMatrixFourier Φ) (t⁻¹ • intMatrixCast γ)) :=
    (summable_norm_tensorMatrixSchwartz_smul_intMatrixCast
      (tensorMatrixFourier Φ) (inv_pos.mpr ht)).of_norm
  have h0₁ : tensorMatrixSchwartz Φ (t • intMatrixCast (0 : Matrix (Fin n) (Fin n) ℤ)) =
      tensorMatrixSchwartz Φ 0 := by
    rw [intMatrixCast_zero, smul_zero]
  have h0₂ : tensorMatrixSchwartz (tensorMatrixFourier Φ)
          (t⁻¹ • intMatrixCast (0 : Matrix (Fin n) (Fin n) ℤ)) =
        tensorMatrixSchwartz (tensorMatrixFourier Φ) 0 := by
    rw [intMatrixCast_zero, smul_zero]
  rw [← h0₁, ← h0₂, tsum_punctured_add_zero hsum₁, tsum_punctured_add_zero hsum₂]
  exact tsum_tensorMatrixSchwartz_smul_intMatrixCast Φ ht

/-- Boundary-free punctured matrix Poisson summation when both $T_\Phi(0) = 0$ and
$T_{\widehat{\Phi}}(0) = 0$. -/
theorem punctured_intMatrix_poisson_of_zero_eq_zero {n : ℕ} (Φ : Matrix (Fin n) (Fin n) 𝓢(ℝ, ℂ))
    (hΦ : tensorMatrixSchwartz Φ 0 = 0)
    (hΦhat : tensorMatrixSchwartz (tensorMatrixFourier Φ) 0 = 0) {t : ℝ} (ht : 0 < t) :
    (∑' γ : {γ : Matrix (Fin n) (Fin n) ℤ // γ ≠ 0},
        tensorMatrixSchwartz Φ (t • intMatrixCast γ.1)) = (t : ℂ) ^ (-(n ^ 2 : ℤ)) *
        ∑' γ : {γ : Matrix (Fin n) (Fin n) ℤ // γ ≠ 0},
          tensorMatrixSchwartz (tensorMatrixFourier Φ) (t⁻¹ • intMatrixCast γ.1) := by
  have h := split_zero_intMatrix_poisson Φ ht
  rw [hΦ, hΦhat, add_zero, add_zero] at h
  exact h

end MatrixLatticePoisson

/-! ### Canonical $\mathrm{O}(n)$-Bi-Invariant Matrix Gaussian and Exponential Tail Decay -/
section MatrixGaussian
/-- Canonical self-dual one-dimensional Schwartz Gaussian
$g_1(x) = \exp(-\pi x^2) \in \mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
noncomputable def gaussianSchwartz : 𝓢(ℝ, ℂ) where
  toFun x := Complex.exp (-Real.pi * (x : ℂ) ^ 2)
  smooth' := Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.pow 2))
  decay' k m := by
    let gR : ℝ → ℝ := fun y ↦ Real.exp (-Real.pi * y ^ 2)
    have hgR_deriv : ∀ x : ℝ, HasDerivAt gR ((-2 * Real.pi * x) * gR x) x := by
      intro x
      have hpow : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x ^ (2 - 1)) x := by
        simpa using hasDerivAt_pow 2 x
      have hquad : HasDerivAt (fun y : ℝ ↦ -Real.pi * y ^ 2) (-Real.pi * (2 * x)) x := by
        simpa only [Nat.reduceSub, pow_one] using hpow.const_mul (-Real.pi)
      convert hquad.exp using 1
      ring
    have hpoly_iter : ∃ P : Polynomial ℝ, iteratedDeriv m gR = fun x : ℝ ↦ P.eval x * gR x := by
      induction m with
      | zero =>
        refine ⟨1, ?_⟩
        ext x
        simp
      | succ d ih =>
        obtain ⟨P, hP⟩ := ih
        refine ⟨Polynomial.derivative P - Polynomial.C (2 * Real.pi) * Polynomial.X * P, ?_⟩
        rw [iteratedDeriv_succ, hP]
        ext x
        have hprod := (P.hasDerivAt x).mul (hgR_deriv x)
        change deriv ((fun y : ℝ ↦ P.eval y) * gR) x = _
        rw [hprod.deriv]
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        ring
    obtain ⟨P, hP⟩ := hpoly_iter
    have hpow_le_gR : ∀ (r : ℕ) (x : ℝ), |x| ^ r * gR x ≤ 1 + (r.factorial : ℝ) / Real.pi ^ r := by
      intro r x
      have hfac_nonneg : 0 ≤ (r.factorial : ℝ) / Real.pi ^ r := by positivity
      by_cases hx : |x| ≤ 1
      · have hpow : |x| ^ r ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
        have hexp : gR x ≤ 1 := by
          dsimp [gR]
          rw [Real.exp_le_one_iff]
          nlinarith [sq_nonneg x, Real.pi_pos]
        have hmul : |x| ^ r * gR x ≤ 1 * 1 := mul_le_mul hpow hexp (Real.exp_pos _).le zero_le_one
        linarith
      · have hx_gt : 1 < |x| := not_le.mp hx
        have hpow_le : |x| ^ r ≤ (x ^ 2) ^ r := by
          rw [← sq_abs, sq, mul_pow]
          exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hx_gt.le)
        have hpi_nonneg : 0 ≤ Real.pi * x ^ 2 := by positivity
        have hexp_ge : (Real.pi * x ^ 2) ^ r / (r.factorial : ℝ) ≤ Real.exp (Real.pi * x ^ 2) :=
          Real.pow_div_factorial_le_exp (Real.pi * x ^ 2) hpi_nonneg r
        have hneg_eq : -Real.pi * x ^ 2 = -(Real.pi * x ^ 2) := by ring
        have hdiv_le : (Real.pi * x ^ 2) ^ r / (r.factorial : ℝ) * gR x ≤ 1 := by
          dsimp [gR]
          rw [hneg_eq, Real.exp_neg, ← div_eq_mul_inv]
          exact (div_le_one (Real.exp_pos _)).mpr hexp_ge
        have hbound : (x ^ 2) ^ r * gR x ≤ (r.factorial : ℝ) / Real.pi ^ r := by
          have hpi_pow_pos : 0 < Real.pi ^ r := pow_pos Real.pi_pos r
          have hfac_pos : 0 < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
          rw [mul_pow] at hdiv_le
          rw [le_div_iff₀ hpi_pow_pos]
          have hrew : Real.pi ^ r * (x ^ 2) ^ r / (r.factorial : ℝ) * gR x =
              ((x ^ 2) ^ r * gR x * Real.pi ^ r) / (r.factorial : ℝ) := by ring
          rw [hrew, div_le_one hfac_pos] at hdiv_le
          exact hdiv_le
        have hstep : |x| ^ r * gR x ≤ (r.factorial : ℝ) / Real.pi ^ r :=
          (mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le).trans hbound
        linarith
    refine ⟨‖(Complex.ofRealCLM : ℝ →L[ℝ] ℂ)‖ *
      ∑ i ∈ P.support, |P.coeff i| * (1 + ((k + i).factorial : ℝ) / Real.pi ^ (k + i)), fun x ↦ ?_⟩
    have hcomp : (fun y : ℝ ↦ Complex.exp (-Real.pi * (y : ℂ) ^ 2)) = Complex.ofRealCLM ∘ gR := by
      ext y
      change Complex.exp (-Real.pi * (y : ℂ) ^ 2) = (Real.exp (-Real.pi * y ^ 2) : ℂ)
      rw [Complex.ofReal_exp]
      push_cast
      rfl
    have hsmooth : ContDiff ℝ ∞ gR := by
      dsimp [gR]
      fun_prop
    rw [hcomp, Complex.ofRealCLM.iteratedFDeriv_comp_left hsmooth.contDiffAt (mod_cast le_top)]
    have hop := Complex.ofRealCLM.norm_compContinuousMultilinearMap_le (iteratedFDeriv ℝ m gR x)
    have hgR_nonneg : 0 ≤ gR x := (Real.exp_pos _).le
    have hreal_bound : |x| ^ k * ‖iteratedFDeriv ℝ m gR x‖ ≤
        ∑ i ∈ P.support, |P.coeff i| * (1 + ((k + i).factorial : ℝ) / Real.pi ^ (k + i)) := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hP, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg hgR_nonneg, Polynomial.eval_eq_sum]
      calc |x| ^ k * (|∑ i ∈ P.support, P.coeff i * x ^ i| * gR x)
            ≤ |x| ^ k * ((∑ i ∈ P.support, |P.coeff i * x ^ i|) * gR x) := by
              gcongr
              exact Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ P.support, |P.coeff i| * (|x| ^ (k + i) * gR x) := by
              simp_rw [abs_mul, abs_pow, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [pow_add]
              ring
        _ ≤ ∑ i ∈ P.support, |P.coeff i| * (1 + ((k + i).factorial : ℝ) / Real.pi ^ (k + i)) :=
              Finset.sum_le_sum fun i _ ↦
                mul_le_mul_of_nonneg_left (hpow_le_gR (k + i) x) (abs_nonneg _)
    rw [Real.norm_eq_abs]
    calc |x| ^ k * ‖Complex.ofRealCLM.compContinuousMultilinearMap (iteratedFDeriv ℝ m gR x)‖
          ≤ |x| ^ k * (‖Complex.ofRealCLM‖ * ‖iteratedFDeriv ℝ m gR x‖) :=
            mul_le_mul_of_nonneg_left hop (by positivity)
      _ = ‖Complex.ofRealCLM‖ * (|x| ^ k * ‖iteratedFDeriv ℝ m gR x‖) := by ring
      _ ≤ ‖Complex.ofRealCLM‖ *
            ∑ i ∈ P.support, |P.coeff i| * (1 + ((k + i).factorial : ℝ) / Real.pi ^ (k + i)) :=
            mul_le_mul_of_nonneg_left hreal_bound (norm_nonneg _)

/-- Pointwise evaluation of `Automorphic.AdelicMatrixZeta.gaussianSchwartz`. -/
theorem gaussianSchwartz_apply (x : ℝ) :
    gaussianSchwartz x = Complex.exp (-Real.pi * (x : ℂ) ^ 2) := rfl

/-- Canonical $n \times n$ matrix Gaussian
$\Phi_{\mathrm{Gauss}, n} \in M_n(\mathcal{S}(\mathbb{R}, \mathbb{C}))$ with every entry equal to
`gaussianSchwartz`. -/
noncomputable def matrixGaussianSchwartz (n : ℕ) : Matrix (Fin n) (Fin n) 𝓢(ℝ, ℂ) :=
  Matrix.of fun _ _ ↦ gaussianSchwartz

/-- Unfolding formula for `Automorphic.AdelicMatrixZeta.matrixGaussianSchwartz`. -/
theorem matrixGaussianSchwartz_def (n : ℕ) :
    matrixGaussianSchwartz n = Matrix.of fun _ _ ↦ gaussianSchwartz := rfl

/-- Entrywise evaluation of `Automorphic.AdelicMatrixZeta.matrixGaussianSchwartz`. -/
@[scoped simp]
theorem matrixGaussianSchwartz_apply (n : ℕ) (i j : Fin n) :
    matrixGaussianSchwartz n i j = gaussianSchwartz := Matrix.of_apply _ i j

/-- Matrix Gaussian theta function $\Theta_n(t) = \sum_{\gamma \in M_n(\mathbb{Z})}
\exp(-\pi t^2\,\mathrm{tr}(\gamma^\top \gamma))$ over $M_n(\mathbb{Z})$. -/
noncomputable def matrixGaussianTheta (n : ℕ) (t : ℝ) : ℂ :=
  matrixTheta (matrixGaussianSchwartz n) t

/-- Unfolding formula for `Automorphic.AdelicMatrixZeta.matrixGaussianTheta`. -/
theorem matrixGaussianTheta_def (n : ℕ) (t : ℝ) : matrixGaussianTheta n t =
      ∑' γ : Matrix (Fin n) (Fin n) ℤ,
        tensorMatrixSchwartz (matrixGaussianSchwartz n) (t • intMatrixCast γ) := rfl

/-- Evaluation of `gaussianSchwartz` at `0`. -/
theorem gaussianSchwartz_zero : gaussianSchwartz 0 = 1 := by
  rw [gaussianSchwartz_apply]
  simp

/-- Self-duality of `gaussianSchwartz` under the one-dimensional Schwartz Fourier transform:
$\mathcal{F} g_1 = g_1$. -/
theorem fourier_gaussianSchwartz :
    FourierTransform.fourier gaussianSchwartz = gaussianSchwartz := by
  ext ξ
  change 𝓕 (gaussianSchwartz : ℝ → ℂ) ξ = gaussianSchwartz ξ
  have hfun : (gaussianSchwartz : ℝ → ℂ) =
      fun x : ℝ ↦ Complex.exp (-Real.pi * (1 : ℂ) * (x : ℂ) ^ 2) := by
    ext x
    rw [gaussianSchwartz_apply]
    ring_nf
  rw [hfun, fourier_gaussian_pi (b := 1) (by simp)]
  simp

/-- Closed-form Frobenius trace evaluation of the $n \times n$ matrix Gaussian:
$T_{\Phi_{\mathrm{Gauss}, n}}(X) = \exp(-\pi\,\mathrm{tr}(X^\top X))$. -/
theorem tensorMatrixSchwartz_matrixGaussianSchwartz (n : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) :
    tensorMatrixSchwartz (matrixGaussianSchwartz n) X =
      Complex.exp (-Real.pi * ((Xᵀ * X).trace : ℂ)) := by
  rw [tensorMatrixSchwartz_def]
  have hentry : ∀ i j : Fin n, matrixGaussianSchwartz n i j (X i j) =
      Complex.exp (-Real.pi * (X i j : ℂ) ^ 2) := fun i j ↦ by
    rw [matrixGaussianSchwartz_apply, gaussianSchwartz_apply]
  simp_rw [hentry, ← Complex.exp_sum]
  congr 1
  rw [trace_transpose_mul_eq_sum_sq]
  simp only [Complex.ofReal_sum, Complex.ofReal_pow, Finset.mul_sum]

/-- Evaluation of the $n \times n$ matrix Gaussian at the origin $0 \in M_n(\mathbb{R})$. -/
@[scoped simp]
theorem tensorMatrixSchwartz_matrixGaussianSchwartz_zero (n : ℕ) :
    tensorMatrixSchwartz (matrixGaussianSchwartz n) 0 = 1 := by
  rw [tensorMatrixSchwartz_matrixGaussianSchwartz]
  simp

/-- Orthogonal bi-invariance of the $n \times n$ matrix Gaussian:
$T_{\Phi_{\mathrm{Gauss}, n}}(U X V) = T_{\Phi_{\mathrm{Gauss}, n}}(X)$ whenever $U^\top U = I_n$
and $V V^\top = I_n$. -/
theorem tensorMatrixSchwartz_matrixGaussianSchwartz_orthogonal {n : ℕ}
    {U V : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1) (hV : V * Vᵀ = 1)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    tensorMatrixSchwartz (matrixGaussianSchwartz n) (U * X * V) =
      tensorMatrixSchwartz (matrixGaussianSchwartz n) X := by
  rw [tensorMatrixSchwartz_matrixGaussianSchwartz, tensorMatrixSchwartz_matrixGaussianSchwartz]
  congr 3
  calc ((U * X * V)ᵀ * (U * X * V)).trace
        = (Vᵀ * Xᵀ * (Uᵀ * U) * X * V).trace := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (Vᵀ * (Xᵀ * X) * V).trace := by
          rw [hU, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = (V * Vᵀ * (Xᵀ * X)).trace := Matrix.trace_mul_cycle Vᵀ (Xᵀ * X) V
    _ = (Xᵀ * X).trace := by rw [hV, Matrix.one_mul]

/-- Exact trace-Fourier self-duality of `matrixGaussianSchwartz n`:
$\widehat{\Phi_{\mathrm{Gauss}, n}} = \Phi_{\mathrm{Gauss}, n}$. -/
theorem tensorMatrixFourier_matrixGaussianSchwartz (n : ℕ) :
    tensorMatrixFourier (matrixGaussianSchwartz n) = matrixGaussianSchwartz n := by
  ext i j x
  rw [tensorMatrixFourier_apply, matrixGaussianSchwartz_apply, matrixGaussianSchwartz_apply,
    fourier_gaussianSchwartz]

/-- Functional equation of the $M_n(\mathbb{Z})$ Gaussian theta series for $t > 0$:
$\Theta_n(t) = t^{-n^2} \Theta_n(t^{-1})$. -/
theorem matrixGaussianTheta_functional_equation (n : ℕ) {t : ℝ} (ht : 0 < t) :
    matrixGaussianTheta n t = (t : ℂ) ^ (-(n ^ 2 : ℤ)) * matrixGaussianTheta n t⁻¹ := by
  unfold matrixGaussianTheta
  rw [matrixTheta_functional_equation (matrixGaussianSchwartz n) ht,
    tensorMatrixFourier_matrixGaussianSchwartz]

/-- Identification of `matrixGaussianTheta n t - 1` with the origin-punctured Gaussian lattice sum
over $\{\gamma \in M_n(\mathbb{Z}) : \gamma \ne 0\}$ for $t > 0$. -/
theorem matrixGaussianTheta_sub_one_eq_punctured_tsum (n : ℕ) {t : ℝ} (ht : 0 < t) :
    matrixGaussianTheta n t - 1 = ∑' γ : {γ : Matrix (Fin n) (Fin n) ℤ // γ ≠ 0},
        tensorMatrixSchwartz (matrixGaussianSchwartz n) (t • intMatrixCast γ.1) := by
  have hsum : Summable (fun γ : Matrix (Fin n) (Fin n) ℤ ↦
      tensorMatrixSchwartz (matrixGaussianSchwartz n) (t • intMatrixCast γ)) :=
    (summable_norm_tensorMatrixSchwartz_smul_intMatrixCast (matrixGaussianSchwartz n) ht).of_norm
  have hsplit := tsum_punctured_add_zero hsum
  rw [intMatrixCast_zero, smul_zero, tensorMatrixSchwartz_matrixGaussianSchwartz_zero] at hsplit
  rw [matrixGaussianTheta_def, ← hsplit, add_sub_cancel_right]

private noncomputable def realTheta1D (t : ℝ) : ℝ :=
  ∑' m : ℤ, Real.exp (-Real.pi * t ^ 2 * (m : ℝ) ^ 2)

private theorem summable_realTheta1D {t : ℝ} (ht : 0 < t) :
    Summable (fun m : ℤ ↦ Real.exp (-Real.pi * t ^ 2 * (m : ℝ) ^ 2)) := by
  have h := summable_norm_schwartz_add_mul_int gaussianSchwartz 0 ht
  refine h.congr fun m ↦ ?_
  rw [zero_add, gaussianSchwartz_apply]
  have hrew : -Real.pi * ((t * (m : ℝ) : ℝ) : ℂ) ^ 2 =
      ((-Real.pi * t ^ 2 * (m : ℝ) ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hrew, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

private theorem matrixGaussianTheta_eq_ofReal_pow (n : ℕ) {t : ℝ} (ht : 0 < t) :
    matrixGaussianTheta n t = ((realTheta1D t ^ (n ^ 2) : ℝ) : ℂ) := by
  rw [matrixGaussianTheta_def]
  have hfac := tsum_tensorMatrixSchwartz_add_smul_eq_prod (matrixGaussianSchwartz n) 0 ht
  have hzero_add : ∀ γ : Matrix (Fin n) (Fin n) ℤ,
      (0 : Matrix (Fin n) (Fin n) ℝ) + t • intMatrixCast γ = t • intMatrixCast γ :=
    fun γ ↦ zero_add _
  simp_rw [hzero_add] at hfac
  rw [hfac]
  have h1d : ∀ i j : Fin n,
      (∑' m : ℤ, matrixGaussianSchwartz n i j ((0 : Matrix (Fin n) (Fin n) ℝ) i j + t * (m : ℝ))) =
        (realTheta1D t : ℂ) := by
    intro i j
    unfold realTheta1D
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun m ↦ ?_
    rw [Matrix.zero_apply, zero_add, matrixGaussianSchwartz_apply, gaussianSchwartz_apply,
      Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  simp_rw [h1d, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, ← sq]
  exact (Complex.ofReal_pow (realTheta1D t) (n ^ 2)).symm

/-- `matrixGaussianTheta n t` has vanishing imaginary part for all `t : ℝ`. -/
theorem im_matrixGaussianTheta_eq_zero (n : ℕ) (t : ℝ) : (matrixGaussianTheta n t).im = 0 := by
  rw [matrixGaussianTheta_def]
  have hreal : ∀ γ : Matrix (Fin n) (Fin n) ℤ,
      tensorMatrixSchwartz (matrixGaussianSchwartz n) (t • intMatrixCast γ) =
        ((Real.exp (-Real.pi * (((t • intMatrixCast γ)ᵀ * (t • intMatrixCast γ)).trace)) : ℝ) :
          ℂ) := by
    intro γ
    rw [tensorMatrixSchwartz_matrixGaussianSchwartz, Complex.ofReal_exp]
    congr 1
    push_cast
    rfl
  simp_rw [hreal, ← Complex.ofReal_tsum, Complex.ofReal_im]

private theorem one_le_realTheta1D {t : ℝ} (ht : 0 < t) : 1 ≤ realTheta1D t := by
  unfold realTheta1D
  have hsum := summable_realTheta1D ht
  rw [hsum.tsum_eq_add_tsum_ite 0]
  have h0 : Real.exp (-Real.pi * t ^ 2 * ((0 : ℤ) : ℝ) ^ 2) = 1 := by simp
  have hrest : 0 ≤ ∑' m : ℤ, ite (m = 0) 0 (Real.exp (-Real.pi * t ^ 2 * (m : ℝ) ^ 2)) := by
    refine tsum_nonneg fun m ↦ ?_
    by_cases hm : m = 0
    · simp [hm]
    · simp only [hm, ↓reduceIte]
      exact (Real.exp_pos _).le
  linarith

private theorem one_add_exp_le_realTheta1D {t : ℝ} (ht : 0 < t) :
    1 + Real.exp (-Real.pi * t ^ 2) ≤ realTheta1D t := by
  unfold realTheta1D
  let s : Finset ℤ := {0, 1}
  have hle := (summable_realTheta1D ht).sum_le_tsum s (fun m _ ↦ (Real.exp_pos _).le)
  have hs_eval : ∑ m ∈ s, Real.exp (-Real.pi * t ^ 2 * (m : ℝ) ^ 2) =
      1 + Real.exp (-Real.pi * t ^ 2) := by simp [s]
  linarith

/-- For every $t > 0$, $1 \le \mathrm{Re}\,\Theta_n(t)$. -/
theorem one_le_re_matrixGaussianTheta (n : ℕ) {t : ℝ} (ht : 0 < t) :
    1 ≤ (matrixGaussianTheta n t).re := by
  rw [matrixGaussianTheta_eq_ofReal_pow n ht, Complex.ofReal_re]
  exact one_le_pow₀ (one_le_realTheta1D ht)

private theorem exp_neg_pi_lt_quarter : Real.exp (-Real.pi) < 1 / 4 := by
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hquad := Real.quadratic_le_exp_of_nonneg Real.pi_pos.le
  have hfive : (5 : ℝ) ≤ Real.exp Real.pi := by nlinarith
  have hprod : Real.exp (-Real.pi) * Real.exp Real.pi = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hexp_pos : 0 < Real.exp (-Real.pi) := Real.exp_pos _
  nlinarith

private theorem realTheta1D_sub_one_le {t : ℝ} (ht : 1 ≤ t) :
    realTheta1D t - 1 ≤ 4 * Real.exp (-Real.pi * t ^ 2) := by
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  let g : ℤ → ℝ := fun m ↦ Real.exp (-Real.pi * t ^ 2 * (m : ℝ) ^ 2)
  have hsum : Summable g := summable_realTheta1D ht_pos
  have hsum_nat : Summable (fun k : ℕ ↦ g k) := hsum.comp_injective Nat.cast_injective
  have hsum_neg : Summable (fun k : ℕ ↦ g (-(k + 1))) :=
    hsum.comp_injective (fun a b hab ↦ by omega)
  have hsplit : realTheta1D t = g 0 + (∑' k : ℕ, g (k + 1 : ℕ)) + ∑' k : ℕ, g (-(k + 1)) := by
    unfold realTheta1D
    change (∑' m : ℤ, g m) = _
    rw [tsum_of_nat_of_neg_add_one hsum_nat hsum_neg, hsum_nat.tsum_eq_zero_add, Nat.cast_zero]
  have h0 : g 0 = 1 := by simp [g]
  have hsymm : (∑' k : ℕ, g (-(k + 1))) = ∑' k : ℕ, Real.exp (-Real.pi * t ^ 2 * (k + 1 : ℝ) ^ 2) :=
    tsum_congr fun k ↦ by
      dsimp [g]
      push_cast
      ring_nf
  have hpos_cast :
      (∑' k : ℕ, g (k + 1 : ℕ)) = ∑' k : ℕ, Real.exp (-Real.pi * t ^ 2 * (k + 1 : ℝ) ^ 2) :=
    tsum_congr fun k ↦ by
      dsimp [g]
      push_cast
      rfl
  rw [h0, hsymm, hpos_cast] at hsplit
  have hterm_le : ∀ k : ℕ, Real.exp (-Real.pi * t ^ 2 * (k + 1 : ℝ) ^ 2) ≤
        Real.exp (-Real.pi * t ^ 2) * (Real.exp (-Real.pi)) ^ k := by
    intro k
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have ht2 : 1 ≤ t ^ 2 := one_le_pow₀ ht
    have hk_sq : 1 + (k : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hmul1 : Real.pi * t ^ 2 * (1 + (k : ℝ)) ≤ Real.pi * t ^ 2 * ((k : ℝ) + 1) ^ 2 :=
      mul_le_mul_of_nonneg_left hk_sq (by positivity)
    have hmul2 : Real.pi * (k : ℝ) ≤ Real.pi * t ^ 2 * (k : ℝ) :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right Real.pi_pos.le ht2) (Nat.cast_nonneg k)
    linarith
  have hr_nonneg : 0 ≤ Real.exp (-Real.pi) := (Real.exp_pos _).le
  have hr_lt_one : Real.exp (-Real.pi) < 1 := by linarith [exp_neg_pi_lt_quarter]
  have hgeom : Summable (fun k : ℕ ↦ Real.exp (-Real.pi * t ^ 2) * (Real.exp (-Real.pi)) ^ k) :=
    (summable_geometric_of_lt_one hr_nonneg hr_lt_one).mul_left _
  have htail : Summable (fun k : ℕ ↦ Real.exp (-Real.pi * t ^ 2 * (k + 1 : ℝ) ^ 2)) :=
    Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) hterm_le hgeom
  have htsum_le : (∑' k : ℕ, Real.exp (-Real.pi * t ^ 2 * (k + 1 : ℝ) ^ 2)) ≤
        Real.exp (-Real.pi * t ^ 2) * (1 - Real.exp (-Real.pi))⁻¹ := by
    calc (∑' k : ℕ, Real.exp (-Real.pi * t ^ 2 * (k + 1 : ℝ) ^ 2))
          ≤ ∑' k : ℕ, Real.exp (-Real.pi * t ^ 2) * (Real.exp (-Real.pi)) ^ k :=
            htail.tsum_le_tsum hterm_le hgeom
      _ = Real.exp (-Real.pi * t ^ 2) * (1 - Real.exp (-Real.pi))⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nonneg hr_lt_one]
  have hinv_le : (1 - Real.exp (-Real.pi))⁻¹ ≤ 2 := by
    have hsub_pos : 0 < 1 - Real.exp (-Real.pi) := by linarith [exp_neg_pi_lt_quarter]
    rw [inv_le_iff_one_le_mul₀ hsub_pos]
    linarith [exp_neg_pi_lt_quarter]
  have hprod_le : Real.exp (-Real.pi * t ^ 2) * (1 - Real.exp (-Real.pi))⁻¹ ≤
      Real.exp (-Real.pi * t ^ 2) * 2 := mul_le_mul_of_nonneg_left hinv_le (Real.exp_pos _).le
  linarith

private theorem one_add_pow_sub_one_le_two_pow_sub_one_mul (N : ℕ) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : (1 + u) ^ N - 1 ≤ ((2 : ℝ) ^ N - 1) * u := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hpow_nonneg : 0 ≤ (1 + u) ^ N - 1 := by
      linarith [one_le_pow₀ (n := N) (by linarith : 1 ≤ 1 + u)]
    calc (1 + u) ^ (N + 1) - 1 = (1 + u) * ((1 + u) ^ N - 1) + u := by ring
      _ ≤ 2 * ((1 + u) ^ N - 1) + u := by nlinarith
      _ ≤ 2 * (((2 : ℝ) ^ N - 1) * u) + u := by linarith
      _ = ((2 : ℝ) ^ (N + 1) - 1) * u := by ring

/-- Quadratic-exponential tail decay bound on `matrixGaussianTheta n t - 1` for $t \ge 1$:
$\|\Theta_n(t) - 1\| \le 4 \cdot 2^{n^2} \exp(-\pi t^2)$. -/
theorem norm_matrixGaussianTheta_sub_one_le_exp_sq (n : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    ‖matrixGaussianTheta n t - 1‖ ≤ (4 * 2 ^ (n ^ 2) : ℝ) * Real.exp (-Real.pi * t ^ 2) := by
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  rw [matrixGaussianTheta_eq_ofReal_pow n ht_pos]
  let u : ℝ := realTheta1D t - 1
  have hu_nonneg : 0 ≤ u := by linarith [one_le_realTheta1D ht_pos]
  have hu_bound : u ≤ 4 * Real.exp (-Real.pi * t ^ 2) := realTheta1D_sub_one_le ht
  have hexp_le : Real.exp (-Real.pi * t ^ 2) ≤ Real.exp (-Real.pi) :=
    Real.exp_le_exp.mpr (by nlinarith [one_le_pow₀ (n := 2) ht, Real.pi_pos])
  have hu_le_one : u ≤ 1 := by linarith [exp_neg_pi_lt_quarter]
  have hcast : ((realTheta1D t ^ (n ^ 2) : ℝ) : ℂ) - 1 = (((1 + u) ^ (n ^ 2) - 1 : ℝ) : ℂ) := by
    have h1u : 1 + u = realTheta1D t := by ring
    rw [h1u]
    push_cast
    rfl
  rw [hcast, Complex.norm_real]
  have hpow_nonneg : 0 ≤ (1 + u) ^ (n ^ 2) - 1 := by
    linarith [one_le_pow₀ (n := n ^ 2) (by linarith : 1 ≤ 1 + u)]
  rw [Real.norm_of_nonneg hpow_nonneg]
  have hstep1 := one_add_pow_sub_one_le_two_pow_sub_one_mul (n ^ 2) hu_nonneg hu_le_one
  have hstep2 : ((2 : ℝ) ^ (n ^ 2) - 1) * u ≤ (2 : ℝ) ^ (n ^ 2) * u := by nlinarith
  have hstep3 : (2 : ℝ) ^ (n ^ 2) * u ≤ (2 : ℝ) ^ (n ^ 2) * (4 * Real.exp (-Real.pi * t ^ 2)) :=
    mul_le_mul_of_nonneg_left hu_bound (by positivity)
  linarith

/-- Linear-exponential tail decay bound on `matrixGaussianTheta n t - 1` for $t \ge 1$:
$\|\Theta_n(t) - 1\| \le 4 \cdot 2^{n^2} \exp(-\pi t)$. -/
theorem norm_matrixGaussianTheta_sub_one_le_exp (n : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    ‖matrixGaussianTheta n t - 1‖ ≤ (4 * 2 ^ (n ^ 2) : ℝ) * Real.exp (-Real.pi * t) := by
  refine (norm_matrixGaussianTheta_sub_one_le_exp_sq n ht).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have htsq : t ≤ t ^ 2 := by nlinarith
  have hpi_mul : Real.pi * t ≤ Real.pi * t ^ 2 := mul_le_mul_of_nonneg_left htsq Real.pi_pos.le
  exact Real.exp_le_exp.mpr (by linarith)

/-- Existence of positive constants $C > 0$ and $c > 0$ governing exponential tail decay
$\|\Theta_n(t) - 1\| \le C e^{-c t}$ for all $t \ge 1$. -/
theorem exists_exp_decay_matrixGaussianTheta_sub_one (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧
      ∀ t : ℝ, 1 ≤ t → ‖matrixGaussianTheta n t - 1‖ ≤ C * Real.exp (-c * t) :=
  ⟨4 * 2 ^ (n ^ 2), by positivity, Real.pi, Real.pi_pos,
    fun _ ht ↦ norm_matrixGaussianTheta_sub_one_le_exp n ht⟩

end MatrixGaussian

/-! ### Rank-$2$ Concrete Witnesses and Origin-Boundary Sharpness -/
section RankTwoWitnesses
/-- **Witness 1 (Rank-$2$ Self-Dual Matrix Gaussian)**: exact weight-$4$ functional equation
$\Theta_2(t) = t^{-4} \Theta_2(t^{-1})$ for $t > 0$. -/
theorem matrixGaussianTheta_two_functional_equation {t : ℝ} (ht : 0 < t) :
    matrixGaussianTheta 2 t = (t : ℂ) ^ (-4 : ℤ) * matrixGaussianTheta 2 t⁻¹ := by
  simpa using matrixGaussianTheta_functional_equation 2 ht

/-- For every $t > 0$, the rank-$2$ Gaussian theta function satisfies
$1 < \mathrm{Re}\,\Theta_2(t)$. -/
theorem one_lt_re_matrixGaussianTheta_two {t : ℝ} (ht : 0 < t) :
    1 < (matrixGaussianTheta 2 t).re := by
  rw [matrixGaussianTheta_eq_ofReal_pow 2 ht, Complex.ofReal_re]
  have h1d : 1 < realTheta1D t := by
    linarith [one_add_exp_le_realTheta1D ht, Real.exp_pos (-Real.pi * t ^ 2)]
  exact one_lt_pow₀ h1d (by decide)

/-- For every $t > 0$, `matrixGaussianTheta 2 t` is nonzero. -/
theorem matrixGaussianTheta_two_ne_zero {t : ℝ} (ht : 0 < t) : matrixGaussianTheta 2 t ≠ 0 := by
  intro hzero
  have hre := one_lt_re_matrixGaussianTheta_two ht
  rw [hzero, Complex.zero_re] at hre
  linarith

/-- Nonvanishing unit polar boundary values of the rank-$2$ matrix Gaussian and its trace-Fourier
dual at the origin $0 \in M_2(\mathbb{R})$. -/
theorem matrixGaussianSchwartz_two_boundary_values :
    tensorMatrixSchwartz (matrixGaussianSchwartz 2) 0 = 1 ∧
      tensorMatrixSchwartz (tensorMatrixFourier (matrixGaussianSchwartz 2)) 0 = 1 := by
  rw [tensorMatrixFourier_matrixGaussianSchwartz]
  exact ⟨tensorMatrixSchwartz_matrixGaussianSchwartz_zero 2,
    tensorMatrixSchwartz_matrixGaussianSchwartz_zero 2⟩

/-- Odd one-dimensional Hermite--Schwartz test function
$h_1(x) = x \exp(-\pi x^2) \in \mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
noncomputable def hermiteOddSchwartz : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (Complex.ofRealCLM : ℝ → ℂ) gaussianSchwartz

/-- Pointwise evaluation of `Automorphic.AdelicMatrixZeta.hermiteOddSchwartz`. -/
theorem hermiteOddSchwartz_apply (x : ℝ) :
    hermiteOddSchwartz x = (x : ℂ) * Complex.exp (-Real.pi * (x : ℂ) ^ 2) := by
  unfold hermiteOddSchwartz
  rw [SchwartzMap.smulLeftCLM_apply_apply Complex.ofRealCLM.hasTemperateGrowth,
    Complex.ofRealCLM_apply, smul_eq_mul, gaussianSchwartz_apply]

/-- **Witness 2 (Off-Diagonal Odd Rank-$2$ Matrix Schwartz Family)**: $2 \times 2$ factorizable
Schwartz test family replacing entry `(0, 1)` of `matrixGaussianSchwartz 2` by
`hermiteOddSchwartz`. -/
noncomputable def hermiteOddMatrixSchwartz : Matrix (Fin 2) (Fin 2) 𝓢(ℝ, ℂ) :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then hermiteOddSchwartz else gaussianSchwartz

/-- Unfolding formula for `Automorphic.AdelicMatrixZeta.hermiteOddMatrixSchwartz`. -/
theorem hermiteOddMatrixSchwartz_def : hermiteOddMatrixSchwartz =
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then hermiteOddSchwartz else gaussianSchwartz := rfl

/-- Oddness of `hermiteOddSchwartz`: $h_1(-x) = -h_1(x)$. -/
theorem hermiteOddSchwartz_neg (x : ℝ) : hermiteOddSchwartz (-x) = -hermiteOddSchwartz x := by
  rw [hermiteOddSchwartz_apply, hermiteOddSchwartz_apply, Complex.ofReal_neg, neg_sq]
  ring

/-- Vanishing of `hermiteOddSchwartz` at `0`. -/
theorem hermiteOddSchwartz_zero : hermiteOddSchwartz 0 = 0 := by
  rw [hermiteOddSchwartz_apply]
  simp

/-- Oddness of the Fourier transform of `hermiteOddSchwartz`:
$(\mathcal{F} h_1)(-\xi) = -(\mathcal{F} h_1)(\xi)$. -/
theorem fourier_hermiteOddSchwartz_neg (ξ : ℝ) :
    FourierTransform.fourier hermiteOddSchwartz (-ξ) =
      -FourierTransform.fourier hermiteOddSchwartz ξ := by
  change 𝓕 (hermiteOddSchwartz : ℝ → ℂ) (LinearIsometryEquiv.neg ℝ ξ) =
    -𝓕 (hermiteOddSchwartz : ℝ → ℂ) ξ
  rw [← Real.fourier_comp_linearIsometry (LinearIsometryEquiv.neg ℝ)
    (hermiteOddSchwartz : ℝ → ℂ) ξ]
  have hcomp : (hermiteOddSchwartz : ℝ → ℂ) ∘ (LinearIsometryEquiv.neg ℝ) =
      -(hermiteOddSchwartz : ℝ → ℂ) := by
    ext x
    exact hermiteOddSchwartz_neg x
  rw [hcomp]
  simp only [Real.fourier_real_eq, Pi.neg_apply, smul_neg, integral_neg]

/-- Vanishing of the Fourier transform of `hermiteOddSchwartz` at `0`. -/
theorem fourier_hermiteOddSchwartz_zero : FourierTransform.fourier hermiteOddSchwartz 0 = 0 := by
  have h := fourier_hermiteOddSchwartz_neg 0
  rw [neg_zero] at h
  exact CharZero.eq_neg_self_iff.mp h

/-- Evaluation of `tensorMatrixSchwartz hermiteOddMatrixSchwartz` at `Matrix.single 0 1 1`:
$T_{\Phi_{\mathrm{odd}}}(E_{0, 1}) = e^{-\pi}$. -/
theorem tensorMatrixSchwartz_hermiteOddMatrixSchwartz_single :
    tensorMatrixSchwartz hermiteOddMatrixSchwartz (Matrix.single 0 1 (1 : ℝ)) =
      Complex.exp (-Real.pi) := by
  rw [tensorMatrixSchwartz_def, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [hermiteOddMatrixSchwartz_def, Matrix.of_apply, Matrix.single_apply, Fin.isValue]
  have h01 : ¬((0 : Fin 2) = 1) := by decide
  have h10 : ¬((1 : Fin 2) = 0) := by decide
  simp only [and_self, ↓reduceIte, h01, and_false, false_and, h10, gaussianSchwartz_zero,
    hermiteOddSchwartz_apply, Complex.ofReal_one, one_pow, mul_one, one_mul]

/-- Nontriviality of `tensorMatrixSchwartz hermiteOddMatrixSchwartz` on $M_2(\mathbb{R})$. -/
theorem tensorMatrixSchwartz_hermiteOddMatrixSchwartz_ne_zero :
    tensorMatrixSchwartz hermiteOddMatrixSchwartz ≠ 0 := by
  intro hzero
  have hval : tensorMatrixSchwartz hermiteOddMatrixSchwartz (Matrix.single 0 1 (1 : ℝ)) = 0 :=
    congr($hzero (Matrix.single 0 1 (1 : ℝ)))
  rw [tensorMatrixSchwartz_hermiteOddMatrixSchwartz_single] at hval
  exact Complex.exp_ne_zero (-Real.pi) hval

/-- `tensorMatrixSchwartz hermiteOddMatrixSchwartz` vanishes on every diagonal matrix in
$M_2(\mathbb{R})$. -/
theorem tensorMatrixSchwartz_hermiteOddMatrixSchwartz_diagonal_eq_zero (d : Fin 2 → ℝ) :
    tensorMatrixSchwartz hermiteOddMatrixSchwartz (Matrix.diagonal d) = 0 := by
  rw [tensorMatrixSchwartz_def, Fin.prod_univ_two, Fin.prod_univ_two]
  have h01 : Matrix.diagonal d 0 1 = 0 := Matrix.diagonal_apply_ne d (by decide : (0 : Fin 2) ≠ 1)
  have hentry : hermiteOddMatrixSchwartz 0 1 = hermiteOddSchwartz := rfl
  rw [hentry, h01, hermiteOddSchwartz_zero, mul_zero, zero_mul]

/-- `tensorMatrixSchwartz hermiteOddMatrixSchwartz` vanishes at $0 \in M_2(\mathbb{R})$. -/
@[scoped simp]
theorem tensorMatrixSchwartz_hermiteOddMatrixSchwartz_zero :
    tensorMatrixSchwartz hermiteOddMatrixSchwartz 0 = 0 := by
  rw [← Matrix.diagonal_zero]
  exact tensorMatrixSchwartz_hermiteOddMatrixSchwartz_diagonal_eq_zero 0

/-- The trace-Fourier dual `tensorMatrixSchwartz (tensorMatrixFourier hermiteOddMatrixSchwartz)`
vanishes on every diagonal matrix in $M_2(\mathbb{R})$. -/
theorem tensorMatrixSchwartz_fourier_hermiteOdd_diagonal (d : Fin 2 → ℝ) :
    tensorMatrixSchwartz (tensorMatrixFourier hermiteOddMatrixSchwartz)
      (Matrix.diagonal d) = 0 := by
  rw [tensorMatrixSchwartz_def, Fin.prod_univ_two]
  rw [Fin.prod_univ_two (fun j ↦ tensorMatrixFourier hermiteOddMatrixSchwartz 1 j
    (Matrix.diagonal d 1 j))]
  have h10 : Matrix.diagonal d 1 0 = 0 := Matrix.diagonal_apply_ne d (by decide : (1 : Fin 2) ≠ 0)
  have hentry : tensorMatrixFourier hermiteOddMatrixSchwartz 1 0 =
      FourierTransform.fourier hermiteOddSchwartz := rfl
  rw [hentry, h10, fourier_hermiteOddSchwartz_zero, zero_mul, mul_zero]

/-- The trace-Fourier dual `tensorMatrixSchwartz (tensorMatrixFourier hermiteOddMatrixSchwartz)`
vanishes at $0 \in M_2(\mathbb{R})$. -/
theorem tensorMatrixSchwartz_fourier_hermiteOddMatrixSchwartz_zero :
    tensorMatrixSchwartz (tensorMatrixFourier hermiteOddMatrixSchwartz) 0 = 0 := by
  rw [← Matrix.diagonal_zero]
  exact tensorMatrixSchwartz_fourier_hermiteOdd_diagonal 0

/-- Homogeneous boundary-free punctured matrix Poisson summation for `hermiteOddMatrixSchwartz`
over $M_2(\mathbb{Z}) \setminus \{0\}$ for all $t > 0$. -/
theorem punctured_poisson_hermiteOddMatrixSchwartz {t : ℝ} (ht : 0 < t) :
    (∑' γ : {γ : Matrix (Fin 2) (Fin 2) ℤ // γ ≠ 0},
        tensorMatrixSchwartz hermiteOddMatrixSchwartz (t • intMatrixCast γ.1)) =
      (t : ℂ) ^ (-4 : ℤ) * ∑' γ : {γ : Matrix (Fin 2) (Fin 2) ℤ // γ ≠ 0},
          tensorMatrixSchwartz (tensorMatrixFourier hermiteOddMatrixSchwartz)
            (t⁻¹ • intMatrixCast γ.1) := by
  simpa using punctured_intMatrix_poisson_of_zero_eq_zero hermiteOddMatrixSchwartz
    tensorMatrixSchwartz_hermiteOddMatrixSchwartz_zero
    tensorMatrixSchwartz_fourier_hermiteOddMatrixSchwartz_zero ht

/-- **Sharpness Discrepancy at $n = 2$, $t = 2$**: for $F(t) = \Theta_2(t) - 1$, the difference
$2^{-4} F(2^{-1}) - F(2)$ equals $15/16$ explicitly. -/
theorem matrixGaussianTheta_two_punctured_discrepancy :
    (2 : ℂ) ^ (-4 : ℤ) * (matrixGaussianTheta 2 (2 : ℝ)⁻¹ - 1) - (matrixGaussianTheta 2 2 - 1) =
      (15 / 16 : ℂ) := by
  have hfe := matrixGaussianTheta_two_functional_equation (t := 2) two_pos
  have hpow : ((2 : ℝ) : ℂ) ^ (-4 : ℤ) = (1 / 16 : ℂ) := by norm_num
  rw [Complex.ofReal_ofNat] at hpow
  calc (2 : ℂ) ^ (-4 : ℤ) * (matrixGaussianTheta 2 (2 : ℝ)⁻¹ - 1) - (matrixGaussianTheta 2 2 - 1)
        = ((2 : ℂ) ^ (-4 : ℤ) * matrixGaussianTheta 2 (2 : ℝ)⁻¹ - matrixGaussianTheta 2 2) +
            (1 - (2 : ℂ) ^ (-4 : ℤ)) := by ring
    _ = 0 + (1 - (2 : ℂ) ^ (-4 : ℤ)) := by
          rw [hfe]
          simp
    _ = 1 - (1 / 16 : ℂ) := by rw [zero_add, hpow]
    _ = (15 / 16 : ℂ) := by norm_num

/-- **Sharpness Counterexample**: at $n = 2$ and $t = 2$, the origin-punctured Gaussian theta sum
$F(t) = \Theta_2(t) - 1$ violates the homogeneous relation $F(2) = 2^{-4} F(2^{-1})$. -/
theorem matrixGaussianTheta_two_punctured_ne : matrixGaussianTheta 2 2 - 1 ≠
      (2 : ℂ) ^ (-4 : ℤ) * (matrixGaussianTheta 2 (2 : ℝ)⁻¹ - 1) := by
  intro heq
  have hdisc := matrixGaussianTheta_two_punctured_discrepancy
  rw [heq, sub_self] at hdisc
  norm_num at hdisc

/-- Explicit sharpness theorem on the nonzero lattice $M_2(\mathbb{Z}) \setminus \{0\}$ at
$t = 2$, proving that the $\gamma = 0$ polar boundary terms in `split_zero_intMatrix_poisson`
cannot be omitted when $T_\Phi(0) \ne 0$. -/
theorem not_punctured_poisson_matrixGaussianSchwartz_two :
    (∑' γ : {γ : Matrix (Fin 2) (Fin 2) ℤ // γ ≠ 0},
        tensorMatrixSchwartz (matrixGaussianSchwartz 2) ((2 : ℝ) • intMatrixCast γ.1)) ≠
      (2 : ℂ) ^ (-4 : ℤ) * ∑' γ : {γ : Matrix (Fin 2) (Fin 2) ℤ // γ ≠ 0},
          tensorMatrixSchwartz (tensorMatrixFourier (matrixGaussianSchwartz 2))
            ((2 : ℝ)⁻¹ • intMatrixCast γ.1) := by
  rw [tensorMatrixFourier_matrixGaussianSchwartz]
  rw [← matrixGaussianTheta_sub_one_eq_punctured_tsum 2 two_pos]
  rw [← matrixGaussianTheta_sub_one_eq_punctured_tsum 2 (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)]
  exact matrixGaussianTheta_two_punctured_ne

end RankTwoWitnesses

end Automorphic.AdelicMatrixZeta
