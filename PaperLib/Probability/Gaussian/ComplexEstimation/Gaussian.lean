module

public import PaperLib.Probability.Gaussian.ComplexEstimation.Moments
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.HasLaw

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Circularly Symmetric Complex Gaussian Random Vectors

Complex-to-real stacked vector and matrix representations, the circularly symmetric complex
Gaussian law `circularComplexGaussian`, exact first, second, and vanishing pseudo-covariance
and unit-norm linear combinations of i.i.d. complex Gaussians.

## Main definitions

- `PaperLib.ProbabilityTheory.complexPiEquiv`,
  `PaperLib.ProbabilityTheory.complexPiMeasurableEquiv`,
  `PaperLib.ProbabilityTheory.complexPiRealLinearEquiv`,
  `PaperLib.ProbabilityTheory.complexPiContinuousLinearEquiv`: canonical real-stacked equivalence
  `(n → ℂ) ≃ ((n ⊕ n) → ℝ)` with measurability, real linearity, and topological continuity.
- `PaperLib.ProbabilityTheory.realifyMean`, `PaperLib.ProbabilityTheory.realifyMatrix`,
  `PaperLib.ProbabilityTheory.realifyCovMatrix`: realification of complex vectors, matrices, and
  Hermitian covariance matrices.
- `PaperLib.ProbabilityTheory.circularComplexGaussian`: circularly symmetric complex normal
  distribution $\mathcal{CN}(\mu, \Sigma)$.

## Main results

- `PaperLib.ProbabilityTheory.complexPiEquiv_mulVec`,
  `PaperLib.ProbabilityTheory.realifyMatrix_conjTranspose`,
  `PaperLib.ProbabilityTheory.realifyMatrix_mul`,
  `PaperLib.ProbabilityTheory.isSymm_realifyCovMatrix`,
  `PaperLib.ProbabilityTheory.posSemidef_realifyCovMatrix`: realification algebra and positivity.
- `PaperLib.ProbabilityTheory.cvecMean_of_hasLaw_circularComplexGaussian`,
  `PaperLib.ProbabilityTheory.cvecCov_of_hasLaw_circularComplexGaussian`,
  `PaperLib.ProbabilityTheory.pseudoCov_of_hasLaw_circularComplexGaussian`,
  `PaperLib.ProbabilityTheory.hasLaw_circularComplexGaussian_iff`: moments, vanishing
  pseudo-covariance, and second-order Gaussian characterization.
- `PaperLib.ProbabilityTheory.hasLaw_affine_circularComplexGaussian`,
  `PaperLib.ProbabilityTheory.hasLaw_add_circularComplexGaussian_of_indepFun`,
  `PaperLib.ProbabilityTheory.hasLaw_finsetSum_circularComplexGaussian_of_iIndepFun`,
  `PaperLib.ProbabilityTheory.hasLaw_sum_mul_circularComplexGaussian_of_iIndepFun`: closure under
  complex affine maps, independent sums, and unit-norm linear combinations.

## References

- N. R. Goodman, *Statistical Analysis Based on a Certain Multivariate Complex Gaussian
  Distribution (An Introduction)*, Ann. Math. Statist. **34** (1963), no. 1, 152–177,
  DOI `10.1214/aoms/1177704250`.
- F. D. Neeser and J. L. Massey, *Proper complex random processes with applications to information
  theory*, IEEE Trans. Inform. Theory **39** (1993), no. 4, 1293–1302, DOI `10.1109/18.243446`.
- P. J. Schreier and L. L. Scharf, *Statistical Signal Processing of Complex-Valued Data*,
  Cambridge University Press, 2010, DOI `10.1017/cbo9780511815911`.
-/

public section

open MeasureTheory Matrix ProbabilityTheory WithLp
open scoped ComplexOrder RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### Section 1: Complex-to-real stacked representation -/

section ComplexToRealRepresentation

/-- Equivalence stacking the real and imaginary parts of a complex vector `n → ℂ` into a real
vector `(n ⊕ n) → ℝ`. -/
@[expose] def complexPiEquiv (n : Type*) : (n → ℂ) ≃ ((n ⊕ n) → ℝ) where
  toFun z := Sum.elim (fun i ↦ (z i).re) (fun i ↦ (z i).im)
  invFun u i := ⟨u (Sum.inl i), u (Sum.inr i)⟩
  left_inv z := funext fun i ↦ Complex.ext rfl rfl
  right_inv u := funext fun s ↦ by rcases s with i | i <;> rfl

/-- Left-block (`Sum.inl`) evaluation of `complexPiEquiv`. -/
@[simp, grind =] lemma complexPiEquiv_apply_inl (n : Type*) (z : n → ℂ) (i : n) :
    complexPiEquiv n z (Sum.inl i) = (z i).re := by rfl

/-- Right-block (`Sum.inr`) evaluation of `complexPiEquiv`. -/
@[simp, grind =] lemma complexPiEquiv_apply_inr (n : Type*) (z : n → ℂ) (i : n) :
    complexPiEquiv n z (Sum.inr i) = (z i).im := by rfl

/-- Coordinate evaluation of `(complexPiEquiv n).symm`. -/
@[simp, grind =] lemma complexPiEquiv_symm_apply (n : Type*) (u : (n ⊕ n) → ℝ) (i : n) :
    (complexPiEquiv n).symm u i = ⟨u (Sum.inl i), u (Sum.inr i)⟩ := by rfl

/-- `complexPiEquiv` sends `0` to `0`. -/
@[simp] lemma complexPiEquiv_zero (n : Type*) : complexPiEquiv n 0 = 0 := by
  ext s; rcases s with i | i <;> rfl

/-- `complexPiEquiv` preserves vector addition. -/
@[simp] lemma complexPiEquiv_add (n : Type*) (z₁ z₂ : n → ℂ) :
    complexPiEquiv n (z₁ + z₂) = complexPiEquiv n z₁ + complexPiEquiv n z₂ := by
  ext s; rcases s with i | i <;> simp

/-- `complexPiEquiv` preserves vector subtraction. -/
@[simp] lemma complexPiEquiv_sub (n : Type*) (z₁ z₂ : n → ℂ) :
    complexPiEquiv n (z₁ - z₂) = complexPiEquiv n z₁ - complexPiEquiv n z₂ := by
  ext s; rcases s with i | i <;> simp

/-- `complexPiEquiv` preserves negation. -/
@[simp] lemma complexPiEquiv_neg (n : Type*) (z : n → ℂ) :
    complexPiEquiv n (-z) = -complexPiEquiv n z := by
  ext s; rcases s with i | i <;> simp

/-- `complexPiEquiv` preserves real scalar multiplication. -/
@[simp] lemma complexPiEquiv_smul_real (n : Type*) (r : ℝ) (z : n → ℂ) :
    complexPiEquiv n (r • z) = r • complexPiEquiv n z := by
  ext s; rcases s with i | i <;> simp

/-- Measurable equivalence stacking the real and imaginary parts of `n → ℂ` into `(n ⊕ n) → ℝ`. -/
@[expose] def complexPiMeasurableEquiv (n : Type*) : (n → ℂ) ≃ᵐ ((n ⊕ n) → ℝ) where
  toEquiv := complexPiEquiv n
  measurable_toFun := by
    refine measurable_pi_iff.mpr fun s ↦ ?_
    rcases s with i | i
    · exact Complex.continuous_re.measurable.comp (measurable_pi_apply i)
    · exact Complex.continuous_im.measurable.comp (measurable_pi_apply i)
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    have h : (fun u : (n ⊕ n) → ℝ ↦ (⟨u (Sum.inl i), u (Sum.inr i)⟩ : ℂ)) =
        fun u ↦ (u (Sum.inl i) : ℂ) + (u (Sum.inr i) : ℂ) * Complex.I := by
      ext u; simp [Complex.ext_iff]
    change Measurable fun u : (n ⊕ n) → ℝ ↦ (⟨u (Sum.inl i), u (Sum.inr i)⟩ : ℂ)
    rw [h]; fun_prop

/-- Underlying function of `complexPiMeasurableEquiv n`. -/
@[simp] lemma coe_complexPiMeasurableEquiv (n : Type*) :
    ⇑(complexPiMeasurableEquiv n) = complexPiEquiv n := by rfl

/-- Underlying inverse function of `complexPiMeasurableEquiv n`. -/
@[simp] lemma coe_complexPiMeasurableEquiv_symm (n : Type*) :
    ⇑(complexPiMeasurableEquiv n).symm = (complexPiEquiv n).symm := by rfl

/-- Real-linear equivalence stacking `n → ℂ` into `(n ⊕ n) → ℝ`. -/
def complexPiRealLinearEquiv (n : Type*) : (n → ℂ) ≃ₗ[ℝ] ((n ⊕ n) → ℝ) where
  toEquiv := complexPiEquiv n
  map_add' := complexPiEquiv_add n
  map_smul' := complexPiEquiv_smul_real n

/-- Underlying function of `complexPiRealLinearEquiv n`. -/
@[simp] lemma coe_complexPiRealLinearEquiv (n : Type*) :
    ⇑(complexPiRealLinearEquiv n) = complexPiEquiv n := by rfl

/-- Underlying inverse function of `complexPiRealLinearEquiv n`. -/
@[simp] lemma coe_complexPiRealLinearEquiv_symm (n : Type*) :
    ⇑(complexPiRealLinearEquiv n).symm = (complexPiEquiv n).symm := by rfl

/-- Continuous real-linear equivalence stacking `n → ℂ` into `(n ⊕ n) → ℝ`. -/
def complexPiContinuousLinearEquiv (n : Type*) : (n → ℂ) ≃L[ℝ] ((n ⊕ n) → ℝ) where
  toLinearEquiv := complexPiRealLinearEquiv n
  continuous_toFun := by
    refine continuous_pi fun s ↦ ?_
    rcases s with i | i
    · exact Complex.continuous_re.comp (continuous_apply i)
    · exact Complex.continuous_im.comp (continuous_apply i)
  continuous_invFun := by
    refine continuous_pi fun i ↦ ?_
    have h : (fun u : (n ⊕ n) → ℝ ↦ (⟨u (Sum.inl i), u (Sum.inr i)⟩ : ℂ)) =
        fun u ↦ (u (Sum.inl i) : ℂ) + (u (Sum.inr i) : ℂ) * Complex.I := by
      ext u; simp [Complex.ext_iff]
    change Continuous fun u : (n ⊕ n) → ℝ ↦ (⟨u (Sum.inl i), u (Sum.inr i)⟩ : ℂ)
    rw [h]; fun_prop

/-- Underlying function of `complexPiContinuousLinearEquiv n`. -/
@[simp] lemma coe_complexPiContinuousLinearEquiv (n : Type*) :
    ⇑(complexPiContinuousLinearEquiv n) = complexPiEquiv n := by rfl

/-- Underlying inverse function of `complexPiContinuousLinearEquiv n`. -/
@[simp] lemma coe_complexPiContinuousLinearEquiv_symm (n : Type*) :
    ⇑(complexPiContinuousLinearEquiv n).symm = (complexPiEquiv n).symm := by rfl

/-- Realified stacked mean vector $(\mathrm{Re}\,\mu, \mathrm{Im}\,\mu)$ in `(n ⊕ n) → ℝ`. -/
def realifyMean {n : Type*} (μ : n → ℂ) : (n ⊕ n) → ℝ := complexPiEquiv n μ

/-- Definitional formula for `realifyMean`. -/
lemma realifyMean_def {n : Type*} (μ : n → ℂ) : realifyMean μ = complexPiEquiv n μ := by rfl

/-- Left-block (`Sum.inl`) evaluation of `realifyMean`. -/
@[simp, grind =] lemma realifyMean_apply_inl {n : Type*} (μ : n → ℂ) (i : n) :
    realifyMean μ (Sum.inl i) = (μ i).re := by rfl

/-- Right-block (`Sum.inr`) evaluation of `realifyMean`. -/
@[simp, grind =] lemma realifyMean_apply_inr {n : Type*} (μ : n → ℂ) (i : n) :
    realifyMean μ (Sum.inr i) = (μ i).im := by rfl

/-- `realifyMean` of the zero vector is zero. -/
@[simp] lemma realifyMean_zero (n : Type*) : realifyMean (0 : n → ℂ) = 0 := by
  exact complexPiEquiv_zero n

/-- `realifyMean` preserves vector addition. -/
@[simp] lemma realifyMean_add {n : Type*} (μ₁ μ₂ : n → ℂ) :
    realifyMean (μ₁ + μ₂) = realifyMean μ₁ + realifyMean μ₂ := by
  exact complexPiEquiv_add n μ₁ μ₂

/-- `realifyMean` preserves vector subtraction. -/
@[simp] lemma realifyMean_sub {n : Type*} (μ₁ μ₂ : n → ℂ) :
    realifyMean (μ₁ - μ₂) = realifyMean μ₁ - realifyMean μ₂ := by
  exact complexPiEquiv_sub n μ₁ μ₂

/-- Realified block matrix
$\begin{pmatrix} \mathrm{Re}(A) & -\mathrm{Im}(A) \\ \mathrm{Im}(A) & \mathrm{Re}(A) \end{pmatrix}$
representing multiplication by $A \in \mathbb{C}^{m \times n}$ on stacked real vectors. -/
def realifyMatrix {m n : Type*} (A : Matrix m n ℂ) : Matrix (m ⊕ m) (n ⊕ n) ℝ :=
  Matrix.fromBlocks (A.map Complex.re) (-(A.map Complex.im)) (A.map Complex.im) (A.map Complex.re)

/-- Definitional block formula for `realifyMatrix`. -/
lemma realifyMatrix_def {m n : Type*} (A : Matrix m n ℂ) :
    realifyMatrix A =
      Matrix.fromBlocks (A.map Complex.re) (-(A.map Complex.im))
        (A.map Complex.im) (A.map Complex.re) := by rfl

/-- Top-left block entry of `realifyMatrix A`. -/
@[simp, grind =] lemma realifyMatrix_apply₁₁ {m n : Type*} (A : Matrix m n ℂ) (i : m) (j : n) :
    realifyMatrix A (Sum.inl i) (Sum.inl j) = (A i j).re := by rfl

/-- Top-right block entry of `realifyMatrix A`. -/
@[simp, grind =] lemma realifyMatrix_apply₁₂ {m n : Type*} (A : Matrix m n ℂ) (i : m) (j : n) :
    realifyMatrix A (Sum.inl i) (Sum.inr j) = -(A i j).im := by rfl

/-- Bottom-left block entry of `realifyMatrix A`. -/
@[simp, grind =] lemma realifyMatrix_apply₂₁ {m n : Type*} (A : Matrix m n ℂ) (i : m) (j : n) :
    realifyMatrix A (Sum.inr i) (Sum.inl j) = (A i j).im := by rfl

/-- Bottom-right block entry of `realifyMatrix A`. -/
@[simp, grind =] lemma realifyMatrix_apply₂₂ {m n : Type*} (A : Matrix m n ℂ) (i : m) (j : n) :
    realifyMatrix A (Sum.inr i) (Sum.inr j) = (A i j).re := by rfl

/-- `realifyMatrix` sends the zero matrix to zero. -/
@[simp] lemma realifyMatrix_zero (m n : Type*) : realifyMatrix (0 : Matrix m n ℂ) = 0 := by
  ext (i | i) (j | j) <;> simp

/-- `realifyMatrix` sends the identity matrix to the identity matrix. -/
@[simp] lemma realifyMatrix_one (n : Type*) [DecidableEq n] :
    realifyMatrix (1 : Matrix n n ℂ) = 1 := by
  ext (i | i) (j | j) <;> simp [Matrix.one_apply, apply_ite Complex.re, apply_ite Complex.im]

/-- `realifyMatrix` preserves matrix addition. -/
@[simp] lemma realifyMatrix_add {m n : Type*} (A B : Matrix m n ℂ) :
    realifyMatrix (A + B) = realifyMatrix A + realifyMatrix B := by
  ext (i | i) (j | j) <;> simp [add_comm]

/-- `realifyMatrix` preserves negation. -/
@[simp] lemma realifyMatrix_neg {m n : Type*} (A : Matrix m n ℂ) :
    realifyMatrix (-A) = -realifyMatrix A := by
  ext (i | i) (j | j) <;> simp

/-- `realifyMatrix` preserves matrix subtraction. -/
@[simp] lemma realifyMatrix_sub {m n : Type*} (A B : Matrix m n ℂ) :
    realifyMatrix (A - B) = realifyMatrix A - realifyMatrix B := by
  rw [sub_eq_add_neg, realifyMatrix_add, realifyMatrix_neg, sub_eq_add_neg]

/-- `realifyMatrix` preserves real scalar multiplication. -/
@[simp] lemma realifyMatrix_smul_real {m n : Type*} (r : ℝ) (A : Matrix m n ℂ) :
    realifyMatrix (r • A) = r • realifyMatrix A := by
  ext (i | i) (j | j) <;> simp

/-- Realified stacked covariance matrix
$\frac{1}{2}\begin{pmatrix} \mathrm{Re}(S) & -\mathrm{Im}(S) \\
\mathrm{Im}(S) & \mathrm{Re}(S) \end{pmatrix}$
associated with a circularly symmetric complex covariance matrix $S$. -/
noncomputable def realifyCovMatrix {n : Type*} (S : Matrix n n ℂ) :
    Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  (1 / 2 : ℝ) • realifyMatrix S

/-- Definitional formula for `realifyCovMatrix`. -/
lemma realifyCovMatrix_def {n : Type*} (S : Matrix n n ℂ) :
    realifyCovMatrix S = (1 / 2 : ℝ) • realifyMatrix S := by rfl

/-- Top-left block entry of `realifyCovMatrix S`. -/
@[simp, grind =] lemma realifyCovMatrix_apply₁₁ {n : Type*} (S : Matrix n n ℂ) (i j : n) :
    realifyCovMatrix S (Sum.inl i) (Sum.inl j) = (1 / 2 : ℝ) * (S i j).re := by rfl

/-- Top-right block entry of `realifyCovMatrix S`. -/
@[simp, grind =] lemma realifyCovMatrix_apply₁₂ {n : Type*} (S : Matrix n n ℂ) (i j : n) :
    realifyCovMatrix S (Sum.inl i) (Sum.inr j) = (1 / 2 : ℝ) * -(S i j).im := by rfl

/-- Bottom-left block entry of `realifyCovMatrix S`. -/
@[simp, grind =] lemma realifyCovMatrix_apply₂₁ {n : Type*} (S : Matrix n n ℂ) (i j : n) :
    realifyCovMatrix S (Sum.inr i) (Sum.inl j) = (1 / 2 : ℝ) * (S i j).im := by rfl

/-- Bottom-right block entry of `realifyCovMatrix S`. -/
@[simp, grind =] lemma realifyCovMatrix_apply₂₂ {n : Type*} (S : Matrix n n ℂ) (i j : n) :
    realifyCovMatrix S (Sum.inr i) (Sum.inr j) = (1 / 2 : ℝ) * (S i j).re := by rfl

/-- `realifyCovMatrix` sends the zero matrix to zero. -/
@[simp] lemma realifyCovMatrix_zero (n : Type*) :
    realifyCovMatrix (0 : Matrix n n ℂ) = 0 := by simp [realifyCovMatrix_def]

/-- Intertwining of complex matrix-vector multiplication with `complexPiEquiv` and
`realifyMatrix`. -/
theorem complexPiEquiv_mulVec {m n : Type*} [Fintype n] (A : Matrix m n ℂ) (z : n → ℂ) :
    complexPiEquiv m (A *ᵥ z) = realifyMatrix A *ᵥ complexPiEquiv n z := by
  rw [realifyMatrix_def, Matrix.fromBlocks_mulVec]
  ext s; rcases s with i | i
  · simp only [complexPiEquiv_apply_inl, Sum.elim_inl, Pi.add_apply, Matrix.mulVec, dotProduct,
      Matrix.map_apply, Matrix.neg_apply, Function.comp_apply, Complex.re_sum, Complex.mul_re,
      ← Finset.sum_add_distrib]
    simp only [complexPiEquiv_apply_inr]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  · simp only [complexPiEquiv_apply_inr, Sum.elim_inr, Pi.add_apply, Matrix.mulVec, dotProduct,
      Matrix.map_apply, Function.comp_apply, Complex.im_sum, Complex.mul_im,
      ← Finset.sum_add_distrib]
    simp only [complexPiEquiv_apply_inl]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- `realifyMatrix` intertwines conjugate transpose with real transpose. -/
theorem realifyMatrix_conjTranspose {m n : Type*} (A : Matrix m n ℂ) :
    realifyMatrix Aᴴ = (realifyMatrix A)ᵀ := by
  rw [realifyMatrix_def, realifyMatrix_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> simp

/-- `realifyMatrix` is multiplicative. -/
theorem realifyMatrix_mul {m n p : Type*} [Fintype n] (A : Matrix m n ℂ) (B : Matrix n p ℂ) :
    realifyMatrix (A * B) = realifyMatrix A * realifyMatrix B := by
  rw [realifyMatrix_def, realifyMatrix_def, realifyMatrix_def, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;>
    simp only [Matrix.neg_apply, Matrix.map_apply, Matrix.mul_apply, Complex.re_sum,
      Complex.im_sum, Complex.mul_re, Complex.mul_im, Matrix.add_apply,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib] <;>
    exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Real symmetry of `realifyCovMatrix S` whenever `S` is Hermitian. -/
theorem isSymm_realifyCovMatrix {n : Type*} {S : Matrix n n ℂ} (hS : S.IsHermitian) :
    (realifyCovMatrix S).IsSymm := by
  rw [Matrix.IsSymm, realifyCovMatrix_def, Matrix.transpose_smul, ← realifyMatrix_conjTranspose,
    hS.eq]

/-- Quadratic-form identity linking `realifyMatrix S` to the real part of the Hermitian form
on `ℂ`. -/
theorem dotProduct_realifyMatrix_mulVec {n : Type*} [Fintype n] (S : Matrix n n ℂ)
    (w : (n ⊕ n) → ℝ) :
    w ⬝ᵥ (realifyMatrix S *ᵥ w) =
      (star ((complexPiEquiv n).symm w) ⬝ᵥ (S *ᵥ (complexPiEquiv n).symm w)).re := by
  let z : n → ℂ := (complexPiEquiv n).symm w
  have hw : complexPiEquiv n z = w := (complexPiEquiv n).apply_symm_apply w
  have hmul : complexPiEquiv n (S *ᵥ z) = realifyMatrix S *ᵥ w := by
    rw [complexPiEquiv_mulVec, hw]
  rw [dotProduct, Fintype.sum_sum_type, dotProduct, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinl : (realifyMatrix S *ᵥ w) (Sum.inl i) = ((S *ᵥ z) i).re :=
    (congrFun hmul (Sum.inl i)).symm
  have hinr : (realifyMatrix S *ᵥ w) (Sum.inr i) = ((S *ᵥ z) i).im :=
    (congrFun hmul (Sum.inr i)).symm
  rw [hinl, hinr]
  simp only [Pi.star_apply, RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    z, complexPiEquiv_symm_apply]; ring

/-- Scaled quadratic-form identity for `realifyCovMatrix S` in terms of the complex Hermitian
quadratic form. -/
theorem two_mul_dotProduct_realifyCovMatrix_mulVec {n : Type*} [Fintype n] (S : Matrix n n ℂ)
    (w : (n ⊕ n) → ℝ) :
    2 * (star w ⬝ᵥ (realifyCovMatrix S *ᵥ w)) =
      (star ((complexPiEquiv n).symm w) ⬝ᵥ (S *ᵥ (complexPiEquiv n).symm w)).re := by
  rw [star_trivial, realifyCovMatrix_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_realifyMatrix_mulVec]; ring

/-- Positive semidefiniteness of `realifyCovMatrix S` whenever `S` is positive semidefinite. -/
theorem posSemidef_realifyCovMatrix {n : Type*} [Finite n] {S : Matrix n n ℂ}
    (hS : S.PosSemidef) : (realifyCovMatrix S).PosSemidef := by
  have := Fintype.ofFinite n
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_realifyCovMatrix hS.isHermitian)) fun w ↦ ?_
  have hquad := two_mul_dotProduct_realifyCovMatrix_mulVec S w
  have hnonneg :
      0 ≤ (star ((complexPiEquiv n).symm w) ⬝ᵥ (S *ᵥ (complexPiEquiv n).symm w)).re :=
    hS.re_dotProduct_nonneg _
  linarith

/-- Congruence equivariance of `realifyCovMatrix` under `A * S * Aᴴ`. -/
theorem realifyCovMatrix_mul_conjTranspose {m n : Type*} [Fintype n]
    (A : Matrix m n ℂ) (S : Matrix n n ℂ) :
    realifyCovMatrix (A * S * Aᴴ) =
      realifyMatrix A * realifyCovMatrix S * (realifyMatrix A)ᵀ := by
  rw [realifyCovMatrix_def, realifyMatrix_mul, realifyMatrix_mul, realifyMatrix_conjTranspose,
    realifyCovMatrix_def]
  ext a b
  simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- Additivity of `realifyCovMatrix`. -/
theorem realifyCovMatrix_add {n : Type*} (S₁ S₂ : Matrix n n ℂ) :
    realifyCovMatrix (S₁ + S₂) = realifyCovMatrix S₁ + realifyCovMatrix S₂ := by
  rw [realifyCovMatrix_def, realifyMatrix_add, smul_add, realifyCovMatrix_def,
    realifyCovMatrix_def]

end ComplexToRealRepresentation

/-! ### Section 2: Circularly symmetric complex Gaussian distribution -/

section CircularComplexGaussian

variable {Ω : Type*} [MeasurableSpace Ω]

private noncomputable def euclideanComplexPiEquiv (n : Type*) :
    EuclideanSpace ℝ (n ⊕ n) ≃ᵐ (n → ℂ) :=
  (MeasurableEquiv.toLp 2 ((n ⊕ n) → ℝ)).symm.trans (complexPiMeasurableEquiv n).symm

/-- Circularly symmetric complex normal distribution $\mathcal{CN}(\mu, S)$ on `n → ℂ`,
defined as the pushforward of `multivariateGaussian` on `EuclideanSpace ℝ (n ⊕ n)` with stacked
real mean `realifyMean μ` and covariance `realifyCovMatrix S`. -/
noncomputable def circularComplexGaussian {n : Type*} [Fintype n] [DecidableEq n]
    (μ : n → ℂ) (S : Matrix n n ℂ) : Measure (n → ℂ) :=
  (multivariateGaussian (WithLp.toLp 2 (realifyMean μ)) (realifyCovMatrix S)).map
    ((MeasurableEquiv.toLp 2 ((n ⊕ n) → ℝ)).symm.trans (complexPiMeasurableEquiv n).symm)

/-- Definitional pushforward formula for `circularComplexGaussian`. -/
lemma circularComplexGaussian_def {n : Type*} [Fintype n] [DecidableEq n]
    (μ : n → ℂ) (S : Matrix n n ℂ) :
    circularComplexGaussian μ S =
      (multivariateGaussian (WithLp.toLp 2 (realifyMean μ)) (realifyCovMatrix S)).map
        ((MeasurableEquiv.toLp 2 ((n ⊕ n) → ℝ)).symm.trans (complexPiMeasurableEquiv n).symm) := by
  rfl

/-- `circularComplexGaussian μ S` is always a probability measure. -/
instance isProbabilityMeasure_circularComplexGaussian {n : Type*} [Fintype n] [DecidableEq n]
    (μ : n → ℂ) (S : Matrix n n ℂ) : IsProbabilityMeasure (circularComplexGaussian μ S) := by
  rw [circularComplexGaussian_def]
  exact (Measure.isProbabilityMeasure_map_iff (MeasurableEquiv.measurable _).aemeasurable).mpr
    inferInstance

/-- Equivalence between `HasLaw X (circularComplexGaussian μ S) P` and `HasLaw` of the stacked
Euclidean vector `fun ω ↦ WithLp.toLp 2 (complexPiEquiv n (X ω))`. -/
theorem hasLaw_circularComplexGaussian_iff_hasLaw_toLp_complexPiEquiv {n : Type*} [Fintype n]
    [DecidableEq n] {P : Measure Ω} {X : Ω → n → ℂ} {μ : n → ℂ} {S : Matrix n n ℂ} :
    HasLaw X (circularComplexGaussian μ S) P ↔
      HasLaw (fun ω ↦ WithLp.toLp 2 (complexPiEquiv n (X ω)))
        (multivariateGaussian (WithLp.toLp 2 (realifyMean μ)) (realifyCovMatrix S)) P := by
  let e : EuclideanSpace ℝ (n ⊕ n) ≃ᵐ (n → ℂ) := euclideanComplexPiEquiv n
  constructor
  · intro hX
    refine ⟨e.symm.measurable.comp_aemeasurable hX.aemeasurable, ?_⟩
    have hcomp : (fun ω ↦ WithLp.toLp 2 (complexPiEquiv n (X ω))) = e.symm ∘ X := rfl
    rw [hcomp,
      ← AEMeasurable.map_map_of_aemeasurable e.symm.measurable.aemeasurable hX.aemeasurable,
      hX.map_eq, circularComplexGaussian_def]
    change ((multivariateGaussian _ _).map e).map e.symm = _
    rw [Measure.map_map e.symm.measurable e.measurable]; simp
  · intro hU
    refine ⟨e.measurable.comp_aemeasurable hU.aemeasurable, ?_⟩
    have hcomp : X = e ∘ (fun ω ↦ WithLp.toLp 2 (complexPiEquiv n (X ω))) := by
      ext ω i; simp [e, euclideanComplexPiEquiv]
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable hU.aemeasurable,
      hU.map_eq, circularComplexGaussian_def]; rfl

/-- If `X` has law `circularComplexGaussian μ S`, then its stacked real representation
`fun ω ↦ complexPiEquiv n (X ω)` has a Gaussian law. -/
theorem hasGaussianLaw_complexPiEquiv {n : Type*} [Fintype n] [DecidableEq n] {P : Measure Ω}
    {X : Ω → n → ℂ} {μ : n → ℂ} {S : Matrix n n ℂ}
    (hX : HasLaw X (circularComplexGaussian μ S) P) :
    HasGaussianLaw (fun ω ↦ complexPiEquiv n (X ω)) P :=
  (hasLaw_circularComplexGaussian_iff_hasLaw_toLp_complexPiEquiv.mp hX).hasGaussianLaw.map_equiv_fun
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : n ⊕ n ↦ ℝ))

/-- If `X` has law `circularComplexGaussian μ S`, then `X` itself has a Gaussian law as an
`n → ℂ`-valued random vector. -/
theorem hasGaussianLaw_of_hasLaw_circularComplexGaussian {n : Type*} [Fintype n] [DecidableEq n]
    {P : Measure Ω} {X : Ω → n → ℂ} {μ : n → ℂ} {S : Matrix n n ℂ}
    (hX : HasLaw X (circularComplexGaussian μ S) P) : HasGaussianLaw X P := by
  have hcomp : X = fun ω ↦ (complexPiContinuousLinearEquiv n).symm (complexPiEquiv n (X ω)) := by
    ext ω i; exact (Complex.eta (X ω i)).symm
  rw [hcomp]; exact (hasGaussianLaw_complexPiEquiv hX).map_equiv_fun _

private lemma hasGaussianLaw_add_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {P : Measure Ω} {Z : Ω → E}
    (hZ : HasGaussianLaw Z P) (c : E) : HasGaussianLaw (fun ω ↦ Z ω + c) P := by
  have hmeas : Measurable (fun x : E ↦ x + c) := by fun_prop
  refine ⟨hmeas.comp_aemeasurable hZ.aemeasurable, ?_⟩
  have hcomp : (fun ω ↦ Z ω + c) = (fun x ↦ x + c) ∘ Z := rfl
  have : IsGaussian (P.map Z) := hZ.isGaussian_map
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hZ.aemeasurable]
  exact inferInstance

private lemma memLp_re_of_memLp_complex {P : Measure Ω} {f : Ω → ℂ} (hf : MemLp f 2 P) :
    MemLp (fun ω ↦ (f ω).re) 2 P :=
  hf.of_le (Complex.continuous_re.measurable.comp_aemeasurable hf.aemeasurable).aestronglyMeasurable
    (.of_forall fun ω ↦ Complex.abs_re_le_norm (f ω))

private lemma memLp_im_of_memLp_complex {P : Measure Ω} {f : Ω → ℂ} (hf : MemLp f 2 P) :
    MemLp (fun ω ↦ (f ω).im) 2 P :=
  hf.of_le (Complex.continuous_im.measurable.comp_aemeasurable hf.aemeasurable).aestronglyMeasurable
    (.of_forall fun ω ↦ Complex.abs_im_le_norm (f ω))

private lemma memLp_of_hasGaussianLaw_complexPiEquiv {n : Type*} {P : Measure Ω}
    {X : Ω → n → ℂ} (hU : HasGaussianLaw (fun ω ↦ complexPiEquiv n (X ω)) P) (i : n) :
    MemLp (fun ω ↦ X ω i) 2 P := by
  have hre := (hU.eval (Sum.inl i)).memLp_two
  have him := (hU.eval (Sum.inr i)).memLp_two
  have hreC : MemLp (fun ω ↦ ((X ω i).re : ℂ)) 2 P :=
    hre.of_le (Complex.continuous_ofReal.measurable.comp_aemeasurable
      hre.aemeasurable).aestronglyMeasurable (.of_forall fun ω ↦ by simp)
  have himC : MemLp (fun ω ↦ ((X ω i).im : ℂ)) 2 P :=
    him.of_le (Complex.continuous_ofReal.measurable.comp_aemeasurable
      him.aemeasurable).aestronglyMeasurable (.of_forall fun ω ↦ by simp)
  have heq : (fun ω ↦ ((X ω i).re : ℂ) + ((X ω i).im : ℂ) * Complex.I) = fun ω ↦ X ω i :=
    funext fun ω ↦ Complex.re_add_im (X ω i)
  rw [← heq]; exact hreC.add (himC.mul_const Complex.I)

/-- Every coordinate of a `circularComplexGaussian` random vector is square-integrable
(`MemLp 2`). -/
theorem memLp_of_hasLaw_circularComplexGaussian {n : Type*} [Fintype n] [DecidableEq n]
    {P : Measure Ω} {X : Ω → n → ℂ} {μ : n → ℂ} {S : Matrix n n ℂ}
    (hX : HasLaw X (circularComplexGaussian μ S) P) : ∀ i, MemLp (fun ω ↦ X ω i) 2 P :=
  memLp_of_hasGaussianLaw_complexPiEquiv (hasGaussianLaw_complexPiEquiv hX)

private lemma integral_re_eq_re_integral {P : Measure Ω} {f : Ω → ℂ} (hf : Integrable f P) :
    ∫ ω, (f ω).re ∂P = (∫ ω, f ω ∂P).re := by
  simpa using ContinuousLinearMap.integral_comp_comm Complex.reCLM hf

private lemma integral_im_eq_im_integral {P : Measure Ω} {f : Ω → ℂ} (hf : Integrable f P) :
    ∫ ω, (f ω).im ∂P = (∫ ω, f ω ∂P).im := by
  simpa using ContinuousLinearMap.integral_comp_comm Complex.imCLM hf

private lemma integral_complexPiEquiv_eq_realifyMean {n : Type*} [Fintype n] [DecidableEq n]
    {P : Measure Ω} {X : Ω → n → ℂ} {μ : n → ℂ} {S : Matrix n n ℂ}
    (hX : HasLaw X (circularComplexGaussian μ S) P) (s : n ⊕ n) :
    ∫ ω, complexPiEquiv n (X ω) s ∂P = realifyMean μ s := by
  have hW := hasLaw_circularComplexGaussian_iff_hasLaw_toLp_complexPiEquiv.mp hX
  let L : EuclideanSpace ℝ (n ⊕ n) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ⊕ n ↦ ℝ) s).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : n ⊕ n ↦ ℝ)).toContinuousLinearMap
  have hL : (fun ω ↦ complexPiEquiv n (X ω) s) =
      L ∘ (fun ω ↦ WithLp.toLp 2 (complexPiEquiv n (X ω))) := rfl
  rw [hL, hW.integral_comp L.continuous.aestronglyMeasurable,
    L.integral_comp_id_comm IsGaussian.hasGaussianLaw_id.integrable,
    integral_id_multivariateGaussian]; rfl

/-- Mean vector of a `circularComplexGaussian μ S` random vector equals `μ`. -/
theorem cvecMean_of_hasLaw_circularComplexGaussian {n : Type*} [Fintype n] [DecidableEq n]
    {P : Measure Ω} {X : Ω → n → ℂ} {μ : n → ℂ} {S : Matrix n n ℂ}
    (hX : HasLaw X (circularComplexGaussian μ S) P) : cvecMean P X = μ := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hlp := memLp_of_hasLaw_circularComplexGaussian hX
  ext i; rw [cvecMean_apply]
  refine Complex.ext ?_ ?_
  · rw [← integral_re_eq_re_integral ((hlp i).integrable one_le_two)]
    exact integral_complexPiEquiv_eq_realifyMean hX (Sum.inl i)
  · rw [← integral_im_eq_im_integral ((hlp i).integrable one_le_two)]
    exact integral_complexPiEquiv_eq_realifyMean hX (Sum.inr i)

private lemma covariance_complexPiEquiv_eq_realifyCovMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {P : Measure Ω} {X : Ω → n → ℂ} {μ : n → ℂ} {S : Matrix n n ℂ} (hS : S.PosSemidef)
    (hX : HasLaw X (circularComplexGaussian μ S) P) (a b : n ⊕ n) :
    cov[fun ω ↦ complexPiEquiv n (X ω) a, fun ω ↦ complexPiEquiv n (X ω) b; P] =
      realifyCovMatrix S a b := by
  have hW := hasLaw_circularComplexGaussian_iff_hasLaw_toLp_complexPiEquiv.mp hX
  have heval_a : (fun ω ↦ complexPiEquiv n (X ω) a) =
      (fun x : EuclideanSpace ℝ (n ⊕ n) ↦ x a) ∘ (fun ω ↦ WithLp.toLp 2 (complexPiEquiv n (X ω))) :=
    rfl
  have heval_b : (fun ω ↦ complexPiEquiv n (X ω) b) =
      (fun x : EuclideanSpace ℝ (n ⊕ n) ↦ x b) ∘ (fun ω ↦ WithLp.toLp 2 (complexPiEquiv n (X ω))) :=
    rfl
  rw [heval_a, heval_b, hW.covariance_comp (by fun_prop) (by fun_prop),
    covariance_eval_multivariateGaussian (posSemidef_realifyCovMatrix hS) a b]

private lemma integral_centered_clm_mul {n m : Type*} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → n → ℂ} {Y : Ω → m → ℂ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P)
    (L₁ L₂ : ℂ →L[ℝ] ℝ) (i : n) (j : m) :
    ∫ ω, L₁ (X ω i - cvecMean P X i) * L₂ (Y ω j - cvecMean P Y j) ∂P =
      cov[fun ω ↦ L₁ (X ω i), fun ω ↦ L₂ (Y ω j); P] := by
  have h1 : L₁ (cvecMean P X i) = P[fun ω ↦ L₁ (X ω i)] := by
    rw [cvecMean_apply, ← L₁.integral_comp_comm ((hX i).integrable one_le_two)]
  have h2 : L₂ (cvecMean P Y j) = P[fun ω ↦ L₂ (Y ω j)] := by
    rw [cvecMean_apply, ← L₂.integral_comp_comm ((hY j).integrable one_le_two)]
  have hpt : (fun ω ↦ L₁ (X ω i - cvecMean P X i) * L₂ (Y ω j - cvecMean P Y j)) =
      fun ω ↦ (L₁ (X ω i) - P[fun ω ↦ L₁ (X ω i)]) * (L₂ (Y ω j) - P[fun ω ↦ L₂ (Y ω j)]) := by
    ext ω; rw [map_sub, map_sub, h1, h2]
  rw [hpt]; rfl

private lemma integral_centered_complex_mul_star_eq {n m : Type*} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → n → ℂ} {Y : Ω → m → ℂ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P)
    (i : n) (j : m) :
    ∫ ω, (X ω i - cvecMean P X i) * star (Y ω j - cvecMean P Y j) ∂P =
      ⟨cov[fun ω ↦ (X ω i).re, fun ω ↦ (Y ω j).re; P] +
          cov[fun ω ↦ (X ω i).im, fun ω ↦ (Y ω j).im; P],
        cov[fun ω ↦ (X ω i).im, fun ω ↦ (Y ω j).re; P] -
          cov[fun ω ↦ (X ω i).re, fun ω ↦ (Y ω j).im; P]⟩ := by
  have hXcre := memLp_re_of_memLp_complex ((hX i).sub (memLp_const (cvecMean P X i)))
  have hXcim := memLp_im_of_memLp_complex ((hX i).sub (memLp_const (cvecMean P X i)))
  have hYcre := memLp_re_of_memLp_complex ((hY j).sub (memLp_const (cvecMean P Y j)))
  have hYcim := memLp_im_of_memLp_complex ((hY j).sub (memLp_const (cvecMean P Y j)))
  have hint_prod :
      Integrable (fun ω ↦ (X ω i - cvecMean P X i) * star (Y ω j - cvecMean P Y j)) P :=
    ((hX i).sub (memLp_const (cvecMean P X i))).integrable_mul
      ((hY j).sub (memLp_const (cvecMean P Y j))).star
  have h1 : Integrable (fun ω ↦ (X ω i - cvecMean P X i).re * (Y ω j - cvecMean P Y j).re) P :=
    hXcre.integrable_mul hYcre
  have h2 : Integrable (fun ω ↦ (X ω i - cvecMean P X i).im * (Y ω j - cvecMean P Y j).im) P :=
    hXcim.integrable_mul hYcim
  have h3 : Integrable (fun ω ↦ (X ω i - cvecMean P X i).im * (Y ω j - cvecMean P Y j).re) P :=
    hXcim.integrable_mul hYcre
  have h4 : Integrable (fun ω ↦ (X ω i - cvecMean P X i).re * (Y ω j - cvecMean P Y j).im) P :=
    hXcre.integrable_mul hYcim
  refine Complex.ext ?_ ?_
  · rw [← integral_re_eq_re_integral hint_prod]
    have hpt : (fun ω ↦ ((X ω i - cvecMean P X i) * star (Y ω j - cvecMean P Y j)).re) =
        fun ω ↦ (X ω i - cvecMean P X i).re * (Y ω j - cvecMean P Y j).re +
          (X ω i - cvecMean P X i).im * (Y ω j - cvecMean P Y j).im := by
      ext ω; simp [RCLike.star_def, Complex.mul_re]; ring
    rw [hpt, integral_add h1 h2]
    exact congrArg₂ (· + ·) (integral_centered_clm_mul hX hY Complex.reCLM Complex.reCLM i j)
      (integral_centered_clm_mul hX hY Complex.imCLM Complex.imCLM i j)
  · rw [← integral_im_eq_im_integral hint_prod]
    have hpt : (fun ω ↦ ((X ω i - cvecMean P X i) * star (Y ω j - cvecMean P Y j)).im) =
        fun ω ↦ (X ω i - cvecMean P X i).im * (Y ω j - cvecMean P Y j).re -
          (X ω i - cvecMean P X i).re * (Y ω j - cvecMean P Y j).im := by
      ext ω; simp [RCLike.star_def, Complex.mul_im]; ring
    rw [hpt, integral_sub h3 h4]
    exact congrArg₂ (· - ·) (integral_centered_clm_mul hX hY Complex.imCLM Complex.reCLM i j)
      (integral_centered_clm_mul hX hY Complex.reCLM Complex.imCLM i j)

private lemma integral_centered_complex_mul_eq {n m : Type*} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → n → ℂ} {Y : Ω → m → ℂ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P)
    (i : n) (j : m) :
    ∫ ω, (X ω i - cvecMean P X i) * (Y ω j - cvecMean P Y j) ∂P =
      ⟨cov[fun ω ↦ (X ω i).re, fun ω ↦ (Y ω j).re; P] -
          cov[fun ω ↦ (X ω i).im, fun ω ↦ (Y ω j).im; P],
        cov[fun ω ↦ (X ω i).im, fun ω ↦ (Y ω j).re; P] +
          cov[fun ω ↦ (X ω i).re, fun ω ↦ (Y ω j).im; P]⟩ := by
  let Y' : Ω → m → ℂ := fun ω k ↦ star (Y ω k)
  have hY' : ∀ k, MemLp (fun ω ↦ Y' ω k) 2 P := fun k ↦ (hY k).star
  have hmean' : cvecMean P Y' j = star (cvecMean P Y j) := by
    refine Complex.ext ?_ ?_
    · rw [cvecMean_apply, ← integral_re_eq_re_integral ((hY' j).integrable one_le_two),
        RCLike.star_def, Complex.conj_re, cvecMean_apply,
        ← integral_re_eq_re_integral ((hY j).integrable one_le_two)]; simp [Y']
    · rw [cvecMean_apply, ← integral_im_eq_im_integral ((hY' j).integrable one_le_two),
        RCLike.star_def, Complex.conj_im, cvecMean_apply,
        ← integral_im_eq_im_integral ((hY j).integrable one_le_two), ← integral_neg]; simp [Y']
  have heq : (fun ω ↦ (X ω i - cvecMean P X i) * (Y ω j - cvecMean P Y j)) =
      fun ω ↦ (X ω i - cvecMean P X i) * star (Y' ω j - cvecMean P Y' j) := by
    ext ω; dsimp only [Y']; rw [hmean', ← star_sub, star_star]
  rw [heq, integral_centered_complex_mul_star_eq hX hY' i j]
  have him_fn : (fun ω ↦ (Y' ω j).im) = -(fun ω ↦ (Y ω j).im) := by ext ω; simp [Y']
  have hre_fn : (fun ω ↦ (Y' ω j).re) = (fun ω ↦ (Y ω j).re) := by ext ω; simp [Y']
  rw [hre_fn, him_fn, covariance_neg_right, covariance_neg_right]
  refine Complex.ext ?_ ?_ <;> simp [sub_eq_add_neg]

/-- Real $2 \times 2$ covariance block of $(\mathrm{Re}\,X_i, \mathrm{Im}\,X_i)$ and
$(\mathrm{Re}\,Y_j, \mathrm{Im}\,Y_j)$ when their complex cross-covariance entry equals `c` and
their pseudo-cross-covariance vanishes. -/
theorem real_cov_quadrants_of_complex_eq {n m : Type*} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → n → ℂ} {Y : Ω → m → ℂ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P)
    (i : n) (j : m) (c : ℂ)
    (hcov : ∫ ω, (X ω i - cvecMean P X i) * star (Y ω j - cvecMean P Y j) ∂P = c)
    (hpseudo : ∫ ω, (X ω i - cvecMean P X i) * (Y ω j - cvecMean P Y j) ∂P = 0) :
    cov[fun ω ↦ (X ω i).re, fun ω ↦ (Y ω j).re; P] = (1 / 2 : ℝ) * c.re ∧
    cov[fun ω ↦ (X ω i).re, fun ω ↦ (Y ω j).im; P] = (1 / 2 : ℝ) * -c.im ∧
    cov[fun ω ↦ (X ω i).im, fun ω ↦ (Y ω j).re; P] = (1 / 2 : ℝ) * c.im ∧
    cov[fun ω ↦ (X ω i).im, fun ω ↦ (Y ω j).im; P] = (1 / 2 : ℝ) * c.re := by
  have hc_re := congrArg Complex.re hcov
  have hc_im := congrArg Complex.im hcov
  have hp_re := congrArg Complex.re hpseudo
  have hp_im := congrArg Complex.im hpseudo
  rw [integral_centered_complex_mul_star_eq hX hY i j] at hc_re hc_im
  rw [integral_centered_complex_mul_eq hX hY i j] at hp_re hp_im
  simp only [Complex.zero_re] at hp_re; simp only [Complex.zero_im] at hp_im
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma covariance_complexPiEquiv_quadrants {n : Type*} [Fintype n] [DecidableEq n]
    {P : Measure Ω} {X : Ω → n → ℂ} {μ : n → ℂ} {S : Matrix n n ℂ} (hS : S.PosSemidef)
    (hX : HasLaw X (circularComplexGaussian μ S) P) (i j : n) :
    cov[fun ω ↦ (X ω i).re, fun ω ↦ (X ω j).re; P] = (1 / 2 : ℝ) * (S i j).re ∧
    cov[fun ω ↦ (X ω i).re, fun ω ↦ (X ω j).im; P] = (1 / 2 : ℝ) * -(S i j).im ∧
    cov[fun ω ↦ (X ω i).im, fun ω ↦ (X ω j).re; P] = (1 / 2 : ℝ) * (S i j).im ∧
    cov[fun ω ↦ (X ω i).im, fun ω ↦ (X ω j).im; P] = (1 / 2 : ℝ) * (S i j).re :=
  ⟨covariance_complexPiEquiv_eq_realifyCovMatrix hS hX (Sum.inl i) (Sum.inl j),
   covariance_complexPiEquiv_eq_realifyCovMatrix hS hX (Sum.inl i) (Sum.inr j),
   covariance_complexPiEquiv_eq_realifyCovMatrix hS hX (Sum.inr i) (Sum.inl j),
   covariance_complexPiEquiv_eq_realifyCovMatrix hS hX (Sum.inr i) (Sum.inr j)⟩

/-- Hermitian covariance matrix of a `circularComplexGaussian μ S` random vector equals `S`
when `S.PosSemidef`. -/
theorem cvecCov_of_hasLaw_circularComplexGaussian {n : Type*} [Fintype n] [DecidableEq n]
    {P : Measure Ω} {X : Ω → n → ℂ} {μ : n → ℂ} {S : Matrix n n ℂ} (hS : S.PosSemidef)
    (hX : HasLaw X (circularComplexGaussian μ S) P) : cvecCov P X = S := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hlp := memLp_of_hasLaw_circularComplexGaussian hX
  ext i j
  obtain ⟨h11, h12, h21, h22⟩ := covariance_complexPiEquiv_quadrants hS hX i j
  rw [cvecCov_apply, integral_centered_complex_mul_star_eq hlp hlp i j]
  refine Complex.ext ?_ ?_
  · simp only [h11, h22]; ring
  · simp only [h21, h12]; ring

/-- Vanishing pseudo-covariance of a circularly symmetric complex Gaussian vector:
$\int_\Omega (X_i - \mu_i)(X_j - \mu_j)\,dP = 0$. -/
theorem pseudoCov_of_hasLaw_circularComplexGaussian {n : Type*} [Fintype n] [DecidableEq n]
    {P : Measure Ω} {X : Ω → n → ℂ} {μ : n → ℂ} {S : Matrix n n ℂ} (hS : S.PosSemidef)
    (hX : HasLaw X (circularComplexGaussian μ S) P) (i j : n) :
    ∫ ω, (X ω i - μ i) * (X ω j - μ j) ∂P = 0 := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hlp := memLp_of_hasLaw_circularComplexGaussian hX
  obtain ⟨h11, h12, h21, h22⟩ := covariance_complexPiEquiv_quadrants hS hX i j
  rw [← cvecMean_of_hasLaw_circularComplexGaussian hX, integral_centered_complex_mul_eq hlp hlp i j]
  refine Complex.ext ?_ ?_
  · simp only [Complex.zero_re, h11, h22]; ring
  · simp only [Complex.zero_im, h21, h12]; ring

/-- Second-order Gaussian characterization of `circularComplexGaussian`: when `S.PosSemidef`,
`Z` has law `circularComplexGaussian μ S` if and only if its realification is Gaussian with
mean `μ`, Hermitian covariance `S`, and zero pseudo-covariance. -/
theorem hasLaw_circularComplexGaussian_iff {n : Type*} [Fintype n] [DecidableEq n]
    {P : Measure Ω} {Z : Ω → n → ℂ} {μ : n → ℂ} {S : Matrix n n ℂ} (hS : S.PosSemidef) :
    HasLaw Z (circularComplexGaussian μ S) P ↔
      HasGaussianLaw (fun ω ↦ complexPiEquiv n (Z ω)) P ∧
        cvecMean P Z = μ ∧
        cvecCov P Z = S ∧
        ∀ i j, ∫ ω, (Z ω i - μ i) * (Z ω j - μ j) ∂P = 0 := by
  refine ⟨fun hZ ↦ ⟨hasGaussianLaw_complexPiEquiv hZ,
      cvecMean_of_hasLaw_circularComplexGaussian hZ,
      cvecCov_of_hasLaw_circularComplexGaussian hS hZ,
      pseudoCov_of_hasLaw_circularComplexGaussian hS hZ⟩, ?_⟩
  rintro ⟨hU, hmean, hcov, hpseudo⟩
  have : IsProbabilityMeasure P := hU.isProbabilityMeasure
  have hlp : ∀ i, MemLp (fun ω ↦ Z ω i) 2 P := memLp_of_hasGaussianLaw_complexPiEquiv hU
  let W : Ω → EuclideanSpace ℝ (n ⊕ n) := fun ω ↦ WithLp.toLp 2 (complexPiEquiv n (Z ω))
  have hW_gauss : HasGaussianLaw W P :=
    hU.map_equiv_fun (PiLp.continuousLinearEquiv 2 ℝ (fun _ : n ⊕ n ↦ ℝ)).symm
  have : IsGaussian (P.map W) := hW_gauss.isGaussian_map
  have hmean_real : ∀ s : n ⊕ n, ∫ ω, complexPiEquiv n (Z ω) s ∂P = realifyMean μ s := by
    intro s; rcases s with i | i
    · simp only [complexPiEquiv_apply_inl, realifyMean_apply_inl]
      rw [integral_re_eq_re_integral ((hlp i).integrable one_le_two), ← cvecMean_apply, hmean]
    · simp only [complexPiEquiv_apply_inr, realifyMean_apply_inr]
      rw [integral_im_eq_im_integral ((hlp i).integrable one_le_two), ← cvecMean_apply, hmean]
  have hcov_real : ∀ a b : n ⊕ n,
      cov[fun ω ↦ complexPiEquiv n (Z ω) a, fun ω ↦ complexPiEquiv n (Z ω) b; P] =
        realifyCovMatrix S a b := by
    intro a b
    have hq := fun (i j : n) ↦ real_cov_quadrants_of_complex_eq hlp hlp i j (S i j)
      (by rw [← cvecCov_apply, hcov]) (by rw [hmean]; exact hpseudo i j)
    rcases a with i | i <;> rcases b with j | j
    · exact (hq i j).1
    · exact (hq i j).2.1
    · exact (hq i j).2.2.1
    · exact (hq i j).2.2.2
  have hmap_eq : P.map W =
      multivariateGaussian (WithLp.toLp 2 (realifyMean μ)) (realifyCovMatrix S) := by
    apply IsGaussian.ext
    · rw [integral_map hW_gauss.aemeasurable aestronglyMeasurable_id]
      change (∫ ω, W ω ∂P) = ∫ x, x ∂multivariateGaussian _ _
      rw [integral_id_multivariateGaussian]; ext s
      let L : EuclideanSpace ℝ (n ⊕ n) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ⊕ n ↦ ℝ) s).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : n ⊕ n ↦ ℝ)).toContinuousLinearMap
      change L (∫ ω, W ω ∂P) = realifyMean μ s
      rw [← L.integral_comp_comm hW_gauss.integrable]; exact hmean_real s
    · rw [← ContinuousLinearMap.toBilinForm_inj]
      refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun (n ⊕ n) ℝ).toBasis
        fun a b ↦ ?_
      rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
        covarianceBilin_apply_eq_cov, covariance_map]
      · have hcomp_a : (fun u : EuclideanSpace ℝ (n ⊕ n) ↦
            ⟪(EuclideanSpace.basisFun (n ⊕ n) ℝ).toBasis a, u⟫) ∘ W =
            fun ω ↦ complexPiEquiv n (Z ω) a := by ext ω; simp [W, PiLp.inner_apply]
        have hcomp_b : (fun u : EuclideanSpace ℝ (n ⊕ n) ↦
            ⟪(EuclideanSpace.basisFun (n ⊕ n) ℝ).toBasis b, u⟫) ∘ W =
            fun ω ↦ complexPiEquiv n (Z ω) b := by ext ω; simp [W, PiLp.inner_apply]
        rw [hcomp_a, hcomp_b, hcov_real a b,
          covarianceBilin_multivariateGaussian (posSemidef_realifyCovMatrix hS)]; simp
      any_goals exact Measurable.aestronglyMeasurable (by fun_prop)
      · exact hW_gauss.aemeasurable
      · exact IsGaussian.hasGaussianLaw_id.memLp_two
  rw [hasLaw_circularComplexGaussian_iff_hasLaw_toLp_complexPiEquiv]
  exact ⟨hW_gauss.aemeasurable, hmap_eq⟩

/-- Degenerate zero circularly symmetric complex Gaussian law on a probability space. -/
theorem hasLaw_zero_circularComplexGaussian {n : Type*} [Fintype n] [DecidableEq n]
    {P : Measure Ω} [IsProbabilityMeasure P] :
    HasLaw (0 : Ω → n → ℂ) (circularComplexGaussian 0 0) P := by
  rw [hasLaw_circularComplexGaussian_iff Matrix.PosSemidef.zero]
  refine ⟨?_, cvecMean_zero P, cvecCov_zero P, fun i j ↦ by simp⟩
  have hdirac : HasLaw (fun _ : Ω ↦ (0 : (n ⊕ n) → ℝ)) (.dirac 0) P :=
    hasLaw_dirac_of_ae_eq (.of_forall fun _ ↦ rfl)
  have heq : (fun ω : Ω ↦ complexPiEquiv n ((0 : Ω → n → ℂ) ω)) = fun _ ↦ 0 :=
    funext fun _ ↦ complexPiEquiv_zero n
  rw [heq]; exact hdirac.hasGaussianLaw

private lemma integral_finset_sum_mul_eq_zero {ι : Type*} (s : Finset ι) {P : Measure Ω}
    (c : ι → ℂ) (f : ι → Ω → ℂ) (hint : ∀ k ∈ s, Integrable (f k) P)
    (h0 : ∀ k ∈ s, ∫ ω, f k ω ∂P = 0) :
    ∫ ω, (∑ k ∈ s, c k * f k ω) ∂P = 0 := by
  rw [integral_finsetSum s fun k hk ↦ (hint k hk).const_mul (c k)]
  exact Finset.sum_eq_zero fun k hk ↦ by rw [integral_const_mul, h0 k hk, mul_zero]

private lemma integral_sum_mul_eq_zero {ι : Type*} (s : Finset ι) {P : Measure Ω}
    (a : ι → ℂ) (f : ι → Ω → ℂ) (g : Ω → ℂ)
    (hint : ∀ k ∈ s, Integrable (fun ω ↦ f k ω * g ω) P)
    (h0 : ∀ k ∈ s, ∫ ω, f k ω * g ω ∂P = 0) :
    ∫ ω, (∑ k ∈ s, a k * f k ω) * g ω ∂P = 0 := by
  have hpt : (fun ω ↦ (∑ k ∈ s, a k * f k ω) * g ω) = fun ω ↦ ∑ k ∈ s, a k * (f k ω * g ω) := by
    ext ω; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _
  rw [hpt]; exact integral_finset_sum_mul_eq_zero s a _ hint h0

private lemma integral_mul_sum_eq_zero {κ : Type*} (t : Finset κ) {P : Measure Ω}
    (b : κ → ℂ) (f : Ω → ℂ) (g : κ → Ω → ℂ)
    (hint : ∀ l ∈ t, Integrable (fun ω ↦ f ω * g l ω) P)
    (h0 : ∀ l ∈ t, ∫ ω, f ω * g l ω ∂P = 0) :
    ∫ ω, f ω * (∑ l ∈ t, b l * g l ω) ∂P = 0 := by
  have hpt : (fun ω ↦ f ω * (∑ l ∈ t, b l * g l ω)) = fun ω ↦ ∑ l ∈ t, b l * (f ω * g l ω) := by
    ext ω; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hpt]; exact integral_finset_sum_mul_eq_zero t b _ hint h0

private lemma integrable_sum_mul {ι : Type*} (s : Finset ι) {P : Measure Ω}
    (a : ι → ℂ) (f : ι → Ω → ℂ) (g : Ω → ℂ)
    (hint : ∀ k ∈ s, Integrable (fun ω ↦ f k ω * g ω) P) :
    Integrable (fun ω ↦ (∑ k ∈ s, a k * f k ω) * g ω) P := by
  have hpt : (fun ω ↦ (∑ k ∈ s, a k * f k ω) * g ω) = fun ω ↦ ∑ k ∈ s, a k * (f k ω * g ω) := by
    ext ω; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _
  rw [hpt]; exact integrable_finsetSum s fun k hk ↦ (hint k hk).const_mul (a k)

private lemma integrable_mul_sum {κ : Type*} (t : Finset κ) {P : Measure Ω}
    (b : κ → ℂ) (f : Ω → ℂ) (g : κ → Ω → ℂ)
    (hint : ∀ l ∈ t, Integrable (fun ω ↦ f ω * g l ω) P) :
    Integrable (fun ω ↦ f ω * (∑ l ∈ t, b l * g l ω)) P := by
  have hpt : (fun ω ↦ f ω * (∑ l ∈ t, b l * g l ω)) = fun ω ↦ ∑ l ∈ t, b l * (f ω * g l ω) := by
    ext ω; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hpt]; exact integrable_finsetSum t fun l hl ↦ (hint l hl).const_mul (b l)

private lemma integrable_sum_mul_sum {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    {P : Measure Ω} (a : ι → ℂ) (b : κ → ℂ) (f : ι → Ω → ℂ) (g : κ → Ω → ℂ)
    (hint : ∀ k ∈ s, ∀ l ∈ t, Integrable (fun ω ↦ f k ω * g l ω) P) :
    Integrable (fun ω ↦ (∑ k ∈ s, a k * f k ω) * (∑ l ∈ t, b l * g l ω)) P :=
  integrable_sum_mul s a _ _ fun k hk ↦
    integrable_mul_sum t b _ _ fun l hl ↦ hint k hk l hl

private lemma integral_sum_mul_sum_eq_zero {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    {P : Measure Ω} (a : ι → ℂ) (b : κ → ℂ) (f : ι → Ω → ℂ) (g : κ → Ω → ℂ)
    (hint : ∀ k ∈ s, ∀ l ∈ t, Integrable (fun ω ↦ f k ω * g l ω) P)
    (h0 : ∀ k ∈ s, ∀ l ∈ t, ∫ ω, f k ω * g l ω ∂P = 0) :
    ∫ ω, (∑ k ∈ s, a k * f k ω) * (∑ l ∈ t, b l * g l ω) ∂P = 0 :=
  integral_sum_mul_eq_zero s a _ _
    (fun k hk ↦ integrable_mul_sum t b _ _ fun l hl ↦ hint k hk l hl)
    (fun k hk ↦ integral_mul_sum_eq_zero t b _ _ (fun l hl ↦ hint k hk l hl)
      (fun l hl ↦ h0 k hk l hl))

/-- **Complex affine closure**: if $X \sim \mathcal{CN}(\mu, S)$ with $S \succeq 0$, then
$A X + b \sim \mathcal{CN}(A \mu + b, A S A^\mathrm{H})$. -/
theorem hasLaw_affine_circularComplexGaussian {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {P : Measure Ω} {X : Ω → n → ℂ} {μ : n → ℂ} {S : Matrix n n ℂ}
    (hS : S.PosSemidef) (hX : HasLaw X (circularComplexGaussian μ S) P)
    (A : Matrix m n ℂ) (b : m → ℂ) :
    HasLaw (fun ω ↦ A *ᵥ X ω + b) (circularComplexGaussian (A *ᵥ μ + b) (A * S * Aᴴ)) P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hlp := memLp_of_hasLaw_circularComplexGaussian hX
  have hint : ∀ i, Integrable (fun ω ↦ X ω i) P := fun i ↦ (hlp i).integrable one_le_two
  rw [hasLaw_circularComplexGaussian_iff (hS.mul_mul_conjTranspose_same A)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · let L : ((n ⊕ n) → ℝ) →L[ℝ] ((m ⊕ m) → ℝ) :=
      (Matrix.mulVecLin (realifyMatrix A)).toContinuousLinearMap
    have heq : (fun ω ↦ complexPiEquiv m (A *ᵥ X ω + b)) =
        fun ω ↦ L (complexPiEquiv n (X ω)) + complexPiEquiv m b := by
      ext ω s; simp [L, complexPiEquiv_add, complexPiEquiv_mulVec]
    rw [heq]; exact hasGaussianLaw_add_const ((hasGaussianLaw_complexPiEquiv hX).map_fun L) _
  · rw [cvecMean_affine A b hint, cvecMean_of_hasLaw_circularComplexGaussian hX]
  · rw [cvecCov_affine A b hlp, cvecCov_of_hasLaw_circularComplexGaussian hS hX]
  · intro i j
    have hdiff : ∀ (r : m) ω, (A *ᵥ X ω + b) r - (A *ᵥ μ + b) r = ∑ k : n, A r k * (X ω k - μ k) :=
      fun r ω ↦ by simp [Matrix.mulVec, dotProduct, Finset.sum_sub_distrib, mul_sub]
    have hpt : (fun ω ↦ ((A *ᵥ X ω + b) i - (A *ᵥ μ + b) i) * ((A *ᵥ X ω + b) j - (A *ᵥ μ + b) j)) =
        fun ω ↦ (∑ k : n, A i k * (X ω k - μ k)) * (∑ l : n, A j l * (X ω l - μ l)) := by
      ext ω; rw [hdiff i ω, hdiff j ω]
    rw [hpt]
    exact integral_sum_mul_sum_eq_zero Finset.univ Finset.univ _ _ _ _
      (fun k _ l _ ↦ ((hlp k).sub (memLp_const (μ k))).integrable_mul
        ((hlp l).sub (memLp_const (μ l))))
      (fun k _ l _ ↦ pseudoCov_of_hasLaw_circularComplexGaussian hS hX k l)

/-- **Complex linear closure**: if $X \sim \mathcal{CN}(\mu, S)$ with $S \succeq 0$, then
$A X \sim \mathcal{CN}(A \mu, A S A^\mathrm{H})$. -/
theorem hasLaw_mulVec_circularComplexGaussian {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {P : Measure Ω} {X : Ω → n → ℂ} {μ : n → ℂ} {S : Matrix n n ℂ}
    (hS : S.PosSemidef) (hX : HasLaw X (circularComplexGaussian μ S) P) (A : Matrix m n ℂ) :
    HasLaw (fun ω ↦ A *ᵥ X ω) (circularComplexGaussian (A *ᵥ μ) (A * S * Aᴴ)) P := by
  simpa using hasLaw_affine_circularComplexGaussian hS hX A 0

/-- **Independent sum closure**: if $X \sim \mathcal{CN}(\mu_1, S_1)$ and
$Y \sim \mathcal{CN}(\mu_2, S_2)$ are independent with $S_1, S_2 \succeq 0$, then
$X + Y \sim \mathcal{CN}(\mu_1 + \mu_2, S_1 + S_2)$. -/
theorem hasLaw_add_circularComplexGaussian_of_indepFun {n : Type*} [Fintype n] [DecidableEq n]
    {P : Measure Ω} {X Y : Ω → n → ℂ} {μ₁ μ₂ : n → ℂ} {S₁ S₂ : Matrix n n ℂ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (hX : HasLaw X (circularComplexGaussian μ₁ S₁) P)
    (hY : HasLaw Y (circularComplexGaussian μ₂ S₂) P) (hXY : X ⟂ᵢ[P] Y) :
    HasLaw (fun ω ↦ X ω + Y ω) (circularComplexGaussian (μ₁ + μ₂) (S₁ + S₂)) P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hXlp := memLp_of_hasLaw_circularComplexGaussian hX
  have hYlp := memLp_of_hasLaw_circularComplexGaussian hY
  have hXint : ∀ i, Integrable (fun ω ↦ X ω i) P := fun i ↦ (hXlp i).integrable one_le_two
  have hYint : ∀ i, Integrable (fun ω ↦ Y ω i) P := fun i ↦ (hYlp i).integrable one_le_two
  have hXmean := cvecMean_of_hasLaw_circularComplexGaussian hX
  have hYmean := cvecMean_of_hasLaw_circularComplexGaussian hY
  rw [hasLaw_circularComplexGaussian_iff (hS₁.add hS₂)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hUXY : (fun ω ↦ complexPiEquiv n (X ω)) ⟂ᵢ[P] (fun ω ↦ complexPiEquiv n (Y ω)) :=
      hXY.comp (complexPiMeasurableEquiv n).measurable (complexPiMeasurableEquiv n).measurable
    have heq : (fun ω ↦ complexPiEquiv n (X ω + Y ω)) =
        fun ω ↦ complexPiEquiv n (X ω) + complexPiEquiv n (Y ω) :=
      funext fun ω ↦ complexPiEquiv_add n (X ω) (Y ω)
    rw [heq]; exact (hUXY.hasGaussianLaw (hasGaussianLaw_complexPiEquiv hX)
      (hasGaussianLaw_complexPiEquiv hY)).fun_add
  · rw [cvecMean_add hXint hYint, hXmean, hYmean]
  · rw [cvecCov_add_of_isCVecUncorrelated hXlp hYlp
        (PaperLib.ProbabilityTheory.IndepFun.isCVecUncorrelated hXY hXlp hYlp),
      cvecCov_of_hasLaw_circularComplexGaussian hS₁ hX,
      cvecCov_of_hasLaw_circularComplexGaussian hS₂ hY]
  · intro i j
    let AX : Ω → ℂ := fun ω ↦ X ω i - μ₁ i
    let BX : Ω → ℂ := fun ω ↦ X ω j - μ₁ j
    let AY : Ω → ℂ := fun ω ↦ Y ω i - μ₂ i
    let BY : Ω → ℂ := fun ω ↦ Y ω j - μ₂ j
    have hAX : MemLp AX 2 P := (hXlp i).sub (memLp_const (μ₁ i))
    have hBX : MemLp BX 2 P := (hXlp j).sub (memLp_const (μ₁ j))
    have hAY : MemLp AY 2 P := (hYlp i).sub (memLp_const (μ₂ i))
    have hBY : MemLp BY 2 P := (hYlp j).sub (memLp_const (μ₂ j))
    have hint1 : Integrable (fun ω ↦ AX ω * BX ω) P := hAX.integrable_mul hBX
    have hint2 : Integrable (fun ω ↦ AX ω * BY ω) P := hAX.integrable_mul hBY
    have hint3 : Integrable (fun ω ↦ AY ω * BX ω) P := hAY.integrable_mul hBX
    have hint4 : Integrable (fun ω ↦ AY ω * BY ω) P := hAY.integrable_mul hBY
    have hint12 : Integrable (fun ω ↦ AX ω * BX ω + AX ω * BY ω) P := hint1.add hint2
    have hint123 : Integrable (fun ω ↦ AX ω * BX ω + AX ω * BY ω + AY ω * BX ω) P :=
      hint12.add hint3
    have hpt : (fun ω ↦ ((X ω + Y ω) i - (μ₁ + μ₂) i) * ((X ω + Y ω) j - (μ₁ + μ₂) j)) =
        fun ω ↦ AX ω * BX ω + AX ω * BY ω + AY ω * BX ω + AY ω * BY ω := by
      ext ω; simp only [Pi.add_apply, AX, BX, AY, BY]; ring
    have hind_AX_BY : AX ⟂ᵢ[P] BY :=
      hXY.comp ((measurable_sub_const (μ₁ i)).comp (measurable_pi_apply i))
        ((measurable_sub_const (μ₂ j)).comp (measurable_pi_apply j))
    have hind_AY_BX : AY ⟂ᵢ[P] BX :=
      (hXY.symm).comp ((measurable_sub_const (μ₂ i)).comp (measurable_pi_apply i))
        ((measurable_sub_const (μ₁ j)).comp (measurable_pi_apply j))
    have hAX_mean0 : ∫ ω, AX ω ∂P = 0 := by
      simp only [AX]
      rw [integral_sub (hXint i) (integrable_const _), integral_const, probReal_univ, one_smul,
        ← cvecMean_apply, hXmean, sub_self]
    have hAY_mean0 : ∫ ω, AY ω ∂P = 0 := by
      simp only [AY]
      rw [integral_sub (hYint i) (integrable_const _), integral_const, probReal_univ, one_smul,
        ← cvecMean_apply, hYmean, sub_self]
    rw [hpt, integral_add hint123 hint4, integral_add hint12 hint3, integral_add hint1 hint2,
      pseudoCov_of_hasLaw_circularComplexGaussian hS₁ hX i j,
      pseudoCov_of_hasLaw_circularComplexGaussian hS₂ hY i j,
      hind_AX_BY.integral_fun_mul_eq_mul_integral hAX.aestronglyMeasurable hBY.aestronglyMeasurable,
      hind_AY_BX.integral_fun_mul_eq_mul_integral hAY.aestronglyMeasurable hBX.aestronglyMeasurable,
      hAX_mean0, hAY_mean0]; simp

/-- Finite sum of mutually independent circularly symmetric complex Gaussian vectors is
circularly symmetric complex Gaussian with summed means and covariances. -/
theorem hasLaw_finsetSum_circularComplexGaussian_of_iIndepFun {n ι : Type*} [Fintype n]
    [DecidableEq n] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → n → ℂ} {μ : ι → n → ℂ} {S : ι → Matrix n n ℂ}
    (hS : ∀ t, (S t).PosSemidef)
    (hX_law : ∀ t, HasLaw (X t) (circularComplexGaussian (μ t) (S t)) P)
    (hX_indep : iIndepFun X P) (s : Finset ι) :
    HasLaw (fun ω ↦ ∑ t ∈ s, X t ω)
      (circularComplexGaussian (∑ t ∈ s, μ t) (∑ t ∈ s, S t)) P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun _ : Ω ↦ (0 : n → ℂ)) = 0 := rfl
    simpa [h0] using hasLaw_zero_circularComplexGaussian (P := P) (n := n)
  | @insert a s ha ih =>
    have hsum_fn : (∑ t ∈ s, X t) = fun ω ↦ ∑ t ∈ s, X t ω := by ext ω; simp
    have hind : (X a) ⟂ᵢ[P] (fun ω ↦ ∑ t ∈ s, X t ω) := by
      rw [← hsum_fn]
      exact (hX_indep.indepFun_finsetSum_of_notMem₀ (fun t ↦ (hX_law t).aemeasurable) ha).symm
    have hpsd_s : (∑ t ∈ s, S t).PosSemidef := Matrix.posSemidef_sum s fun t _ ↦ hS t
    have heq : (fun ω ↦ ∑ t ∈ insert a s, X t ω) = fun ω ↦ X a ω + ∑ t ∈ s, X t ω := by
      ext ω; rw [Finset.sum_insert ha]
    rw [heq, Finset.sum_insert ha, Finset.sum_insert ha]
    exact hasLaw_add_circularComplexGaussian_of_indepFun (hS a) hpsd_s (hX_law a) ih hind

/-- Unit-norm deterministic linear combination of independent isotropic `circularComplexGaussian`
columns has law `circularComplexGaussian 0 (σ2 • 1)`. -/
theorem hasLaw_sum_mul_circularComplexGaussian_of_iIndepFun_cols {n τ : Type*} [Fintype n]
    [DecidableEq n] [Fintype τ] {P : Measure Ω} {σ2 : ℝ} (hσ2 : 0 ≤ σ2)
    {Z : τ → Ω → n → ℂ}
    (hZ_law : ∀ t, HasLaw (Z t) (circularComplexGaussian 0 (σ2 • (1 : Matrix n n ℂ))) P)
    (hZ_indep : iIndepFun Z P) {v : τ → ℂ} (hv : ∑ t : τ, ‖v t‖ ^ 2 = 1) :
    HasLaw (fun ω i ↦ ∑ t : τ, Z t ω i * v t)
      (circularComplexGaussian 0 (σ2 • (1 : Matrix n n ℂ))) P := by
  classical
  have : IsProbabilityMeasure P := hZ_indep.isProbabilityMeasure
  let A : τ → Matrix n n ℂ := fun t ↦ v t • (1 : Matrix n n ℂ)
  let Y : τ → Ω → n → ℂ := fun t ω ↦ A t *ᵥ Z t ω
  let S_t : τ → Matrix n n ℂ := fun t ↦ A t * (σ2 • (1 : Matrix n n ℂ)) * (A t)ᴴ
  have hpsd_base : (σ2 • (1 : Matrix n n ℂ)).PosSemidef := Matrix.PosSemidef.one.smul hσ2
  have hY_law : ∀ t, HasLaw (Y t) (circularComplexGaussian 0 (S_t t)) P := fun t ↦ by
    simpa [Y, S_t] using hasLaw_affine_circularComplexGaussian hpsd_base (hZ_law t) (A t) 0
  have hY_indep : iIndepFun Y P :=
    hZ_indep.comp (fun t z ↦ A t *ᵥ z) fun t ↦ measurable_pi_iff.mpr fun i ↦
      Finset.measurable_sum Finset.univ fun j _ ↦ (measurable_pi_apply j).const_mul _
  have hsum := hasLaw_finsetSum_circularComplexGaussian_of_iIndepFun
    (fun t ↦ hpsd_base.mul_mul_conjTranspose_same (A t)) hY_law hY_indep Finset.univ
  simp only [Finset.sum_const_zero] at hsum
  have hY_eq : (fun ω ↦ ∑ t ∈ Finset.univ, Y t ω) = fun ω i ↦ ∑ t : τ, Z t ω i * v t := by
    ext ω i; simp only [Finset.sum_apply, Y, A, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, smul_eq_mul, mul_comm]
  have hS_term : ∀ t : τ, S_t t = ((σ2 * ‖v t‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
    intro t
    have hmul : v t * star (v t) = ((‖v t‖ ^ 2 : ℝ) : ℂ) := by simp [RCLike.mul_conj]
    have h1 : S_t t = (v t * ((σ2 : ℂ) * star (v t))) • (1 : Matrix n n ℂ) := by
      ext i j
      simp only [S_t, A, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, smul_mul_assoc,
        Matrix.one_mul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Complex.real_smul]; ring
    have hc : v t * ((σ2 : ℂ) * star (v t)) = ((σ2 * ‖v t‖ ^ 2 : ℝ) : ℂ) := by
      rw [← mul_assoc, mul_comm (v t) (σ2 : ℂ), mul_assoc, hmul, Complex.ofReal_mul]
    rw [h1, hc]
  have hS_eq : ∑ t ∈ Finset.univ, S_t t = σ2 • (1 : Matrix n n ℂ) := by
    simp_rw [hS_term, ← Finset.sum_smul, ← Complex.ofReal_sum, ← Finset.mul_sum, hv, mul_one]
    ext i j; simp [Matrix.one_apply]
  rw [hY_eq, hS_eq] at hsum; exact hsum

/-- Unit-norm deterministic linear combination of entrywise independent isotropic scalar
`circularComplexGaussian` variables has law `circularComplexGaussian 0 (σ2 • 1)`. -/
theorem hasLaw_sum_mul_circularComplexGaussian_of_iIndepFun {n τ : Type*} [Fintype n]
    [DecidableEq n] [Fintype τ] {P : Measure Ω} {σ2 : ℝ} (hσ2 : 0 ≤ σ2)
    {Z : Ω → n → τ → ℂ}
    (hZ_law : ∀ i t, HasLaw (fun ω (_ : Unit) ↦ Z ω i t)
      (circularComplexGaussian 0 (fun _ _ : Unit ↦ (σ2 : ℂ))) P)
    (hZ_indep : iIndepFun (fun (p : n × τ) ω (_ : Unit) ↦ Z ω p.1 p.2) P)
    {v : τ → ℂ} (hv : ∑ t : τ, ‖v t‖ ^ 2 = 1) :
    HasLaw (fun ω i ↦ ∑ t : τ, Z ω i t * v t)
      (circularComplexGaussian 0 (σ2 • (1 : Matrix n n ℂ))) P := by
  classical
  have : IsProbabilityMeasure P := hZ_indep.isProbabilityMeasure
  let S₀ : Matrix Unit Unit ℂ := fun _ _ ↦ (σ2 : ℂ)
  have hS₀_psd : S₀.PosSemidef := by
    have h1 : S₀ = σ2 • (1 : Matrix Unit Unit ℂ) := by ext ⟨⟩ ⟨⟩; simp [S₀]
    rw [h1]; exact Matrix.PosSemidef.one.smul hσ2
  let A : n × τ → Matrix n Unit ℂ := fun p i _ ↦ if i = p.1 then v p.2 else 0
  let Y : n × τ → Ω → n → ℂ := fun p ω ↦ A p *ᵥ (fun _ : Unit ↦ Z ω p.1 p.2)
  let S_p : n × τ → Matrix n n ℂ := fun p ↦ A p * S₀ * (A p)ᴴ
  have hY_law : ∀ p, HasLaw (Y p) (circularComplexGaussian 0 (S_p p)) P := fun p ↦ by
    simpa [Y, S_p, S₀] using hasLaw_affine_circularComplexGaussian hS₀_psd (hZ_law p.1 p.2) (A p) 0
  have hY_indep : iIndepFun Y P :=
    hZ_indep.comp (fun p u ↦ A p *ᵥ u) fun p ↦ measurable_pi_iff.mpr fun i ↦
      Finset.measurable_sum Finset.univ fun j _ ↦ (measurable_pi_apply j).const_mul _
  have hsum := hasLaw_finsetSum_circularComplexGaussian_of_iIndepFun
    (fun p ↦ hS₀_psd.mul_mul_conjTranspose_same (A p)) hY_law hY_indep Finset.univ
  simp only [Finset.sum_const_zero] at hsum
  have hY_eq : (fun ω ↦ ∑ p ∈ Finset.univ, Y p ω) = fun ω i ↦ ∑ t : τ, Z ω i t * v t := by
    ext ω i; simp only [Finset.sum_apply, Y, A, Matrix.mulVec, dotProduct, Fintype.sum_unique]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun t _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp [mul_comm]
    · intro i' _ hi'; simp [hi'.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hS_entry : ∀ (p : n × τ) (i j : n),
      S_p p i j = (if i = p.1 then v p.2 else 0) * (σ2 : ℂ) *
        star (if j = p.1 then v p.2 else 0) := by
    intro p i j
    change ((A p * S₀) * (A p)ᴴ) i j = _
    rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.mul_apply, Fintype.sum_unique]; rfl
  have hS_eq : ∑ p ∈ Finset.univ, S_p p = σ2 • (1 : Matrix n n ℂ) := by
    ext i j
    rw [Matrix.sum_apply]; simp_rw [hS_entry]; rw [Fintype.sum_prod_type_right]
    by_cases hij : i = j
    · subst hij
      have hinner : ∀ t : τ,
          (∑ i' : n, (if i = i' then v t else 0) * (σ2 : ℂ) *
            star (if i = i' then v t else 0)) =
            (σ2 : ℂ) * ((‖v t‖ ^ 2 : ℝ) : ℂ) := by
        intro t; rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte]
          have hmul : v t * star (v t) = ((‖v t‖ ^ 2 : ℝ) : ℂ) := by simp [RCLike.mul_conj]
          rw [mul_comm (v t) (σ2 : ℂ), mul_assoc, hmul]
        · intro i' _ hi'; simp [hi'.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      simp_rw [hinner, ← Finset.mul_sum, ← Complex.ofReal_sum, hv, Complex.ofReal_one, mul_one]
      simp
    · have hzero : (∑ t : τ, ∑ i' : n, (if i = i' then v t else 0) * (σ2 : ℂ) *
          star (if j = i' then v t else 0)) = 0 := by
        refine Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun i' _ ↦ ?_
        by_cases hi : i = i'
        · subst hi
          by_cases hj : j = i
          · exact absurd hj.symm hij
          · simp [hj]
        · simp [hi]
      rw [hzero]; simp [hij]
  rw [hY_eq, hS_eq] at hsum; exact hsum

end CircularComplexGaussian


end PaperLib.ProbabilityTheory
