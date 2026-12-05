/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT
public import PaperLib.LinearAlgebra.TensorProduct.TubalProduct

/-!
# Mode-3 Tubal Fourier Transform, Conjugate-Even Symmetry, and Block-Circulant Diagonalization

Real-to-complex embedding (`toComplex`), real-part projection (`rePart`), unnormalized mode-3
discrete Fourier transform (`tubeDFT`) and inverse transform (`tubeIDFT`), conjugate-even
Fourier-domain symmetry (`IsConjEven`), Kronecker DFT block-diagonalization of `bcirc`, and the
slicewise Fourier multiplication theorem for the Kilmer–Martin tubal product `tProd`, all proved
under standard Lean axioms.

## Main definitions

* `PaperLib.Matrix.ThirdOrderTensor.toComplex`: entrywise embedding of a real third-order tensor
  into `ThirdOrderTensor ℂ N₁ N₂ N₃`.
* `PaperLib.Matrix.ThirdOrderTensor.rePart`: entrywise real-part projection of a complex
  third-order tensor.
* `PaperLib.Matrix.ThirdOrderTensor.tubeDFT`: unnormalized mode-3 discrete Fourier transform.
* `PaperLib.Matrix.ThirdOrderTensor.tubeIDFT`: inverse mode-3 discrete Fourier transform.
* `PaperLib.Matrix.ThirdOrderTensor.IsConjEven`: conjugate-even symmetry along mode 3.

## Main results

* `PaperLib.Matrix.ThirdOrderTensor.inner_toComplex`,
  `PaperLib.Matrix.ThirdOrderTensor.norm_toComplex`,
  `PaperLib.Matrix.ThirdOrderTensor.toComplex_tTranspose`,
  `PaperLib.Matrix.ThirdOrderTensor.toComplex_tProd`: isometric and algebraic preservation under
  `toComplex`.
* `PaperLib.Matrix.ThirdOrderTensor.unfold_tubeDFT`,
  `PaperLib.Matrix.ThirdOrderTensor.unfold_tubeIDFT`,
  `PaperLib.Matrix.ThirdOrderTensor.tubeIDFT_tubeDFT`,
  `PaperLib.Matrix.ThirdOrderTensor.tubeDFT_tubeIDFT`: Kronecker DFT unfolding formulas and
  Fourier inversion.
* `PaperLib.Matrix.ThirdOrderTensor.inner_tubeDFT`,
  `PaperLib.Matrix.ThirdOrderTensor.norm_sq_tubeDFT`,
  `PaperLib.Matrix.ThirdOrderTensor.norm_sq_tubeIDFT`,
  `PaperLib.Matrix.ThirdOrderTensor.sum_norm_sq_frontalSlice_tubeDFT`: Parseval–Plancherel
  identities for `tubeDFT` and `tubeIDFT`.
* `PaperLib.Matrix.ThirdOrderTensor.isConjEven_tubeDFT_toComplex`,
  `PaperLib.Matrix.ThirdOrderTensor.exists_toComplex_tubeDFT_eq_iff_isConjEven`: realizability
  characterization of Fourier images of real third-order tensors via conjugate-even symmetry.
* `PaperLib.Matrix.ThirdOrderTensor.dft_kronecker_mul_bcirc_mul_conjTranspose`,
  `PaperLib.Matrix.ThirdOrderTensor.frontalSlice_tubeDFT_tProd`,
  `PaperLib.Matrix.ThirdOrderTensor.tProd_eq_iff_frontalSlice_tubeDFT_mul_eq`,
  `PaperLib.Matrix.ThirdOrderTensor.rePart_tubeIDFT_ofFrontalSlices_mul_of_isConjEven`:
  Kronecker DFT block-diagonalization of `bcirc` and slicewise Fourier multiplication theorems.
* `PaperLib.Matrix.ThirdOrderTensor.frontalSlice_tubeDFT_toComplex_eq_fft3`,
  `PaperLib.Matrix.ThirdOrderTensor.toTProductEquiv_tubeIDFT_eq_ifft3`,
  `PaperLib.Matrix.ThirdOrderTensor.toTubalTensorEquiv_tubeDFT_toComplex`,
  `PaperLib.Matrix.ThirdOrderTensor.toTubalTensorEquiv_tubeIDFT`: canonical Fourier bridges to
  `Matrix.TProduct` and `TubalTensor`, and `PaperLib.Matrix.ThirdOrderTensor.exists_not_isConjEven`
  for non-surjectivity onto complex tensors.

## References

* M. E. Kilmer and C. D. Moravitz Martin, *Factorization strategies for third-order tensors*,
  Linear Algebra Appl. **435** (2011), 641–658, `doi:10.1016/j.laa.2010.09.020`.
* M. E. Kilmer, K. S. Braman, N. Hao, and R. C. Hoover, *Third-order tensors as operators on
  matrices: a theoretical and computational framework with applications in imaging*,
  SIAM J. Matrix Anal. Appl. **34** (2013), 148–172, `doi:10.1137/110837711`.
* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins Univ. Press,
  2012, `doi:10.56021/9781421407944`.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge Univ. Press, 2013,
  ISBN `978-0-521-54823-6`, `doi:10.1017/cbo9781139020411`.
-/

public section

open scoped BigOperators InnerProductSpace Kronecker Matrix Matrix.Norms.Frobenius

namespace PaperLib

open Matrix
open Matrix.ThirdOrderTensor

namespace Matrix.ThirdOrderTensor

private lemma complex_sqrt_ne_zero (N : ℕ) [NeZero N] : (Real.sqrt N : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos N)))

private lemma kronecker_dftMatrix_conjTranspose_mul_self (N₁ N₃ : ℕ) [NeZero N₃] :
    (Matrix.dftMatrix N₃ ⊗ₖ (1 : Matrix (Fin N₁) (Fin N₁) ℂ))ᴴ *
        (Matrix.dftMatrix N₃ ⊗ₖ (1 : Matrix (Fin N₁) (Fin N₁) ℂ)) =
      1 := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.dftMatrix_conjTranspose_mul_self N₃, Matrix.one_mul, Matrix.one_kronecker_one]

private lemma dftMatrix_mul_conjTranspose_self_aux (N : ℕ) [NeZero N] :
    Matrix.dftMatrix N * (Matrix.dftMatrix N)ᴴ = 1 := by
  have h := Matrix.posDFTMatrix_conjTranspose_mul_self N
  rwa [Matrix.conjTranspose_posDFTMatrix, Matrix.posDFTMatrix_def] at h

private lemma exp_neg_two_pi_I_eq_star {N : ℕ} (k d : Fin N) :
    Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (N : ℂ)) =
      star (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (N : ℂ))) := by
  rw [RCLike.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_natCast]
  ring

private lemma star_exp_two_pi_I {N : ℕ} [NeZero N] (k d : Fin N) :
    star (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (N : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * ((-k : Fin N) : ℂ) * (d : ℂ) / (N : ℂ)) := by
  have hpos := Matrix.star_posDFTMatrix_apply N k d
  rw [Matrix.posDFTMatrix_apply, Matrix.posDFTMatrix_apply, RCLike.star_def, map_mul,
    map_inv₀, Complex.conj_ofReal, ← RCLike.star_def] at hpos
  exact mul_left_cancel₀ (inv_ne_zero (complex_sqrt_ne_zero N)) hpos

private lemma star_exp_neg_two_pi_I {N : ℕ} [NeZero N] (k d : Fin N) :
    star (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (N : ℂ))) =
      Complex.exp (-2 * Real.pi * Complex.I * ((-k : Fin N) : ℂ) * (d : ℂ) / (N : ℂ)) := by
  rw [exp_neg_two_pi_I_eq_star k d, exp_neg_two_pi_I_eq_star (-k) d, star_star,
    star_exp_two_pi_I (-k) d, neg_neg]

private lemma dftMatrix_eq_posDFTMatrix_neg (N : ℕ) [NeZero N] (k d : Fin N) :
    Matrix.dftMatrix N k d = Matrix.posDFTMatrix N (-k) d := by
  rw [Matrix.dftMatrix_apply, Matrix.posDFTMatrix_apply, exp_neg_two_pi_I_eq_star k d,
    star_exp_two_pi_I k d]

private lemma dftMatrix_conjTranspose_eq_posDFTMatrix_conjTranspose_neg (N : ℕ) [NeZero N]
    (s l : Fin N) :
    (Matrix.dftMatrix N)ᴴ s l = (Matrix.posDFTMatrix N)ᴴ s (-l) := by
  rw [Matrix.conjTranspose_posDFTMatrix N, Matrix.conjTranspose_apply,
    Matrix.dftMatrix_apply, Matrix.dftMatrix_apply, RCLike.star_def, map_mul, map_inv₀,
    Complex.conj_ofReal, ← RCLike.star_def, star_exp_neg_two_pi_I l s]
  congr 2
  ring

/-! ### 1. Real-to-complex embedding and real part -/

section RealComplex

variable {N₁ N₂ K N₃ : ℕ}

/-- Embed a real third-order tensor `A : ThirdOrderTensor ℝ N₁ N₂ N₃` into
`ThirdOrderTensor ℂ N₁ N₂ N₃` entrywise via `Complex.ofReal`. -/
def toComplex (A : ThirdOrderTensor ℝ N₁ N₂ N₃) : ThirdOrderTensor ℂ N₁ N₂ N₃ :=
  ofFn fun i j k ↦ (A.entry i j k : ℂ)

@[simp, grind =]
theorem entry_toComplex (A : ThirdOrderTensor ℝ N₁ N₂ N₃)
    (i : Fin N₁) (j : Fin N₂) (k : Fin N₃) :
    (toComplex A).entry i j k = (A.entry i j k : ℂ) := by rfl

@[simp]
theorem frontalSlice_toComplex (A : ThirdOrderTensor ℝ N₁ N₂ N₃) (k : Fin N₃) :
    (toComplex A).frontalSlice k = (A.frontalSlice k).map Complex.ofReal := by rfl

/-- `toComplex` commutes with horizontal slicing. -/
theorem horizSlice_toComplex (A : ThirdOrderTensor ℝ N₁ N₂ N₃) (i : Fin N₁) :
    (toComplex A).horizSlice i = toComplex (A.horizSlice i) := by rfl

@[simp] theorem toComplex_zero : toComplex (0 : ThirdOrderTensor ℝ N₁ N₂ N₃) = 0 := by
  apply ThirdOrderTensor.ext; intro i j k; simp

@[simp] theorem toComplex_add (A B : ThirdOrderTensor ℝ N₁ N₂ N₃) :
    toComplex (A + B) = toComplex A + toComplex B := by
  apply ThirdOrderTensor.ext; intro i j k; simp

@[simp] theorem toComplex_sub (A B : ThirdOrderTensor ℝ N₁ N₂ N₃) :
    toComplex (A - B) = toComplex A - toComplex B := by
  apply ThirdOrderTensor.ext; intro i j k; simp

@[simp] theorem toComplex_neg (A : ThirdOrderTensor ℝ N₁ N₂ N₃) :
    toComplex (-A) = -toComplex A := by apply ThirdOrderTensor.ext; intro i j k; simp

@[simp] theorem toComplex_smul (c : ℝ) (A : ThirdOrderTensor ℝ N₁ N₂ N₃) :
    toComplex (c • A) = c • toComplex A := by apply ThirdOrderTensor.ext; intro i j k; simp

/-- `toComplex` is injective. -/
theorem toComplex_injective :
    Function.Injective (toComplex : ThirdOrderTensor ℝ N₁ N₂ N₃ → _) := by
  intro A B h
  apply ThirdOrderTensor.ext; intro i j k
  exact Complex.ofReal_injective (congrArg (fun T ↦ T.entry i j k) h)

@[simp]
theorem toComplex_inj {A B : ThirdOrderTensor ℝ N₁ N₂ N₃} :
    toComplex A = toComplex B ↔ A = B :=
  toComplex_injective.eq_iff

/-- `toComplex` preserves the Euclidean inner product as a cast from `ℝ` to `ℂ`. -/
theorem inner_toComplex (A B : ThirdOrderTensor ℝ N₁ N₂ N₃) :
    ⟪toComplex A, toComplex B⟫_ℂ = (⟪A, B⟫_ℝ : ℂ) := by
  rw [inner_eq_sum, real_inner_eq_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [RCLike.star_def]

/-- `toComplex` is an isometry for the Frobenius norm. -/
@[simp]
theorem norm_toComplex (A : ThirdOrderTensor ℝ N₁ N₂ N₃) : ‖toComplex A‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp [norm_sq_eq_sum]

/-- `toComplex` sends `tTranspose` to `tConjTranspose`. -/
theorem toComplex_tTranspose (A : ThirdOrderTensor ℝ N₁ N₂ N₃) :
    toComplex (tTranspose A) = tConjTranspose (toComplex A) := by
  apply ThirdOrderTensor.ext; intro j i k; simp [RCLike.star_def]

/-- `toComplex` is multiplicative with respect to `tProd`. -/
theorem toComplex_tProd (A : ThirdOrderTensor ℝ N₁ N₂ N₃) (C : ThirdOrderTensor ℝ N₂ K N₃) :
    toComplex (tProd A C) = tProd (toComplex A) (toComplex C) := by
  apply ThirdOrderTensor.ext; intro i l r; simp [entry_tProd]

/-- Entrywise real part `rePart W : ThirdOrderTensor ℝ N₁ N₂ N₃` of a complex tensor `W`. -/
def rePart (W : ThirdOrderTensor ℂ N₁ N₂ N₃) : ThirdOrderTensor ℝ N₁ N₂ N₃ :=
  ofFn fun i j k ↦ (W.entry i j k).re

@[simp, grind =]
theorem entry_rePart (W : ThirdOrderTensor ℂ N₁ N₂ N₃)
    (i : Fin N₁) (j : Fin N₂) (k : Fin N₃) :
    (rePart W).entry i j k = (W.entry i j k).re := by rfl

/-- `rePart` commutes with frontal slicing. -/
theorem frontalSlice_rePart (W : ThirdOrderTensor ℂ N₁ N₂ N₃) (k : Fin N₃) :
    (rePart W).frontalSlice k = (W.frontalSlice k).map Complex.re := by rfl

@[simp] theorem rePart_zero : rePart (0 : ThirdOrderTensor ℂ N₁ N₂ N₃) = 0 := by
  apply ThirdOrderTensor.ext; intro i j k; simp

@[simp] theorem rePart_add (V W : ThirdOrderTensor ℂ N₁ N₂ N₃) :
    rePart (V + W) = rePart V + rePart W := by apply ThirdOrderTensor.ext; intro i j k; simp

@[simp] theorem rePart_sub (V W : ThirdOrderTensor ℂ N₁ N₂ N₃) :
    rePart (V - W) = rePart V - rePart W := by apply ThirdOrderTensor.ext; intro i j k; simp

@[simp] theorem rePart_neg (W : ThirdOrderTensor ℂ N₁ N₂ N₃) :
    rePart (-W) = -rePart W := by apply ThirdOrderTensor.ext; intro i j k; simp

@[simp] theorem rePart_smul (c : ℝ) (W : ThirdOrderTensor ℂ N₁ N₂ N₃) :
    rePart (c • W) = c • rePart W := by apply ThirdOrderTensor.ext; intro i j k; simp

@[simp] theorem rePart_toComplex (A : ThirdOrderTensor ℝ N₁ N₂ N₃) :
    rePart (toComplex A) = A := by apply ThirdOrderTensor.ext; intro i j k; simp

end RealComplex

/-! ### 2. Mode-3 DFT and IDFT, Kronecker unfolding, inversion, and Parseval -/

section TubeDFT

variable {N₁ N₂ N₃ : ℕ}

/-- Unnormalized mode-3 discrete Fourier transform `tubeDFT A` with entries
`∑ d : Fin N₃, exp (-2πi k d / N₃) * A.entry i j d`. -/
noncomputable def tubeDFT (A : ThirdOrderTensor ℂ N₁ N₂ N₃) : ThirdOrderTensor ℂ N₁ N₂ N₃ :=
  ofFn fun i j k ↦
    ∑ d : Fin N₃,
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (N₃ : ℂ)) * A.entry i j d

@[simp, grind =]
theorem entry_tubeDFT (A : ThirdOrderTensor ℂ N₁ N₂ N₃)
    (i : Fin N₁) (j : Fin N₂) (k : Fin N₃) :
    (tubeDFT A).entry i j k =
      ∑ d : Fin N₃,
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (N₃ : ℂ)) *
          A.entry i j d := by rfl

/-- Inverse mode-3 discrete Fourier transform `tubeIDFT W` with entries
`(N₃ : ℂ)⁻¹ * ∑ k : Fin N₃, exp (2πi k d / N₃) * W.entry i j k`. -/
noncomputable def tubeIDFT (W : ThirdOrderTensor ℂ N₁ N₂ N₃) : ThirdOrderTensor ℂ N₁ N₂ N₃ :=
  ofFn fun i j d ↦
    ((N₃ : ℂ)⁻¹) *
      ∑ k : Fin N₃,
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (N₃ : ℂ)) * W.entry i j k

@[simp, grind =]
theorem entry_tubeIDFT (W : ThirdOrderTensor ℂ N₁ N₂ N₃)
    (i : Fin N₁) (j : Fin N₂) (d : Fin N₃) :
    (tubeIDFT W).entry i j d =
      ((N₃ : ℂ)⁻¹) *
        ∑ k : Fin N₃,
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (N₃ : ℂ)) *
            W.entry i j k := by rfl

@[simp] theorem tubeDFT_zero : tubeDFT (0 : ThirdOrderTensor ℂ N₁ N₂ N₃) = 0 := by
  apply ThirdOrderTensor.ext; intro i j k; simp

@[simp] theorem tubeDFT_add (A B : ThirdOrderTensor ℂ N₁ N₂ N₃) :
    tubeDFT (A + B) = tubeDFT A + tubeDFT B := by
  apply ThirdOrderTensor.ext; intro i j k; simp [mul_add, Finset.sum_add_distrib]

@[simp] theorem tubeDFT_sub (A B : ThirdOrderTensor ℂ N₁ N₂ N₃) :
    tubeDFT (A - B) = tubeDFT A - tubeDFT B := by
  apply ThirdOrderTensor.ext; intro i j k; simp [mul_sub, Finset.sum_sub_distrib]

@[simp] theorem tubeDFT_neg (A : ThirdOrderTensor ℂ N₁ N₂ N₃) :
    tubeDFT (-A) = -tubeDFT A := by
  apply ThirdOrderTensor.ext; intro i j k; simp [Finset.sum_neg_distrib]

@[simp] theorem tubeDFT_smul (c : ℂ) (A : ThirdOrderTensor ℂ N₁ N₂ N₃) :
    tubeDFT (c • A) = c • tubeDFT A := by
  apply ThirdOrderTensor.ext; intro i j k; simp [Finset.mul_sum, mul_left_comm]

@[simp] theorem tubeIDFT_zero : tubeIDFT (0 : ThirdOrderTensor ℂ N₁ N₂ N₃) = 0 := by
  apply ThirdOrderTensor.ext; intro i j d; simp

@[simp] theorem tubeIDFT_add (V W : ThirdOrderTensor ℂ N₁ N₂ N₃) :
    tubeIDFT (V + W) = tubeIDFT V + tubeIDFT W := by
  apply ThirdOrderTensor.ext; intro i j d; simp [mul_add, Finset.sum_add_distrib]

@[simp] theorem tubeIDFT_sub (V W : ThirdOrderTensor ℂ N₁ N₂ N₃) :
    tubeIDFT (V - W) = tubeIDFT V - tubeIDFT W := by
  apply ThirdOrderTensor.ext; intro i j d; simp [mul_sub, Finset.sum_sub_distrib]

@[simp] theorem tubeIDFT_neg (W : ThirdOrderTensor ℂ N₁ N₂ N₃) :
    tubeIDFT (-W) = -tubeIDFT W := by
  apply ThirdOrderTensor.ext; intro i j d; simp [Finset.sum_neg_distrib]

@[simp] theorem tubeIDFT_smul (c : ℂ) (W : ThirdOrderTensor ℂ N₁ N₂ N₃) :
    tubeIDFT (c • W) = c • tubeIDFT W := by
  apply ThirdOrderTensor.ext; intro i j d
  simp only [entry_tubeIDFT, entry_smul, smul_eq_mul]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Frontal slice expansion of `tubeDFT A`. -/
theorem frontalSlice_tubeDFT (A : ThirdOrderTensor ℂ N₁ N₂ N₃) (k : Fin N₃) :
    (tubeDFT A).frontalSlice k =
      ∑ d : Fin N₃,
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (N₃ : ℂ)) •
          A.frontalSlice d := by
  ext i j
  simp [Matrix.sum_apply]

/-- Frontal slice expansion of `tubeIDFT W`. -/
theorem frontalSlice_tubeIDFT (W : ThirdOrderTensor ℂ N₁ N₂ N₃) (d : Fin N₃) :
    (tubeIDFT W).frontalSlice d =
      ((N₃ : ℂ)⁻¹) •
        ∑ k : Fin N₃,
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (N₃ : ℂ)) •
            W.frontalSlice k := by
  ext i j
  simp [Matrix.sum_apply]

/-- Vertical unfolding of `tubeDFT A` in terms of the Kronecker DFT matrix `dftMatrix N₃ ⊗ₖ 1`. -/
theorem unfold_tubeDFT [NeZero N₃] (A : ThirdOrderTensor ℂ N₁ N₂ N₃) :
    unfold (tubeDFT A) =
      (Real.sqrt N₃ : ℂ) •
        ((Matrix.dftMatrix N₃ ⊗ₖ (1 : Matrix (Fin N₁) (Fin N₁) ℂ)) * unfold A) := by
  ext ⟨k, i⟩ j
  rw [unfold_apply, entry_tubeDFT, Matrix.smul_apply, smul_eq_mul,
    Matrix.kronecker_one_mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Matrix.dftMatrix_apply, unfold_apply]
  linear_combination
    (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (N₃ : ℂ)) * A.entry i j d) *
      (mul_inv_cancel₀ (complex_sqrt_ne_zero N₃)).symm

/-- Vertical unfolding of `tubeIDFT W` in terms of `(dftMatrix N₃)ᴴ ⊗ₖ 1`. -/
theorem unfold_tubeIDFT (W : ThirdOrderTensor ℂ N₁ N₂ N₃) :
    unfold (tubeIDFT W) =
      ((Real.sqrt N₃ : ℂ)⁻¹) •
        (((Matrix.dftMatrix N₃)ᴴ ⊗ₖ (1 : Matrix (Fin N₁) (Fin N₁) ℂ)) * unfold W) := by
  have hsqrt_sq : ((Real.sqrt N₃ : ℂ)⁻¹) * ((Real.sqrt N₃ : ℂ)⁻¹) = (N₃ : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N₃),
      Complex.ofReal_natCast]
  ext ⟨d, i⟩ j
  rw [unfold_apply, entry_tubeIDFT, Matrix.smul_apply, smul_eq_mul,
    Matrix.kronecker_one_mul_apply, Finset.mul_sum, ← hsqrt_sq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.conjTranspose_apply, Matrix.dftMatrix_apply, unfold_apply, RCLike.star_def, map_mul,
    map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj]
  have hconj : starRingEnd ℂ (-2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (N₃ : ℂ)) =
      2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (N₃ : ℂ) := by
    simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_natCast]
    ring
  rw [hconj]
  ring

/-- `tubeIDFT` is a left inverse to `tubeDFT` when `N₃ ≠ 0`. -/
@[simp]
theorem tubeIDFT_tubeDFT [NeZero N₃] (A : ThirdOrderTensor ℂ N₁ N₂ N₃) :
    tubeIDFT (tubeDFT A) = A := by
  apply unfold_injective
  rw [unfold_tubeIDFT, unfold_tubeDFT, Matrix.mul_smul, smul_smul,
    inv_mul_cancel₀ (complex_sqrt_ne_zero N₃), one_smul, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, Matrix.dftMatrix_conjTranspose_mul_self N₃, Matrix.one_mul,
    Matrix.one_kronecker_one, Matrix.one_mul]

/-- `tubeIDFT` is a right inverse to `tubeDFT` when `N₃ ≠ 0`. -/
@[simp]
theorem tubeDFT_tubeIDFT [NeZero N₃] (W : ThirdOrderTensor ℂ N₁ N₂ N₃) :
    tubeDFT (tubeIDFT W) = W := by
  apply unfold_injective
  rw [unfold_tubeDFT, unfold_tubeIDFT, Matrix.mul_smul, smul_smul,
    mul_inv_cancel₀ (complex_sqrt_ne_zero N₃), one_smul, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, dftMatrix_mul_conjTranspose_self_aux N₃, Matrix.one_mul,
    Matrix.one_kronecker_one, Matrix.one_mul]

/-- `tubeDFT` is injective when `N₃ ≠ 0`. -/
theorem tubeDFT_injective [NeZero N₃] :
    Function.Injective (tubeDFT : ThirdOrderTensor ℂ N₁ N₂ N₃ → _) :=
  Function.LeftInverse.injective tubeIDFT_tubeDFT

@[simp]
theorem tubeDFT_inj [NeZero N₃] {A B : ThirdOrderTensor ℂ N₁ N₂ N₃} :
    tubeDFT A = tubeDFT B ↔ A = B :=
  tubeDFT_injective.eq_iff

/-- `tubeIDFT` is injective when `N₃ ≠ 0`. -/
theorem tubeIDFT_injective [NeZero N₃] :
    Function.Injective (tubeIDFT : ThirdOrderTensor ℂ N₁ N₂ N₃ → _) :=
  Function.LeftInverse.injective tubeDFT_tubeIDFT

@[simp]
theorem tubeIDFT_inj [NeZero N₃] {V W : ThirdOrderTensor ℂ N₁ N₂ N₃} :
    tubeIDFT V = tubeIDFT W ↔ V = W :=
  tubeIDFT_injective.eq_iff

/-- Complex Parseval inner-product identity: `⟪tubeDFT A, tubeDFT B⟫_ℂ = N₃ * ⟪A, B⟫_ℂ`. -/
theorem inner_tubeDFT [NeZero N₃] (A B : ThirdOrderTensor ℂ N₁ N₂ N₃) :
    ⟪tubeDFT A, tubeDFT B⟫_ℂ = (N₃ : ℂ) * ⟪A, B⟫_ℂ := by
  rw [← inner_unfold (tubeDFT A) (tubeDFT B), ← inner_unfold A B,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul, unfold_tubeDFT, unfold_tubeDFT]
  let U : Matrix (Fin N₃ × Fin N₁) (Fin N₃ × Fin N₁) ℂ :=
    Matrix.dftMatrix N₃ ⊗ₖ (1 : Matrix (Fin N₁) (Fin N₁) ℂ)
  have hUU : Uᴴ * U = 1 := kronecker_dftMatrix_conjTranspose_mul_self N₁ N₃
  have hsqrt_sq : star (Real.sqrt N₃ : ℂ) * (Real.sqrt N₃ : ℂ) = (N₃ : ℂ) := by
    rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg N₃), Complex.ofReal_natCast]
  calc
    (((Real.sqrt N₃ : ℂ) • (U * unfold A))ᴴ * ((Real.sqrt N₃ : ℂ) • (U * unfold B))).trace
      = ((star (Real.sqrt N₃ : ℂ) • ((unfold A)ᴴ * Uᴴ)) *
          ((Real.sqrt N₃ : ℂ) • (U * unfold B))).trace := by
        rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul]
    _ = ((star (Real.sqrt N₃ : ℂ) * (Real.sqrt N₃ : ℂ)) •
          ((unfold A)ᴴ * (Uᴴ * U) * unfold B)).trace := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        simp only [Matrix.mul_assoc]
    _ = (N₃ : ℂ) * ((unfold A)ᴴ * unfold B).trace := by
        rw [hUU, Matrix.mul_one, hsqrt_sq, Matrix.trace_smul, smul_eq_mul]

/-- Plancherel norm identity for `tubeDFT`: `‖tubeDFT A‖ ^ 2 = N₃ * ‖A‖ ^ 2`. -/
theorem norm_sq_tubeDFT [NeZero N₃] (A : ThirdOrderTensor ℂ N₁ N₂ N₃) :
    ‖tubeDFT A‖ ^ 2 = (N₃ : ℝ) * ‖A‖ ^ 2 := by
  have h := inner_tubeDFT A A
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  exact Complex.ofReal_injective (by push_cast; exact h)

/-- Plancherel norm identity for `tubeIDFT`: `‖tubeIDFT W‖ ^ 2 = N₃⁻¹ * ‖W‖ ^ 2`. -/
theorem norm_sq_tubeIDFT [NeZero N₃] (W : ThirdOrderTensor ℂ N₁ N₂ N₃) :
    ‖tubeIDFT W‖ ^ 2 = (N₃ : ℝ)⁻¹ * ‖W‖ ^ 2 := by
  have hNpos : (0 : ℝ) < N₃ := Nat.cast_pos.mpr (NeZero.pos N₃)
  have h := norm_sq_tubeDFT (tubeIDFT W)
  rw [tubeDFT_tubeIDFT] at h
  rw [h, inv_mul_cancel_left₀ hNpos.ne']

/-- Frontal-slice Parseval identity: `∑ k, ‖(tubeDFT A).frontalSlice k‖ ^ 2 = N₃ * ‖A‖ ^ 2`. -/
theorem sum_norm_sq_frontalSlice_tubeDFT [NeZero N₃] (A : ThirdOrderTensor ℂ N₁ N₂ N₃) :
    ∑ k : Fin N₃, ‖(tubeDFT A).frontalSlice k‖ ^ 2 = (N₃ : ℝ) * ‖A‖ ^ 2 := by
  rw [← norm_sq_eq_sum_frontalSlice, norm_sq_tubeDFT]

end TubeDFT

/-! ### 3. Conjugate-even symmetry in the Fourier domain -/

section ConjEven

variable {N₁ N₂ K M N₃ : ℕ}

/-- A complex third-order tensor `W` is **conjugate-even** along mode 3 if
`W.entry i j (-k) = star (W.entry i j k)` for all `(i, j, k)`. -/
def IsConjEven (W : ThirdOrderTensor ℂ N₁ N₂ N₃) : Prop :=
  ∀ (i : Fin N₁) (j : Fin N₂) (k : Fin N₃), W.entry i j (-k) = star (W.entry i j k)

/-- Entrywise characterization of conjugate-even symmetry. -/
theorem isConjEven_iff {W : ThirdOrderTensor ℂ N₁ N₂ N₃} :
    IsConjEven W ↔
      ∀ (i : Fin N₁) (j : Fin N₂) (k : Fin N₃), W.entry i j (-k) = star (W.entry i j k) :=
  Iff.rfl

/-- Frontal-slice characterization of conjugate-even symmetry:
`IsConjEven W ↔ ∀ k, W.frontalSlice (-k) = (W.frontalSlice k).map star`. -/
theorem isConjEven_iff_frontalSlice (W : ThirdOrderTensor ℂ N₁ N₂ N₃) :
    IsConjEven W ↔ ∀ k : Fin N₃, W.frontalSlice (-k) = (W.frontalSlice k).map star := by
  refine ⟨fun h k ↦ by ext i j; exact h i j k, fun h i j k ↦ ?_⟩
  simpa using congrFun (congrFun (h k) i) j

/-- The zero tensor is conjugate-even. -/
theorem isConjEven_zero : IsConjEven (0 : ThirdOrderTensor ℂ N₁ N₂ N₃) := by
  intro i j k; simp

/-- Sum of two conjugate-even tensors is conjugate-even. -/
theorem IsConjEven.add {V W : ThirdOrderTensor ℂ N₁ N₂ N₃}
    (hV : IsConjEven V) (hW : IsConjEven W) : IsConjEven (V + W) := by
  intro i j k; simp [hV i j k, hW i j k]

/-- Difference of two conjugate-even tensors is conjugate-even. -/
theorem IsConjEven.sub {V W : ThirdOrderTensor ℂ N₁ N₂ N₃}
    (hV : IsConjEven V) (hW : IsConjEven W) : IsConjEven (V - W) := by
  intro i j k; simp [hV i j k, hW i j k]

/-- Negation of a conjugate-even tensor is conjugate-even. -/
theorem IsConjEven.neg {W : ThirdOrderTensor ℂ N₁ N₂ N₃}
    (hW : IsConjEven W) : IsConjEven (-W) := by intro i j k; simp [hW i j k]

/-- Real scalar multiple of a conjugate-even tensor is conjugate-even. -/
theorem IsConjEven.real_smul (c : ℝ) {W : ThirdOrderTensor ℂ N₁ N₂ N₃}
    (hW : IsConjEven W) : IsConjEven (c • W) := by intro i j k; simp [hW i j k]

/-- Conjugate-even symmetry is preserved by `tConjTranspose`. -/
theorem IsConjEven.tConjTranspose {W : ThirdOrderTensor ℂ N₁ N₂ N₃}
    (hW : IsConjEven W) : IsConjEven (tConjTranspose W) := by
  intro j i k
  have : NeZero N₃ := ⟨(Fin.pos k).ne'⟩
  rw [entry_tConjTranspose, entry_tConjTranspose, neg_neg, star_star, hW i j k]

/-- Conjugate-even symmetry is preserved by `tProd`. -/
theorem IsConjEven.tProd {V : ThirdOrderTensor ℂ N₁ N₂ N₃} {W : ThirdOrderTensor ℂ N₂ K N₃}
    (hV : IsConjEven V) (hW : IsConjEven W) : IsConjEven (tProd V W) := by
  intro i l r
  have : NeZero N₃ := ⟨(Fin.pos r).ne'⟩
  rw [entry_tProd, entry_tProd, star_sum]
  refine (Fintype.sum_equiv (Equiv.neg (Fin N₃)) _ _ fun s ↦ ?_).symm
  rw [Equiv.neg_apply, star_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hidx : (-r : Fin N₃) - (-s) = -(r - s) := by
    rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg, neg_sub]
  rw [hidx, hV i j (r - s), hW j l s, star_mul']

/-- Any slicewise map `F` commuting with entrywise complex conjugation preserves `IsConjEven`. -/
theorem IsConjEven.ofFrontalSlices_slicewise {W : ThirdOrderTensor ℂ N₁ N₂ N₃}
    (hW : IsConjEven W) (F : Matrix (Fin N₁) (Fin N₂) ℂ → Matrix (Fin K) (Fin M) ℂ)
    (hF : ∀ S : Matrix (Fin N₁) (Fin N₂) ℂ, F (S.map star) = (F S).map star) :
    IsConjEven (ofFrontalSlices fun k ↦ F (W.frontalSlice k)) := by
  rw [isConjEven_iff_frontalSlice]
  intro k
  rw [frontalSlice_ofFrontalSlices, frontalSlice_ofFrontalSlices,
    (isConjEven_iff_frontalSlice W).mp hW k, hF]

/-- The mode-3 DFT of any real tensor (`toComplex A`) is conjugate-even. -/
theorem isConjEven_tubeDFT_toComplex (A : ThirdOrderTensor ℝ N₁ N₂ N₃) :
    IsConjEven (tubeDFT (toComplex A)) := by
  intro i j k
  have : NeZero N₃ := ⟨(Fin.pos k).ne'⟩
  rw [entry_tubeDFT, entry_tubeDFT, star_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [star_mul', entry_toComplex, RCLike.star_def, Complex.conj_ofReal,
    ← RCLike.star_def, star_exp_neg_two_pi_I k d, mul_comm]

/-- For any conjugate-even tensor `W`, `tubeIDFT W` is purely real (`toComplex (rePart _) = _`). -/
theorem toComplex_rePart_tubeIDFT_of_isConjEven {W : ThirdOrderTensor ℂ N₁ N₂ N₃}
    (hW : IsConjEven W) : toComplex (rePart (tubeIDFT W)) = tubeIDFT W := by
  rcases Nat.eq_zero_or_pos N₃ with rfl | hN
  · apply ThirdOrderTensor.ext; intro i j d; exact d.elim0
  · have : NeZero N₃ := ⟨hN.ne'⟩
    apply ThirdOrderTensor.ext; intro i j d
    rw [entry_toComplex, entry_rePart]
    have him : ((tubeIDFT W).entry i j d).im = 0 := by
      refine Complex.conj_eq_iff_im.mp ?_
      change star ((tubeIDFT W).entry i j d) = (tubeIDFT W).entry i j d
      rw [entry_tubeIDFT, star_mul', RCLike.star_def, map_inv₀, Complex.conj_natCast,
        ← RCLike.star_def, star_sum]
      congr 1
      symm
      refine Fintype.sum_equiv (Equiv.neg (Fin N₃)) _ _ fun k ↦ ?_
      rw [Equiv.neg_apply, star_mul', star_exp_two_pi_I (-k) d, neg_neg, hW i j k, star_star,
        mul_comm]
    exact Complex.ext rfl him.symm

/-- Inverting and taking the real part of a conjugate-even tensor recovers `W` under `tubeDFT`. -/
theorem tubeDFT_toComplex_rePart_tubeIDFT_of_isConjEven [NeZero N₃]
    {W : ThirdOrderTensor ℂ N₁ N₂ N₃} (hW : IsConjEven W) :
    tubeDFT (toComplex (rePart (tubeIDFT W))) = W := by
  rw [toComplex_rePart_tubeIDFT_of_isConjEven hW, tubeDFT_tubeIDFT]

/-- Realizability characterization: `W` is the mode-3 DFT of a real tensor iff `IsConjEven W`. -/
theorem exists_toComplex_tubeDFT_eq_iff_isConjEven [NeZero N₃]
    (W : ThirdOrderTensor ℂ N₁ N₂ N₃) :
    (∃ A : ThirdOrderTensor ℝ N₁ N₂ N₃, tubeDFT (toComplex A) = W) ↔ IsConjEven W :=
  ⟨fun ⟨A, hA⟩ ↦ hA ▸ isConjEven_tubeDFT_toComplex A,
   fun hW ↦ ⟨rePart (tubeIDFT W), tubeDFT_toComplex_rePart_tubeIDFT_of_isConjEven hW⟩⟩

end ConjEven

/-! ### 4. Fourier diagonalization of `bcirc` and `tProd` -/

section Diagonalization

variable {N₁ N₂ K N₃ : ℕ}

/-- Mode-3 DFT converts `tConjTranspose` into slicewise matrix conjugate transpose. -/
theorem frontalSlice_tubeDFT_tConjTranspose (A : ThirdOrderTensor ℂ N₁ N₂ N₃) (k : Fin N₃) :
    (tubeDFT (tConjTranspose A)).frontalSlice k = ((tubeDFT A).frontalSlice k)ᴴ := by
  have : NeZero N₃ := ⟨(Fin.pos k).ne'⟩
  ext j i
  rw [frontalSlice_apply, entry_tubeDFT, Matrix.conjTranspose_apply, frontalSlice_apply,
    entry_tubeDFT, RCLike.star_def, map_sum]
  refine (Fintype.sum_equiv (Equiv.neg (Fin N₃)) _ _ fun d ↦ ?_).symm
  rw [Equiv.neg_apply, entry_tConjTranspose, neg_neg, map_mul, ← RCLike.star_def]
  congr 1
  have hcomm : Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (N₃ : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I * (d : ℂ) * (k : ℂ) / (N₃ : ℂ)) := by
    congr 2; ring
  have hcomm' :
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * ((-d : Fin N₃) : ℂ) / (N₃ : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * ((-d : Fin N₃) : ℂ) * (k : ℂ) / (N₃ : ℂ)) := by
    congr 2; ring
  rw [hcomm, hcomm', star_exp_neg_two_pi_I d k]

/-- **Kronecker DFT block-diagonalization of `bcirc A`**:
`(dftMatrix N₃ ⊗ₖ I_{N₁}) * bcirc A * ((dftMatrix N₃)ᴴ ⊗ₖ I_{N₂})` equals the rectangular
block-diagonal matrix of frontal slices of `tubeDFT A`. -/
theorem dft_kronecker_mul_bcirc_mul_conjTranspose [NeZero N₃]
    (A : ThirdOrderTensor ℂ N₁ N₂ N₃) :
    (Matrix.dftMatrix N₃ ⊗ₖ (1 : Matrix (Fin N₁) (Fin N₁) ℂ)) * bcirc A *
        ((Matrix.dftMatrix N₃)ᴴ ⊗ₖ (1 : Matrix (Fin N₂) (Fin N₂) ℂ)) =
      Matrix.blockDiagRect (tubeDFT A).frontalSlice := by
  have hpos :=
    Matrix.posDFTMatrix_kronecker_one_mul_blockCirculant_mul_conjTranspose A.frontalSlice
  ext ⟨k, i⟩ ⟨l, j⟩
  have hlhs : ((Matrix.dftMatrix N₃ ⊗ₖ (1 : Matrix (Fin N₁) (Fin N₁) ℂ)) * bcirc A *
      ((Matrix.dftMatrix N₃)ᴴ ⊗ₖ (1 : Matrix (Fin N₂) (Fin N₂) ℂ))) (k, i) (l, j) =
      ((Matrix.posDFTMatrix N₃ ⊗ₖ (1 : Matrix (Fin N₁) (Fin N₁) ℂ)) * bcirc A *
        ((Matrix.posDFTMatrix N₃)ᴴ ⊗ₖ (1 : Matrix (Fin N₂) (Fin N₂) ℂ))) (-k, i) (-l, j) := by
    rw [Matrix.mul_kronecker_one_apply, Matrix.mul_kronecker_one_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Matrix.kronecker_one_mul_apply, Matrix.kronecker_one_mul_apply,
      dftMatrix_conjTranspose_eq_posDFTMatrix_conjTranspose_neg N₃ s l]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [dftMatrix_eq_posDFTMatrix_neg N₃ k r]
  rw [hlhs, bcirc_def, hpos, Matrix.blockDiagRect_apply, Matrix.blockDiagRect_apply]
  by_cases hkl : k = l
  · subst hkl
    simp only [↓reduceIte, Matrix.blockCirculantFreq_apply, frontalSlice_apply, entry_tubeDFT]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    congr 1
    rw [← star_exp_two_pi_I k d, exp_neg_two_pi_I_eq_star k d]
  · have hneg_ne : (-k : Fin N₃) ≠ -l := fun h ↦ hkl (neg_inj.mp h)
    simp [hkl, hneg_ne]

/-- **Fourier diagonalization of the tubal product**: `tubeDFT` converts `tProd` into
slicewise matrix multiplication on every frontal slice. -/
theorem frontalSlice_tubeDFT_tProd [NeZero N₃]
    (A : ThirdOrderTensor ℂ N₁ N₂ N₃) (X : ThirdOrderTensor ℂ N₂ K N₃) (k : Fin N₃) :
    (tubeDFT (tProd A X)).frontalSlice k =
      (tubeDFT A).frontalSlice k * (tubeDFT X).frontalSlice k := by
  let F₁ : Matrix (Fin N₃ × Fin N₁) (Fin N₃ × Fin N₁) ℂ :=
    Matrix.dftMatrix N₃ ⊗ₖ (1 : Matrix (Fin N₁) (Fin N₁) ℂ)
  let F₂ : Matrix (Fin N₃ × Fin N₂) (Fin N₃ × Fin N₂) ℂ :=
    Matrix.dftMatrix N₃ ⊗ₖ (1 : Matrix (Fin N₂) (Fin N₂) ℂ)
  let F₃ : Matrix (Fin N₃ × Fin K) (Fin N₃ × Fin K) ℂ :=
    Matrix.dftMatrix N₃ ⊗ₖ (1 : Matrix (Fin K) (Fin K) ℂ)
  have hF₂ : F₂ᴴ * F₂ = 1 := kronecker_dftMatrix_conjTranspose_mul_self N₂ N₃
  have hF₂' : F₂ᴴ = (Matrix.dftMatrix N₃)ᴴ ⊗ₖ (1 : Matrix (Fin N₂) (Fin N₂) ℂ) := by
    dsimp [F₂]; rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  have hF₃' : F₃ᴴ = (Matrix.dftMatrix N₃)ᴴ ⊗ₖ (1 : Matrix (Fin K) (Fin K) ℂ) := by
    dsimp [F₃]; rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  have hdiag : Matrix.blockDiagRect (tubeDFT (tProd A X)).frontalSlice =
      Matrix.blockDiagRect fun m ↦ (tubeDFT A).frontalSlice m * (tubeDFT X).frontalSlice m := by
    rw [← Matrix.blockDiagRect_mul, ← dft_kronecker_mul_bcirc_mul_conjTranspose A,
      ← dft_kronecker_mul_bcirc_mul_conjTranspose X,
      ← dft_kronecker_mul_bcirc_mul_conjTranspose (tProd A X), bcirc_tProd,
      ← hF₂', ← hF₃']
    calc
      F₁ * (bcirc A * bcirc X) * F₃ᴴ
        = F₁ * bcirc A * ((1 : Matrix (Fin N₃ × Fin N₂) (Fin N₃ × Fin N₂) ℂ) * bcirc X) *
            F₃ᴴ := by rw [Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = F₁ * bcirc A * ((F₂ᴴ * F₂) * bcirc X) * F₃ᴴ := by rw [hF₂]
      _ = (F₁ * bcirc A * F₂ᴴ) * (F₂ * bcirc X * F₃ᴴ) := by simp only [Matrix.mul_assoc]
  ext i l
  have hij := congrFun (congrFun hdiag (k, i)) (k, l)
  simpa [Matrix.blockDiagRect_apply] using hij

/-- `tProd A X = B` iff slicewise matrix multiplication holds in the `tubeDFT` domain. -/
theorem tProd_eq_iff_frontalSlice_tubeDFT_mul_eq [NeZero N₃]
    (A : ThirdOrderTensor ℂ N₁ N₂ N₃) (X : ThirdOrderTensor ℂ N₂ K N₃)
    (B : ThirdOrderTensor ℂ N₁ K N₃) :
    tProd A X = B ↔
      ∀ k : Fin N₃, (tubeDFT A).frontalSlice k * (tubeDFT X).frontalSlice k =
        (tubeDFT B).frontalSlice k := by
  refine ⟨fun h k ↦ by rw [← h, frontalSlice_tubeDFT_tProd], fun h ↦ ?_⟩
  apply tubeDFT_injective
  rw [← ofFrontalSlices_frontalSlice (tubeDFT (tProd A X)),
    ← ofFrontalSlices_frontalSlice (tubeDFT B)]
  congr 1
  ext k i l
  rw [frontalSlice_tubeDFT_tProd, h k]

/-- Adjoint Kronecker DFT block-diagonalization of `(bcirc A)ᴴ`. -/
theorem dft_kronecker_mul_conjTranspose_bcirc_mul_conjTranspose [NeZero N₃]
    (A : ThirdOrderTensor ℂ N₁ N₂ N₃) :
    (Matrix.dftMatrix N₃ ⊗ₖ (1 : Matrix (Fin N₂) (Fin N₂) ℂ)) * (bcirc A)ᴴ *
        ((Matrix.dftMatrix N₃)ᴴ ⊗ₖ (1 : Matrix (Fin N₁) (Fin N₁) ℂ)) =
      Matrix.blockDiagRect (fun k ↦ ((tubeDFT A).frontalSlice k)ᴴ) := by
  rw [← bcirc_tConjTranspose, dft_kronecker_mul_bcirc_mul_conjTranspose]
  congr 1
  ext k j i
  rw [frontalSlice_tubeDFT_tConjTranspose]

/-- Adjoint block-circulant unfolding in Fourier space:
`√N₃ • ((dftMatrix N₃ ⊗ₖ I_{N₂}) * ((bcirc A)ᴴ * unfold X))` equals
`unfold (ofFrontalSlices fun k ↦ ((tubeDFT A).frontalSlice k)ᴴ * (tubeDFT X).frontalSlice k)`. -/
theorem dft_kronecker_mul_conjTranspose_bcirc_unfold [NeZero N₃]
    (A : ThirdOrderTensor ℂ N₁ N₂ N₃) (X : ThirdOrderTensor ℂ N₁ K N₃) :
    (Real.sqrt N₃ : ℂ) •
        ((Matrix.dftMatrix N₃ ⊗ₖ (1 : Matrix (Fin N₂) (Fin N₂) ℂ)) * ((bcirc A)ᴴ * unfold X)) =
      unfold
        (ofFrontalSlices fun k ↦ ((tubeDFT A).frontalSlice k)ᴴ * (tubeDFT X).frontalSlice k) := by
  rw [← bcirc_tConjTranspose, ← unfold_tProd, ← unfold_tubeDFT]
  congr 1
  rw [← ofFrontalSlices_frontalSlice (tubeDFT (tProd (tConjTranspose A) X))]
  congr 1
  ext k j l
  rw [frontalSlice_tubeDFT_tProd, frontalSlice_tubeDFT_tConjTranspose]

/-- Real-tensor slicewise Fourier multiplication theorem via conjugate-even symmetry. -/
theorem rePart_tubeIDFT_ofFrontalSlices_mul_of_isConjEven [NeZero N₃]
    {V : ThirdOrderTensor ℂ N₁ N₂ N₃} {W : ThirdOrderTensor ℂ N₂ K N₃}
    (hV : IsConjEven V) (hW : IsConjEven W) :
    rePart (tubeIDFT (ofFrontalSlices fun k ↦ V.frontalSlice k * W.frontalSlice k)) =
      tProd (rePart (tubeIDFT V)) (rePart (tubeIDFT W)) := by
  have hprod :
      tubeDFT (toComplex (tProd (rePart (tubeIDFT V)) (rePart (tubeIDFT W)))) =
        ofFrontalSlices fun k ↦ V.frontalSlice k * W.frontalSlice k := by
    rw [← ofFrontalSlices_frontalSlice (tubeDFT _)]
    congr 1
    ext k i l
    rw [toComplex_tProd, frontalSlice_tubeDFT_tProd,
      tubeDFT_toComplex_rePart_tubeIDFT_of_isConjEven hV,
      tubeDFT_toComplex_rePart_tubeIDFT_of_isConjEven hW]
  rw [← hprod, tubeIDFT_tubeDFT, rePart_toComplex]

/-- The mode-3 DFT of the identity tensor `tIdentity ℂ N₁ N₃` has `1` on every frontal slice. -/
theorem tubeDFT_tIdentity [NeZero N₃] (N₁ : ℕ) :
    tubeDFT (tIdentity ℂ N₁ N₃) =
      ofFrontalSlices (fun _ : Fin N₃ ↦ (1 : Matrix (Fin N₁) (Fin N₁) ℂ)) := by
  rw [← ofFrontalSlices_frontalSlice (tubeDFT _)]
  congr 1
  ext k i j
  rw [frontalSlice_tubeDFT, Matrix.sum_apply, Finset.sum_eq_single 0]
  · simp [Matrix.one_apply]
  · intro d _ hd
    simp [frontalSlice_tIdentity_of_ne hd]
  · exact fun hm ↦ absurd (Finset.mem_univ 0) hm

end Diagonalization

/-! ### 5. Concrete non-vacuity and sharpness witnesses -/

section Witnesses

private lemma exp_neg_pi_mul_I : Complex.exp (-Real.pi * Complex.I) = -1 := by
  rw [show -Real.pi * Complex.I = -(Real.pi * Complex.I) by ring, Complex.exp_neg,
    Complex.exp_pi_mul_I]
  norm_num

private theorem tubeDFT_fin2_witness :
    let A : ThirdOrderTensor ℝ 2 2 2 :=
      ofFrontalSlices fun
        | 0 => Matrix.of fun | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => 0 | 1, 1 => 3
        | 1 => Matrix.of fun | 0, 0 => 4 | 0, 1 => -1 | 1, 0 => 2 | 1, 1 => 1
    let X : ThirdOrderTensor ℝ 2 1 2 :=
      ofFrontalSlices fun
        | 0 => Matrix.of fun | 0, 0 => 1 | 1, 0 => -2
        | 1 => Matrix.of fun | 0, 0 => 3 | 1, 0 => 1
    (tubeDFT (toComplex A)).frontalSlice 0 =
        Matrix.of (fun | 0, 0 => (5 : ℂ) | 0, 1 => 1 | 1, 0 => 2 | 1, 1 => 4) ∧
      (tubeDFT (toComplex A)).frontalSlice 1 =
        Matrix.of (fun | 0, 0 => (-3 : ℂ) | 0, 1 => 3 | 1, 0 => -2 | 1, 1 => 2) ∧
      IsConjEven (tubeDFT (toComplex A)) ∧
      tubeIDFT (tubeDFT (toComplex A)) = toComplex A ∧
      (tubeDFT (toComplex (tProd A X))).frontalSlice 0 =
        (tubeDFT (toComplex A)).frontalSlice 0 * (tubeDFT (toComplex X)).frontalSlice 0 ∧
      (tubeDFT (toComplex (tProd A X))).frontalSlice 1 =
        (tubeDFT (toComplex A)).frontalSlice 1 * (tubeDFT (toComplex X)).frontalSlice 1 := by
  dsimp only
  set A : ThirdOrderTensor ℝ 2 2 2 :=
    ofFrontalSlices fun
      | 0 => Matrix.of fun | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => 0 | 1, 1 => 3
      | 1 => Matrix.of fun | 0, 0 => 4 | 0, 1 => -1 | 1, 0 => 2 | 1, 1 => 1
  set X : ThirdOrderTensor ℝ 2 1 2 :=
    ofFrontalSlices fun
      | 0 => Matrix.of fun | 0, 0 => 1 | 1, 0 => -2
      | 1 => Matrix.of fun | 0, 0 => 3 | 1, 0 => 1
  have h0 : (tubeDFT (toComplex A)).frontalSlice 0 =
      Matrix.of (fun | 0, 0 => (5 : ℂ) | 0, 1 => 1 | 1, 0 => 2 | 1, 1 => 4) := by
    ext i j
    rw [frontalSlice_apply, entry_tubeDFT, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [A] <;> norm_num
  have h1 : (tubeDFT (toComplex A)).frontalSlice 1 =
      Matrix.of (fun | 0, 0 => (-3 : ℂ) | 0, 1 => 3 | 1, 0 => -2 | 1, 1 => 2) := by
    ext i j
    rw [frontalSlice_apply, entry_tubeDFT, Fin.sum_univ_two]
    have hexp : Complex.exp (-(2 * Real.pi * Complex.I) / 2) = -1 := by
      rw [show -(2 * Real.pi * Complex.I) / 2 = -Real.pi * Complex.I by ring, exp_neg_pi_mul_I]
    fin_cases i <;> fin_cases j <;> simp [A, hexp] <;> norm_num
  refine ⟨h0, h1, isConjEven_tubeDFT_toComplex A, tubeIDFT_tubeDFT (toComplex A), ?_, ?_⟩
  · rw [toComplex_tProd, frontalSlice_tubeDFT_tProd]
  · rw [toComplex_tProd, frontalSlice_tubeDFT_tProd]

private theorem exists_not_isConjEven_fin3 :
    ∃ W : ThirdOrderTensor ℂ 1 1 3,
      ¬ IsConjEven W ∧ ¬ ∃ A : ThirdOrderTensor ℝ 1 1 3, tubeDFT (toComplex A) = W := by
  let W : ThirdOrderTensor ℂ 1 1 3 :=
    ofFn fun _ _ k ↦ if k = 1 then (1 : ℂ) else if k = 2 then (2 : ℂ) else 0
  have hnot : ¬ IsConjEven W := by
    intro h
    have h1 := h 0 0 1
    have hneg : (-(1 : Fin 3)) = 2 := by decide
    rw [hneg] at h1
    simp [W] at h1
  exact ⟨W, hnot, fun hex ↦ hnot ((exists_toComplex_tubeDFT_eq_iff_isConjEven W).mp hex)⟩

/-- For all nonzero dimensions `N₁, N₂, N₃`, there exists a complex tensor failing
conjugate-even symmetry and hence lying outside the image of `tubeDFT ∘ toComplex`. -/
theorem exists_not_isConjEven (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃] :
    ∃ W : ThirdOrderTensor ℂ N₁ N₂ N₃,
      ¬ IsConjEven W ∧ ¬ ∃ A : ThirdOrderTensor ℝ N₁ N₂ N₃, tubeDFT (toComplex A) = W := by
  let W : ThirdOrderTensor ℂ N₁ N₂ N₃ :=
    ofFn fun i j k ↦ if i = 0 ∧ j = 0 ∧ k = 0 then Complex.I else 0
  have hnot : ¬ IsConjEven W := by
    intro h
    have h0 := h 0 0 0
    have hval : W.entry 0 0 0 = Complex.I := by simp [W]
    rw [neg_zero, hval, RCLike.star_def, Complex.conj_I] at h0
    have him := congrArg Complex.im h0
    norm_num at him
  exact ⟨W, hnot, fun hex ↦ hnot ((exists_toComplex_tubeDFT_eq_iff_isConjEven W).mp hex)⟩

end Witnesses

/-! ### 6. Canonical Fourier bridges to `Matrix.TProduct` and `TubalTensor` -/

section Bridge

private lemma zmod_finEquiv_eq_natCast {n : ℕ} [NeZero n] (x : Fin n) :
    ZMod.finEquiv n x = ((x : ℕ) : ZMod n) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    have hval : (ZMod.finEquiv (m + 1) x).val = (x : ℕ) := rfl
    rw [← ZMod.natCast_zmod_val (ZMod.finEquiv (m + 1) x), hval]

private lemma exp_neg_two_pi_I_eq_stdAddChar {N₃ : ℕ} [NeZero N₃] (k d : Fin N₃) :
    Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (N₃ : ℂ)) =
      (ZMod.stdAddChar (-(ZMod.finEquiv N₃ d * ZMod.finEquiv N₃ k)) : ℂ) := by
  rw [zmod_finEquiv_eq_natCast, zmod_finEquiv_eq_natCast]
  have hcast :
      -(((d : ℕ) : ZMod N₃) * ((k : ℕ) : ZMod N₃)) =
        (((-((d : ℤ) * (k : ℤ)) : ℤ)) : ZMod N₃) := by
    push_cast; ring
  rw [hcast, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

private lemma exp_pos_two_pi_I_eq_stdAddChar {N₃ : ℕ} [NeZero N₃] (k d : Fin N₃) :
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (N₃ : ℂ)) =
      (ZMod.stdAddChar (ZMod.finEquiv N₃ k * ZMod.finEquiv N₃ d) : ℂ) := by
  rw [zmod_finEquiv_eq_natCast, zmod_finEquiv_eq_natCast]
  have hcast :
      (((k : ℕ) : ZMod N₃) * ((d : ℕ) : ZMod N₃)) =
        ((((k : ℤ) * (d : ℤ) : ℤ)) : ZMod N₃) := by
    push_cast; ring
  rw [hcast, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

/-- Slicewise bridge between `tubeDFT (toComplex A)` and `Matrix.TProduct.fft3`. -/
theorem frontalSlice_tubeDFT_toComplex_eq_fft3 {N₁ N₂ N₃ : ℕ} [NeZero N₃]
    (A : ThirdOrderTensor ℝ N₁ N₂ N₃) (k : Fin N₃) :
    (tubeDFT (toComplex A)).frontalSlice k =
      Matrix.TProduct.fft3 (toTProductEquiv ℝ N₁ N₂ N₃ A) k := by
  ext i j
  rw [frontalSlice_apply, entry_tubeDFT, Matrix.TProduct.fft3_apply]
  refine Fintype.sum_equiv (ZMod.finEquiv N₃).toEquiv _ _ fun d ↦ ?_
  have heq : (ZMod.finEquiv N₃).toEquiv d = ZMod.finEquiv N₃ d := rfl
  rw [heq, RingEquiv.symm_apply_apply, entry_toComplex, toTProductEquiv_apply,
    exp_neg_two_pi_I_eq_stdAddChar]

/-- Bridge identifying `toTProductEquiv ℂ N₁ N₂ N₃ (tubeIDFT W)` with
`Matrix.TProduct.ifft3 W.frontalSlice`. -/
theorem toTProductEquiv_tubeIDFT_eq_ifft3 {N₁ N₂ N₃ : ℕ} [NeZero N₃]
    (W : ThirdOrderTensor ℂ N₁ N₂ N₃) :
    toTProductEquiv ℂ N₁ N₂ N₃ (tubeIDFT W) = Matrix.TProduct.ifft3 W.frontalSlice := by
  funext i j d
  rw [toTProductEquiv_apply, entry_tubeIDFT, Matrix.TProduct.ifft3_apply]
  congr 1
  refine Fintype.sum_equiv (ZMod.finEquiv N₃).toEquiv _ _ fun k ↦ ?_
  have heq : (ZMod.finEquiv N₃).toEquiv k = ZMod.finEquiv N₃ k := rfl
  rw [heq, RingEquiv.symm_apply_apply, frontalSlice_apply, exp_pos_two_pi_I_eq_stdAddChar]

/-- Bridge identifying `toTubalTensorEquiv ℂ N₁ N₂ N₃ (tubeDFT (toComplex A))` with
`TubalTensor.mode3DFT (TubalTensor.ofRealTensor (toTubalTensorEquiv ℝ N₁ N₂ N₃ A))`. -/
theorem toTubalTensorEquiv_tubeDFT_toComplex {N₁ N₂ N₃ : ℕ}
    (A : ThirdOrderTensor ℝ N₁ N₂ N₃) :
    toTubalTensorEquiv ℂ N₁ N₂ N₃ (tubeDFT (toComplex A)) =
      TubalTensor.mode3DFT (TubalTensor.ofRealTensor (toTubalTensorEquiv ℝ N₁ N₂ N₃ A)) := by
  funext i j k
  rw [toTubalTensorEquiv_apply, entry_tubeDFT, TubalTensor.mode3DFT_def,
    TubalTensor.mode3Prod_apply]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [TubalTensor.ofRealTensor_apply, toTubalTensorEquiv_apply, entry_toComplex]
  rfl

/-- Bridge identifying `toTubalTensorEquiv ℂ N₁ N₂ N₃ (tubeIDFT W)` with
`TubalTensor.mode3IDFT (toTubalTensorEquiv ℂ N₁ N₂ N₃ W)`. -/
theorem toTubalTensorEquiv_tubeIDFT {N₁ N₂ N₃ : ℕ}
    (W : ThirdOrderTensor ℂ N₁ N₂ N₃) :
    toTubalTensorEquiv ℂ N₁ N₂ N₃ (tubeIDFT W) =
      TubalTensor.mode3IDFT (toTubalTensorEquiv ℂ N₁ N₂ N₃ W) := by
  funext i j d
  have hidft :
      TubalTensor.mode3IDFT (toTubalTensorEquiv ℂ N₁ N₂ N₃ W) i j d =
        ∑ k : Fin N₃,
          (((N₃ : ℂ)⁻¹) • (TubalTensor.dftMatrix N₃).conjTranspose) d k *
            W.entry i j k :=
    rfl
  rw [toTubalTensorEquiv_apply, entry_tubeIDFT, hidft, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.conjTranspose_apply]
  have hdft :
      TubalTensor.dftMatrix N₃ k d =
        Complex.exp (-2 * Real.pi * Complex.I * ((k : ℕ) : ℂ) * ((d : ℕ) : ℂ) / (N₃ : ℂ)) :=
    rfl
  rw [hdft, exp_neg_two_pi_I_eq_star, star_star]
  ring

end Bridge

end Matrix.ThirdOrderTensor

end PaperLib
