module

public import PaperLib.Analysis.Fourier.ProductTorus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.Analysis.Fourier.ZMod

import Mathlib.Algebra.Ring.GeomSum

/-!
# Multi-Dimensional Unitary DFT, Multi-Circulant Diagonalization, and Multi-Toeplitz Embeddings

Multi-dimensional discrete Fourier analysis on arbitrary finite product cyclic grids
`(i : ι) → ZMod (M i)` (`[Fintype ι] [DecidableEq ι]`, `[∀ i, NeZero (M i)]`), diagonalization
of multi-level circulant matrices, canonical minimal `(2 * N i - 1)`-periodic circulant embedding
of multi-level Toeplitz matrices on `(i : ι) → Fin (N i)`, and real-spectrum quadratic-form
representations for symmetric multi-level Toeplitz matrices.

## Main declarations

* `ZMod.prodUnitaryDFT`, `ZMod.prodUnitaryDFT_def`, `ZMod.prodUnitaryDFT_apply`,
  `ZMod.prodUnitaryDFT_transpose`, `ZMod.prodUnitaryDFT_mul_conjTranspose`,
  `ZMod.conjTranspose_mul_prodUnitaryDFT`, `ZMod.sum_norm_sq_prodUnitaryDFT_mulVec`,
  `ZMod.im_prodUnitaryDFT_mulVec_of_even`: multi-dimensional unitary DFT matrix on
  `(i : ι) → ZMod (M i)`, unitarity, Parseval–Plancherel identity, and real-spectrum property for
  even real signals.
* `Matrix.IsMultiCirculant`, `Matrix.isMultiCirculant_def`, `Matrix.isMultiCirculant_iff`,
  `Matrix.multiCirculant_eq_circulant`, `Matrix.isMultiCirculant_multiCirculant`,
  `Matrix.IsMultiCirculant.eq_multiCirculant_firstCol`,
  `Matrix.IsMultiCirculant.eq_conjTranspose_mul_diagonal_prodUnitaryDFT`: multi-level circulant
  matrices (reusing `Matrix.multiCirculant` from `PaperLib.Analysis.Fourier.ProductTorus`) and
  their unitary spectral diagonalization via `ZMod.prodUnitaryDFT`.
* `Matrix.IsMultiToeplitz`, `Matrix.isMultiToeplitz_def`, `Matrix.isMultiToeplitz_iff`,
  `Matrix.IsMultiToeplitz.transpose`, `Matrix.IsMultiToeplitz.map`, `Matrix.multiZeroPad`,
  `Matrix.toeplitzCirculantKernel`,
  `Matrix.IsMultiToeplitz.multiZeroPad_conjTranspose_mul_multiCirculant`,
  `Matrix.toeplitzEigenvalues`,
  `Matrix.IsMultiToeplitz.eq_conjTranspose_multiZeroPad_mul_diagonal_prodUnitaryDFT`,
  `Matrix.IsMultiToeplitz.even_toeplitzCirculantKernel_of_isSymm`,
  `Matrix.IsMultiToeplitz.im_toeplitzEigenvalues_eq_zero_of_isSymm`,
  `Matrix.IsMultiToeplitz.quadForm_eq_sum_re_mul_norm_sq`,
  `Matrix.IsMultiToeplitz.quadForm_eq_sum_re_mul_norm_sq_real`: multi-level Toeplitz matrices,
  minimal zero-padded circulant embedding, and spectral quadratic-form decomposition.
* `Matrix.exists_nontrivial_isMultiCirculant_finTwo`,
  `Matrix.exists_symm_isMultiToeplitz_not_isMultiCirculant_finTwo`,
  `Matrix.exists_nonsymm_isMultiToeplitz_im_toeplitzEigenvalues_ne_zero_finOne`: concrete
  non-vacuity and sharpness witnesses on `Fin 2` (`N = ![2, 3]`) and `Fin 1` (`N = ![2]`).
-/

public section

noncomputable section

open scoped BigOperators Matrix Real

namespace ZMod

section ProductUnitaryDFT

private lemma prod_inv_sqrt_eq_inv_sqrt_prod {ι : Type*} [Fintype ι] (M : ι → ℕ) :
    (∏ i : ι, (Real.sqrt (M i) : ℂ)⁻¹) = (Real.sqrt ((∏ i : ι, M i : ℕ) : ℝ) : ℂ)⁻¹ := by
  classical
  have haux : ∀ s : Finset ι, ∏ i ∈ s, Real.sqrt (M i : ℝ) = Real.sqrt (∏ i ∈ s, (M i : ℝ)) :=
    fun s ↦ Finset.induction_on s (by simp) fun a s ha ih ↦ by
      rw [Finset.prod_insert ha, ih, Finset.prod_insert ha, Real.sqrt_mul (Nat.cast_nonneg (M a))]
  have hprod : ∏ i : ι, Real.sqrt (M i : ℝ) = Real.sqrt ((∏ i : ι, M i : ℕ) : ℝ) := by
    rw [haux Finset.univ, Nat.cast_prod]
  rw [Finset.prod_inv_distrib, ← Complex.ofReal_prod, hprod]

private lemma star_stdAddChar {n : ℕ} [NeZero n] (a : ZMod n) :
    star (stdAddChar a) = stdAddChar (-a) := by
  rw [stdAddChar_apply, stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj,
    Complex.star_def]

private lemma sum_stdAddChar_mul_star {n : ℕ} [NeZero n] (a b : ZMod n) :
    ∑ x : ZMod n, (Real.sqrt n : ℂ)⁻¹ * stdAddChar (-(a * x)) *
      star ((Real.sqrt n : ℂ)⁻¹ * stdAddChar (-(b * x))) = if a = b then 1 else 0 := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hsq : (Real.sqrt n : ℂ)⁻¹ * (Real.sqrt n : ℂ)⁻¹ = (n : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n),
      Complex.ofReal_natCast]
  have hterm : ∀ x : ZMod n,
      (Real.sqrt n : ℂ)⁻¹ * stdAddChar (-(a * x)) *
        star ((Real.sqrt n : ℂ)⁻¹ * stdAddChar (-(b * x))) =
      (n : ℂ)⁻¹ * stdAddChar ((b - a) * x) := fun x ↦ by
    rw [star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
      star_stdAddChar]
    have hchar : stdAddChar (-(a * x)) * stdAddChar (-(-(b * x))) = stdAddChar ((b - a) * x) := by
      rw [← AddChar.map_add_eq_mul]; congr 1; ring
    linear_combination stdAddChar ((b - a) * x) * hsq +
      ((Real.sqrt n : ℂ)⁻¹ * (Real.sqrt n : ℂ)⁻¹) * hchar
  simp_rw [hterm, ← Finset.mul_sum]
  have hsum : ∑ x : ZMod n, stdAddChar ((b - a) * x) = if b - a = 0 then (n : ℂ) else 0 := by
    split_ifs with h
    · simp only [h, zero_mul, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ,
        ZMod.card, nsmul_eq_mul, mul_one]
    · exact AddChar.sum_eq_zero_of_ne_one (isPrimitive_stdAddChar n h)
  rw [hsum]
  split_ifs with h1 h2 h2
  · exact inv_mul_cancel₀ hn
  · exact absurd (sub_eq_zero.mp h1).symm h2
  · exact absurd (sub_eq_zero.mpr h2.symm) h1
  · exact mul_zero _

private lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]

/-- Multi-dimensional unitary DFT matrix on the finite product cyclic group
`(i : ι) → ZMod (M i)`. -/
def prodUnitaryDFT {ι : Type*} [Fintype ι] (M : ι → ℕ) [∀ i, NeZero (M i)] :
    Matrix ((i : ι) → ZMod (M i)) ((i : ι) → ZMod (M i)) ℂ :=
  Matrix.of fun ω x ↦ (∏ i : ι, (Real.sqrt (M i) : ℂ)⁻¹) * ∏ i : ι, stdAddChar (-(ω i * x i))

theorem prodUnitaryDFT_def {ι : Type*} [Fintype ι] (M : ι → ℕ) [∀ i, NeZero (M i)] :
    prodUnitaryDFT M = Matrix.of fun ω x ↦
      (∏ i : ι, (Real.sqrt (M i) : ℂ)⁻¹) * ∏ i : ι, stdAddChar (-(ω i * x i)) := by rfl

@[simp, grind =] theorem prodUnitaryDFT_apply {ι : Type*} [Fintype ι] (M : ι → ℕ)
    [∀ i, NeZero (M i)] (ω x : (i : ι) → ZMod (M i)) :
    prodUnitaryDFT M ω x =
      (∏ i : ι, (Real.sqrt (M i) : ℂ)⁻¹) * ∏ i : ι, stdAddChar (-(ω i * x i)) := by rfl

/-- Entry formula for `ZMod.prodUnitaryDFT M` with combined normalization factor
`(Real.sqrt (∏ i, M i : ℕ) : ℂ)⁻¹`. -/
theorem prodUnitaryDFT_apply_eq_inv_sqrt_prod {ι : Type*} [Fintype ι] (M : ι → ℕ)
    [∀ i, NeZero (M i)] (ω x : (i : ι) → ZMod (M i)) :
    prodUnitaryDFT M ω x =
      (Real.sqrt ((∏ i : ι, M i : ℕ) : ℝ) : ℂ)⁻¹ * ∏ i : ι, stdAddChar (-(ω i * x i)) := by
  rw [prodUnitaryDFT_apply, prod_inv_sqrt_eq_inv_sqrt_prod]

/-- Symmetry of `ZMod.prodUnitaryDFT M`: `(prodUnitaryDFT M)ᵀ = prodUnitaryDFT M`. -/
@[simp] theorem prodUnitaryDFT_transpose {ι : Type*} [Fintype ι] (M : ι → ℕ)
    [∀ i, NeZero (M i)] : (prodUnitaryDFT M)ᵀ = prodUnitaryDFT M := by
  ext ω x; simp only [Matrix.transpose_apply, prodUnitaryDFT_apply]
  congr 1; exact Finset.prod_congr rfl fun i _ ↦ by rw [mul_comm]

/-- Right unitarity of `ZMod.prodUnitaryDFT`: `prodUnitaryDFT M * (prodUnitaryDFT M)ᴴ = 1`. -/
@[simp] theorem prodUnitaryDFT_mul_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ℕ) [∀ i, NeZero (M i)] : prodUnitaryDFT M * (prodUnitaryDFT M)ᴴ = 1 := by
  classical
  ext ω₁ ω₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  let g : ∀ i, ZMod (M i) → ℂ := fun i y ↦
    (Real.sqrt (M i) : ℂ)⁻¹ * stdAddChar (-(ω₁ i * y)) *
      star ((Real.sqrt (M i) : ℂ)⁻¹ * stdAddChar (-(ω₂ i * y)))
  have hterm : ∀ x : (i : ι) → ZMod (M i),
      prodUnitaryDFT M ω₁ x * (prodUnitaryDFT M)ᴴ x ω₂ = ∏ i : ι, g i (x i) := fun x ↦ by
    rw [Matrix.conjTranspose_apply, prodUnitaryDFT_apply, prodUnitaryDFT_apply,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, star_prod, ← Finset.prod_mul_distrib]
  have hprod_sum :
      (∑ x : (i : ι) → ZMod (M i), ∏ i : ι, g i (x i)) = ∏ i : ι, ∑ y : ZMod (M i), g i y := by
    rw [← Fintype.piFinset_univ]
    exact (Finset.prod_univ_sum (fun _ : ι ↦ (Finset.univ : Finset (ZMod (M _)))) g).symm
  simp_rw [hterm]
  rw [hprod_sum]
  have h1d : ∀ i : ι, (∑ y : ZMod (M i), g i y) = if ω₁ i = ω₂ i then 1 else 0 :=
    fun i ↦ sum_stdAddChar_mul_star (ω₁ i) (ω₂ i)
  simp_rw [h1d]
  by_cases h : ω₁ = ω₂
  · subst h; simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Left unitarity of `ZMod.prodUnitaryDFT`: `(prodUnitaryDFT M)ᴴ * prodUnitaryDFT M = 1`. -/
@[simp] theorem conjTranspose_mul_prodUnitaryDFT {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ℕ) [∀ i, NeZero (M i)] : (prodUnitaryDFT M)ᴴ * prodUnitaryDFT M = 1 := by
  have htr : ((prodUnitaryDFT M)ᴴ)ᵀ = (prodUnitaryDFT M)ᴴ := by
    ext x ω; simp only [Matrix.transpose_apply, Matrix.conjTranspose_apply, prodUnitaryDFT_apply]
    congr 2; exact Finset.prod_congr rfl fun i _ ↦ by rw [mul_comm]
  simpa only [Matrix.transpose_mul, Matrix.transpose_one, prodUnitaryDFT_transpose, htr] using
    congrArg Matrix.transpose (prodUnitaryDFT_mul_conjTranspose M)

theorem prodUnitaryDFT_conjTranspose_mulVec_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ℕ) [∀ i, NeZero (M i)] (v : ((i : ι) → ZMod (M i)) → ℂ) :
    (prodUnitaryDFT M)ᴴ *ᵥ (prodUnitaryDFT M *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, conjTranspose_mul_prodUnitaryDFT, Matrix.one_mulVec]

theorem prodUnitaryDFT_mulVec_conjTranspose_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ℕ) [∀ i, NeZero (M i)] (v : ((i : ι) → ZMod (M i)) → ℂ) :
    prodUnitaryDFT M *ᵥ ((prodUnitaryDFT M)ᴴ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, prodUnitaryDFT_mul_conjTranspose, Matrix.one_mulVec]

/-- Parseval–Plancherel norm-square identity for `ZMod.prodUnitaryDFT`. -/
theorem sum_norm_sq_prodUnitaryDFT_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ℕ) [∀ i, NeZero (M i)] (v : ((i : ι) → ZMod (M i)) → ℂ) :
    ∑ ω, ‖(prodUnitaryDFT M *ᵥ v) ω‖ ^ 2 = ∑ x, ‖v x‖ ^ 2 := by
  have hdot : dotProduct (star (prodUnitaryDFT M *ᵥ v)) (prodUnitaryDFT M *ᵥ v) =
      dotProduct (star v) v := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      conjTranspose_mul_prodUnitaryDFT, Matrix.one_mulVec]
  have hre : ∀ u : ((i : ι) → ZMod (M i)) → ℂ, (dotProduct (star u) u).re = ∑ x, ‖u x‖ ^ 2 :=
    fun u ↦ by
      rw [dotProduct, Complex.re_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [Pi.star_apply, star_mul_self_eq_norm_sq, Complex.ofReal_re]
  simpa only [hre] using congrArg Complex.re hdot

/-- Parseval–Plancherel identity for `ZMod.prodUnitaryDFT` applied to a real vector. -/
theorem sum_norm_sq_prodUnitaryDFT_mulVec_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ℕ) [∀ i, NeZero (M i)] (v : ((i : ι) → ZMod (M i)) → ℝ) :
    ∑ ω, ‖(prodUnitaryDFT M *ᵥ (fun x ↦ (v x : ℂ))) ω‖ ^ 2 = ∑ x, v x ^ 2 := by
  rw [sum_norm_sq_prodUnitaryDFT_mulVec]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma star_prodUnitaryDFT_entry {ι : Type*} [Fintype ι] (M : ι → ℕ) [∀ i, NeZero (M i)]
    (ω x : (i : ι) → ZMod (M i)) : star (prodUnitaryDFT M ω x) = prodUnitaryDFT M (-ω) x := by
  rw [prodUnitaryDFT_apply, prodUnitaryDFT_apply, star_mul', star_prod, star_prod]
  congr 1
  · exact Finset.prod_congr rfl fun i _ ↦ by rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  · exact Finset.prod_congr rfl fun i _ ↦ by rw [star_stdAddChar, Pi.neg_apply, neg_mul, neg_neg]

/-- Conjugate symmetry of `ZMod.prodUnitaryDFT` applied to a complex vector. -/
theorem star_prodUnitaryDFT_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ℕ) [∀ i, NeZero (M i)] (v : ((i : ι) → ZMod (M i)) → ℂ)
    (ω : (i : ι) → ZMod (M i)) :
    star ((prodUnitaryDFT M *ᵥ v) ω) = (prodUnitaryDFT M *ᵥ (fun x ↦ star (v x))) (-ω) := by
  simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', star_prodUnitaryDFT_entry]

/-- Conjugate invariance of `ZMod.prodUnitaryDFT` on an even real-valued signal. -/
theorem star_prodUnitaryDFT_mulVec_of_even {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ℕ) [∀ i, NeZero (M i)] {f : ((i : ι) → ZMod (M i)) → ℝ}
    (hf : ∀ x, f (-x) = f x) (ω : (i : ι) → ZMod (M i)) :
    star ((prodUnitaryDFT M *ᵥ (fun x ↦ (f x : ℂ))) ω) =
      (prodUnitaryDFT M *ᵥ (fun x ↦ (f x : ℂ))) ω := by
  rw [star_prodUnitaryDFT_mulVec]
  have hconj : (fun x ↦ star ((f x : ℂ))) = fun x ↦ (f x : ℂ) := by
    ext x; rw [Complex.star_def, Complex.conj_ofReal]
  rw [hconj]
  simp only [Matrix.mulVec, dotProduct]
  refine Fintype.sum_equiv (Equiv.neg ((i : ι) → ZMod (M i))) _ _ fun x ↦ ?_
  simp only [Equiv.neg_apply, hf x]
  congr 1; rw [prodUnitaryDFT_apply, prodUnitaryDFT_apply]
  congr 1; exact Finset.prod_congr rfl fun i _ ↦ by simp

/-- The multi-dimensional unitary DFT of an even real-valued function on `(i : ι) → ZMod (M i)` is
purely real (has zero imaginary part at every frequency). -/
theorem im_prodUnitaryDFT_mulVec_of_even {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ℕ) [∀ i, NeZero (M i)] {f : ((i : ι) → ZMod (M i)) → ℝ}
    (hf : ∀ x, f (-x) = f x) (ω : (i : ι) → ZMod (M i)) :
    ((prodUnitaryDFT M *ᵥ (fun x ↦ (f x : ℂ))) ω).im = 0 := by
  have h := star_prodUnitaryDFT_mulVec_of_even M hf ω
  rw [Complex.star_def] at h
  exact Complex.conj_eq_iff_im.mp h

end ProductUnitaryDFT

end ZMod

namespace Matrix

/-! ### Multi-Level Circulant Matrices and Unitary Fourier Diagonalization -/

section MultiCirculant

variable {ι : Type*}

/-- A matrix `A` indexed by `(i : ι) → ZMod (M i)` is *multi-level circulant* if it is invariant
under simultaneous periodic shifts of row and column multi-indices. -/
def IsMultiCirculant (M : ι → ℕ) {R : Type*}
    (A : Matrix ((i : ι) → ZMod (M i)) ((i : ι) → ZMod (M i)) R) : Prop :=
  ∀ x y s, A (x + s) (y + s) = A x y

theorem isMultiCirculant_def (M : ι → ℕ) {R : Type*}
    (A : Matrix ((i : ι) → ZMod (M i)) ((i : ι) → ZMod (M i)) R) :
    IsMultiCirculant M A = ∀ x y s, A (x + s) (y + s) = A x y := by rfl

@[simp, grind =] theorem isMultiCirculant_iff (M : ι → ℕ) {R : Type*}
    (A : Matrix ((i : ι) → ZMod (M i)) ((i : ι) → ZMod (M i)) R) :
    IsMultiCirculant M A ↔ ∀ x y s, A (x + s) (y + s) = A x y := by rfl

/-- `Matrix.multiCirculant M c` coincides with `Matrix.circulant c` on `(i : ι) → ZMod (M i)`. -/
theorem multiCirculant_eq_circulant (M : ι → ℕ) {R : Type*} (c : ((i : ι) → ZMod (M i)) → R) :
    multiCirculant M c = circulant c := multiCirculant_def M c

/-- Every matrix constructed via `Matrix.multiCirculant` satisfies `Matrix.IsMultiCirculant`. -/
theorem isMultiCirculant_multiCirculant (M : ι → ℕ) {R : Type*}
    (c : ((i : ι) → ZMod (M i)) → R) : IsMultiCirculant M (multiCirculant M c) :=
  fun x y s ↦ by simp only [multiCirculant_apply, add_sub_add_right_eq_sub]

/-- A multi-level circulant matrix is uniquely determined by its column `0`. -/
theorem IsMultiCirculant.eq_multiCirculant_firstCol {M : ι → ℕ} {R : Type*}
    {A : Matrix ((i : ι) → ZMod (M i)) ((i : ι) → ZMod (M i)) R} (hA : IsMultiCirculant M A) :
    A = multiCirculant M (fun x ↦ A x 0) := by
  ext x y; rw [multiCirculant_apply]; simpa only [sub_add_cancel, zero_add] using hA (x - y) 0 y

/-- A matrix on `(i : ι) → ZMod (M i)` is multi-level circulant if and only if it equals
`Matrix.multiCirculant M c` for some generator `c`. -/
theorem isMultiCirculant_iff_exists_multiCirculant (M : ι → ℕ) {R : Type*}
    (A : Matrix ((i : ι) → ZMod (M i)) ((i : ι) → ZMod (M i)) R) :
    IsMultiCirculant M A ↔ ∃ c, A = multiCirculant M c :=
  ⟨fun hA ↦ ⟨fun x ↦ A x 0, hA.eq_multiCirculant_firstCol⟩,
    fun ⟨c, h⟩ ↦ h ▸ isMultiCirculant_multiCirculant M c⟩

theorem isMultiCirculant_zero (M : ι → ℕ) {R : Type*} [Zero R] :
    IsMultiCirculant M (0 : Matrix ((i : ι) → ZMod (M i)) ((i : ι) → ZMod (M i)) R) :=
  fun _ _ _ ↦ rfl

theorem isMultiCirculant_one [Fintype ι] (M : ι → ℕ) {R : Type*} [Zero R] [One R] :
    IsMultiCirculant M (1 : Matrix ((i : ι) → ZMod (M i)) ((i : ι) → ZMod (M i)) R) :=
  fun x y s ↦ by
    classical
    rw [Matrix.one_apply, Matrix.one_apply, if_congr (add_left_inj s) rfl rfl]

theorem IsMultiCirculant.add {M : ι → ℕ} {R : Type*} [Add R]
    {A B : Matrix ((i : ι) → ZMod (M i)) ((i : ι) → ZMod (M i)) R}
    (hA : IsMultiCirculant M A) (hB : IsMultiCirculant M B) : IsMultiCirculant M (A + B) :=
  fun x y s ↦ by rw [Matrix.add_apply, Matrix.add_apply, hA x y s, hB x y s]

theorem IsMultiCirculant.smul {M : ι → ℕ} {S R : Type*} [SMul S R] (c : S)
    {A : Matrix ((i : ι) → ZMod (M i)) ((i : ι) → ZMod (M i)) R}
    (hA : IsMultiCirculant M A) : IsMultiCirculant M (c • A) :=
  fun x y s ↦ by rw [Matrix.smul_apply, Matrix.smul_apply, hA x y s]

theorem IsMultiCirculant.map {M : ι → ℕ} {R S : Type*} (f : R → S)
    {A : Matrix ((i : ι) → ZMod (M i)) ((i : ι) → ZMod (M i)) R}
    (hA : IsMultiCirculant M A) : IsMultiCirculant M (A.map f) :=
  fun x y s ↦ by rw [Matrix.map_apply, Matrix.map_apply, hA x y s]

theorem IsMultiCirculant.transpose {M : ι → ℕ} {R : Type*}
    {A : Matrix ((i : ι) → ZMod (M i)) ((i : ι) → ZMod (M i)) R}
    (hA : IsMultiCirculant M A) : IsMultiCirculant M Aᵀ := fun x y s ↦ hA y x s

theorem IsMultiCirculant.conjTranspose {M : ι → ℕ} {R : Type*} [Star R]
    {A : Matrix ((i : ι) → ZMod (M i)) ((i : ι) → ZMod (M i)) R}
    (hA : IsMultiCirculant M A) : IsMultiCirculant M Aᴴ := fun x y s ↦ congrArg star (hA y x s)

theorem IsMultiCirculant.mul [Fintype ι] [DecidableEq ι] {M : ι → ℕ} [∀ i, NeZero (M i)]
    {R : Type*} [NonUnitalNonAssocSemiring R]
    {A B : Matrix ((i : ι) → ZMod (M i)) ((i : ι) → ZMod (M i)) R}
    (hA : IsMultiCirculant M A) (hB : IsMultiCirculant M B) : IsMultiCirculant M (A * B) := by
  rw [hA.eq_multiCirculant_firstCol, hB.eq_multiCirculant_firstCol,
    multiCirculant_eq_circulant, multiCirculant_eq_circulant, circulant_mul,
    ← multiCirculant_eq_circulant]
  exact isMultiCirculant_multiCirculant M _

/-- Intertwining identity `prodUnitaryDFT M * multiCirculant M c = diagonal lam * prodUnitaryDFT M`.
-/
theorem prodUnitaryDFT_mul_multiCirculant [Fintype ι] [DecidableEq ι]
    (M : ι → ℕ) [∀ i, NeZero (M i)] (c : ((i : ι) → ZMod (M i)) → ℂ) :
    ZMod.prodUnitaryDFT M * multiCirculant M c =
      diagonal (fun ω ↦ (Real.sqrt (∏ i, M i : ℕ) : ℂ) *
        (ZMod.prodUnitaryDFT M *ᵥ c) ω) * ZMod.prodUnitaryDFT M := by
  have hprod_pos : 0 < (∏ i : ι, M i : ℕ) := Finset.prod_pos fun i _ ↦ NeZero.pos (M i)
  have hsqrt_ne : (Real.sqrt ((∏ i : ι, M i : ℕ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hprod_pos)).ne'
  ext ω y
  rw [Matrix.mul_apply, Matrix.diagonal_mul]
  simp only [multiCirculant_apply, mulVec, dotProduct]
  have hshift :
      ∑ x : (i : ι) → ZMod (M i), ZMod.prodUnitaryDFT M ω x * c (x - y) =
        ∑ z : (i : ι) → ZMod (M i), ZMod.prodUnitaryDFT M ω (z + y) * c z :=
    (Fintype.sum_equiv (Equiv.addRight y) _ _ fun z ↦ by simp).symm
  rw [hshift, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hchar : ZMod.prodUnitaryDFT M ω (z + y) =
      (Real.sqrt (∏ i, M i : ℕ) : ℂ) * ZMod.prodUnitaryDFT M ω z * ZMod.prodUnitaryDFT M ω y := by
    rw [ZMod.prodUnitaryDFT_apply_eq_inv_sqrt_prod, ZMod.prodUnitaryDFT_apply_eq_inv_sqrt_prod,
      ZMod.prodUnitaryDFT_apply_eq_inv_sqrt_prod]
    have hprod : (∏ i : ι, ZMod.stdAddChar (-(ω i * (z + y) i))) =
        (∏ i : ι, ZMod.stdAddChar (-(ω i * z i))) *
          ∏ i : ι, ZMod.stdAddChar (-(ω i * y i)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← AddChar.map_add_eq_mul]; congr 1; simp only [Pi.add_apply]; ring
    rw [hprod]; field_simp [hsqrt_ne]
  rw [hchar]; ring

/-- Spectral decomposition of `Matrix.multiCirculant M c` via `ZMod.prodUnitaryDFT M`. -/
theorem multiCirculant_eq_conjTranspose_mul_diagonal_prodUnitaryDFT
    [Fintype ι] [DecidableEq ι] (M : ι → ℕ) [∀ i, NeZero (M i)]
    (c : ((i : ι) → ZMod (M i)) → ℂ) :
    multiCirculant M c = (ZMod.prodUnitaryDFT M)ᴴ *
      diagonal (fun ω ↦ (Real.sqrt (∏ i, M i : ℕ) : ℂ) *
        (ZMod.prodUnitaryDFT M *ᵥ c) ω) * ZMod.prodUnitaryDFT M := by
  rw [Matrix.mul_assoc, ← prodUnitaryDFT_mul_multiCirculant, ← Matrix.mul_assoc,
    ZMod.conjTranspose_mul_prodUnitaryDFT, Matrix.one_mul]

/-- Explicit unitary Fourier diagonalization of any multi-level circulant matrix `A` via its
column `0`. -/
theorem IsMultiCirculant.eq_conjTranspose_mul_diagonal_prodUnitaryDFT
    [Fintype ι] [DecidableEq ι] {M : ι → ℕ} [∀ i, NeZero (M i)]
    {A : Matrix ((i : ι) → ZMod (M i)) ((i : ι) → ZMod (M i)) ℂ} (hA : IsMultiCirculant M A) :
    A = (ZMod.prodUnitaryDFT M)ᴴ *
      diagonal (fun ω ↦ (Real.sqrt (∏ i, M i : ℕ) : ℂ) *
        (ZMod.prodUnitaryDFT M *ᵥ (fun x ↦ A x 0)) ω) * ZMod.prodUnitaryDFT M := by
  conv_lhs => rw [hA.eq_multiCirculant_firstCol]
  exact multiCirculant_eq_conjTranspose_mul_diagonal_prodUnitaryDFT M _

/-- Every matrix unitarily diagonalized by `ZMod.prodUnitaryDFT M` is multi-level circulant. -/
theorem isMultiCirculant_conjTranspose_mul_diagonal_prodUnitaryDFT
    [Fintype ι] [DecidableEq ι] (M : ι → ℕ) [∀ i, NeZero (M i)]
    (lam : ((i : ι) → ZMod (M i)) → ℂ) :
    IsMultiCirculant M ((ZMod.prodUnitaryDFT M)ᴴ * diagonal lam * ZMod.prodUnitaryDFT M) := by
  intro x y s
  simp only [Matrix.mul_apply, diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  simp only [Matrix.conjTranspose_apply, ZMod.prodUnitaryDFT_apply, star_mul', star_prod]
  have hprod : (∏ i : ι, star (ZMod.stdAddChar (-(ω i * (x + s) i)))) *
      (∏ i : ι, ZMod.stdAddChar (-(ω i * (y + s) i))) =
      (∏ i : ι, star (ZMod.stdAddChar (-(ω i * x i)))) *
        (∏ i : ι, ZMod.stdAddChar (-(ω i * y i))) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [ZMod.star_stdAddChar, ZMod.star_stdAddChar, ← AddChar.map_add_eq_mul,
      ← AddChar.map_add_eq_mul]
    congr 1; simp only [Pi.add_apply]; ring
  linear_combination
    ((∏ i : ι, star (Real.sqrt (M i) : ℂ)⁻¹) * lam ω * (∏ i : ι, (Real.sqrt (M i) : ℂ)⁻¹)) *
      hprod

/-- **Multi-Level Circulant Fourier Diagonalization Theorem**: a complex matrix `A` indexed by
`(i : ι) → ZMod (M i)` is multi-level circulant if and only if it is unitarily diagonalized by
`ZMod.prodUnitaryDFT M`. -/
theorem isMultiCirculant_iff_exists_diagonal_prodUnitaryDFT
    [Fintype ι] [DecidableEq ι] (M : ι → ℕ) [∀ i, NeZero (M i)]
    (A : Matrix ((i : ι) → ZMod (M i)) ((i : ι) → ZMod (M i)) ℂ) :
    IsMultiCirculant M A ↔ ∃ lam : ((i : ι) → ZMod (M i)) → ℂ,
      A = (ZMod.prodUnitaryDFT M)ᴴ * diagonal lam * ZMod.prodUnitaryDFT M :=
  ⟨fun hA ↦ ⟨_, hA.eq_conjTranspose_mul_diagonal_prodUnitaryDFT⟩,
    fun ⟨lam, h⟩ ↦ h ▸ isMultiCirculant_conjTranspose_mul_diagonal_prodUnitaryDFT M lam⟩

end MultiCirculant

/-! ### Multi-Level Toeplitz Matrices, Minimal Circulant Embedding, and Quadratic Forms -/

section MultiToeplitz

variable {ι : Type*}

/-- A matrix `T` indexed by `(i : ι) → Fin (N i)` is *multi-level Toeplitz* if `T x y` depends
only on the coordinatewise integer lag vector `i ↦ (x i : ℤ) - (y i : ℤ)`. -/
def IsMultiToeplitz (N : ι → ℕ) {R : Type*}
    (T : Matrix ((i : ι) → Fin (N i)) ((i : ι) → Fin (N i)) R) : Prop :=
  ∀ x y x' y', (∀ i, (x i : ℤ) - y i = (x' i : ℤ) - y' i) → T x y = T x' y'

theorem isMultiToeplitz_def (N : ι → ℕ) {R : Type*}
    (T : Matrix ((i : ι) → Fin (N i)) ((i : ι) → Fin (N i)) R) :
    IsMultiToeplitz N T =
      ∀ x y x' y', (∀ i, (x i : ℤ) - y i = (x' i : ℤ) - y' i) → T x y = T x' y' := by rfl

@[simp, grind =] theorem isMultiToeplitz_iff (N : ι → ℕ) {R : Type*}
    (T : Matrix ((i : ι) → Fin (N i)) ((i : ι) → Fin (N i)) R) :
    IsMultiToeplitz N T ↔
      ∀ x y x' y', (∀ i, (x i : ℤ) - y i = (x' i : ℤ) - y' i) → T x y = T x' y' := by rfl

theorem IsMultiToeplitz.transpose {N : ι → ℕ} {R : Type*}
    {T : Matrix ((i : ι) → Fin (N i)) ((i : ι) → Fin (N i)) R} (hT : IsMultiToeplitz N T) :
    IsMultiToeplitz N Tᵀ :=
  fun x y x' y' h ↦ hT y x y' x' fun i ↦ by have := h i; omega

theorem IsMultiToeplitz.map {N : ι → ℕ} {R S : Type*} (f : R → S)
    {T : Matrix ((i : ι) → Fin (N i)) ((i : ι) → Fin (N i)) R} (hT : IsMultiToeplitz N T) :
    IsMultiToeplitz N (T.map f) :=
  fun x y x' y' h ↦ congrArg f (hT x y x' y' h)

theorem IsMultiToeplitz.conjTranspose {N : ι → ℕ} {R : Type*} [Star R]
    {T : Matrix ((i : ι) → Fin (N i)) ((i : ι) → Fin (N i)) R} (hT : IsMultiToeplitz N T) :
    IsMultiToeplitz N Tᴴ :=
  hT.transpose.map star

theorem IsMultiToeplitz.add {N : ι → ℕ} {R : Type*} [Add R]
    {T₁ T₂ : Matrix ((i : ι) → Fin (N i)) ((i : ι) → Fin (N i)) R}
    (h₁ : IsMultiToeplitz N T₁) (h₂ : IsMultiToeplitz N T₂) : IsMultiToeplitz N (T₁ + T₂) :=
  fun x y x' y' h ↦ by rw [Matrix.add_apply, Matrix.add_apply, h₁ x y x' y' h, h₂ x y x' y' h]

theorem IsMultiToeplitz.smul {N : ι → ℕ} {S R : Type*} [SMul S R] (c : S)
    {T : Matrix ((i : ι) → Fin (N i)) ((i : ι) → Fin (N i)) R} (hT : IsMultiToeplitz N T) :
    IsMultiToeplitz N (c • T) :=
  fun x y x' y' h ↦ by rw [Matrix.smul_apply, Matrix.smul_apply, hT x y x' y' h]

theorem isMultiToeplitz_zero (N : ι → ℕ) {R : Type*} [Zero R] :
    IsMultiToeplitz N (0 : Matrix ((i : ι) → Fin (N i)) ((i : ι) → Fin (N i)) R) :=
  fun _ _ _ _ _ ↦ rfl

theorem isMultiToeplitz_one [Fintype ι] (N : ι → ℕ) {R : Type*} [Zero R] [One R] :
    IsMultiToeplitz N (1 : Matrix ((i : ι) → Fin (N i)) ((i : ι) → Fin (N i)) R) :=
  fun x y x' y' h ↦ by
    classical
    have hiff : x = y ↔ x' = y' := by
      simp only [funext_iff, Fin.ext_iff]
      exact forall_congr' fun i ↦ by have := h i; omega
    rw [Matrix.one_apply, Matrix.one_apply, if_congr hiff rfl rfl]

/-- For every `n ≥ 1`, the minimal circulant period `2 * n - 1` is nonzero. -/
scoped instance instNeZeroTwoMulSubOne (n : ℕ) [NeZero n] : NeZero (2 * n - 1) :=
  ⟨by have := NeZero.pos n; omega⟩

open scoped Matrix

/-- Canonical zero-padding isometry embedding `(i : ι) → Fin (N i)` into the minimal periodic
torus `(i : ι) → ZMod (2 * N i - 1)`. -/
def multiZeroPad [Fintype ι] (N : ι → ℕ) :
    Matrix ((i : ι) → ZMod (2 * N i - 1)) ((i : ι) → Fin (N i)) ℂ :=
  of fun r x ↦ if ∀ i, r i = ((x i : ℕ) : ZMod (2 * N i - 1)) then 1 else 0

theorem multiZeroPad_def [Fintype ι] (N : ι → ℕ) :
    multiZeroPad N =
      of fun r x ↦ if ∀ i, r i = ((x i : ℕ) : ZMod (2 * N i - 1)) then 1 else 0 := by rfl

@[simp, grind =] theorem multiZeroPad_apply [Fintype ι] (N : ι → ℕ)
    (r : (i : ι) → ZMod (2 * N i - 1)) (x : (i : ι) → Fin (N i)) :
    multiZeroPad N r x =
      if ∀ i, r i = ((x i : ℕ) : ZMod (2 * N i - 1)) then 1 else 0 := by rfl

private lemma natCast_zmod_injOn_fin {n : ℕ} [NeZero n] (a b : Fin n) :
    ((a : ℕ) : ZMod (2 * n - 1)) = ((b : ℕ) : ZMod (2 * n - 1)) ↔ a = b := by
  refine ⟨fun h ↦ Fin.ext ?_, fun h ↦ h ▸ rfl⟩
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast,
    Nat.mod_eq_of_lt (by have := a.isLt; have := NeZero.pos n; omega),
    Nat.mod_eq_of_lt (by have := b.isLt; have := NeZero.pos n; omega)] at hval
  exact hval

/-- `Matrix.multiZeroPad N` is an isometry: `(multiZeroPad N)ᴴ * multiZeroPad N = 1`. -/
@[simp] theorem conjTranspose_multiZeroPad_mul_multiZeroPad [Fintype ι] [DecidableEq ι]
    (N : ι → ℕ) [∀ i, NeZero (N i)] : (multiZeroPad N)ᴴ * multiZeroPad N = 1 := by
  ext x y; rw [Matrix.mul_apply, Matrix.one_apply]; simp_rw [Matrix.conjTranspose_apply]
  let r₀ : (i : ι) → ZMod (2 * N i - 1) := fun i ↦ ((x i : ℕ) : ZMod (2 * N i - 1))
  have hsum :
      ∑ r : (i : ι) → ZMod (2 * N i - 1), star (multiZeroPad N r x) * multiZeroPad N r y =
      star (multiZeroPad N r₀ x) * multiZeroPad N r₀ y := by
    refine Finset.sum_eq_single r₀ (fun r _ hr ↦ ?_) (fun hm ↦ (hm (Finset.mem_univ _)).elim)
    have hnot : ¬ ∀ i, r i = ((x i : ℕ) : ZMod (2 * N i - 1)) := fun hall ↦ hr (funext hall)
    simp [multiZeroPad_apply, hnot]
  rw [hsum]
  have hr₀ : ∀ i, r₀ i = ((x i : ℕ) : ZMod (2 * N i - 1)) := fun _ ↦ rfl
  have hiff : (∀ i, ((x i : ℕ) : ZMod (2 * N i - 1)) = ((y i : ℕ) : ZMod (2 * N i - 1))) ↔
      x = y := by simp only [natCast_zmod_injOn_fin, funext_iff]
  simp only [multiZeroPad_apply, hr₀, forall_true_iff, ↓reduceIte, star_one, one_mul, hiff]

/-- Canonical minimal `(2 * N i - 1)`-periodic circulant generator associated to a multi-level
Toeplitz matrix `T` on `(i : ι) → Fin (N i)`. -/
def toeplitzCirculantKernel (N : ι → ℕ) [∀ i, NeZero (N i)] {R : Type*}
    (T : Matrix ((i : ι) → Fin (N i)) ((i : ι) → Fin (N i)) R)
    (r : (i : ι) → ZMod (2 * N i - 1)) : R :=
  T (fun i ↦ if h : (r i).val < N i then ⟨(r i).val, h⟩ else 0)
    (fun i ↦ if h : (r i).val < N i then 0 else
      ⟨(2 * N i - 1) - (r i).val, by have := ZMod.val_lt (r i); have := NeZero.pos (N i); omega⟩)

theorem toeplitzCirculantKernel_def (N : ι → ℕ) [∀ i, NeZero (N i)] {R : Type*}
    (T : Matrix ((i : ι) → Fin (N i)) ((i : ι) → Fin (N i)) R) (r : (i : ι) → ZMod (2 * N i - 1)) :
    toeplitzCirculantKernel N T r = T (fun i ↦ if h : (r i).val < N i then ⟨(r i).val, h⟩ else 0)
      (fun i ↦ if h : (r i).val < N i then 0 else ⟨(2 * N i - 1) - (r i).val, by
        have := ZMod.val_lt (r i); have := NeZero.pos (N i); omega⟩) := by rfl

@[simp, grind =] theorem toeplitzCirculantKernel_apply (N : ι → ℕ) [∀ i, NeZero (N i)] {R : Type*}
    (T : Matrix ((i : ι) → Fin (N i)) ((i : ι) → Fin (N i)) R) (r : (i : ι) → ZMod (2 * N i - 1)) :
    toeplitzCirculantKernel N T r = T (fun i ↦ if h : (r i).val < N i then ⟨(r i).val, h⟩ else 0)
      (fun i ↦ if h : (r i).val < N i then 0 else ⟨(2 * N i - 1) - (r i).val, by
        have := ZMod.val_lt (r i); have := NeZero.pos (N i); omega⟩) := by rfl

private lemma toeplitzKernel_lag_sub {n : ℕ} [NeZero n] (a b : Fin n) :
    let r : ZMod (2 * n - 1) := ((a : ℕ) : ZMod (2 * n - 1)) - ((b : ℕ) : ZMod (2 * n - 1))
    ((if h : r.val < n then (⟨r.val, h⟩ : Fin n) else 0 : Fin n) : ℤ) -
      ((if h : r.val < n then (0 : Fin n) else
        ⟨(2 * n - 1) - r.val, by have := ZMod.val_lt r; have := NeZero.pos n; omega⟩ : Fin n) : ℤ) =
    (a : ℤ) - (b : ℤ) := by
  intro r
  have hn : 0 < n := NeZero.pos n
  have ha : (a : ℕ) < n := a.isLt
  have hb : (b : ℕ) < n := b.isLt
  by_cases hba : (b : ℕ) ≤ (a : ℕ)
  · have hr_val : r.val = (a : ℕ) - (b : ℕ) := by
      rw [show r = (((a : ℕ) - (b : ℕ) : ℕ) : ZMod (2 * n - 1)) by simp [r, Nat.cast_sub hba],
        ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hlt : r.val < n := by omega
    rw [dite_eq_left hlt, dite_eq_left hlt]
    simp only [Fin.val_zero, CharP.cast_eq_zero, sub_zero]; omega
  · set k : ℕ := (2 * n - 1) - ((b : ℕ) - (a : ℕ))
    have hadd : (k : ZMod (2 * n - 1)) + ((b : ℕ) : ZMod (2 * n - 1)) =
        ((a : ℕ) : ZMod (2 * n - 1)) := by
      have hk_nat : k + (b : ℕ) = (2 * n - 1) + (a : ℕ) := by omega
      have hcast := congrArg (Nat.cast : ℕ → ZMod (2 * n - 1)) hk_nat
      simpa only [Nat.cast_add, ZMod.natCast_self, zero_add] using hcast
    have hr_eq : r = (k : ZMod (2 * n - 1)) := (eq_sub_of_add_eq hadd).symm
    have hr_val : r.val = k := by rw [hr_eq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hnot : ¬ (r.val < n) := by omega
    rw [dite_eq_right hnot, dite_eq_right hnot]
    simp only [Fin.val_zero, CharP.cast_eq_zero, zero_sub]; omega

/-- Evaluating `Matrix.toeplitzCirculantKernel N T` on the modular difference of two grid indices
`x, y : (i : ι) → Fin (N i)` recovers `T x y` whenever `T` is multi-level Toeplitz. -/
theorem IsMultiToeplitz.toeplitzCirculantKernel_sub {N : ι → ℕ} [∀ i, NeZero (N i)] {R : Type*}
    {T : Matrix ((i : ι) → Fin (N i)) ((i : ι) → Fin (N i)) R}
    (hT : IsMultiToeplitz N T) (x y : (i : ι) → Fin (N i)) :
    toeplitzCirculantKernel N T
        (fun i ↦ ((x i : ℕ) : ZMod (2 * N i - 1)) - ((y i : ℕ) : ZMod (2 * N i - 1))) = T x y := by
  rw [toeplitzCirculantKernel_apply]
  exact hT _ _ x y fun i ↦ toeplitzKernel_lag_sub (x i) (y i)

/-- Minimal `(2 * N i - 1)`-periodic circulant embedding of a complex multi-level Toeplitz
matrix via `Matrix.multiZeroPad`. -/
theorem IsMultiToeplitz.multiZeroPad_conjTranspose_mul_multiCirculant_complex
    [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {T : Matrix ((i : ι) → Fin (N i)) ((i : ι) → Fin (N i)) ℂ} (hT : IsMultiToeplitz N T) :
    (multiZeroPad N)ᴴ *
      multiCirculant (fun i ↦ 2 * N i - 1) (toeplitzCirculantKernel N T) * multiZeroPad N = T := by
  ext x y
  let rx : (i : ι) → ZMod (2 * N i - 1) := fun i ↦ ((x i : ℕ) : ZMod (2 * N i - 1))
  let ry : (i : ι) → ZMod (2 * N i - 1) := fun i ↦ ((y i : ℕ) : ZMod (2 * N i - 1))
  have hcol :
      (multiCirculant (fun i ↦ 2 * N i - 1) (toeplitzCirculantKernel N T) *
        multiZeroPad N) rx y = toeplitzCirculantKernel N T (rx - ry) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single ry
      (fun s _ hs ↦ by
        have hnot : ¬ ∀ i, s i = ((y i : ℕ) : ZMod (2 * N i - 1)) := fun hall ↦ hs (funext hall)
        simp [multiZeroPad_apply, hnot])
      (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
    have hry : ∀ i, ry i = ((y i : ℕ) : ZMod (2 * N i - 1)) := fun _ ↦ rfl
    simp [multiZeroPad_apply, hry]
  rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single rx
    (fun r _ hr ↦ by
      have hnot : ¬ ∀ i, r i = ((x i : ℕ) : ZMod (2 * N i - 1)) := fun hall ↦ hr (funext hall)
      simp [Matrix.conjTranspose_apply, multiZeroPad_apply, hnot])
    (fun hm ↦ (hm (Finset.mem_univ _)).elim), Matrix.conjTranspose_apply, multiZeroPad_apply]
  have hrx : ∀ i, rx i = ((x i : ℕ) : ZMod (2 * N i - 1)) := fun _ ↦ rfl
  rw [ite_eq_left hrx, star_one, one_mul, hcol]
  exact hT.toeplitzCirculantKernel_sub x y

/-- Minimal `(2 * N i - 1)`-periodic circulant embedding of a real multi-level Toeplitz matrix
via `Matrix.multiZeroPad`. -/
theorem IsMultiToeplitz.multiZeroPad_conjTranspose_mul_multiCirculant
    [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {T : Matrix ((i : ι) → Fin (N i)) ((i : ι) → Fin (N i)) ℝ} (hT : IsMultiToeplitz N T) :
    (multiZeroPad N)ᴴ *
      multiCirculant (fun i ↦ 2 * N i - 1)
        (fun r ↦ Complex.ofReal (toeplitzCirculantKernel N T r)) *
      multiZeroPad N = T.map Complex.ofReal :=
  (hT.map Complex.ofReal).multiZeroPad_conjTranspose_mul_multiCirculant_complex

/-- Eigenvalues of the minimal `(2 * N i - 1)`-periodic circulant embedding of a real multi-level
Toeplitz matrix `T`. -/
def toeplitzEigenvalues [Fintype ι] [DecidableEq ι]
    (N : ι → ℕ) [∀ i, NeZero (N i)]
    (T : Matrix ((i : ι) → Fin (N i)) ((i : ι) → Fin (N i)) ℝ) :
    ((i : ι) → ZMod (2 * N i - 1)) → ℂ :=
  fun ω ↦ (Real.sqrt (∏ i, (2 * N i - 1) : ℕ) : ℂ) *
    (ZMod.prodUnitaryDFT (fun i ↦ 2 * N i - 1) *ᵥ
      (fun r ↦ Complex.ofReal (toeplitzCirculantKernel N T r))) ω

theorem toeplitzEigenvalues_def [Fintype ι] [DecidableEq ι] (N : ι → ℕ) [∀ i, NeZero (N i)]
    (T : Matrix ((i : ι) → Fin (N i)) ((i : ι) → Fin (N i)) ℝ) :
    toeplitzEigenvalues N T = fun ω ↦ (Real.sqrt (∏ i, (2 * N i - 1) : ℕ) : ℂ) *
      (ZMod.prodUnitaryDFT (fun i ↦ 2 * N i - 1) *ᵥ
        (fun r ↦ Complex.ofReal (toeplitzCirculantKernel N T r))) ω := by rfl

@[simp, grind =] theorem toeplitzEigenvalues_apply [Fintype ι] [DecidableEq ι]
    (N : ι → ℕ) [∀ i, NeZero (N i)]
    (T : Matrix ((i : ι) → Fin (N i)) ((i : ι) → Fin (N i)) ℝ)
    (ω : (i : ι) → ZMod (2 * N i - 1)) :
    toeplitzEigenvalues N T ω = (Real.sqrt (∏ i, (2 * N i - 1) : ℕ) : ℂ) *
      (ZMod.prodUnitaryDFT (fun i ↦ 2 * N i - 1) *ᵥ
        (fun r ↦ Complex.ofReal (toeplitzCirculantKernel N T r))) ω := by rfl

/-- Spectral factorization of the complexification of a real multi-level Toeplitz matrix `T` via
zero-padding and `ZMod.prodUnitaryDFT (fun i ↦ 2 * N i - 1)`. -/
theorem IsMultiToeplitz.eq_conjTranspose_multiZeroPad_mul_diagonal_prodUnitaryDFT
    [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {T : Matrix ((i : ι) → Fin (N i)) ((i : ι) → Fin (N i)) ℝ} (hT : IsMultiToeplitz N T) :
    T.map Complex.ofReal = (multiZeroPad N)ᴴ *
      (ZMod.prodUnitaryDFT (fun i ↦ 2 * N i - 1))ᴴ *
      diagonal (toeplitzEigenvalues N T) *
      ZMod.prodUnitaryDFT (fun i ↦ 2 * N i - 1) *
      multiZeroPad N := by
  rw [← hT.multiZeroPad_conjTranspose_mul_multiCirculant,
    multiCirculant_eq_conjTranspose_mul_diagonal_prodUnitaryDFT]
  simp only [Matrix.mul_assoc]; rfl

private lemma toeplitzKernel_neg_lag {n : ℕ} [NeZero n] (r : ZMod (2 * n - 1)) :
    ((if h : (-r).val < n then (0 : Fin n) else
        ⟨(2 * n - 1) - (-r).val, by have := ZMod.val_lt (-r); have := NeZero.pos n; omega⟩ :
        Fin n) : ℤ) -
      ((if h : (-r).val < n then (⟨(-r).val, h⟩ : Fin n) else 0 : Fin n) : ℤ) =
    ((if h : r.val < n then (⟨r.val, h⟩ : Fin n) else 0 : Fin n) : ℤ) -
      ((if h : r.val < n then (0 : Fin n) else
        ⟨(2 * n - 1) - r.val, by have := ZMod.val_lt r; have := NeZero.pos n; omega⟩ :
        Fin n) : ℤ) := by
  have hn : 0 < n := NeZero.pos n
  by_cases hr0 : r = 0
  · rw [hr0]; simp [hn]
  · have hr_lt : r.val < 2 * n - 1 := ZMod.val_lt r
    have hr_pos : 0 < r.val := ZMod.val_pos.mpr hr0
    have hneg_val : (-r).val = (2 * n - 1) - r.val := by rw [ZMod.neg_val r, ite_eq_right hr0]
    by_cases h1 : r.val < n <;> by_cases h2 : (-r).val < n
    · omega
    · rw [dite_eq_right h2, dite_eq_right h2, dite_eq_left h1, dite_eq_left h1]
      simp only [Fin.val_zero, CharP.cast_eq_zero, sub_zero]; omega
    · rw [dite_eq_left h2, dite_eq_left h2, dite_eq_right h1, dite_eq_right h1]
      simp only [Fin.val_zero, CharP.cast_eq_zero, zero_sub]; omega
    · omega

/-- Symmetry `Tᵀ = T` of a multi-level Toeplitz matrix implies evenness of its minimal
periodic circulant kernel `r ↦ toeplitzCirculantKernel N T r`. -/
theorem IsMultiToeplitz.even_toeplitzCirculantKernel_of_isSymm
    {N : ι → ℕ} [∀ i, NeZero (N i)] {R : Type*}
    {T : Matrix ((i : ι) → Fin (N i)) ((i : ι) → Fin (N i)) R}
    (hT : IsMultiToeplitz N T) (hSymm : Tᵀ = T) (r : (i : ι) → ZMod (2 * N i - 1)) :
    toeplitzCirculantKernel N T (-r) = toeplitzCirculantKernel N T r := by
  rw [toeplitzCirculantKernel_apply, toeplitzCirculantKernel_apply]
  have htr : T (fun i ↦ if h : ((-r) i).val < N i then ⟨((-r) i).val, h⟩ else 0)
      (fun i ↦ if h : ((-r) i).val < N i then 0 else
        ⟨(2 * N i - 1) - ((-r) i).val, by
          have := ZMod.val_lt ((-r) i); have := NeZero.pos (N i); omega⟩) =
      Tᵀ (fun i ↦ if h : ((-r) i).val < N i then 0 else
        ⟨(2 * N i - 1) - ((-r) i).val, by
          have := ZMod.val_lt ((-r) i); have := NeZero.pos (N i); omega⟩)
      (fun i ↦ if h : ((-r) i).val < N i then ⟨((-r) i).val, h⟩ else 0) := rfl
  rw [htr, hSymm]
  exact hT _ _ _ _ fun i ↦ toeplitzKernel_neg_lag (r i)

/-- Every eigenvalue of the minimal circulant embedding of a symmetric real multi-level Toeplitz
matrix is purely real (`(toeplitzEigenvalues N T ω).im = 0`). -/
theorem IsMultiToeplitz.im_toeplitzEigenvalues_eq_zero_of_isSymm
    [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {T : Matrix ((i : ι) → Fin (N i)) ((i : ι) → Fin (N i)) ℝ}
    (hT : IsMultiToeplitz N T) (hSymm : Tᵀ = T) (ω : (i : ι) → ZMod (2 * N i - 1)) :
    (toeplitzEigenvalues N T ω).im = 0 := by
  rw [toeplitzEigenvalues_apply]
  have him : ((ZMod.prodUnitaryDFT (fun i ↦ 2 * N i - 1) *ᵥ
      (fun r ↦ Complex.ofReal (toeplitzCirculantKernel N T r))) ω).im = 0 :=
    ZMod.im_prodUnitaryDFT_mulVec_of_even (fun i ↦ 2 * N i - 1)
      (hT.even_toeplitzCirculantKernel_of_isSymm hSymm) ω
  rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, him, mul_zero, zero_mul, add_zero]

/-- Complexified quadratic-form spectral representation for a symmetric real multi-level Toeplitz
matrix `T` in terms of `Matrix.toeplitzEigenvalues N T` and the zero-padded unitary DFT. -/
theorem IsMultiToeplitz.quadForm_eq_sum_re_mul_norm_sq
    [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {T : Matrix ((i : ι) → Fin (N i)) ((i : ι) → Fin (N i)) ℝ}
    (hT : IsMultiToeplitz N T) (hSymm : Tᵀ = T) (v : ((i : ι) → Fin (N i)) → ℝ) :
    ((dotProduct v (T *ᵥ v) : ℝ) : ℂ) = ∑ ω, ((toeplitzEigenvalues N T ω).re : ℂ) *
      ((‖(ZMod.prodUnitaryDFT (fun i ↦ 2 * N i - 1) *ᵥ
        (multiZeroPad N *ᵥ fun x ↦ (v x : ℂ))) ω‖ ^ 2 : ℝ) : ℂ) := by
  let M : ι → ℕ := fun i ↦ 2 * N i - 1
  let vC : ((i : ι) → Fin (N i)) → ℂ := fun x ↦ (v x : ℂ)
  let w : ((i : ι) → ZMod (M i)) → ℂ := ZMod.prodUnitaryDFT M *ᵥ (multiZeroPad N *ᵥ vC)
  have hv_star : star vC = vC := by
    ext x; rw [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  have hquad : ((dotProduct v (T *ᵥ v) : ℝ) : ℂ) =
      dotProduct (star vC) (T.map Complex.ofReal *ᵥ vC) := by
    rw [hv_star]
    simp only [dotProduct, mulVec, Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul, vC]
  rw [hquad, hT.eq_conjTranspose_multiZeroPad_mul_diagonal_prodUnitaryDFT]
  simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  change dotProduct (star w) (diagonal (toeplitzEigenvalues N T) *ᵥ w) =
    ∑ ω, ((toeplitzEigenvalues N T ω).re : ℂ) * ((‖w ω‖ ^ 2 : ℝ) : ℂ)
  simp only [dotProduct, mulVec_diagonal]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have hreal : toeplitzEigenvalues N T ω = ((toeplitzEigenvalues N T ω).re : ℂ) :=
    Complex.ext rfl (hT.im_toeplitzEigenvalues_eq_zero_of_isSymm hSymm ω)
  have hnorm : star (w ω) * w ω = ((‖w ω‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
  rw [← hreal, mul_left_comm]; congr 1

/-- Real quadratic-form spectral representation for a symmetric real multi-level Toeplitz
matrix `T`. -/
theorem IsMultiToeplitz.quadForm_eq_sum_re_mul_norm_sq_real
    [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {T : Matrix ((i : ι) → Fin (N i)) ((i : ι) → Fin (N i)) ℝ}
    (hT : IsMultiToeplitz N T) (hSymm : Tᵀ = T) (v : ((i : ι) → Fin (N i)) → ℝ) :
    dotProduct v (T *ᵥ v) = ∑ ω, (toeplitzEigenvalues N T ω).re *
      ‖(ZMod.prodUnitaryDFT (fun i ↦ 2 * N i - 1) *ᵥ
        (multiZeroPad N *ᵥ fun x ↦ (v x : ℂ))) ω‖ ^ 2 := by
  have h := congrArg Complex.re (hT.quadForm_eq_sum_re_mul_norm_sq hSymm v)
  simpa only [Complex.ofReal_re, Complex.re_sum, ← Complex.ofReal_mul] using h

/-- Nonnegativity of the real quadratic form `v ⬝ᵥ (T *ᵥ v)` when all circulant-embedding
eigenvalues of a symmetric multi-level Toeplitz matrix `T` have nonnegative real part. -/
theorem IsMultiToeplitz.quadForm_nonneg_of_re_nonneg
    [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {T : Matrix ((i : ι) → Fin (N i)) ((i : ι) → Fin (N i)) ℝ}
    (hT : IsMultiToeplitz N T) (hSymm : Tᵀ = T)
    (hnonneg : ∀ ω, 0 ≤ (toeplitzEigenvalues N T ω).re) (v : ((i : ι) → Fin (N i)) → ℝ) :
    0 ≤ dotProduct v (T *ᵥ v) := by
  rw [hT.quadForm_eq_sum_re_mul_norm_sq_real hSymm v]
  exact Finset.sum_nonneg fun ω _ ↦ mul_nonneg (hnonneg ω) (sq_nonneg _)

end MultiToeplitz

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

scoped instance instNeZeroFinTwoGrid (i : Fin 2) : NeZero ((![2, 3] : Fin 2 → ℕ) i) := by
  fin_cases i <;> exact ⟨by decide⟩

scoped instance instNeZeroFinOneGrid (i : Fin 1) : NeZero ((![2] : Fin 1 → ℕ) i) := by
  fin_cases i; exact ⟨by decide⟩

open scoped Matrix

/-- Nontrivial multi-level circulant witness on the rectangular `2 × 3` grid
`(i : Fin 2) → ZMod (![2, 3] i)`. -/
theorem exists_nontrivial_isMultiCirculant_finTwo :
    ∃ A : Matrix ((i : Fin 2) → ZMod ((![2, 3] : Fin 2 → ℕ) i))
        ((i : Fin 2) → ZMod ((![2, 3] : Fin 2 → ℕ) i)) ℂ,
      A ≠ 0 ∧ (∀ c : ℂ, A ≠ c • 1) ∧ IsMultiCirculant ![2, 3] A := by
  let M : Fin 2 → ℕ := ![2, 3]
  let k : ((i : Fin 2) → ZMod (M i)) → ℂ := fun x ↦ if x 0 = 1 then 1 else 0
  let x₁ : (i : Fin 2) → ZMod (M i) := fun _ ↦ 1
  refine ⟨multiCirculant M k, ?_, ?_, isMultiCirculant_multiCirculant M k⟩
  · intro h0; have h := congrFun (congrFun h0 x₁) 0; simp [k, x₁] at h
  · intro c hc
    have h := congrFun (congrFun hc x₁) 0
    have hne : x₁ ≠ 0 := fun hx ↦ (by decide : (1 : ZMod 2) ≠ 0) (congrFun hx 0)
    simp [k, x₁, hne] at h

/-- Concrete `Fin 2` witness with `N = ![2, 3]` (rectangular `2 × 3` grid) exhibiting a nontrivial
symmetric real multi-level Toeplitz matrix that is not multi-level circulant after reindexing,
together with purely real embedding spectrum. -/
theorem exists_symm_isMultiToeplitz_not_isMultiCirculant_finTwo :
    let e : ((i : Fin 2) → ZMod ((![2, 3] : Fin 2 → ℕ) i)) ≃
        ((i : Fin 2) → Fin ((![2, 3] : Fin 2 → ℕ) i)) :=
      Equiv.piCongrRight fun i ↦ (ZMod.finEquiv ((![2, 3] : Fin 2 → ℕ) i)).symm
    ∃ T : Matrix ((i : Fin 2) → Fin ((![2, 3] : Fin 2 → ℕ) i))
        ((i : Fin 2) → Fin ((![2, 3] : Fin 2 → ℕ) i)) ℝ,
      T ≠ 0 ∧ (∀ c : ℝ, T ≠ c • 1) ∧ IsMultiToeplitz ![2, 3] T ∧ Tᵀ = T ∧
        ¬ IsMultiCirculant ![2, 3] (reindex e.symm e.symm T) ∧
        ∀ ω, (toeplitzEigenvalues ![2, 3] T ω).im = 0 := by
  intro e
  let N : Fin 2 → ℕ := ![2, 3]
  let T : Matrix ((i : Fin 2) → Fin ((![2, 3] : Fin 2 → ℕ) i))
      ((i : Fin 2) → Fin ((![2, 3] : Fin 2 → ℕ) i)) ℝ :=
    of fun x y ↦ (((x 0 : ℤ) - y 0 : ℤ) : ℝ) ^ 2 + (((x 1 : ℤ) - y 1 : ℤ) : ℝ) ^ 2
  have hT : IsMultiToeplitz ![2, 3] T := fun x y x' y' h ↦ by simp only [T, of_apply, h 0, h 1]
  have hSymm : Tᵀ = T := by ext x y; simp only [T, transpose_apply, of_apply, Int.cast_sub]; ring
  let x₁ : (i : Fin 2) → Fin ((![2, 3] : Fin 2 → ℕ) i) | 0 => ⟨1, by decide⟩ | 1 => ⟨0, by decide⟩
  refine ⟨T, ?_, ?_, hT, hSymm, ?_, hT.im_toeplitzEigenvalues_eq_zero_of_isSymm hSymm⟩
  · intro h0; have h := congrFun (congrFun h0 x₁) 0; norm_num [T, x₁] at h
  · intro c hc
    have h := congrFun (congrFun hc x₁) 0
    have hne : x₁ ≠ 0 := fun hx ↦ by
      have h0 := congrArg Fin.val (congrFun hx 0); norm_num [x₁] at h0
    change T x₁ 0 = c * (1 : Matrix _ _ ℝ) x₁ 0 at h
    rw [Matrix.one_apply_ne hne, mul_zero] at h; norm_num [T, x₁] at h
  · intro hcirc
    let x : (i : Fin 2) → ZMod (N i) := fun _ ↦ 0
    let y : (i : Fin 2) → ZMod (N i) | 0 => 0 | 1 => 1
    let s : (i : Fin 2) → ZMod (N i) | 0 => 0 | 1 => 2
    have h := hcirc x y s
    simp only [reindex_apply, submatrix_apply, Equiv.symm_symm, T, of_apply] at h
    have hvals : (e (x + s) 0 : ℕ) = 0 ∧ (e (y + s) 0 : ℕ) = 0 ∧ (e (x + s) 1 : ℕ) = 2 ∧
        (e (y + s) 1 : ℕ) = 0 ∧ (e x 0 : ℕ) = 0 ∧ (e y 0 : ℕ) = 0 ∧ (e x 1 : ℕ) = 0 ∧
        (e y 1 : ℕ) = 1 := by decide
    simp only [Int.cast_sub, Int.cast_natCast, hvals] at h; norm_num at h

/-- Sharpness witness on `Fin 1` with `N = ![2]`: omitting the symmetry assumption `Tᵀ = T`
allows `Matrix.toeplitzEigenvalues` to have strictly nonzero imaginary part. -/
theorem exists_nonsymm_isMultiToeplitz_im_toeplitzEigenvalues_ne_zero_finOne :
    ∃ (T : Matrix ((i : Fin 1) → Fin ((![2] : Fin 1 → ℕ) i))
          ((i : Fin 1) → Fin ((![2] : Fin 1 → ℕ) i)) ℝ)
      (ω : (i : Fin 1) → ZMod (2 * (![2] : Fin 1 → ℕ) i - 1)),
      IsMultiToeplitz ![2] T ∧ Tᵀ ≠ T ∧ (toeplitzEigenvalues ![2] T ω).im ≠ 0 := by
  let T : Matrix ((i : Fin 1) → Fin ((![2] : Fin 1 → ℕ) i))
      ((i : Fin 1) → Fin ((![2] : Fin 1 → ℕ) i)) ℝ :=
    of fun x y ↦ (((x 0 : ℤ) - y 0 : ℤ) : ℝ)
  have hT : IsMultiToeplitz ![2] T := fun x y x' y' h ↦ by simp only [T, of_apply, h 0]
  have hNotSymm : Tᵀ ≠ T := by
    intro hsymm
    let x₁ : (i : Fin 1) → Fin ((![2] : Fin 1 → ℕ) i) := fun i ↦ ⟨1, by fin_cases i; decide⟩
    have h := congrFun (congrFun hsymm x₁) 0; norm_num [T, x₁] at h
  let ω : (i : Fin 1) → ZMod (2 * (![2] : Fin 1 → ℕ) i - 1) := fun _ ↦ 1
  refine ⟨T, ω, hT, hNotSymm, ?_⟩
  rw [toeplitzEigenvalues_apply,
    show (∏ i : Fin 1, (2 * (![2] : Fin 1 → ℕ) i - 1) : ℕ) = 3 by decide]
  have hsqrt_ne : (Real.sqrt (3 : ℕ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  let e : Fin 3 ≃ ((i : Fin 1) → ZMod (2 * (![2] : Fin 1 → ℕ) i - 1)) :=
    (ZMod.finEquiv 3).toEquiv.trans
      (Equiv.piUnique fun i ↦ ZMod (2 * (![2] : Fin 1 → ℕ) i - 1)).symm
  have hsum :
      (ZMod.prodUnitaryDFT (fun i ↦ 2 * (![2] : Fin 1 → ℕ) i - 1) *ᵥ
        (fun r ↦ Complex.ofReal (toeplitzCirculantKernel ![2] T r))) ω =
      (Real.sqrt (3 : ℕ) : ℂ)⁻¹ *
        (ZMod.stdAddChar (2 : ZMod 3) - ZMod.stdAddChar (1 : ZMod 3)) := by
    rw [Matrix.mulVec, dotProduct]
    have hrew :
        ∑ r : (i : Fin 1) → ZMod (2 * (![2] : Fin 1 → ℕ) i - 1),
          ZMod.prodUnitaryDFT (fun i ↦ 2 * (![2] : Fin 1 → ℕ) i - 1) ω r *
            Complex.ofReal (toeplitzCirculantKernel ![2] T r) =
        ∑ a : Fin 3, (Real.sqrt (3 : ℕ) : ℂ)⁻¹ * ZMod.stdAddChar (-(ZMod.finEquiv 3 a)) *
          Complex.ofReal (toeplitzCirculantKernel ![2] T (e a)) := by
      refine (Fintype.sum_equiv e _ _ fun a ↦ ?_).symm
      simp only [e, RingEquiv.toEquiv_eq_coe, ZMod.prodUnitaryDFT_apply, Fin.prod_univ_one,
        ω, one_mul]; rfl
    rw [hrew, Fin.sum_univ_three]
    let x₀ : (i : Fin 1) → Fin ((![2] : Fin 1 → ℕ) i) := fun _ ↦ 0
    let x₁ : (i : Fin 1) → Fin ((![2] : Fin 1 → ℕ) i) := fun i ↦ ⟨1, by fin_cases i; decide⟩
    have hk0 : toeplitzCirculantKernel ![2] T (e 0) = 0 := by
      rw [show e 0 = fun i ↦ ((x₀ i : ℕ) : ZMod _) - ((x₀ i : ℕ) : ZMod _) by decide,
        hT.toeplitzCirculantKernel_sub]; norm_num [T, x₀]
    have hk1 : toeplitzCirculantKernel ![2] T (e 1) = 1 := by
      rw [show e 1 = fun i ↦ ((x₁ i : ℕ) : ZMod _) - ((x₀ i : ℕ) : ZMod _) by decide,
        hT.toeplitzCirculantKernel_sub]; norm_num [T, x₀, x₁]
    have hk2 : toeplitzCirculantKernel ![2] T (e 2) = -1 := by
      rw [show e 2 = fun i ↦ ((x₀ i : ℕ) : ZMod _) - ((x₁ i : ℕ) : ZMod _) by decide,
        hT.toeplitzCirculantKernel_sub]; norm_num [T, x₀, x₁]
    rw [hk0, hk1, hk2, show ZMod.finEquiv 3 0 = (0 : ZMod 3) from rfl,
      show ZMod.finEquiv 3 1 = (1 : ZMod 3) from rfl,
      show ZMod.finEquiv 3 2 = (2 : ZMod 3) from rfl,
      show -(1 : ZMod 3) = 2 by decide, show -(2 : ZMod 3) = 1 by decide]
    push_cast; ring
  rw [hsum, ← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul]
  let ζ : ℂ := ZMod.stdAddChar (1 : ZMod 3)
  have hζ2 : ZMod.stdAddChar (2 : ZMod 3) = ζ ^ 2 := by
    rw [show (2 : ZMod 3) = 1 + 1 by decide, AddChar.map_add_eq_mul, sq]
  have hζ3 : ζ ^ 3 = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, show (3 : ℕ) • (1 : ZMod 3) = 0 by decide,
      AddChar.map_zero_eq_one]
  have hζ_ne : ζ ≠ 1 := by
    simpa [ζ] using ZMod.injective_stdAddChar.ne (by decide : (1 : ZMod 3) ≠ 0)
  have hζ_quad : ζ ^ 2 + ζ + 1 = 0 :=
    (mul_eq_zero.mp (by linear_combination hζ3 : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0)).resolve_left
      (sub_ne_zero.mpr hζ_ne)
  have hdiff : ZMod.stdAddChar (2 : ZMod 3) - ZMod.stdAddChar (1 : ZMod 3) =
      ((-2 : ℝ) : ℂ) * ζ - ((1 : ℝ) : ℂ) := by rw [hζ2]; push_cast; linear_combination hζ_quad
  have hζ_im : ζ.im = Real.sin (2 * Real.pi / 3) := by
    have hcoe : ζ = Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
      rw [show ζ = ZMod.stdAddChar ((1 : ℤ) : ZMod 3) from rfl, ZMod.stdAddChar_coe]
      congr 1; push_cast; ring
    rw [hcoe, Complex.exp_ofReal_mul_I_im]
  have hsin_pos : 0 < Real.sin (2 * Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [hdiff]
  simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, hζ_im]
  linarith

end Witnesses

end Matrix
