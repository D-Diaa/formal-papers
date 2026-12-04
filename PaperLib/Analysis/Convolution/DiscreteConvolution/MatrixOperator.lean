/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Convolution.DiscreteConvolution.SymplecticSeries
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
public import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

import TauCeti.Analysis.Matrix.L2OpNorm
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Matrix Discrete Convolution Operators on $\ell^2(\Lambda)^N$

This file develops the matrix discrete convolution operator theory on $\ell^2(\Lambda)^N$
associated with a full lattice $\Lambda$ in a finite-dimensional real inner product space $E$
equipped with a skew-adjoint linear isometry $J$.

## Main declarations

* `PaperLib.DiscreteConvolution.SeqProd`, `PaperLib.DiscreteConvolution.seqProdTranslate`:
  product Hilbert space $\ell^2(\iota)^\kappa$ and coordinatewise lattice translation.
* `PaperLib.DiscreteConvolution.matrixConvApply`, `PaperLib.DiscreteConvolution.matrixRowConj`,
  `PaperLib.DiscreteConvolution.matrixAdjoint`: matrix discrete convolution and formal adjoint
  kernel.
* `PaperLib.DiscreteConvolution.transferMatrix`, `PaperLib.DiscreteConvolution.maxGramEig`,
  `PaperLib.DiscreteConvolution.minGramEig`: matrix transfer symbol and Gram spectral extrema.
* `PaperLib.DiscreteConvolution.betaBound`, `PaperLib.DiscreteConvolution.alphaBound`,
  `PaperLib.DiscreteConvolution.detGramBound`, `PaperLib.DiscreteConvolution.absDetBound`,
  `PaperLib.DiscreteConvolution.absDetSup`: essential spectral and determinant bounds on the dual
  torus.
* `PaperLib.DiscreteConvolution.memℓp_matrixConvApply_iff_memLp_top`,
  `PaperLib.DiscreteConvolution.matrixConvCLM`,
  `PaperLib.DiscreteConvolution.norm_matrixConvCLM_sq_eq`,
  `PaperLib.DiscreteConvolution.adjoint_matrixConvCLM`: boundedness, operator norm equality, and
  adjointness of matrix discrete convolution operators.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Set Module
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator ComplexOrder
  Matrix

namespace PaperLib.DiscreteConvolution

section SequenceProduct

/-- The product Hilbert space `ℓ²(ι)^κ` modeled as `PiLp 2` of `lp (fun _ : ι ↦ ℂ) 2`. -/
abbrev SeqProd (κ ι : Type*) :=
  PiLp 2 (fun _ : κ ↦ lp (fun _ : ι ↦ ℂ) 2)

variable {κ ι : Type*} [Fintype κ]

section Translate

variable [AddCommGroup ι]

/-- Coordinatewise sequence translation on `SeqProd κ ι`. -/
@[expose] def seqProdTranslate (k : ι) : SeqProd κ ι ≃ₗᵢ[ℂ] SeqProd κ ι where
  toFun c := WithLp.toLp 2 fun j ↦ seqTranslate k (c j)
  invFun c := WithLp.toLp 2 fun j ↦ seqTranslate (-k) (c j)
  left_inv c := by ext j μ; simp
  right_inv c := by ext j μ; simp
  map_add' c₁ c₂ := by ext j μ; simp
  map_smul' a c := by ext j μ; simp
  norm_map' c := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- Evaluation of `seqProdTranslate k c` at coordinate `j`. -/
@[simp]
theorem seqProdTranslate_apply (k : ι) (c : SeqProd κ ι) (j : κ) :
    seqProdTranslate k c j = seqTranslate k (c j) :=
  rfl

/-- The inverse of `seqProdTranslate k` is `seqProdTranslate (-k)`. -/
@[simp]
theorem seqProdTranslate_symm (k : ι) :
    (seqProdTranslate (κ := κ) k).symm = seqProdTranslate (-k) := by
  ext c j μ; rfl

/-- Translation by `0` is the identity isometry on `SeqProd κ ι`. -/
@[simp]
theorem seqProdTranslate_zero :
    seqProdTranslate (κ := κ) (0 : ι) = LinearIsometryEquiv.refl ℂ (SeqProd κ ι) := by
  ext c j μ; simp

/-- Composition law for coordinatewise translation on `SeqProd κ ι`. -/
theorem seqProdTranslate_add (k₁ k₂ : ι) (c : SeqProd κ ι) :
    seqProdTranslate (k₁ + k₂) c = seqProdTranslate k₁ (seqProdTranslate k₂ c) := by
  ext j μ; simp [seqTranslate_add]

end Translate

section MatrixOps

variable {m n : Type*} [AddCommGroup ι]

/-- Pointwise matrix discrete convolution `(A * c)_i(k) = ∑ j, (A_{i,j} * c_j)(k)`. -/
@[expose] def matrixConvApply [Fintype n] (A : Matrix m n (lp (fun _ : ι ↦ ℂ) 2))
    (c : SeqProd n ι) (i : m) (k : ι) : ℂ :=
  ∑ j : n, seqConvPointwise (A i j) (c j) k

/-- The conjugated and reflected `i`-th row of `A` in `SeqProd n ι`. -/
@[expose] def matrixRowConj (A : Matrix m n (lp (fun _ : ι ↦ ℂ) 2)) (i : m) :
    SeqProd n ι :=
  WithLp.toLp 2 fun j ↦ seqStar (A i j)

/-- Evaluation of `matrixRowConj A i` at column `j`. -/
@[simp]
theorem matrixRowConj_apply (A : Matrix m n (lp (fun _ : ι ↦ ℂ) 2)) (i : m) (j : n) :
    matrixRowConj A i j = seqStar (A i j) :=
  rfl

/-- Formal adjoint kernel `(A^*)_{j,i} = seqStar (A_{i,j})`. -/
@[expose] def matrixAdjoint (A : Matrix m n (lp (fun _ : ι ↦ ℂ) 2)) :
    Matrix n m (lp (fun _ : ι ↦ ℂ) 2) :=
  Matrix.of fun j i ↦ seqStar (A i j)

/-- Entrywise evaluation of `matrixAdjoint A`. -/
@[simp]
theorem matrixAdjoint_apply (A : Matrix m n (lp (fun _ : ι ↦ ℂ) 2)) (j : n) (i : m) :
    matrixAdjoint A j i = seqStar (A i j) :=
  rfl

/-- Applying `matrixAdjoint` twice recovers `A`. -/
@[simp]
theorem matrixAdjoint_matrixAdjoint (A : Matrix m n (lp (fun _ : ι ↦ ℂ) 2)) :
    matrixAdjoint (matrixAdjoint A) = A := by
  ext j i μ; simp

/-- Pointwise matrix discrete convolution expressed as an inner product in `SeqProd n ι`:
`matrixConvApply A c i k = ⟪seqProdTranslate k (matrixRowConj A i), c⟫_ℂ`. -/
theorem matrixConvApply_eq_inner [Fintype n] (A : Matrix m n (lp (fun _ : ι ↦ ℂ) 2))
    (c : SeqProd n ι) (i : m) (k : ι) :
    matrixConvApply A c i k = ⟪seqProdTranslate k (matrixRowConj A i), c⟫_ℂ := by
  rw [matrixConvApply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [seqConvPointwise_comm, seqConvPointwise_eq_inner]
  rfl

end MatrixOps

end SequenceProduct

section SpectralExtrema

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Largest Gram eigenvalue `λ_max(Bᴴ * B) = ‖B‖²` under the Euclidean operator norm. -/
@[expose] def maxGramEig (B : Matrix m n ℂ) : ℝ :=
  ‖B‖ ^ 2

/-- Nonnegativity of `maxGramEig B`. -/
theorem maxGramEig_nonneg (B : Matrix m n ℂ) : 0 ≤ maxGramEig B :=
  sq_nonneg _

/-- On a nonempty domain, `maxGramEig B` equals the top ordered eigenvalue of `Bᴴ * B`. -/
theorem maxGramEig_eq_eigenvalues₀ [Nonempty n] (B : Matrix m n ℂ) :
    maxGramEig B = (Matrix.isHermitian_conjTranspose_mul_self B).eigenvalues₀
      ⟨0, Fintype.card_pos⟩ :=
  Matrix.l2_opNorm_sq_eq_eigenvalues₀_conjTranspose_mul_self B

/-- Upper quadratic form bound `‖B.toEuclideanLin x‖² ≤ maxGramEig B * ‖x‖²`. -/
theorem norm_toEuclideanLin_sq_le_maxGramEig (B : Matrix m n ℂ) (x : EuclideanSpace ℂ n) :
    ‖B.toEuclideanLin x‖ ^ 2 ≤ maxGramEig B * ‖x‖ ^ 2 := by
  have hle : ‖B.toEuclideanLin x‖ ≤ ‖B‖ * ‖x‖ := by
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using B.l2_opNorm_mulVec x
  simpa [maxGramEig, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- Entrywise bound `‖B i j‖² ≤ maxGramEig B`. -/
theorem norm_apply_sq_le_maxGramEig (B : Matrix m n ℂ) (i : m) (j : n) :
    ‖B i j‖ ^ 2 ≤ maxGramEig B :=
  pow_le_pow_left₀ (norm_nonneg _) (Matrix.norm_apply_le_l2_opNorm B i j) 2

/-- Smallest Gram eigenvalue `λ_min(Bᴴ * B)` for a nonempty source index type `n`. -/
@[expose] def minGramEig [Nonempty n] (B : Matrix m n ℂ) : ℝ :=
  (Matrix.isHermitian_conjTranspose_mul_self B).eigenvalues₀
    ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩

/-- Nonnegativity of `minGramEig B`. -/
theorem minGramEig_nonneg [Nonempty n] (B : Matrix m n ℂ) : 0 ≤ minGramEig B := by
  let hG := Matrix.isHermitian_conjTranspose_mul_self B
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  have he : hG.eigenvalues (e ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩) =
      minGramEig B := by
    simp [minGramEig, Matrix.IsHermitian.eigenvalues, e]
  rw [← he]
  exact (Matrix.posSemidef_conjTranspose_mul_self B).eigenvalues_nonneg _

/-- Ordering `minGramEig B ≤ maxGramEig B`. -/
theorem minGramEig_le_maxGramEig [Nonempty n] (B : Matrix m n ℂ) :
    minGramEig B ≤ maxGramEig B := by
  rw [maxGramEig_eq_eigenvalues₀, minGramEig]
  exact (Matrix.isHermitian_conjTranspose_mul_self B).eigenvalues₀_antitone (Fin.zero_le _)

/-- Lower quadratic form bound `minGramEig B * ‖x‖² ≤ ‖B.toEuclideanLin x‖²`. -/
theorem norm_toEuclideanLin_sq_ge_minGramEig [Nonempty n] (B : Matrix m n ℂ)
    (x : EuclideanSpace ℂ n) :
    minGramEig B * ‖x‖ ^ 2 ≤ ‖B.toEuclideanLin x‖ ^ 2 := by
  classical
  let hG := Matrix.isHermitian_conjTranspose_mul_self B
  let b := hG.eigenvectorBasis
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  have heig : ∀ i : n, (Bᴴ * B).toEuclideanLin (b i) = ((hG.eigenvalues i : ℝ) : ℂ) • b i := by
    intro i
    apply WithLp.ofLp_injective 2
    ext k
    have hk := congr_fun (hG.mulVec_eigenvectorBasis i) k
    simpa [b, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Complex.real_smul] using hk
  have hinner_sq : (‖B.toEuclideanLin x‖ ^ 2 : ℂ) =
      ∑ i : n, ((hG.eigenvalues i * ‖b.repr x i‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : (‖B.toEuclideanLin x‖ ^ 2 : ℂ) = ⟪B.toEuclideanLin x, B.toEuclideanLin x⟫_ℂ :=
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (B.toEuclideanLin x)).symm
    have h2 : ⟪B.toEuclideanLin x, B.toEuclideanLin x⟫_ℂ = ⟪x, (Bᴴ * B).toEuclideanLin x⟫_ℂ := by
      simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
        Matrix.mul_one] using B.inner_toEuclideanLin_toEuclideanLin 1 x
    have hGx : (Bᴴ * B).toEuclideanLin x =
        ∑ i : n, (b.repr x i * (hG.eigenvalues i : ℂ)) • b i := by
      conv_lhs => rw [← b.sum_repr x, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, heig i, smul_smul]
    rw [h1, h2, hGx, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, b.repr_apply_apply, (inner_conj_symm x (b i)).symm]
    have hmul : ⟪b i, x⟫_ℂ * (hG.eigenvalues i : ℂ) * (starRingEnd ℂ) ⟪b i, x⟫_ℂ =
        (hG.eigenvalues i : ℂ) * (⟪b i, x⟫_ℂ * (starRingEnd ℂ) ⟪b i, x⟫_ℂ) := by ring
    rw [hmul, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  have hreal : ‖B.toEuclideanLin x‖ ^ 2 = ∑ i : n, hG.eigenvalues i * ‖b.repr x i‖ ^ 2 := by
    have hre := congrArg RCLike.re hinner_sq
    rw [← Complex.ofReal_pow] at hre
    simpa only [RCLike.re_to_complex, Complex.ofReal_re, map_sum] using hre
  have hnorm_x : ‖x‖ ^ 2 = ∑ i : n, ‖b.repr x i‖ ^ 2 := by
    rw [← b.repr.norm_map x, PiLp.norm_sq_eq_of_L2]
  rw [hreal, hnorm_x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have he : hG.eigenvalues i = hG.eigenvalues₀ (e.symm i) := by
    simp [Matrix.IsHermitian.eigenvalues, e]
  rw [he, minGramEig]
  exact hG.eigenvalues₀_antitone (Nat.le_sub_one_of_lt (e.symm i).isLt)

/-- Existence of a unit eigenvector attaining `minGramEig B`. -/
theorem exists_unit_eigenvector_minGramEig [Nonempty n] (B : Matrix m n ℂ) :
    ∃ v : EuclideanSpace ℂ n, ‖v‖ = 1 ∧ ‖B.toEuclideanLin v‖ ^ 2 = minGramEig B := by
  classical
  let hG := Matrix.isHermitian_conjTranspose_mul_self B
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let idx := e ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
  let v := hG.eigenvectorBasis idx
  have hv : ‖v‖ = 1 := hG.eigenvectorBasis.norm_eq_one idx
  have heig : (Bᴴ * B).toEuclideanLin v = ((minGramEig B : ℝ) : ℂ) • v := by
    have hval : hG.eigenvalues idx = minGramEig B := by
      simp [minGramEig, Matrix.IsHermitian.eigenvalues, e, idx]
    apply WithLp.ofLp_injective 2
    ext k
    have hk := congr_fun (hG.mulVec_eigenvectorBasis idx) k
    simpa [v, Matrix.toEuclideanLin, Matrix.toLpLin_apply, hval, Complex.real_smul] using hk
  refine ⟨v, hv, ?_⟩
  have hinner : ⟪B.toEuclideanLin v, B.toEuclideanLin v⟫_ℂ = ⟪v, (Bᴴ * B).toEuclideanLin v⟫_ℂ := by
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
      Matrix.mul_one] using B.inner_toEuclideanLin_toEuclideanLin 1 v
  rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hv] at hinner
  exact_mod_cast
    (by simpa using hinner : ((‖B.toEuclideanLin v‖ ^ 2 : ℝ) : ℂ) = ((minGramEig B : ℝ) : ℂ))

/-- The real part of `det (Bᴴ * B)` equals the product of the ordered eigenvalues of `Bᴴ * B`. -/
theorem re_det_conjTranspose_mul_self_eq_prod (B : Matrix m n ℂ) :
    RCLike.re (Bᴴ * B).det = ∏ i : Fin (Fintype.card n),
      (Matrix.isHermitian_conjTranspose_mul_self B).eigenvalues₀ i := by
  let hG := Matrix.isHermitian_conjTranspose_mul_self B
  let U : Matrix n n ℂ := hG.eigenvectorUnitary
  have hspec : Bᴴ * B = U * Matrix.diagonal (RCLike.ofReal ∘ hG.eigenvalues) * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hG.spectral_theorem
  have hUdet : U.det * (star U).det = 1 := by
    dsimp only [U]
    rw [← Matrix.det_mul, ← Unitary.coe_star, Unitary.coe_mul_star_self hG.eigenvectorUnitary,
      Matrix.det_one]
  have hdet : (Bᴴ * B).det = ∏ i : n, ((hG.eigenvalues i : ℝ) : ℂ) := by
    conv_lhs => rw [hspec]
    rw [Matrix.det_mul, Matrix.det_mul, mul_assoc, mul_comm (Matrix.diagonal _).det,
      ← mul_assoc, hUdet, one_mul, Matrix.det_diagonal]
    rfl
  have hre : RCLike.re (Bᴴ * B).det = ∏ i : n, hG.eigenvalues i := by
    rw [hdet]
    have hprod : (∏ i : n, ((hG.eigenvalues i : ℝ) : ℂ)) =
        ((∏ i : n, hG.eigenvalues i : ℝ) : ℂ) := by push_cast; rfl
    rw [hprod]
    exact Complex.ofReal_re _
  rw [hre]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  refine Fintype.prod_equiv e.symm _ _ fun i ↦ ?_
  simp [Matrix.IsHermitian.eigenvalues, e]

private theorem finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-- Lower Gram determinant bound `minGramEig B ^ card n ≤ RCLike.re (Bᴴ * B).det`. -/
theorem minGramEig_pow_le_det [Nonempty n] (B : Matrix m n ℂ) :
    minGramEig B ^ Fintype.card n ≤ RCLike.re (Bᴴ * B).det := by
  rw [re_det_conjTranspose_mul_self_eq_prod]
  let hG := Matrix.isHermitian_conjTranspose_mul_self B
  calc minGramEig B ^ Fintype.card n = ∏ _ : Fin (Fintype.card n), minGramEig B := by simp
    _ ≤ ∏ i : Fin (Fintype.card n), hG.eigenvalues₀ i :=
        finset_prod_le_prod_nonneg Finset.univ (fun _ _ ↦ minGramEig_nonneg B)
          fun i _ ↦ hG.eigenvalues₀_antitone (Nat.le_sub_one_of_lt i.isLt)

/-- Upper Gram determinant bound
`RCLike.re (Bᴴ * B).det ≤ minGramEig B * maxGramEig B ^ (card n - 1)`. -/
theorem det_le_minGramEig_mul_maxGramEig_pow [Nonempty n] (B : Matrix m n ℂ) :
    RCLike.re (Bᴴ * B).det ≤ minGramEig B * maxGramEig B ^ (Fintype.card n - 1) := by
  rw [re_det_conjTranspose_mul_self_eq_prod]
  let hG := Matrix.isHermitian_conjTranspose_mul_self B
  let last : Fin (Fintype.card n) := ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ hG.eigenvalues₀ i) (Finset.mem_univ last)]
  change minGramEig B * ∏ i ∈ Finset.univ.erase last, hG.eigenvalues₀ i ≤ _
  refine mul_le_mul_of_nonneg_left ?_ (minGramEig_nonneg B)
  have hle : ∀ i ∈ Finset.univ.erase last, hG.eigenvalues₀ i ≤ maxGramEig B := fun i _ ↦ by
    rw [maxGramEig_eq_eigenvalues₀]; exact hG.eigenvalues₀_antitone (Fin.zero_le i)
  have hnonneg : ∀ i ∈ Finset.univ.erase last, 0 ≤ hG.eigenvalues₀ i := fun i _ ↦
    (minGramEig_nonneg B).trans (hG.eigenvalues₀_antitone (Nat.le_sub_one_of_lt i.isLt))
  calc ∏ i ∈ Finset.univ.erase last, hG.eigenvalues₀ i
      ≤ ∏ _ ∈ Finset.univ.erase last, maxGramEig B := finset_prod_le_prod_nonneg _ hnonneg hle
    _ = maxGramEig B ^ (Fintype.card n - 1) := by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ last), Finset.card_fin]

/-- For a square matrix `B`, `det (Bᴴ * B) = ‖B.det‖²`. -/
theorem det_conjTranspose_mul_self (B : Matrix n n ℂ) :
    (Bᴴ * B).det = (‖B.det‖ ^ 2 : ℂ) := by
  rw [Matrix.det_mul, Matrix.det_conjTranspose]
  have h : star B.det * B.det = ((‖B.det‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul']; simp
  simpa using h

/-- Conjugate transposition preserves `maxGramEig`. -/
theorem maxGramEig_conjTranspose [DecidableEq m] (B : Matrix m n ℂ) :
    maxGramEig (Bᴴ) = maxGramEig B := by
  simp [maxGramEig, Matrix.l2_opNorm_conjTranspose]

/-- Frobenius upper bound `maxGramEig B ≤ ∑ i, ∑ j, ‖B i j‖²`. -/
theorem maxGramEig_le_sum_norm_sq (B : Matrix m n ℂ) :
    maxGramEig B ≤ ∑ i : m, ∑ j : n, ‖B i j‖ ^ 2 := by
  let T : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ m :=
    (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) B
  have hT : ∀ x : EuclideanSpace ℂ n, ‖T x‖ ≤ √(∑ i : m, ∑ j : n, ‖B i j‖ ^ 2) * ‖x‖ := by
    intro x
    have hsq : ‖T x‖ ^ 2 ≤ (∑ i : m, ∑ j : n, ‖B i j‖ ^ 2) * ‖x‖ ^ 2 := by
      have hTx : ‖T x‖ ^ 2 = ∑ i : m, ‖∑ j : n, B i j * x j‖ ^ 2 := by
        change ‖B.toEuclideanLin x‖ ^ 2 = _
        rw [PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [hTx, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      calc ‖∑ j : n, B i j * x j‖ ^ 2
          ≤ (∑ j : n, ‖B i j‖ * ‖x j‖) ^ 2 := by
            refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
            simpa only [norm_mul] using norm_sum_le (Finset.univ : Finset n) fun j ↦ B i j * x j
        _ ≤ (∑ j : n, ‖B i j‖ ^ 2) * (∑ j : n, ‖x j‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖B i j‖) (fun j ↦ ‖x j‖)
        _ = (∑ j : n, ‖B i j‖ ^ 2) * ‖x‖ ^ 2 := by congr 1; rw [PiLp.norm_sq_eq_of_L2]
    have hsqrt := Real.le_sqrt_of_sq_le hsq
    rwa [Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _)] at hsqrt
  have hnorm : ‖B‖ ≤ √(∑ i : m, ∑ j : n, ‖B i j‖ ^ 2) := by
    rw [Matrix.l2_opNorm_def]
    exact ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) hT
  calc maxGramEig B = ‖B‖ ^ 2 := rfl
    _ ≤ (√(∑ i : m, ∑ j : n, ‖B i j‖ ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = ∑ i : m, ∑ j : n, ‖B i j‖ ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

end SpectralExtrema

section TransferMatrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
  (J : E ≃ₗᵢ[ℝ] E) (hJ : ∀ x y : E, ⟪J x, y⟫_ℝ = -⟪x, J y⟫_ℝ)

/-- The `m × n` matrix-valued transfer symbol `(sympFourierSeries Λ J hJ (A i j) ξ)` on
`LatticeDualTorus Λ J`. -/
@[expose] def transferMatrix {m n : Type*} (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2))
    (ξ : LatticeDualTorus Λ J) : Matrix m n ℂ :=
  Matrix.of fun i j ↦ sympFourierSeries Λ J hJ (A i j) ξ

/-- Entrywise evaluation of `transferMatrix Λ J hJ A ξ`. -/
@[simp]
theorem transferMatrix_apply {m n : Type*} (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2))
    (ξ : LatticeDualTorus Λ J) (i : m) (j : n) :
    transferMatrix Λ J hJ A ξ i j = sympFourierSeries Λ J hJ (A i j) ξ :=
  rfl

/-- Measurability of `transferMatrix Λ J hJ A`. -/
theorem measurable_transferMatrix {m n : Type*} (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2)) :
    Measurable (transferMatrix Λ J hJ A) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    (Lp.stronglyMeasurable (sympFourierSeries Λ J hJ (A i j))).measurable

private theorem measurable_gramHermitian {m n : Type*} [Fintype m]
    (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2)) :
    Measurable fun ξ ↦
      (⟨(transferMatrix Λ J hJ A ξ)ᴴ * transferMatrix Λ J hJ A ξ,
        Matrix.isHermitian_conjTranspose_mul_self _⟩ :
        {G : Matrix n n ℂ // G.IsHermitian}) := by
  have hmat : Measurable fun ξ ↦ (transferMatrix Λ J hJ A ξ)ᴴ * transferMatrix Λ J hJ A ξ := by
    refine measurable_pi_iff.mpr fun j₁ ↦ measurable_pi_iff.mpr fun j₂ ↦ ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, transferMatrix_apply]
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    exact (continuous_star.measurable.comp
      (Lp.stronglyMeasurable (sympFourierSeries Λ J hJ (A i j₁))).measurable).mul
      (Lp.stronglyMeasurable (sympFourierSeries Λ J hJ (A i j₂))).measurable
  exact hmat.subtype_mk

/-- Measurability of `ξ ↦ maxGramEig (transferMatrix Λ J hJ A ξ)`. -/
theorem measurable_maxGramEig_transferMatrix {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2)) :
    Measurable fun ξ ↦ maxGramEig (transferMatrix Λ J hJ A ξ) := by
  by_cases hn : Nonempty n
  · let : Nonempty n := hn
    have heq : (fun ξ ↦ maxGramEig (transferMatrix Λ J hJ A ξ)) =
        (fun G : {G : Matrix n n ℂ // G.IsHermitian} ↦
          G.2.eigenvalues₀ ⟨0, Fintype.card_pos⟩) ∘
          fun ξ ↦ ⟨(transferMatrix Λ J hJ A ξ)ᴴ * transferMatrix Λ J hJ A ξ,
            Matrix.isHermitian_conjTranspose_mul_self _⟩ := by
      ext ξ; exact maxGramEig_eq_eigenvalues₀ (transferMatrix Λ J hJ A ξ)
    rw [heq]
    exact ((measurable_pi_apply _).comp Matrix.measurable_eigenvalues₀).comp
      (measurable_gramHermitian Λ J hJ A)
  · have : IsEmpty n := not_nonempty_iff.mp hn
    have hconst : (fun ξ ↦ maxGramEig (transferMatrix Λ J hJ A ξ)) = fun _ ↦ 0 := by
      ext ξ
      exact le_antisymm (by simpa using maxGramEig_le_sum_norm_sq (transferMatrix Λ J hJ A ξ))
        (maxGramEig_nonneg _)
    rw [hconst]; exact measurable_const

/-- Measurability of `ξ ↦ minGramEig (transferMatrix Λ J hJ A ξ)`. -/
theorem measurable_minGramEig_transferMatrix {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Nonempty n] (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2)) :
    Measurable fun ξ ↦ minGramEig (transferMatrix Λ J hJ A ξ) := by
  have heq : (fun ξ ↦ minGramEig (transferMatrix Λ J hJ A ξ)) =
      (fun G : {G : Matrix n n ℂ // G.IsHermitian} ↦
        G.2.eigenvalues₀ ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩) ∘
        fun ξ ↦ ⟨(transferMatrix Λ J hJ A ξ)ᴴ * transferMatrix Λ J hJ A ξ,
          Matrix.isHermitian_conjTranspose_mul_self _⟩ := rfl
  rw [heq]
  exact ((measurable_pi_apply _).comp Matrix.measurable_eigenvalues₀).comp
    (measurable_gramHermitian Λ J hJ A)

/-- Essential supremum of `λ_max((transferMatrix A ξ)ᴴ * transferMatrix A ξ)` in `ℝ≥0∞`. -/
@[expose] def betaBound {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2)) : ℝ≥0∞ :=
  essSup (fun ξ ↦ ENNReal.ofReal (maxGramEig (transferMatrix Λ J hJ A ξ)))
    (dualTorusMeasure Λ J)

/-- Essential infimum of `λ_min((transferMatrix A ξ)ᴴ * transferMatrix A ξ)` in `ℝ≥0∞`. -/
@[expose] def alphaBound {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2)) : ℝ≥0∞ :=
  essInf (fun ξ ↦ ENNReal.ofReal (minGramEig (transferMatrix Λ J hJ A ξ)))
    (dualTorusMeasure Λ J)

/-- Essential infimum of the Gram determinant `det((transferMatrix A ξ)ᴴ * transferMatrix A ξ)`
as an element of `ℝ≥0∞`. -/
@[expose] def detGramBound {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2)) : ℝ≥0∞ :=
  essInf (fun ξ ↦ ENNReal.ofReal
      (RCLike.re ((transferMatrix Λ J hJ A ξ)ᴴ * transferMatrix Λ J hJ A ξ).det))
    (dualTorusMeasure Λ J)

/-- Essential infimum of `‖det (transferMatrix A ξ)‖ₑ` for square kernels `A`. -/
@[expose] def absDetBound {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n (lp (fun _ : Λ ↦ ℂ) 2)) : ℝ≥0∞ :=
  essInf (fun ξ ↦ ‖(transferMatrix Λ J hJ A ξ).det‖ₑ) (dualTorusMeasure Λ J)

/-- Essential supremum of `‖det (transferMatrix A ξ)‖ₑ` for square kernels `A`. -/
@[expose] def absDetSup {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n (lp (fun _ : Λ ↦ ℂ) 2)) : ℝ≥0∞ :=
  essSup (fun ξ ↦ ‖(transferMatrix Λ J hJ A ξ).det‖ₑ) (dualTorusMeasure Λ J)

private theorem ofReal_norm_eq_enorm {α : Type*} [SeminormedAddCommGroup α] (x : α) :
    ENNReal.ofReal ‖x‖ = ‖x‖ₑ := by
  rw [← coe_nnNorm, ENNReal.ofReal_coe_nnreal, eNorm_eq_nnNorm]

/-- Ordering `alphaBound Λ J hJ A ≤ betaBound Λ J hJ A`. -/
theorem alphaBound_le_betaBound {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2)) :
    alphaBound Λ J hJ A ≤ betaBound Λ J hJ A := by
  have hae : ∀ᵐ _ ∂(dualTorusMeasure Λ J), alphaBound Λ J hJ A ≤ betaBound Λ J hJ A := by
    filter_upwards [ae_essInf_le (μ := dualTorusMeasure Λ J)
        (f := fun ξ ↦ ENNReal.ofReal (minGramEig (transferMatrix Λ J hJ A ξ))),
      ae_le_essSup (μ := dualTorusMeasure Λ J)
        (f := fun ξ ↦ ENNReal.ofReal (maxGramEig (transferMatrix Λ J hJ A ξ)))] with ξ h1 h2
    exact h1.trans ((ENNReal.ofReal_le_ofReal (minGramEig_le_maxGramEig _)).trans h2)
  exact hae.exists.choose_spec

/-- If `minGramEig (transferMatrix A ξ) = 0` almost everywhere, then `alphaBound Λ J hJ A = 0`. -/
theorem alphaBound_eq_zero_of_ae {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2)}
    (h : ∀ᵐ ξ ∂(dualTorusMeasure Λ J), minGramEig (transferMatrix Λ J hJ A ξ) = 0) :
    alphaBound Λ J hJ A = 0 := by
  have hae : (fun ξ ↦ ENNReal.ofReal (minGramEig (transferMatrix Λ J hJ A ξ))) =ᵐ[
      dualTorusMeasure Λ J] fun _ ↦ 0 := by
    filter_upwards [h] with ξ hξ; simp [hξ]
  rw [alphaBound, essInf_congr_ae hae, essInf_const _ (NeZero.ne _)]

/-- Ordering `absDetBound Λ J hJ A ≤ absDetSup Λ J hJ A`. -/
theorem absDetBound_le_absDetSup {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n (lp (fun _ : Λ ↦ ℂ) 2)) :
    absDetBound Λ J hJ A ≤ absDetSup Λ J hJ A := by
  have hae : ∀ᵐ _ ∂(dualTorusMeasure Λ J), absDetBound Λ J hJ A ≤ absDetSup Λ J hJ A := by
    filter_upwards [ae_essInf_le (μ := dualTorusMeasure Λ J)
        (f := fun ξ ↦ ‖(transferMatrix Λ J hJ A ξ).det‖ₑ),
      ae_le_essSup (μ := dualTorusMeasure Λ J)
        (f := fun ξ ↦ ‖(transferMatrix Λ J hJ A ξ).det‖ₑ)] with ξ h1 h2
    exact h1.trans h2
  exact hae.exists.choose_spec

/-- Almost-everywhere agreement of `transferMatrix (matrixAdjoint A) ξ` with
`(transferMatrix A ξ)ᴴ`. -/
theorem transferMatrix_matrixAdjoint_ae {m n : Type*} [Finite m] [Finite n]
    (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2)) :
    ∀ᵐ ξ ∂(dualTorusMeasure Λ J),
      transferMatrix Λ J hJ (matrixAdjoint A) ξ = (transferMatrix Λ J hJ A ξ)ᴴ := by
  have hcoord : ∀ p : n × m, ∀ᵐ ξ ∂(dualTorusMeasure Λ J),
      sympFourierSeries Λ J hJ (matrixAdjoint A p.1 p.2) ξ =
        star (sympFourierSeries Λ J hJ (A p.2 p.1) ξ) :=
    fun p ↦ coeFn_sympFourierSeries_seqStar Λ J hJ (A p.2 p.1)
  rw [← ae_all_iff] at hcoord
  filter_upwards [hcoord] with ξ hξ
  ext j i; exact hξ (j, i)

/-- Adjoint invariance of `betaBound`. -/
theorem betaBound_matrixAdjoint {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2)) :
    betaBound Λ J hJ (matrixAdjoint A) = betaBound Λ J hJ A := by
  refine essSup_congr_ae ?_
  filter_upwards [transferMatrix_matrixAdjoint_ae Λ J hJ A] with ξ hξ
  rw [hξ, maxGramEig_conjTranspose]

/-- Finiteness of `betaBound` is preserved by `matrixAdjoint`. -/
theorem betaBound_matrixAdjoint_lt_top {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] {A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2)} (hA : betaBound Λ J hJ A < ⊤) :
    betaBound Λ J hJ (matrixAdjoint A) < ⊤ := by
  rwa [betaBound_matrixAdjoint]

/-- Adjoint invariance of `absDetBound`. -/
theorem absDetBound_matrixAdjoint {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n (lp (fun _ : Λ ↦ ℂ) 2)) :
    absDetBound Λ J hJ (matrixAdjoint A) = absDetBound Λ J hJ A := by
  refine essInf_congr_ae ?_
  filter_upwards [transferMatrix_matrixAdjoint_ae Λ J hJ A] with ξ hξ
  rw [hξ, Matrix.det_conjTranspose, eNorm_eq_nnNorm, nnNorm_star, ← eNorm_eq_nnNorm]

/-- Finiteness of `absDetSup` when `betaBound Λ J hJ A < ⊤`. -/
theorem absDetSup_lt_top {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n (lp (fun _ : Λ ↦ ℂ) 2)} (hA : betaBound Λ J hJ A < ⊤) :
    absDetSup Λ J hJ A < ⊤ := by
  by_cases hn : Nonempty n
  · let : Nonempty n := hn
    let M : ℝ := (betaBound Λ J hJ A).toReal
    have hae : ∀ᵐ ξ ∂(dualTorusMeasure Λ J),
        ‖(transferMatrix Λ J hJ A ξ).det‖ₑ ≤ ENNReal.ofReal (√(M ^ Fintype.card n)) := by
      filter_upwards [ae_le_essSup (μ := dualTorusMeasure Λ J)
          (f := fun ξ ↦ ENNReal.ofReal (maxGramEig (transferMatrix Λ J hJ A ξ)))] with ξ hξ
      have hmax : maxGramEig (transferMatrix Λ J hJ A ξ) ≤ M :=
        (ENNReal.ofReal_le_iff_le_toReal hA.ne).mp hξ
      have hdet_sq : ‖(transferMatrix Λ J hJ A ξ).det‖ ^ 2 ≤ M ^ Fintype.card n := by
        have h1 : ‖(transferMatrix Λ J hJ A ξ).det‖ ^ 2 =
            RCLike.re ((transferMatrix Λ J hJ A ξ)ᴴ * transferMatrix Λ J hJ A ξ).det := by
          rw [det_conjTranspose_mul_self, RCLike.re_to_complex, ← Complex.ofReal_pow,
            Complex.ofReal_re]
        have h3 : minGramEig (transferMatrix Λ J hJ A ξ) *
            maxGramEig (transferMatrix Λ J hJ A ξ) ^ (Fintype.card n - 1) ≤
            M * M ^ (Fintype.card n - 1) :=
          mul_le_mul ((minGramEig_le_maxGramEig _).trans hmax)
            (pow_le_pow_left₀ (maxGramEig_nonneg _) hmax _)
            (pow_nonneg (maxGramEig_nonneg _) _) ENNReal.toReal_nonneg
        have h4 : M * M ^ (Fintype.card n - 1) = M ^ Fintype.card n := by
          rw [← pow_succ', Nat.sub_add_cancel Fintype.card_pos]
        exact h1 ▸ ((det_le_minGramEig_mul_maxGramEig_pow _).trans (h3.trans_eq h4))
      rw [← ofReal_norm_eq_enorm]
      exact ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le hdet_sq)
    exact (essSup_le_of_ae_le _ hae).trans_lt ENNReal.ofReal_lt_top
  · have : IsEmpty n := not_nonempty_iff.mp hn
    have hconst : (fun ξ ↦ ‖(transferMatrix Λ J hJ A ξ).det‖ₑ) = fun _ ↦ 1 := by
      ext ξ; simp [Matrix.det_isEmpty]
    rw [absDetSup, hconst, essSup_const _ (NeZero.ne _)]
    exact ENNReal.one_lt_top

/-- Under `betaBound Λ J hJ A < ⊤`, `0 < alphaBound Λ J hJ A ↔ 0 < detGramBound Λ J hJ A`. -/
theorem alphaBound_pos_iff_detGramBound_pos {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Nonempty n] {A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2)} (hA : betaBound Λ J hJ A < ⊤) :
    0 < alphaBound Λ J hJ A ↔ 0 < detGramBound Λ J hJ A := by
  let M : ℝ := (betaBound Λ J hJ A).toReal + 1
  have hMpos : 0 < M := by positivity
  have hae_max : ∀ᵐ ξ ∂(dualTorusMeasure Λ J), maxGramEig (transferMatrix Λ J hJ A ξ) ≤ M := by
    filter_upwards [ae_le_essSup (μ := dualTorusMeasure Λ J)
        (f := fun ξ ↦ ENNReal.ofReal (maxGramEig (transferMatrix Λ J hJ A ξ)))] with ξ hξ
    linarith [(ENNReal.ofReal_le_iff_le_toReal hA.ne).mp hξ]
  constructor
  · intro hα
    have hα_lt : alphaBound Λ J hJ A < ⊤ := (alphaBound_le_betaBound Λ J hJ A).trans_lt hA
    let α : ℝ := (alphaBound Λ J hJ A).toReal
    have hαpos : 0 < α := ENNReal.toReal_pos hα.ne' hα_lt.ne
    refine lt_of_lt_of_le
      (ENNReal.ofReal_pos.mpr (pow_pos hαpos (Fintype.card n)))
      (le_essInf_of_ae_le (ENNReal.ofReal (α ^ Fintype.card n)) ?_)
    filter_upwards [ae_essInf_le (μ := dualTorusMeasure Λ J)
        (f := fun ξ ↦ ENNReal.ofReal (minGramEig (transferMatrix Λ J hJ A ξ)))] with ξ hξ
    have hmin : α ≤ minGramEig (transferMatrix Λ J hJ A ξ) := by
      rw [← ENNReal.ofReal_le_ofReal_iff (minGramEig_nonneg _), ENNReal.ofReal_toReal hα_lt.ne]
      exact hξ
    exact ENNReal.ofReal_le_ofReal
      ((pow_le_pow_left₀ hαpos.le hmin _).trans (minGramEig_pow_le_det _))
  · intro hdet
    obtain ⟨c, hc0, hc_lt⟩ := exists_between hdet
    let δ : ℝ := min 1 c.toReal
    have hδpos : 0 < δ := lt_min one_pos (ENNReal.toReal_pos hc0.ne' (hc_lt.trans_le le_top).ne)
    have hδ_le : ENNReal.ofReal δ ≤ detGramBound Λ J hJ A :=
      ((ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans_eq
        (ENNReal.ofReal_toReal (hc_lt.trans_le le_top).ne)).trans hc_lt.le
    refine lt_of_lt_of_le
      (ENNReal.ofReal_pos.mpr (div_pos hδpos (pow_pos hMpos (Fintype.card n - 1))))
      (le_essInf_of_ae_le (ENNReal.ofReal (δ / M ^ (Fintype.card n - 1))) ?_)
    filter_upwards [ae_essInf_le (μ := dualTorusMeasure Λ J)
        (f := fun ξ ↦ ENNReal.ofReal
          (RCLike.re ((transferMatrix Λ J hJ A ξ)ᴴ * transferMatrix Λ J hJ A ξ).det)),
      hae_max] with ξ hξ hmax
    have hdet_pos : 0 ≤ RCLike.re
        ((transferMatrix Λ J hJ A ξ)ᴴ * transferMatrix Λ J hJ A ξ).det :=
      (pow_nonneg (minGramEig_nonneg _) _).trans (minGramEig_pow_le_det _)
    have hδ_le_det : δ ≤ RCLike.re
        ((transferMatrix Λ J hJ A ξ)ᴴ * transferMatrix Λ J hJ A ξ).det := by
      rw [← ENNReal.ofReal_le_ofReal_iff hdet_pos]; exact hδ_le.trans hξ
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (pow_pos hMpos _)).mpr
      (hδ_le_det.trans ((det_le_minGramEig_mul_maxGramEig_pow _).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (maxGramEig_nonneg _) hmax _)
          (minGramEig_nonneg _)))))

/-- For square kernels `A`, `0 < detGramBound Λ J hJ A ↔ 0 < absDetBound Λ J hJ A`. -/
theorem detGramBound_pos_iff_absDetBound_pos {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n (lp (fun _ : Λ ↦ ℂ) 2)) :
    0 < detGramBound Λ J hJ A ↔ 0 < absDetBound Λ J hJ A := by
  have heq : (fun ξ ↦ ENNReal.ofReal
      (RCLike.re ((transferMatrix Λ J hJ A ξ)ᴴ * transferMatrix Λ J hJ A ξ).det)) =
      fun ξ ↦ ‖(transferMatrix Λ J hJ A ξ).det‖ₑ ^ 2 := by
    ext ξ
    rw [det_conjTranspose_mul_self, RCLike.re_to_complex, ← Complex.ofReal_pow,
      Complex.ofReal_re, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
  rw [detGramBound, heq]
  constructor
  · intro h
    obtain ⟨c, hc0, hc_lt⟩ := exists_between h
    let δ : ℝ≥0∞ := min 1 c
    refine lt_of_lt_of_le (lt_min one_pos hc0) (le_essInf_of_ae_le _ ?_)
    filter_upwards [ae_essInf_le (μ := dualTorusMeasure Λ J)
        (f := fun ξ ↦ ‖(transferMatrix Λ J hJ A ξ).det‖ₑ ^ 2)] with ξ hξ
    by_contra! hlt
    have hsq : ‖(transferMatrix Λ J hJ A ξ).det‖ₑ ^ 2 < δ ^ 2 := by
      rw [sq, sq]; exact ENNReal.mul_lt_mul hlt hlt
    have hδ_le : δ ^ 2 ≤ δ := by rw [sq]; exact mul_le_of_le_one_right' (min_le_left 1 c)
    exact (hsq.trans_le hδ_le).not_ge ((min_le_right 1 c).trans (hc_lt.le.trans hξ))
  · intro h
    obtain ⟨c, hc0, hc_lt⟩ := exists_between h
    refine lt_of_lt_of_le (by positivity : (0 : ℝ≥0∞) < c ^ 2) (le_essInf_of_ae_le _ ?_)
    filter_upwards [ae_essInf_le (μ := dualTorusMeasure Λ J)
        (f := fun ξ ↦ ‖(transferMatrix Λ J hJ A ξ).det‖ₑ)] with ξ hξ
    have hc_le : c ≤ ‖(transferMatrix Λ J hJ A ξ).det‖ₑ := hc_lt.le.trans hξ
    rw [sq, sq]; exact mul_le_mul' hc_le hc_le

end TransferMatrix

section MatrixConvolutionOperator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
  (J : E ≃ₗᵢ[ℝ] E) (hJ : ∀ x y : E, ⟪J x, y⟫_ℝ = -⟪x, J y⟫_ℝ)

/-- Coordinatewise unitary symplectic Fourier series on `SeqProd κ Λ`. -/
@[expose] def sympFourierProd {κ : Type*} [Fintype κ] :
    SeqProd κ Λ ≃ₗᵢ[ℂ] PiLp 2 (fun _ : κ ↦ Lp ℂ 2 (dualTorusMeasure Λ J)) where
  toFun c := WithLp.toLp 2 fun j ↦ sympFourierSeries Λ J hJ (c j)
  invFun f := WithLp.toLp 2 fun j ↦ (sympFourierSeries Λ J hJ).symm (f j)
  left_inv c := by ext j v; simp
  right_inv f := by ext j; simp
  map_add' c₁ c₂ := by ext j; simp
  map_smul' a c := by ext j; simp
  norm_map' c := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- Evaluation of `sympFourierProd Λ J hJ c` at coordinate `j`. -/
@[simp]
theorem sympFourierProd_apply {κ : Type*} [Fintype κ] (c : SeqProd κ Λ) (j : κ) :
    sympFourierProd Λ J hJ c j = sympFourierSeries Λ J hJ (c j) :=
  rfl

private theorem coeFn_lp_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → Lp ℂ 2 (dualTorusMeasure Λ J)) :
    ((∑ j ∈ s, f j : Lp ℂ 2 (dualTorusMeasure Λ J)) : LatticeDualTorus Λ J → ℂ) =ᵐ[
      dualTorusMeasure Λ J]
      fun ξ ↦ ∑ j ∈ s, f j ξ := by
  classical
  induction s using Finset.induction with
  | empty => exact (Lp.coeFn_zero ℂ 2 (dualTorusMeasure Λ J)).trans (ae_of_all _ fun _ ↦ rfl)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ j ∈ s, f j), ih] with ξ hadd hsum
    rw [hadd, Pi.add_apply, hsum, Finset.sum_insert ha]

private theorem integrable_finset_sum' {ι α F : Type*} [NormedAddCommGroup F]
    {m : MeasurableSpace α} {μ : Measure α} (s : Finset ι) (f : ι → α → F)
    (hf : ∀ j ∈ s, Integrable (f j) μ) :
    Integrable (fun x ↦ ∑ j ∈ s, f j x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero _ _ _
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem integral_finset_sum' {ι α F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : MeasurableSpace α} {μ : Measure α} (s : Finset ι) (f : ι → α → F)
    (hf : ∀ j ∈ s, Integrable (f j) μ) :
    ∫ x, ∑ j ∈ s, f j x ∂μ = ∑ j ∈ s, ∫ x, f j x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hs_int := integrable_finset_sum' s f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s)) hs_int,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private theorem norm_sq_sympFourierSeries_eq_integral (u : lp (fun _ : Λ ↦ ℂ) 2) :
    ‖u‖ ^ 2 = ∫ ξ, ‖sympFourierSeries Λ J hJ u ξ‖ ^ 2 ∂(dualTorusMeasure Λ J) := by
  have h1 : ‖u‖ ^ 2 = RCLike.re ⟪sympFourierSeries Λ J hJ u, sympFourierSeries Λ J hJ u⟫_ℂ := by
    rw [← (sympFourierSeries Λ J hJ).norm_map u, norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hint : Integrable (fun ξ ↦ ⟪sympFourierSeries Λ J hJ u ξ,
      sympFourierSeries Λ J hJ u ξ⟫_ℂ) (dualTorusMeasure Λ J) :=
    ((Lp.memLp _).integrable_mul (Lp.memLp _).star).congr
      (ae_of_all _ fun _ ↦ (RCLike.inner_apply _ _).symm)
  rw [h1, MeasureTheory.L2.inner_def, ← integral_re hint]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

/-- Plancherel identity for `SeqProd n Λ`: `‖c‖²` equals the dual-torus integral of the
pointwise `ℓ²(n)` norm squared of the coordinatewise symplectic Fourier series. -/
theorem norm_sq_seqProd_eq_integral {n : Type*} [Fintype n] (c : SeqProd n Λ) :
    ‖c‖ ^ 2 = ∫ ξ, ‖WithLp.toLp 2 (fun j ↦ sympFourierSeries Λ J hJ (c j) ξ)‖ ^ 2
      ∂(dualTorusMeasure Λ J) := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp_rw [norm_sq_sympFourierSeries_eq_integral Λ J hJ]
  rw [← integral_finset_sum' Finset.univ _ fun j _ ↦ (Lp.memLp _).norm.integrable_sq]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only; rw [PiLp.norm_sq_eq_of_L2]

/-- Integrability of the pointwise `ℓ²(n)` norm squared of the coordinatewise symplectic Fourier
series of `c : SeqProd n Λ`. -/
theorem integrable_seqProd_sympFourier_norm_sq {n : Type*} [Fintype n] (c : SeqProd n Λ) :
    Integrable (fun ξ ↦ ‖WithLp.toLp 2 (fun j ↦ sympFourierSeries Λ J hJ (c j) ξ)‖ ^ 2)
      (dualTorusMeasure Λ J) := by
  have h1 : (fun ξ ↦ ‖WithLp.toLp 2 (fun j ↦ sympFourierSeries Λ J hJ (c j) ξ)‖ ^ 2) =
      fun ξ ↦ ∑ j : n, ‖sympFourierSeries Λ J hJ (c j) ξ‖ ^ 2 := by
    ext ξ; rw [PiLp.norm_sq_eq_of_L2]
  exact h1 ▸ integrable_finset_sum' Finset.univ _ fun j _ ↦ (Lp.memLp _).norm.integrable_sq

/-- Entrywise `L^∞` membership of the transfer symbol is equivalent to `betaBound < ⊤`. -/
theorem memLp_top_iff_betaBound_lt_top {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2)) :
    (∀ i j, MemLp (sympFourierSeries Λ J hJ (A i j)) ⊤ (dualTorusMeasure Λ J)) ↔
      betaBound Λ J hJ A < ⊤ := by
  constructor
  · intro hmem
    let C : m → n → ℝ := fun i j ↦ (eLpNorm (sympFourierSeries Λ J hJ (A i j)) ⊤
      (dualTorusMeasure Λ J)).toReal
    have hcoord : ∀ p : m × n, ∀ᵐ ξ ∂(dualTorusMeasure Λ J),
        ‖sympFourierSeries Λ J hJ (A p.1 p.2) ξ‖ ≤ C p.1 p.2 := fun p ↦ by
      have hlt : eLpNorm (sympFourierSeries Λ J hJ (A p.1 p.2)) ⊤ (dualTorusMeasure Λ J) < ⊤ :=
        (hmem p.1 p.2).eLpNorm_lt_top
      filter_upwards [ae_le_eLpNormEssSup (μ := dualTorusMeasure Λ J)
          (f := (sympFourierSeries Λ J hJ (A p.1 p.2) : LatticeDualTorus Λ J → ℂ))] with ξ hξ
      have h' : ‖sympFourierSeries Λ J hJ (A p.1 p.2) ξ‖ₑ ≤
          eLpNorm (sympFourierSeries Λ J hJ (A p.1 p.2)) ⊤ (dualTorusMeasure Λ J) := by
        rw [eLpNorm_exponent_top]
        · exact hξ
        · exact (hmem p.1 p.2).aestronglyMeasurable
      rwa [← ofReal_norm_eq_enorm, ENNReal.ofReal_le_iff_le_toReal hlt.ne] at h'
    rw [← ae_all_iff] at hcoord
    refine (essSup_le_of_ae_le (ENNReal.ofReal (∑ i : m, ∑ j : n, C i j ^ 2)) ?_).trans_lt
      ENNReal.ofReal_lt_top
    filter_upwards [hcoord] with ξ hξ
    exact ENNReal.ofReal_le_ofReal ((maxGramEig_le_sum_norm_sq _).trans
      (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (hξ (i, j)) 2))
  · intro hA i j
    let M : ℝ := (betaBound Λ J hJ A).toReal
    refine MemLp.of_bound (Lp.aestronglyMeasurable _) (√M) ?_
    filter_upwards [ae_le_essSup (μ := dualTorusMeasure Λ J)
        (f := fun ξ ↦ ENNReal.ofReal (maxGramEig (transferMatrix Λ J hJ A ξ)))] with ξ hξ
    exact Real.le_sqrt_of_sq_le ((norm_apply_sq_le_maxGramEig (transferMatrix Λ J hJ A ξ) i j).trans
      ((ENNReal.ofReal_le_iff_le_toReal hA.ne).mp hξ))

private theorem memLp_top_of_forall_memℓp_seqConv (a : lp (fun _ : Λ ↦ ℂ) 2)
    (ha : ∀ q : lp (fun _ : Λ ↦ ℂ) 2, Memℓp (seqConvPointwise a q) 2) :
    MemLp (sympFourierSeries Λ J hJ a) ⊤ (dualTorusMeasure Λ J) := by
  let T : lp (fun _ : Λ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : Λ ↦ ℂ) 2 :=
    { toFun := fun q ↦ ⟨seqConvPointwise a q, ha q⟩
      map_add' := fun q₁ q₂ ↦ by
        ext k
        change seqConvPointwise (a : Λ → ℂ) ((q₁ + q₂ : lp (fun _ : Λ ↦ ℂ) 2) : Λ → ℂ) k =
          seqConvPointwise a q₁ k + seqConvPointwise a q₂ k
        rw [seqConvPointwise_comm _ _ k, seqConvPointwise_eq_inner (q₁ + q₂) a k, inner_add_right,
          ← seqConvPointwise_eq_inner q₁ a k, ← seqConvPointwise_eq_inner q₂ a k,
          seqConvPointwise_comm q₁ a k, seqConvPointwise_comm q₂ a k]
      map_smul' := fun r q ↦ by
        ext k
        change seqConvPointwise (a : Λ → ℂ) ((r • q : lp (fun _ : Λ ↦ ℂ) 2) : Λ → ℂ) k =
          r * seqConvPointwise a q k
        rw [seqConvPointwise_comm _ _ k, seqConvPointwise_eq_inner (r • q) a k, inner_smul_right,
          ← seqConvPointwise_eq_inner q a k, seqConvPointwise_comm q a k] }
  have hcont : Continuous T := by
    refine LinearMap.continuous_of_seq_closed_graph T fun u q y hu hy ↦ ?_
    ext k
    have h1 : Tendsto (fun r ↦ T (u r) k) atTop (𝓝 (T q k)) := by
      have heq : (fun r ↦ T (u r) k) = fun r ↦ ⟪seqTranslate k (seqStar a), u r⟫_ℂ :=
        funext fun r ↦ by
          change seqConvPointwise (a : Λ → ℂ) (u r : Λ → ℂ) k = _
          rw [seqConvPointwise_comm _ _ k, seqConvPointwise_eq_inner (u r) a k]
      rw [heq]
      change Tendsto _ _ (𝓝 (seqConvPointwise (a : Λ → ℂ) (q : Λ → ℂ) k))
      rw [seqConvPointwise_comm _ _ k, seqConvPointwise_eq_inner q a k]
      exact tendsto_const_nhds.inner hu
    have h2 : Tendsto (fun r ↦ T (u r) k) atTop (𝓝 (y k)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun r ↦ lp.norm_apply_le_norm (by norm_num) (T (u r) - y) k) ?_
      simpa [tendsto_iff_norm_sub_tendsto_zero] using hy
    exact tendsto_nhds_unique h2 h1
  let Tclm : lp (fun _ : Λ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Λ ↦ ℂ) 2 := ⟨T, hcont⟩
  let C : ℝ := ‖Tclm‖ + 1
  let Eset : Set (LatticeDualTorus Λ J) := {ξ | C ≤ ‖sympFourierSeries Λ J hJ a ξ‖}
  have hEmeas : MeasurableSet Eset :=
    measurableSet_le measurable_const (Lp.stronglyMeasurable _).measurable.norm
  have hEzero : dualTorusMeasure Λ J Eset = 0 := by
    by_contra hne
    let r : ℝ := (dualTorusMeasure Λ J).real Eset
    have hrpos : 0 < r := ENNReal.toReal_pos hne (measure_ne_top _ Eset)
    let f : Lp ℂ 2 (dualTorusMeasure Λ J) :=
      indicatorConstLp 2 hEmeas (measure_ne_top _ Eset) (1 : ℂ)
    let q : lp (fun _ : Λ ↦ ℂ) 2 := (sympFourierSeries Λ J hJ).symm f
    have hq_sq : ‖q‖ ^ 2 = r := by
      have hn : ‖f‖ = √r := by
        simpa [f, r, Real.sqrt_eq_rpow] using
          norm_indicatorConstLp (p := 2) (μ := dualTorusMeasure Λ J)
            (s := Eset) (hs := hEmeas) (hμs := measure_ne_top _ Eset) (c := (1 : ℂ))
            (by norm_num) (by norm_num)
      calc ‖q‖ ^ 2 = ‖f‖ ^ 2 := by simp [q]
        _ = r := by rw [hn, Real.sq_sqrt hrpos.le]
    have hcomm_mem : Memℓp (seqConvPointwise q a) 2 := by
      have hfun : seqConvPointwise (q : Λ → ℂ) (a : Λ → ℂ) = seqConvPointwise a q :=
        funext fun k ↦ seqConvPointwise_comm q a k
      simpa [hfun] using ha q
    have hcom : (⟨seqConvPointwise q a, hcomm_mem⟩ : lp (fun _ : Λ ↦ ℂ) 2) = T q := by
      ext k; exact seqConvPointwise_comm q a k
    have hind : (fun ξ ↦ ‖sympFourierSeries Λ J hJ (T q) ξ‖ ^ 2) =ᵐ[dualTorusMeasure Λ J]
        Eset.indicator fun ξ ↦ ‖sympFourierSeries Λ J hJ a ξ‖ ^ 2 := by
      classical
      rw [← hcom]
      filter_upwards [sympFourierSeries_seqConv_of_memℓp Λ J hJ hcomm_mem,
        indicatorConstLp_coeFn (μ := dualTorusMeasure Λ J) (s := Eset) (hs := hEmeas)
          (hμs := measure_ne_top _ Eset) (c := (1 : ℂ))] with ξ h1 h2
      rw [h1, (sympFourierSeries Λ J hJ).apply_symm_apply f, h2]
      by_cases hξE : ξ ∈ Eset <;> simp [hξE]
    have hTq_eq : ‖Tclm q‖ ^ 2 =
        ∫ ξ in Eset, ‖sympFourierSeries Λ J hJ a ξ‖ ^ 2 ∂(dualTorusMeasure Λ J) := by
      rw [show ‖Tclm q‖ ^ 2 = ‖T q‖ ^ 2 from rfl, norm_sq_sympFourierSeries_eq_integral Λ J hJ,
        integral_congr_ae hind, integral_indicator hEmeas]
    have hlow : C ^ 2 * r ≤
        ∫ ξ in Eset, ‖sympFourierSeries Λ J hJ a ξ‖ ^ 2 ∂(dualTorusMeasure Λ J) := by
      have hmono := setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ Eset))
        ((Lp.memLp (sympFourierSeries Λ J hJ a)).norm.integrable_sq).integrableOn
        hEmeas fun _ hξ ↦ pow_le_pow_left₀ (by positivity : 0 ≤ C) hξ 2
      simpa [r, setIntegral_const, smul_eq_mul, mul_comm] using hmono
    have hupp : ‖Tclm q‖ ^ 2 ≤ ‖Tclm‖ ^ 2 * r := by
      rw [← hq_sq, ← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (Tclm.le_opNorm q) 2
    linarith [le_of_sq_le_sq ((mul_le_mul_iff_left₀ hrpos).mp (hlow.trans (hTq_eq ▸ hupp)))
      (norm_nonneg _)]
  have hnot : ∀ᵐ ξ ∂(dualTorusMeasure Λ J), ¬ C ≤ ‖sympFourierSeries Λ J hJ a ξ‖ :=
    ae_iff.mpr (by simpa [Eset] using hEzero)
  exact MemLp.of_bound (Lp.aestronglyMeasurable _) C
    (by filter_upwards [hnot] with ξ hξ; exact le_of_lt (not_le.mp hξ))

/-- **Item 1 (Boundedness characterization)**: matrix convolution maps `SeqProd n Λ` into
`SeqProd m Λ` iff every transfer matrix entry belongs to `L^∞(dualTorusMeasure Λ J)`. -/
theorem memℓp_matrixConvApply_iff_memLp_top {m n : Type*} [Fintype n]
    (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2)) :
    (∀ c : SeqProd n Λ, ∀ i : m, Memℓp (matrixConvApply A c i) 2) ↔
      ∀ i j, MemLp (sympFourierSeries Λ J hJ (A i j)) ⊤ (dualTorusMeasure Λ J) := by
  constructor
  · intro h i₀ j₀
    classical
    refine memLp_top_of_forall_memℓp_seqConv Λ J hJ (A i₀ j₀) fun q ↦ ?_
    let c : SeqProd n Λ := WithLp.toLp 2 (Pi.single j₀ q)
    have heq : matrixConvApply A c i₀ = seqConvPointwise (A i₀ j₀) q := by
      ext k
      rw [matrixConvApply]
      refine (Finset.sum_eq_single j₀ (fun j _ hj ↦ ?_) (fun hmem ↦ ?_)).trans ?_
      · have h0 : c j = 0 := by simp [c, hj]
        rw [seqConvPointwise_def, h0]; simp
      · exact False.elim (hmem (Finset.mem_univ j₀))
      · have hj0 : c j₀ = q := by simp [c]
        rw [hj0]
    simpa [heq] using h c i₀
  · intro hA c i
    have hterm : ∀ j : n, Memℓp (seqConvPointwise (A i j) (c j)) 2 := fun j ↦ by
      have hcomm : seqConvPointwise (A i j) (c j) = seqConvPointwise (c j) (A i j) :=
        funext fun k ↦ seqConvPointwise_comm _ _ k
      rw [hcomm]; exact memℓp_seqConv_of_memLp_top Λ J hJ (hA i j)
    let S : lp (fun _ : Λ ↦ ℂ) 2 := ∑ j : n, ⟨seqConvPointwise (A i j) (c j), hterm j⟩
    have hSeq : (S : Λ → ℂ) = matrixConvApply A c i := by
      ext k; simp only [S, lp.coeFn_sum, Finset.sum_apply]; rfl
    rw [← hSeq]; exact lp.memℓp S

/-- **Item 1 (`betaBound` form)**: matrix convolution maps `SeqProd n Λ` into `SeqProd m Λ`
iff `betaBound Λ J hJ A < ⊤`. -/
theorem memℓp_matrixConvApply_iff_betaBound_lt_top {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2)) :
    (∀ c : SeqProd n Λ, ∀ i : m, Memℓp (matrixConvApply A c i) 2) ↔ betaBound Λ J hJ A < ⊤ :=
  (memℓp_matrixConvApply_iff_memLp_top Λ J hJ A).trans
    (memLp_top_iff_betaBound_lt_top Λ J hJ A)

private theorem coeFn_sympFourierSeries_matrixConvApply {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2)) (hA : betaBound Λ J hJ A < ⊤)
    (c : SeqProd n Λ) (i : m) (hy : Memℓp (matrixConvApply A c i) 2) :
    (sympFourierSeries Λ J hJ ⟨matrixConvApply A c i, hy⟩ : LatticeDualTorus Λ J → ℂ) =ᵐ[
      dualTorusMeasure Λ J]
      fun ξ ↦ ∑ j : n, transferMatrix Λ J hJ A ξ i j * sympFourierSeries Λ J hJ (c j) ξ := by
  have htop := (memLp_top_iff_betaBound_lt_top Λ J hJ A).mpr hA
  have hsum_lp : (⟨matrixConvApply A c i, hy⟩ : lp (fun _ : Λ ↦ ℂ) 2) =
      ∑ j : n, ⟨seqConvPointwise (c j) (A i j), memℓp_seqConv_of_memLp_top Λ J hJ (htop i j)⟩ := by
    ext k; simp only [lp.coeFn_sum, Finset.sum_apply, matrixConvApply]
    exact Finset.sum_congr rfl fun j _ ↦ seqConvPointwise_comm _ _ k
  rw [hsum_lp, map_sum]
  have hterm : ∀ j : n, (sympFourierSeries Λ J hJ ⟨seqConvPointwise (c j) (A i j),
      memℓp_seqConv_of_memLp_top Λ J hJ (htop i j)⟩ : LatticeDualTorus Λ J → ℂ) =ᵐ[
      dualTorusMeasure Λ J]
      fun ξ ↦ transferMatrix Λ J hJ A ξ i j * sympFourierSeries Λ J hJ (c j) ξ := fun j ↦ by
    filter_upwards [sympFourierSeries_seqConv_of_memℓp Λ J hJ (c := c j) (q := A i j)
        (memℓp_seqConv_of_memLp_top Λ J hJ (htop i j))] with ξ hξ
    rw [hξ, transferMatrix_apply, mul_comm]
  have hae_sum := coeFn_lp_finset_sum Λ J Finset.univ fun j : n ↦
    sympFourierSeries Λ J hJ ⟨seqConvPointwise (c j) (A i j),
      memℓp_seqConv_of_memLp_top Λ J hJ (htop i j)⟩
  filter_upwards [hae_sum, ae_all_iff.mpr hterm] with ξ h1 h2
  rw [h1]; exact Finset.sum_congr rfl fun j _ ↦ h2 j

private theorem norm_sq_transferMatrix_mulVec_ae {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2)) (hA : betaBound Λ J hJ A < ⊤)
    (c : SeqProd n Λ) :
    (fun ξ ↦ ∑ i : m, ‖sympFourierSeries Λ J hJ ⟨matrixConvApply A c i,
        (memℓp_matrixConvApply_iff_betaBound_lt_top Λ J hJ A).mpr hA c i⟩ ξ‖ ^ 2) =ᵐ[
      dualTorusMeasure Λ J]
      fun ξ ↦ ‖(transferMatrix Λ J hJ A ξ).toEuclideanLin
        (WithLp.toLp 2 fun j ↦ sympFourierSeries Λ J hJ (c j) ξ)‖ ^ 2 := by
  have hmem := (memℓp_matrixConvApply_iff_betaBound_lt_top Λ J hJ A).mpr hA c
  filter_upwards [ae_all_iff.mpr fun i ↦
      coeFn_sympFourierSeries_matrixConvApply Λ J hJ A hA c i (hmem i)] with ξ hξ
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hξ i]; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private theorem norm_sq_matrixConvApply_eq_integral {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2)) (hA : betaBound Λ J hJ A < ⊤)
    (c : SeqProd n Λ) (y : SeqProd m Λ) (hy : ∀ i k, y i k = matrixConvApply A c i k) :
    ‖y‖ ^ 2 = ∫ ξ, ‖(transferMatrix Λ J hJ A ξ).toEuclideanLin
        (WithLp.toLp 2 fun j ↦ sympFourierSeries Λ J hJ (c j) ξ)‖ ^ 2
        ∂(dualTorusMeasure Λ J) := by
  have hmem := (memℓp_matrixConvApply_iff_betaBound_lt_top Λ J hJ A).mpr hA c
  have hy_eq : ∀ i : m, y i = ⟨matrixConvApply A c i, hmem i⟩ := fun i ↦ by ext k; exact hy i k
  rw [PiLp.norm_sq_eq_of_L2]
  simp_rw [hy_eq, norm_sq_sympFourierSeries_eq_integral Λ J hJ]
  rw [← integral_finset_sum' Finset.univ _ fun i _ ↦ (Lp.memLp _).norm.integrable_sq]
  exact integral_congr_ae (norm_sq_transferMatrix_mulVec_ae Λ J hJ A hA c)

/-- Integrability of the squared norm of `(transferMatrix A ξ).toEuclideanLin` applied to the
symplectic Fourier transform of `c : SeqProd n Λ`. -/
theorem integrable_transferMatrix_mulVec_norm_sq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2)) (hA : betaBound Λ J hJ A < ⊤)
    (c : SeqProd n Λ) :
    Integrable (fun ξ ↦ ‖(transferMatrix Λ J hJ A ξ).toEuclideanLin
        (WithLp.toLp 2 fun j ↦ sympFourierSeries Λ J hJ (c j) ξ)‖ ^ 2)
      (dualTorusMeasure Λ J) :=
  (integrable_finset_sum' Finset.univ _ fun _ _ ↦ (Lp.memLp _).norm.integrable_sq).congr
    (norm_sq_transferMatrix_mulVec_ae Λ J hJ A hA c)

/-- The matrix discrete convolution operator `SeqProd n Λ →L[ℂ] SeqProd m Λ` when
`betaBound Λ J hJ A < ⊤`. -/
@[expose] def matrixConvCLM {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2)) (hA : betaBound Λ J hJ A < ⊤) :
    SeqProd n Λ →L[ℂ] SeqProd m Λ :=
  let hmem := (memℓp_matrixConvApply_iff_betaBound_lt_top Λ J hJ A).mpr hA
  LinearMap.mkContinuous
    { toFun := fun c ↦ WithLp.toLp 2 fun i ↦ ⟨matrixConvApply A c i, hmem c i⟩
      map_add' := fun c₁ c₂ ↦ by
        ext i k
        change matrixConvApply A (c₁ + c₂) i k =
          matrixConvApply A c₁ i k + matrixConvApply A c₂ i k
        simp only [matrixConvApply_eq_inner, inner_add_right]
      map_smul' := fun r c ↦ by
        ext i k
        change matrixConvApply A (r • c) i k = r * matrixConvApply A c i k
        simp only [matrixConvApply_eq_inner, inner_smul_right] }
    (√(betaBound Λ J hJ A).toReal)
    (fun c ↦ by
      let y : SeqProd m Λ := WithLp.toLp 2 fun i ↦ ⟨matrixConvApply A c i, hmem c i⟩
      have hmono : ∀ᵐ ξ ∂(dualTorusMeasure Λ J),
          ‖(transferMatrix Λ J hJ A ξ).toEuclideanLin
            (WithLp.toLp 2 fun j ↦ sympFourierSeries Λ J hJ (c j) ξ)‖ ^ 2 ≤
          (betaBound Λ J hJ A).toReal *
            ‖WithLp.toLp 2 (fun j ↦ sympFourierSeries Λ J hJ (c j) ξ)‖ ^ 2 := by
        filter_upwards [ae_le_essSup (μ := dualTorusMeasure Λ J)
            (f := fun ξ ↦ ENNReal.ofReal (maxGramEig (transferMatrix Λ J hJ A ξ)))] with ξ hξ
        exact (norm_toEuclideanLin_sq_le_maxGramEig _ _).trans (mul_le_mul_of_nonneg_right
          ((ENNReal.ofReal_le_iff_le_toReal hA.ne).mp hξ) (sq_nonneg _))
      have hsq_le : ‖y‖ ^ 2 ≤ (betaBound Λ J hJ A).toReal * ‖c‖ ^ 2 := by
        rw [norm_sq_matrixConvApply_eq_integral Λ J hJ A hA c y fun _ _ ↦ rfl,
          norm_sq_seqProd_eq_integral Λ J hJ c, ← integral_const_mul]
        exact integral_mono_ae (integrable_transferMatrix_mulVec_norm_sq Λ J hJ A hA c)
          ((integrable_seqProd_sympFourier_norm_sq Λ J hJ c).const_mul _) hmono
      have hsqrt := Real.le_sqrt_of_sq_le hsq_le
      rwa [Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_sq (norm_nonneg _)] at hsqrt)

/-- Pointwise evaluation of `matrixConvCLM Λ J hJ A hA c`. -/
@[simp]
theorem matrixConvCLM_apply {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2)) (hA : betaBound Λ J hJ A < ⊤)
    (c : SeqProd n Λ) (i : m) (k : Λ) :
    matrixConvCLM Λ J hJ A hA c i k = matrixConvApply A c i k := by
  simp [matrixConvCLM]

/-- Symplectic Fourier series of `matrixConvCLM Λ J hJ A hA c i` agrees a.e. with
matrix-vector multiplication by `transferMatrix Λ J hJ A`. -/
theorem coeFn_sympFourierSeries_matrixConvCLM {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2)) (hA : betaBound Λ J hJ A < ⊤)
    (c : SeqProd n Λ) (i : m) :
    (sympFourierSeries Λ J hJ (matrixConvCLM Λ J hJ A hA c i) : LatticeDualTorus Λ J → ℂ) =ᵐ[
      dualTorusMeasure Λ J]
      fun ξ ↦ ∑ j : n, transferMatrix Λ J hJ A ξ i j * sympFourierSeries Λ J hJ (c j) ξ := by
  have hmem := (memℓp_matrixConvApply_iff_betaBound_lt_top Λ J hJ A).mpr hA c i
  have heq : matrixConvCLM Λ J hJ A hA c i = ⟨matrixConvApply A c i, hmem⟩ := by
    ext k; exact matrixConvCLM_apply Λ J hJ A hA c i k
  rw [heq]; exact coeFn_sympFourierSeries_matrixConvApply Λ J hJ A hA c i hmem

/-- Plancherel representation for `‖matrixConvCLM Λ J hJ A hA c‖²` as a dual-torus integral. -/
theorem norm_matrixConvCLM_sq_eq_integral {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2)) (hA : betaBound Λ J hJ A < ⊤)
    (c : SeqProd n Λ) :
    ‖matrixConvCLM Λ J hJ A hA c‖ ^ 2 =
      ∫ ξ, ‖(transferMatrix Λ J hJ A ξ).toEuclideanLin
        (WithLp.toLp 2 fun j ↦ sympFourierSeries Λ J hJ (c j) ξ)‖ ^ 2
        ∂(dualTorusMeasure Λ J) :=
  norm_sq_matrixConvApply_eq_integral Λ J hJ A hA c (matrixConvCLM Λ J hJ A hA c)
    (matrixConvCLM_apply Λ J hJ A hA c)

/-- Upper operator norm bound `‖matrixConvCLM Λ J hJ A hA‖² ≤ (betaBound Λ J hJ A).toReal`. -/
theorem norm_matrixConvCLM_sq_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2)) (hA : betaBound Λ J hJ A < ⊤) :
    ‖matrixConvCLM Λ J hJ A hA‖ ^ 2 ≤ (betaBound Λ J hJ A).toReal := by
  have hle : ‖matrixConvCLM Λ J hJ A hA‖ ≤ √(betaBound Λ J hJ A).toReal := by
    dsimp only [matrixConvCLM]; exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _
  calc ‖matrixConvCLM Λ J hJ A hA‖ ^ 2 ≤ (√(betaBound Λ J hJ A).toReal) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = (betaBound Λ J hJ A).toReal := Real.sq_sqrt ENNReal.toReal_nonneg

/-- Given a positive-measure subset `Eset` of `LatticeDualTorus Λ J` and a unit vector
`u : EuclideanSpace ℂ n`, there exists a unit sequence `c : SeqProd n Λ` whose convolution norm
squared averages `‖(transferMatrix A ξ).toEuclideanLin u‖²` over `Eset`. -/
theorem exists_unit_seq_setIntegral {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2)) (hA : betaBound Λ J hJ A < ⊤)
    {Eset : Set (LatticeDualTorus Λ J)} (hEm : MeasurableSet Eset)
    (hEpos : 0 < dualTorusMeasure Λ J Eset) (u : EuclideanSpace ℂ n) (hu : ‖u‖ = 1) :
    ∃ c : SeqProd n Λ, ‖c‖ = 1 ∧
      ‖matrixConvCLM Λ J hJ A hA c‖ ^ 2 =
        ((dualTorusMeasure Λ J).real Eset)⁻¹ *
          ∫ ξ in Eset, ‖(transferMatrix Λ J hJ A ξ).toEuclideanLin u‖ ^ 2
            ∂(dualTorusMeasure Λ J) := by
  classical
  let r : ℝ := (dualTorusMeasure Λ J).real Eset
  have hrpos : 0 < r := ENNReal.toReal_pos hEpos.ne' (measure_ne_top _ Eset)
  let g : Lp ℂ 2 (dualTorusMeasure Λ J) :=
    indicatorConstLp 2 hEm (measure_ne_top _ Eset) (1 : ℂ)
  let f : PiLp 2 (fun _ : n ↦ Lp ℂ 2 (dualTorusMeasure Λ J)) :=
    WithLp.toLp 2 fun j ↦ ((u j / (√r : ℂ)) : ℂ) • g
  let c : SeqProd n Λ := (sympFourierProd Λ J hJ).symm f
  have hg_norm : ‖g‖ ^ 2 = r := by
    have hn : ‖g‖ = √r := by
      simpa [g, r, Real.sqrt_eq_rpow] using
        norm_indicatorConstLp (p := 2) (μ := dualTorusMeasure Λ J)
          (s := Eset) (hs := hEm) (hμs := measure_ne_top _ Eset) (c := (1 : ℂ))
          (by norm_num) (by norm_num)
    rw [hn, Real.sq_sqrt hrpos.le]
  have hc_sq : ‖c‖ ^ 2 = 1 := by
    calc ‖c‖ ^ 2 = ‖f‖ ^ 2 := by simp [c]
      _ = ∑ j : n, ‖((u j / (√r : ℂ)) : ℂ) • g‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]
      _ = ∑ j : n, (‖u j‖ ^ 2 / r) * r := Finset.sum_congr rfl fun j _ ↦ by
          rw [norm_smul, mul_pow, norm_div, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt hrpos.le, hg_norm]
      _ = ∑ j : n, ‖u j‖ ^ 2 := Finset.sum_congr rfl fun j _ ↦ by field_simp [hrpos.ne']
      _ = ‖u‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]
      _ = 1 := by rw [hu, one_pow]
  refine ⟨c, by nlinarith [norm_nonneg c], ?_⟩
  rw [norm_matrixConvCLM_sq_eq_integral Λ J hJ A hA c]
  have hfc : ∀ j : n, sympFourierSeries Λ J hJ (c j) = ((u j / (√r : ℂ)) : ℂ) • g := fun j ↦
    congrFun (congrArg WithLp.ofLp ((sympFourierProd Λ J hJ).apply_symm_apply f)) j
  have hfg : ∀ j : n, (sympFourierSeries Λ J hJ (c j) : LatticeDualTorus Λ J → ℂ) =ᵐ[
      dualTorusMeasure Λ J] fun ξ ↦ (if ξ ∈ Eset then (u j / (√r : ℂ)) else 0) := fun j ↦ by
    rw [hfc j]
    filter_upwards [Lp.coeFn_smul ((u j / (√r : ℂ)) : ℂ) g,
      indicatorConstLp_coeFn (μ := dualTorusMeasure Λ J) (s := Eset) (hs := hEm)
        (hμs := measure_ne_top _ Eset) (c := (1 : ℂ))] with ξ hsmul hind
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hind]
    by_cases hξ : ξ ∈ Eset <;> simp [hξ]
  have hae_int : (fun ξ ↦ ‖(transferMatrix Λ J hJ A ξ).toEuclideanLin
      (WithLp.toLp 2 fun j ↦ sympFourierSeries Λ J hJ (c j) ξ)‖ ^ 2) =ᵐ[dualTorusMeasure Λ J]
      Eset.indicator fun ξ ↦ r⁻¹ * ‖(transferMatrix Λ J hJ A ξ).toEuclideanLin u‖ ^ 2 := by
    filter_upwards [ae_all_iff.mpr hfg] with ξ hξ
    by_cases hξE : ξ ∈ Eset
    · have hu_vec : WithLp.toLp 2 (fun j ↦ sympFourierSeries Λ J hJ (c j) ξ) =
          ((√r : ℂ)⁻¹) • u := by ext j; simpa [hξE, div_eq_mul_inv, mul_comm] using hξ j
      rw [hu_vec, map_smul, norm_smul, mul_pow, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hrpos.le]
      simp [hξE]
    · have h0_vec : WithLp.toLp 2 (fun j ↦ sympFourierSeries Λ J hJ (c j) ξ) = 0 := by
        ext j; simp [hξ j, hξE]
      simp [h0_vec, hξE]
  rw [integral_congr_ae hae_int, integral_indicator hEm, integral_const_mul]

private theorem ae_le_of_setIntegral_le {f : LatticeDualTorus Λ J → ℝ} (hf : Measurable f)
    (hf_int : ∀ E, IntegrableOn f E (dualTorusMeasure Λ J)) (C : ℝ)
    (hC : ∀ E, MeasurableSet E → 0 < dualTorusMeasure Λ J E →
      ∫ ξ in E, f ξ ∂(dualTorusMeasure Λ J) ≤ C * (dualTorusMeasure Λ J).real E) :
    ∀ᵐ ξ ∂(dualTorusMeasure Λ J), f ξ ≤ C := by
  have hk : ∀ k : ℕ, dualTorusMeasure Λ J {ξ | C + 1 / ((k : ℝ) + 1) ≤ f ξ} = 0 := by
    intro k
    let E := {ξ : LatticeDualTorus Λ J | C + 1 / ((k : ℝ) + 1) ≤ f ξ}
    have hEm : MeasurableSet E := measurableSet_le measurable_const hf
    by_contra hne
    have hrpos : 0 < (dualTorusMeasure Λ J).real E := ENNReal.toReal_pos hne (measure_ne_top _ E)
    have hmono : (C + 1 / ((k : ℝ) + 1)) * (dualTorusMeasure Λ J).real E ≤
        ∫ ξ in E, f ξ ∂(dualTorusMeasure Λ J) := by
      simpa [setIntegral_const, smul_eq_mul, mul_comm] using
        setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ E)) (hf_int E)
          hEm fun _ hξ ↦ hξ
    have hle := (mul_le_mul_iff_left₀ hrpos).mp (hmono.trans (hC E hEm (pos_iff_ne_zero.mpr hne)))
    have hpos_eps : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  have hnull : dualTorusMeasure Λ J {ξ | C < f ξ} = 0 := by
    have hsub : {ξ : LatticeDualTorus Λ J | C < f ξ} =
        ⋃ k : ℕ, {ξ : LatticeDualTorus Λ J | C + 1 / ((k : ℝ) + 1) ≤ f ξ} := by
      ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      refine ⟨fun h ↦ let ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr h); ⟨k, by linarith⟩,
        fun ⟨k, hk⟩ ↦ ?_⟩
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    rw [hsub, measure_iUnion_null hk]
  have hnot : ∀ᵐ ξ ∂(dualTorusMeasure Λ J), ¬ C < f ξ := ae_iff.mpr (by simpa using hnull)
  filter_upwards [hnot] with ξ hξ
  exact not_lt.mp hξ

/-- Upgrades set-integral quadratic bounds over unit vectors on all positive-measure sets into a
simultaneous almost-everywhere quadratic bound for all vectors `u : EuclideanSpace ℂ n`. -/
theorem ae_toEuclideanLin_sq_bound_of_sphere {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2))
    (hA : betaBound Λ J hJ A < ⊤) (L U : ℝ)
    (hLU : ∀ (Eset : Set (LatticeDualTorus Λ J)), MeasurableSet Eset →
      0 < dualTorusMeasure Λ J Eset → ∀ u : EuclideanSpace ℂ n, ‖u‖ = 1 →
        L * (dualTorusMeasure Λ J).real Eset ≤
          ∫ ξ in Eset, ‖(transferMatrix Λ J hJ A ξ).toEuclideanLin u‖ ^ 2
            ∂(dualTorusMeasure Λ J) ∧
        ∫ ξ in Eset, ‖(transferMatrix Λ J hJ A ξ).toEuclideanLin u‖ ^ 2
            ∂(dualTorusMeasure Λ J) ≤ U * (dualTorusMeasure Λ J).real Eset) :
    ∀ᵐ ξ ∂(dualTorusMeasure Λ J), ∀ u : EuclideanSpace ℂ n,
      L * ‖u‖ ^ 2 ≤ ‖(transferMatrix Λ J hJ A ξ).toEuclideanLin u‖ ^ 2 ∧
      ‖(transferMatrix Λ J hJ A ξ).toEuclideanLin u‖ ^ 2 ≤ U * ‖u‖ ^ 2 := by
  let S := Metric.sphere (0 : EuclideanSpace ℂ n) 1
  obtain ⟨D₀, hD₀_count, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense S
  let D : Set (EuclideanSpace ℂ n) := Subtype.val '' D₀
  have hD_norm : ∀ u ∈ D, ‖u‖ = 1 := by rintro _ ⟨⟨u, hu⟩, _, rfl⟩; simpa [S] using hu
  have hmeas_u : ∀ u : EuclideanSpace ℂ n,
      Measurable fun ξ ↦ ‖(transferMatrix Λ J hJ A ξ).toEuclideanLin u‖ ^ 2 := fun u ↦ by
    have heq : (fun ξ ↦ ‖(transferMatrix Λ J hJ A ξ).toEuclideanLin u‖ ^ 2) =
        fun ξ ↦ ∑ i : m, ‖∑ j : n, sympFourierSeries Λ J hJ (A i j) ξ * u j‖ ^ 2 := by
      ext ξ; rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      ((Finset.measurable_sum Finset.univ fun j _ ↦
        (Lp.stronglyMeasurable _).measurable.mul measurable_const).norm).pow_const 2
  have hint_u : ∀ u ∈ D, ∀ Eset : Set (LatticeDualTorus Λ J),
      IntegrableOn (fun ξ ↦ ‖(transferMatrix Λ J hJ A ξ).toEuclideanLin u‖ ^ 2) Eset
        (dualTorusMeasure Λ J) := fun u hu Eset ↦ by
    have hbound : ∀ᵐ ξ ∂(dualTorusMeasure Λ J),
        ‖(transferMatrix Λ J hJ A ξ).toEuclideanLin u‖ ^ 2 ≤ (betaBound Λ J hJ A).toReal := by
      filter_upwards [ae_le_essSup (μ := dualTorusMeasure Λ J)
          (f := fun ξ ↦ ENNReal.ofReal (maxGramEig (transferMatrix Λ J hJ A ξ)))] with ξ hξ
      have h1 := (norm_toEuclideanLin_sq_le_maxGramEig _ u).trans
        (mul_le_mul_of_nonneg_right ((ENNReal.ofReal_le_iff_le_toReal hA.ne).mp hξ) (sq_nonneg _))
      simpa [hD_norm u hu] using h1
    exact (Integrable.of_mem_Icc 0 (betaBound Λ J hJ A).toReal (hmeas_u u).aemeasurable
      (by filter_upwards [hbound] with ξ hξ; exact ⟨sq_nonneg _, hξ⟩)).integrableOn
  have hD_bounds : ∀ u ∈ D, ∀ᵐ ξ ∂(dualTorusMeasure Λ J),
      L ≤ ‖(transferMatrix Λ J hJ A ξ).toEuclideanLin u‖ ^ 2 ∧
      ‖(transferMatrix Λ J hJ A ξ).toEuclideanLin u‖ ^ 2 ≤ U := by
    intro u hu
    have hupp := ae_le_of_setIntegral_le Λ J (hmeas_u u) (hint_u u hu) U
      fun E hEm hEpos ↦ (hLU E hEm hEpos u (hD_norm u hu)).2
    have hneg_meas : Measurable fun ξ ↦ -‖(transferMatrix Λ J hJ A ξ).toEuclideanLin u‖ ^ 2 :=
      (hmeas_u u).neg
    have hneg_int : ∀ E, IntegrableOn
        (fun ξ ↦ -‖(transferMatrix Λ J hJ A ξ).toEuclideanLin u‖ ^ 2) E (dualTorusMeasure Λ J) :=
      fun E ↦ (hint_u u hu E).neg
    have hlow := ae_le_of_setIntegral_le Λ J hneg_meas hneg_int (-L) fun E hEm hEpos ↦ by
      rw [integral_neg]; linarith [(hLU E hEm hEpos u (hD_norm u hu)).1]
    filter_upwards [hlow, hupp] with ξ h1 h2
    exact ⟨by linarith, h2⟩
  have hae_D : ∀ᵐ ξ ∂(dualTorusMeasure Λ J), ∀ u ∈ D,
      L ≤ ‖(transferMatrix Λ J hJ A ξ).toEuclideanLin u‖ ^ 2 ∧
      ‖(transferMatrix Λ J hJ A ξ).toEuclideanLin u‖ ^ 2 ≤ U := by
    rw [ae_iff]
    have hsub : {ξ : LatticeDualTorus Λ J |
        ¬ ∀ u ∈ D, L ≤ ‖(transferMatrix Λ J hJ A ξ).toEuclideanLin u‖ ^ 2 ∧
          ‖(transferMatrix Λ J hJ A ξ).toEuclideanLin u‖ ^ 2 ≤ U} =
        ⋃ u ∈ D, {ξ : LatticeDualTorus Λ J |
          ¬ (L ≤ ‖(transferMatrix Λ J hJ A ξ).toEuclideanLin u‖ ^ 2 ∧
            ‖(transferMatrix Λ J hJ A ξ).toEuclideanLin u‖ ^ 2 ≤ U)} := by ext ξ; simp
    rw [hsub, measure_biUnion_null_iff (hD₀_count.image Subtype.val)]
    exact fun u hu ↦ ae_iff.mp (hD_bounds u hu)
  filter_upwards [hae_D] with ξ hξD u
  by_cases hu0 : u = 0
  · simp [hu0]
  · have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    let v : EuclideanSpace ℂ n := (‖u‖⁻¹ : ℂ) • u
    have hvS : v ∈ S := by simp [S, v, norm_smul, hunorm.ne']
    have hv_bounds : L ≤ ‖(transferMatrix Λ J hJ A ξ).toEuclideanLin v‖ ^ 2 ∧
        ‖(transferMatrix Λ J hJ A ξ).toEuclideanLin v‖ ^ 2 ≤ U := by
      let f : S → ℝ := fun x ↦ ∑ i : m, ‖∑ j : n, transferMatrix Λ J hJ A ξ i j * x.1 j‖ ^ 2
      have hf_eq : ∀ x : S, f x = ‖(transferMatrix Λ J hJ A ξ).toEuclideanLin x.1‖ ^ 2 := fun x ↦ by
        rw [PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      have hcont : Continuous f := by fun_prop
      have hclosed : IsClosed {x : S | L ≤ f x ∧ f x ≤ U} :=
        (isClosed_Ici.preimage hcont).inter (isClosed_Iic.preimage hcont)
      simpa only [Set.mem_ofPred_eq, hf_eq] using
        (hclosed.closure_subset_iff.mpr fun x hx ↦ by
          simpa only [Set.mem_ofPred_eq, hf_eq] using hξD x.1 ⟨x, hx, rfl⟩)
          (hD₀_dense ⟨v, hvS⟩)
    have hlin : ‖(transferMatrix Λ J hJ A ξ).toEuclideanLin v‖ ^ 2 =
        (‖u‖ ^ 2)⁻¹ * ‖(transferMatrix Λ J hJ A ξ).toEuclideanLin u‖ ^ 2 := by
      have hm : (transferMatrix Λ J hJ A ξ).toEuclideanLin v =
          (‖u‖⁻¹ : ℂ) • (transferMatrix Λ J hJ A ξ).toEuclideanLin u := by simp [v, map_smul]
      rw [hm, norm_smul, mul_pow, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hunorm.le, inv_pow]
    rw [hlin] at hv_bounds
    have hu_sq : 0 < ‖u‖ ^ 2 := sq_pos_of_pos hunorm
    exact ⟨by rw [mul_comm L]; exact (le_inv_mul_iff₀ hu_sq).mp hv_bounds.1,
      by rw [mul_comm U]; exact (inv_mul_le_iff₀ hu_sq).mp hv_bounds.2⟩

/-- Exact operator norm formula `‖matrixConvCLM Λ J hJ A hA‖² = (betaBound Λ J hJ A).toReal`. -/
theorem norm_matrixConvCLM_sq_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2)) (hA : betaBound Λ J hJ A < ⊤) :
    ‖matrixConvCLM Λ J hJ A hA‖ ^ 2 = (betaBound Λ J hJ A).toReal := by
  refine le_antisymm (norm_matrixConvCLM_sq_le Λ J hJ A hA) ?_
  by_cases hn : Nonempty n
  · let : Nonempty n := hn
    let 𝒜 := matrixConvCLM Λ J hJ A hA
    have hae := ae_toEuclideanLin_sq_bound_of_sphere Λ J hJ A hA 0 (‖𝒜‖ ^ 2)
      fun Eset hEm hEpos u hu ↦ by
        obtain ⟨c, hc1, hceq⟩ := exists_unit_seq_setIntegral Λ J hJ A hA hEm hEpos u hu
        have hrpos : 0 < (dualTorusMeasure Λ J).real Eset :=
          ENNReal.toReal_pos hEpos.ne' (measure_ne_top _ Eset)
        refine ⟨by simpa using integral_nonneg fun _ ↦ sq_nonneg _, ?_⟩
        rw [mul_comm, ← inv_mul_le_iff₀ hrpos, ← hceq]
        exact pow_le_pow_left₀ (norm_nonneg _) (by simpa [hc1] using 𝒜.le_opNorm c) 2
    have hbeta : betaBound Λ J hJ A ≤ ENNReal.ofReal (‖𝒜‖ ^ 2) := by
      refine essSup_le_of_ae_le _ ?_
      filter_upwards [hae] with ξ hξ
      have hnormB : ‖transferMatrix Λ J hJ A ξ‖ ≤ ‖𝒜‖ := by
        rw [Matrix.l2_opNorm_def]
        exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦
          le_of_sq_le_sq (by simpa [mul_pow] using (hξ u).2) (by positivity)
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hnormB 2)
    exact ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) hbeta
  · have : IsEmpty n := not_nonempty_iff.mp hn
    have hconst : (fun ξ ↦ ENNReal.ofReal (maxGramEig (transferMatrix Λ J hJ A ξ))) =
        fun _ ↦ 0 := by
      ext ξ
      simp [le_antisymm (by simpa using maxGramEig_le_sum_norm_sq (transferMatrix Λ J hJ A ξ))
        (maxGramEig_nonneg _)]
    rw [betaBound, hconst, essSup_const _ (NeZero.ne _)]
    simp

private theorem inner_seqProd_eq_integral {κ : Type*} [Fintype κ] (x y : SeqProd κ Λ) :
    ⟪x, y⟫_ℂ = ∫ ξ, ∑ j : κ, ⟪sympFourierSeries Λ J hJ (x j) ξ,
      sympFourierSeries Λ J hJ (y j) ξ⟫_ℂ ∂(dualTorusMeasure Λ J) := by
  rw [PiLp.inner_apply]
  have hj : ∀ j : κ, ⟪x j, y j⟫_ℂ =
      ∫ ξ, ⟪sympFourierSeries Λ J hJ (x j) ξ, sympFourierSeries Λ J hJ (y j) ξ⟫_ℂ
        ∂(dualTorusMeasure Λ J) := fun j ↦ by
    rw [← (sympFourierSeries Λ J hJ).inner_map_map (x j) (y j), MeasureTheory.L2.inner_def]
  simp_rw [hj]
  refine (integral_finset_sum' Finset.univ _ fun j _ ↦ ?_).symm
  exact ((Lp.memLp _).integrable_mul (Lp.memLp _).star).congr
    (ae_of_all _ fun _ ↦ (RCLike.inner_apply _ _).symm)

/-- **Item 2 (Adjointness)**: `(matrixConvCLM Λ J hJ A hA).adjoint` equals the matrix convolution
operator associated with `matrixAdjoint A`. -/
theorem adjoint_matrixConvCLM {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n (lp (fun _ : Λ ↦ ℂ) 2)) (hA : betaBound Λ J hJ A < ⊤) :
    (matrixConvCLM Λ J hJ A hA).adjoint =
      matrixConvCLM Λ J hJ (matrixAdjoint A) (betaBound_matrixAdjoint_lt_top Λ J hJ hA) := by
  let 𝒜 := matrixConvCLM Λ J hJ A hA
  let 𝒜s := matrixConvCLM Λ J hJ (matrixAdjoint A) (betaBound_matrixAdjoint_lt_top Λ J hJ hA)
  change 𝒜.adjoint = 𝒜s
  refine ContinuousLinearMap.ext fun d ↦ ext_inner_left ℂ fun c ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, inner_seqProd_eq_integral Λ J hJ,
    inner_seqProd_eq_integral Λ J hJ]
  dsimp only [𝒜, 𝒜s]
  refine integral_congr_ae ?_
  have h1 := ae_all_iff.mpr fun i ↦ coeFn_sympFourierSeries_matrixConvCLM Λ J hJ A hA c i
  have h2 := ae_all_iff.mpr fun j ↦ coeFn_sympFourierSeries_matrixConvCLM Λ J hJ
    (matrixAdjoint A) (betaBound_matrixAdjoint_lt_top Λ J hJ hA) d j
  filter_upwards [h1, h2, transferMatrix_matrixAdjoint_ae Λ J hJ A] with ξ hξ1 hξ2 hξA
  simp_rw [RCLike.inner_apply, hξ1, hξ2, map_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : transferMatrix Λ J hJ (matrixAdjoint A) ξ j i =
      (starRingEnd ℂ) (transferMatrix Λ J hJ A ξ i j) := by
    rw [hξA, Matrix.conjTranspose_apply, Complex.star_def]
  rw [hij, map_mul]; ring

end MatrixConvolutionOperator

end PaperLib.DiscreteConvolution
