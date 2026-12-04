/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.AnisotropicResolvent
public import PaperLib.Probability.SpikedSampleCovariance.EnsembleFoundations

/-!
# Ordered Eigenbasis Split and Shifted-Bulk Woodbury Identity

This module establishes the completely deterministic linear-algebraic bridge between the
anisotropic sample covariance matrix `M_A = A^{1/2} (n⁻¹ Z Zᵀ) A^{1/2}` of a rank-`r` spiked
PSD population matrix `A` and the `r × r` secular matrix
`S_r(x) = -(I_r + D₁ W_r(x) D₁)`:

1. **Ordered eigenbasis split**: Given `A : Matrix (Fin p) (Fin p) ℝ` PSD and `r ≤ p`, we
   form an orthogonal matrix `U = orderedUnitary hA` whose columns are ordered by decreasing
   eigenvalues `λ_j = hA.isHermitian.nthEigenvalue j.val`, extract the top `r` columns
   `U₁ = spikeCols hA hrp`, the bulk matrix `B = bulkMat hA r` (zeroing top `r` eigenvalues),
   and the shifted bulk matrix `B₁ = shiftedBulkMat hA r` (replacing top `r` eigenvalues by `1`).
2. **Shifted-bulk Woodbury identity** (`one_add_secW_mul_shiftedBulkResolvent`): for every
   `z ∈ ℂ⁺`, `(I_r + W_r(z)) (-z U₁ᵀ R_{B₁}(z) U₁) = I_r`, with deterministic limit
   `-z U₁ᵀ (-z (I_p + m B₁))⁻¹ U₁ = (1 + m)⁻¹ I_r`.
3. **Real-axis Lipschitz transfer** (`l2_opNorm_ofRealMat_secWReal_sub_secW_le`): for
   `‖M_B‖ ≤ a₀ < x` and `0 < y`, `‖W_r(x) - W_r(x + i y)‖ ≤ y ‖(√n)⁻¹ Z‖² / (x - a₀)²`.
4. **Double Schur congruence inertia** (`secularMat_eigenvalue_pos_iff`,
   `secularMat_eigenvalue_neg_iff`, `nthEigenvalue_rank_le_l2_opNorm_bulk`): using Sylvester's
   law of inertia on two block matrices, for every `x > ‖M_B‖` and `a : Fin r`,
   `0 < λ_a(S_r(x)) ↔ x < λ_a(M_A)` and `λ_a(S_r(x)) < 0 ↔ λ_a(M_A) < x`, and moreover
   `λ_r(M_A) ≤ ‖M_B‖`.
5. **Weyl secular perturbation** (`nthEigenvalue_gt_of_secWReal_close`,
   `nthEigenvalue_lt_of_secWReal_close`): translates closeness of `W_r(x)` to `-(ξ⁻¹) I_r`
   and closeness of `λ_a(A)` to `α a` into strict inequalities `x < λ_j(M_A)` or
   `λ_j(M_A) < x` with no distinctness assumptions on the spikes `α`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder BoundedContinuousFunction
open Matrix MeasureTheory Complex

namespace ProbabilityTheory

section OrderedEigenSplit

/-- Permutation of `Fin p` aligning `Matrix.IsHermitian.eigenvalues` with decreasing
`nthEigenvalue` order. -/
@[expose] noncomputable def orderedEigenPerm (p : ℕ) : Fin p ≃ Fin p :=
  (finCongr (Fintype.card_fin p).symm).trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p))))

lemma orderedEigenPerm_def (p : ℕ) :
    orderedEigenPerm p =
      (finCongr (Fintype.card_fin p).symm).trans
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))) := rfl

lemma eigenvalues_orderedEigenPerm {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian)
    (j : Fin p) :
    hA.eigenvalues (orderedEigenPerm p j) = hA.nthEigenvalue j.val := by
  rw [Matrix.IsHermitian.eigenvalues, orderedEigenPerm_def, Equiv.trans_apply,
    Equiv.symm_apply_apply, hA.nthEigenvalue_of_lt (by simp)]
  rfl

/-- Real orthogonal matrix whose columns are orthonormal eigenvectors of a real Hermitian matrix
ordered by decreasing eigenvalues `hA.nthEigenvalue j.val`. -/
@[expose] noncomputable def orderedUnitary {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) : Matrix (Fin p) (Fin p) ℝ :=
  (hA.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ).submatrix id (orderedEigenPerm p)

lemma orderedUnitary_def {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian) :
    orderedUnitary hA =
      (hA.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ).submatrix id (orderedEigenPerm p) := rfl

@[simp] lemma orderedUnitary_transpose_mul_self {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) :
    (orderedUnitary hA)ᵀ * orderedUnitary hA = 1 := by
  let V : Matrix (Fin p) (Fin p) ℝ := hA.eigenvectorUnitary
  have hV : Vᵀ * V = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  ext i j
  rw [orderedUnitary_def, Matrix.mul_apply]
  have h1 : (Vᵀ * V) (orderedEigenPerm p i) (orderedEigenPerm p j) =
      (1 : Matrix (Fin p) (Fin p) ℝ) (orderedEigenPerm p i) (orderedEigenPerm p j) := by
    rw [hV]
  rw [Matrix.mul_apply] at h1
  simpa only [Matrix.one_apply, Matrix.submatrix_apply, Matrix.transpose_apply, id_eq, V,
    (orderedEigenPerm p).injective.eq_iff] using h1

@[simp] lemma orderedUnitary_mul_transpose_self {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) :
    orderedUnitary hA * (orderedUnitary hA)ᵀ = 1 := by
  let V : Matrix (Fin p) (Fin p) ℝ := hA.eigenvectorUnitary
  have hV : V * Vᵀ = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2
  ext i j
  rw [orderedUnitary_def, Matrix.mul_apply]
  have h1 : (V * Vᵀ) i j = (1 : Matrix (Fin p) (Fin p) ℝ) i j := by rw [hV]
  rw [Matrix.mul_apply] at h1
  rw [← h1]
  refine Fintype.sum_equiv (orderedEigenPerm p) _ _ fun k ↦ ?_
  simp only [Matrix.submatrix_apply, Matrix.transpose_apply, id_eq, V]

lemma orderedUnitary_mem_unitary {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian) :
    orderedUnitary hA ∈ Matrix.unitaryGroup (Fin p) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff']
  simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

lemma isUnit_det_orderedUnitary {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian) :
    IsUnit (orderedUnitary hA).det := by
  have hdet : (orderedUnitary hA).det * (orderedUnitary hA)ᵀ.det = 1 := by
    rw [← Matrix.det_mul, orderedUnitary_mul_transpose_self hA, Matrix.det_one]
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet)

lemma eq_orderedUnitary_mul_diagonal_mul_transpose {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) :
    A = orderedUnitary hA * Matrix.diagonal (fun j : Fin p ↦ hA.nthEigenvalue j.val) *
      (orderedUnitary hA)ᵀ := by
  let V : Matrix (Fin p) (Fin p) ℝ := hA.eigenvectorUnitary
  have hspec : A = V * Matrix.diagonal hA.eigenvalues * Vᵀ := by
    simpa [V, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hA.spectral_theorem
  ext i l
  conv_lhs => rw [hspec]
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  symm
  refine Fintype.sum_equiv (orderedEigenPerm p) _ _ fun k ↦ ?_
  simp [orderedUnitary_def, V, eigenvalues_orderedEigenPerm hA k]

lemma isHermitian_orderedUnitary_mul_diagonal {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) (d : Fin p → ℝ) :
    (orderedUnitary hA * Matrix.diagonal d * (orderedUnitary hA)ᵀ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

lemma posSemidef_orderedUnitary_mul_diagonal {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) {d : Fin p → ℝ} (hd : ∀ j : Fin p, 0 ≤ d j) :
    (orderedUnitary hA * Matrix.diagonal d * (orderedUnitary hA)ᵀ).PosSemidef := by
  have hD : (Matrix.diagonal d).PosSemidef := Matrix.posSemidef_diagonal_iff.mpr hd
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hD.mul_mul_conjTranspose_same (orderedUnitary hA)

lemma orderedUnitary_mul_diagonal_mul_orderedUnitary_mul_diagonal {p : ℕ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian) (d₁ d₂ : Fin p → ℝ) :
    (orderedUnitary hA * Matrix.diagonal d₁ * (orderedUnitary hA)ᵀ) *
      (orderedUnitary hA * Matrix.diagonal d₂ * (orderedUnitary hA)ᵀ) =
    orderedUnitary hA * Matrix.diagonal (fun j ↦ d₁ j * d₂ j) * (orderedUnitary hA)ᵀ := by
  calc (orderedUnitary hA * Matrix.diagonal d₁ * (orderedUnitary hA)ᵀ) *
        (orderedUnitary hA * Matrix.diagonal d₂ * (orderedUnitary hA)ᵀ)
      = orderedUnitary hA * Matrix.diagonal d₁ *
          ((orderedUnitary hA)ᵀ * orderedUnitary hA) *
          Matrix.diagonal d₂ * (orderedUnitary hA)ᵀ := by simp only [Matrix.mul_assoc]
    _ = orderedUnitary hA * (Matrix.diagonal d₁ * Matrix.diagonal d₂) *
          (orderedUnitary hA)ᵀ := by
        rw [orderedUnitary_transpose_mul_self hA, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = orderedUnitary hA * Matrix.diagonal (fun j ↦ d₁ j * d₂ j) * (orderedUnitary hA)ᵀ := by
        rw [Matrix.diagonal_mul_diagonal]

lemma cfc_sqrt_orderedUnitary_mul_diagonal {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) {d : Fin p → ℝ} (hd : ∀ j : Fin p, 0 ≤ d j) :
    CFC.sqrt (orderedUnitary hA * Matrix.diagonal d * (orderedUnitary hA)ᵀ) =
      orderedUnitary hA * Matrix.diagonal (fun j ↦ √(d j)) * (orderedUnitary hA)ᵀ := by
  have hM : (orderedUnitary hA * Matrix.diagonal d * (orderedUnitary hA)ᵀ).PosSemidef :=
    posSemidef_orderedUnitary_mul_diagonal hA hd
  have hS : (orderedUnitary hA * Matrix.diagonal (fun j ↦ √(d j)) *
      (orderedUnitary hA)ᵀ).PosSemidef :=
    posSemidef_orderedUnitary_mul_diagonal hA fun j ↦ Real.sqrt_nonneg (d j)
  rw [CFC.sqrt_eq_iff _ _ hM.nonneg hS.nonneg,
    orderedUnitary_mul_diagonal_mul_orderedUnitary_mul_diagonal hA]
  congr 1; congr 1; congr 1; ext j; exact Real.mul_self_sqrt (hd j)

lemma l2_opNorm_orderedUnitary_mul_diagonal_le {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) {d : Fin p → ℝ} {C : ℝ} (hC : 0 ≤ C) (hd : ∀ j : Fin p, |d j| ≤ C) :
    ‖orderedUnitary hA * Matrix.diagonal d * (orderedUnitary hA)ᵀ‖ ≤ C := by
  let Uu : Matrix.unitaryGroup (Fin p) ℝ := ⟨orderedUnitary hA, orderedUnitary_mem_unitary hA⟩
  have hU_star : (orderedUnitary hA)ᵀ = ((star Uu : Matrix.unitaryGroup (Fin p) ℝ) :
      Matrix (Fin p) (Fin p) ℝ) := by
    simp [Uu, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hU_star, show orderedUnitary hA = (Uu : Matrix (Fin p) (Fin p) ℝ) from rfl,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal,
    pi_norm_le_iff_of_nonneg hC]
  intro j; simpa [Real.norm_eq_abs] using hd j

lemma charpoly_orderedUnitary_mul_diagonal {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) (d : Fin p → ℝ) :
    (orderedUnitary hA * Matrix.diagonal d * (orderedUnitary hA)ᵀ).charpoly =
      (Matrix.diagonal d).charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    orderedUnitary_transpose_mul_self hA, Matrix.one_mul]

lemma integral_spectralMeasure_orderedUnitary_mul_diagonal {p : ℕ} [Nonempty (Fin p)]
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian) (d : Fin p → ℝ) (f : ℝ → ℝ) :
    ∫ t : ℝ, f t ∂((orderedUnitary hA * Matrix.diagonal d * (orderedUnitary hA)ᵀ).spectralMeasure
        (isHermitian_orderedUnitary_mul_diagonal hA d) : Measure ℝ) =
      (p : ℝ)⁻¹ * ∑ j : Fin p, f (d j) := by
  have hD : (Matrix.diagonal d).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.diagonal_transpose]
  have hspec_eq :
      ((orderedUnitary hA * Matrix.diagonal d * (orderedUnitary hA)ᵀ).spectralMeasure
          (isHermitian_orderedUnitary_mul_diagonal hA d) : Measure ℝ) =
        ((Matrix.diagonal d).spectralMeasure hD : Measure ℝ) :=
    congrArg (fun μ : ProbabilityMeasure ℝ ↦ (μ : Measure ℝ))
      (Matrix.spectralMeasure_eq_of_charpoly_eq _ _ (charpoly_orderedUnitary_mul_diagonal hA d))
  rw [hspec_eq, Matrix.integral_spectralMeasure, Fintype.card_fin, smul_eq_mul]
  congr 1
  have hmult : Multiset.map hD.eigenvalues Finset.univ.val =
      Multiset.map d Finset.univ.val := by
    have h1 := hD.roots_charpoly_eq_eigenvalues
    rw [Matrix.charpoly_diagonal, Polynomial.roots_prod] at h1
    · simpa [Polynomial.roots_X_sub_C] using h1.symm
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]
  change (Multiset.map (f ∘ hD.eigenvalues) Finset.univ.val).sum =
    (Multiset.map (f ∘ d) Finset.univ.val).sum
  rw [← Multiset.map_map, ← Multiset.map_map, hmult]

/-- Top `r` columns of `orderedUnitary hA`, forming an isometry `Fin r → Fin p`. -/
@[expose] noncomputable def spikeCols {p r : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) (hrp : r ≤ p) : Matrix (Fin p) (Fin r) ℝ :=
  Matrix.of fun i a ↦ orderedUnitary hA i (Fin.castLE hrp a)

lemma spikeCols_def {p r : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian) (hrp : r ≤ p) :
    spikeCols hA hrp = Matrix.of fun i a ↦ orderedUnitary hA i (Fin.castLE hrp a) := rfl

@[simp] lemma spikeCols_transpose_mul_self {p r : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) (hrp : r ≤ p) :
    (spikeCols hA hrp)ᵀ * spikeCols hA hrp = 1 := by
  ext a b
  have h1 := congrFun (congrFun (orderedUnitary_transpose_mul_self hA)
    (Fin.castLE hrp a)) (Fin.castLE hrp b)
  simpa [spikeCols_def, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
    Fin.ext_iff] using h1

lemma sum_norm_spikeCols_sq {p r : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) (hrp : r ≤ p) (a : Fin r) :
    ∑ i : Fin p, ‖(spikeCols hA hrp i a : ℂ)‖ ^ 2 = 1 := by
  have h1 := congrFun (congrFun (spikeCols_transpose_mul_self hA hrp) a) a
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h1
  convert h1 using 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, sq]

lemma spikeCols_mul_transpose_self {p r : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) (hrp : r ≤ p) :
    spikeCols hA hrp * (spikeCols hA hrp)ᵀ =
      orderedUnitary hA *
        Matrix.diagonal (fun j : Fin p ↦ if j.val < r then (1 : ℝ) else 0) *
        (orderedUnitary hA)ᵀ := by
  ext i l
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, spikeCols_def, Matrix.of_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  symm
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun (j : Fin p) hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro j₁ _ j₂ _ h; exact Fin.ext (Fin.mk.inj h)
  · intro a _; exact ⟨Fin.castLE hrp a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩, rfl⟩
  · intro j hj; rfl

lemma orderedUnitary_mul_diagonal_mul_spikeCols {p r : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) (hrp : r ≤ p) (d : Fin p → ℝ) :
    (orderedUnitary hA * Matrix.diagonal d * (orderedUnitary hA)ᵀ) * spikeCols hA hrp =
      spikeCols hA hrp * Matrix.diagonal (fun a : Fin r ↦ d (Fin.castLE hrp a)) := by
  ext i a
  have hU : (orderedUnitary hA)ᵀ * spikeCols hA hrp =
      Matrix.of fun j b ↦ if j = Fin.castLE hrp b then (1 : ℝ) else 0 := by
    ext j b
    have h1 := congrFun (congrFun (orderedUnitary_transpose_mul_self hA) j) (Fin.castLE hrp b)
    simpa [spikeCols_def, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h1
  calc ((orderedUnitary hA * Matrix.diagonal d * (orderedUnitary hA)ᵀ) * spikeCols hA hrp) i a
      = (orderedUnitary hA * Matrix.diagonal d * ((orderedUnitary hA)ᵀ * spikeCols hA hrp)) i a :=
        by simp only [Matrix.mul_assoc]
    _ = ∑ j : Fin p, orderedUnitary hA i j * d j *
          (if j = Fin.castLE hrp a then (1 : ℝ) else 0) := by
        rw [hU, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.mul_diagonal]
    _ = orderedUnitary hA i (Fin.castLE hrp a) * d (Fin.castLE hrp a) := by
        simp
    _ = (spikeCols hA hrp * Matrix.diagonal (fun b : Fin r ↦ d (Fin.castLE hrp b))) i a := by
        simp [Matrix.mul_diagonal, spikeCols_def]

/-- Bulk matrix obtained from `A` by zeroing its top `r` eigenvalues. -/
@[expose] noncomputable def bulkMat {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) (r : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  orderedUnitary hA *
    Matrix.diagonal (fun j : Fin p ↦ if j.val < r then 0 else hA.nthEigenvalue j.val) *
    (orderedUnitary hA)ᵀ

lemma bulkMat_def {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian) (r : ℕ) :
    bulkMat hA r =
      orderedUnitary hA *
        Matrix.diagonal (fun j : Fin p ↦ if j.val < r then 0 else hA.nthEigenvalue j.val) *
        (orderedUnitary hA)ᵀ := rfl

/-- Shifted bulk matrix obtained from `A` by replacing its top `r` eigenvalues by `1`. -/
@[expose] noncomputable def shiftedBulkMat {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) (r : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  orderedUnitary hA *
    Matrix.diagonal (fun j : Fin p ↦ if j.val < r then 1 else hA.nthEigenvalue j.val) *
    (orderedUnitary hA)ᵀ

lemma shiftedBulkMat_def {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian) (r : ℕ) :
    shiftedBulkMat hA r =
      orderedUnitary hA *
        Matrix.diagonal (fun j : Fin p ↦ if j.val < r then 1 else hA.nthEigenvalue j.val) *
        (orderedUnitary hA)ᵀ := rfl

lemma posSemidef_bulkMat {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (r : ℕ) :
    (bulkMat hA.isHermitian r).PosSemidef := by
  refine posSemidef_orderedUnitary_mul_diagonal hA.isHermitian fun j ↦ ?_
  split_ifs
  · exact le_rfl
  · exact hA.nthEigenvalue_nonneg j.val

lemma posSemidef_shiftedBulkMat {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) (r : ℕ) :
    (shiftedBulkMat hA.isHermitian r).PosSemidef := by
  refine posSemidef_orderedUnitary_mul_diagonal hA.isHermitian fun j ↦ ?_
  split_ifs
  · exact zero_le_one
  · exact hA.nthEigenvalue_nonneg j.val

lemma l2_opNorm_bulkMat_le {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (r : ℕ) :
    ‖bulkMat hA.isHermitian r‖ ≤ hA.isHermitian.nthEigenvalue r := by
  refine l2_opNorm_orderedUnitary_mul_diagonal_le hA.isHermitian
    (hA.nthEigenvalue_nonneg r) fun j ↦ ?_
  split_ifs with hlt
  · rw [abs_zero]; exact hA.nthEigenvalue_nonneg r
  · rw [abs_of_nonneg (hA.nthEigenvalue_nonneg j.val)]
    exact hA.nthEigenvalue_antitone (not_lt.mp hlt)

lemma l2_opNorm_shiftedBulkMat_le {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) (r : ℕ) :
    ‖shiftedBulkMat hA.isHermitian r‖ ≤ max 1 (hA.isHermitian.nthEigenvalue r) := by
  refine l2_opNorm_orderedUnitary_mul_diagonal_le hA.isHermitian
    (le_max_of_le_left zero_le_one) fun j ↦ ?_
  split_ifs with hlt
  · rw [abs_one]; exact le_max_left _ _
  · rw [abs_of_nonneg (hA.nthEigenvalue_nonneg j.val)]
    exact le_max_of_le_right (hA.nthEigenvalue_antitone (not_lt.mp hlt))

@[simp] lemma cfc_sqrt_bulkMat_mul_spikeCols {p r : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) (hrp : r ≤ p) :
    CFC.sqrt (bulkMat hA.isHermitian r) * spikeCols hA.isHermitian hrp = 0 := by
  rw [bulkMat_def, cfc_sqrt_orderedUnitary_mul_diagonal hA.isHermitian
      (fun j ↦ by split_ifs <;> [exact le_rfl; exact hA.nthEigenvalue_nonneg j.val]),
    orderedUnitary_mul_diagonal_mul_spikeCols]
  have hdiag : Matrix.diagonal (fun a : Fin r ↦
      √(if (Fin.castLE hrp a).val < r then (0 : ℝ) else
        hA.isHermitian.nthEigenvalue (Fin.castLE hrp a).val)) = 0 := by
    ext a b; simp [Matrix.diagonal_apply]
  rw [hdiag, Matrix.mul_zero]

lemma cfc_sqrt_shiftedBulkMat_eq {p r : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) (hrp : r ≤ p) :
    CFC.sqrt (shiftedBulkMat hA.isHermitian r) =
      spikeCols hA.isHermitian hrp * (spikeCols hA.isHermitian hrp)ᵀ +
        CFC.sqrt (bulkMat hA.isHermitian r) := by
  rw [shiftedBulkMat_def, bulkMat_def, spikeCols_mul_transpose_self,
    cfc_sqrt_orderedUnitary_mul_diagonal hA.isHermitian
      (fun j ↦ by split_ifs <;> [exact zero_le_one; exact hA.nthEigenvalue_nonneg j.val]),
    cfc_sqrt_orderedUnitary_mul_diagonal hA.isHermitian
      (fun j ↦ by split_ifs <;> [exact le_rfl; exact hA.nthEigenvalue_nonneg j.val]),
    ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
  congr 1; congr 1; congr 1; ext j; split_ifs <;> simp

lemma cfc_sqrt_eq_spike_add_bulk {p r : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) (hrp : r ≤ p) :
    CFC.sqrt A =
      spikeCols hA.isHermitian hrp *
        Matrix.diagonal (fun a : Fin r ↦ √(hA.isHermitian.nthEigenvalue a.val)) *
        (spikeCols hA.isHermitian hrp)ᵀ +
      CFC.sqrt (bulkMat hA.isHermitian r) := by
  have hsp : spikeCols hA.isHermitian hrp *
      Matrix.diagonal (fun a : Fin r ↦ √(hA.isHermitian.nthEigenvalue a.val)) *
      (spikeCols hA.isHermitian hrp)ᵀ =
      orderedUnitary hA.isHermitian *
        Matrix.diagonal (fun j : Fin p ↦
          if j.val < r then √(hA.isHermitian.nthEigenvalue j.val) else 0) *
        (orderedUnitary hA.isHermitian)ᵀ := by
    ext i l
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, spikeCols_def, Matrix.of_apply,
      mul_ite, mul_zero, ite_mul, zero_mul]
    symm
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun (j : Fin p) hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro j₁ _ j₂ _ h; exact Fin.ext (Fin.mk.inj h)
    · intro a _; exact ⟨Fin.castLE hrp a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩, rfl⟩
    · intro j _; rfl
  conv_lhs => rw [eq_orderedUnitary_mul_diagonal_mul_transpose hA.isHermitian]
  rw [cfc_sqrt_orderedUnitary_mul_diagonal hA.isHermitian (fun j ↦ hA.nthEigenvalue_nonneg j.val),
    hsp, bulkMat_def, cfc_sqrt_orderedUnitary_mul_diagonal hA.isHermitian
      (fun j ↦ by split_ifs <;> [exact le_rfl; exact hA.nthEigenvalue_nonneg j.val]),
    ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
  congr 1; congr 1; congr 1; ext j; split_ifs <;> simp

lemma abs_integral_spectralMeasure_bulkMat_sub_le {p : ℕ} [Nonempty (Fin p)]
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (r : ℕ) (f : ℝ →ᵇ ℝ) :
    |∫ t : ℝ, f t ∂((bulkMat hA.isHermitian r).spectralMeasure
        (posSemidef_bulkMat hA r).isHermitian : Measure ℝ) -
      ∫ t : ℝ, f t ∂(A.spectralMeasure hA.isHermitian : Measure ℝ)| ≤
      2 * ((r : ℝ) / (p : ℝ)) * ‖f‖ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by simpa using Fintype.card_pos (α := Fin p))
  have h1 : ∫ t : ℝ, f t ∂((bulkMat hA.isHermitian r).spectralMeasure
      (posSemidef_bulkMat hA r).isHermitian : Measure ℝ) =
      (p : ℝ)⁻¹ * ∑ j : Fin p, f (if j.val < r then 0 else hA.isHermitian.nthEigenvalue j.val) :=
    integral_spectralMeasure_orderedUnitary_mul_diagonal hA.isHermitian _ _
  have h2 : ∫ t : ℝ, f t ∂(A.spectralMeasure hA.isHermitian : Measure ℝ) =
      (p : ℝ)⁻¹ * ∑ j : Fin p, f (hA.isHermitian.nthEigenvalue j.val) := by
    have hA_eq := eq_orderedUnitary_mul_diagonal_mul_transpose hA.isHermitian
    have hspec := integral_spectralMeasure_orderedUnitary_mul_diagonal hA.isHermitian
      (fun j : Fin p ↦ hA.isHermitian.nthEigenvalue j.val) f
    have hsm : (A.spectralMeasure hA.isHermitian : Measure ℝ) =
        ((orderedUnitary hA.isHermitian *
          Matrix.diagonal (fun j : Fin p ↦ hA.isHermitian.nthEigenvalue j.val) *
          (orderedUnitary hA.isHermitian)ᵀ).spectralMeasure
            (isHermitian_orderedUnitary_mul_diagonal hA.isHermitian _) : Measure ℝ) :=
      congrArg (fun μ : ProbabilityMeasure ℝ ↦ (μ : Measure ℝ))
        (Matrix.spectralMeasure_eq_of_charpoly_eq _ _ (congrArg Matrix.charpoly hA_eq))
    rw [hsm]; exact hspec
  rw [h1, h2, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hp_pos)]
  calc (p : ℝ)⁻¹ * |∑ j : Fin p,
        (f (if j.val < r then 0 else hA.isHermitian.nthEigenvalue j.val) -
          f (hA.isHermitian.nthEigenvalue j.val))|
      ≤ (p : ℝ)⁻¹ * ∑ j : Fin p,
          |f (if j.val < r then 0 else hA.isHermitian.nthEigenvalue j.val) -
            f (hA.isHermitian.nthEigenvalue j.val)| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (p : ℝ)⁻¹ * ∑ j : Fin p, (if j.val < r then 2 * ‖f‖ else 0) := by
        gcongr with j
        split_ifs with hlt
        · have hf1 := BoundedContinuousFunction.norm_coe_le_norm f 0
          have hf2 := BoundedContinuousFunction.norm_coe_le_norm f
            (hA.isHermitian.nthEigenvalue j.val)
          rw [Real.norm_eq_abs] at hf1 hf2
          exact (abs_sub _ _).trans (by linarith)
        · simp
    _ ≤ (p : ℝ)⁻¹ * ((r : ℝ) * (2 * ‖f‖)) := by
        gcongr
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard : (Finset.univ.filter (fun j : Fin p ↦ j.val < r)).card ≤ r := by
          calc (Finset.univ.filter (fun j : Fin p ↦ j.val < r)).card
              ≤ (Finset.range r).card := by
                refine Finset.card_le_card_of_injOn (fun j : Fin p ↦ j.val) ?_ ?_
                · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
                · intro _ _ _ _ h; exact Fin.ext h
            _ = r := Finset.card_range r
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
    _ = 2 * ((r : ℝ) / (p : ℝ)) * ‖f‖ := by ring

lemma abs_integral_spectralMeasure_shiftedBulkMat_sub_le {p : ℕ} [Nonempty (Fin p)]
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (r : ℕ) (f : ℝ →ᵇ ℝ) :
    |∫ t : ℝ, f t ∂((shiftedBulkMat hA.isHermitian r).spectralMeasure
        (posSemidef_shiftedBulkMat hA r).isHermitian : Measure ℝ) -
      ∫ t : ℝ, f t ∂(A.spectralMeasure hA.isHermitian : Measure ℝ)| ≤
      2 * ((r : ℝ) / (p : ℝ)) * ‖f‖ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by simpa using Fintype.card_pos (α := Fin p))
  have h1 : ∫ t : ℝ, f t ∂((shiftedBulkMat hA.isHermitian r).spectralMeasure
      (posSemidef_shiftedBulkMat hA r).isHermitian : Measure ℝ) =
      (p : ℝ)⁻¹ * ∑ j : Fin p, f (if j.val < r then 1 else hA.isHermitian.nthEigenvalue j.val) :=
    integral_spectralMeasure_orderedUnitary_mul_diagonal hA.isHermitian _ _
  have h2 : ∫ t : ℝ, f t ∂(A.spectralMeasure hA.isHermitian : Measure ℝ) =
      (p : ℝ)⁻¹ * ∑ j : Fin p, f (hA.isHermitian.nthEigenvalue j.val) := by
    have hA_eq := eq_orderedUnitary_mul_diagonal_mul_transpose hA.isHermitian
    have hspec := integral_spectralMeasure_orderedUnitary_mul_diagonal hA.isHermitian
      (fun j : Fin p ↦ hA.isHermitian.nthEigenvalue j.val) f
    have hsm : (A.spectralMeasure hA.isHermitian : Measure ℝ) =
        ((orderedUnitary hA.isHermitian *
          Matrix.diagonal (fun j : Fin p ↦ hA.isHermitian.nthEigenvalue j.val) *
          (orderedUnitary hA.isHermitian)ᵀ).spectralMeasure
            (isHermitian_orderedUnitary_mul_diagonal hA.isHermitian _) : Measure ℝ) :=
      congrArg (fun μ : ProbabilityMeasure ℝ ↦ (μ : Measure ℝ))
        (Matrix.spectralMeasure_eq_of_charpoly_eq _ _ (congrArg Matrix.charpoly hA_eq))
    rw [hsm]; exact hspec
  rw [h1, h2, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hp_pos)]
  calc (p : ℝ)⁻¹ * |∑ j : Fin p,
        (f (if j.val < r then 1 else hA.isHermitian.nthEigenvalue j.val) -
          f (hA.isHermitian.nthEigenvalue j.val))|
      ≤ (p : ℝ)⁻¹ * ∑ j : Fin p,
          |f (if j.val < r then 1 else hA.isHermitian.nthEigenvalue j.val) -
            f (hA.isHermitian.nthEigenvalue j.val)| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (p : ℝ)⁻¹ * ∑ j : Fin p, (if j.val < r then 2 * ‖f‖ else 0) := by
        gcongr with j
        split_ifs with hlt
        · have hf1 := BoundedContinuousFunction.norm_coe_le_norm f 1
          have hf2 := BoundedContinuousFunction.norm_coe_le_norm f
            (hA.isHermitian.nthEigenvalue j.val)
          rw [Real.norm_eq_abs] at hf1 hf2
          exact (abs_sub _ _).trans (by linarith)
        · simp
    _ ≤ (p : ℝ)⁻¹ * ((r : ℝ) * (2 * ‖f‖)) := by
        gcongr
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard : (Finset.univ.filter (fun j : Fin p ↦ j.val < r)).card ≤ r := by
          calc (Finset.univ.filter (fun j : Fin p ↦ j.val < r)).card
              ≤ (Finset.range r).card := by
                refine Finset.card_le_card_of_injOn (fun j : Fin p ↦ j.val) ?_ ?_
                · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
                · intro _ _ _ _ h; exact Fin.ext h
            _ = r := Finset.card_range r
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
    _ = 2 * ((r : ℝ) / (p : ℝ)) * ‖f‖ := by ring

end OrderedEigenSplit

section ShiftedBulkWoodbury

/-- Rescaled data matrix `(√n)⁻¹ • Z`. -/
@[expose] noncomputable def scaledZ {p n : ℕ} (Z : Matrix (Fin p) (Fin n) ℝ) :
    Matrix (Fin p) (Fin n) ℝ :=
  (Real.sqrt n : ℝ)⁻¹ • Z

lemma scaledZ_def {p n : ℕ} (Z : Matrix (Fin p) (Fin n) ℝ) :
    scaledZ Z = (Real.sqrt n : ℝ)⁻¹ • Z := rfl

/-- Projected spike data matrix `X₁ = U₁ᵀ * ((√n)⁻¹ • Z)`. -/
@[expose] noncomputable def spikeData {p r n : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) (hrp : r ≤ p) (Z : Matrix (Fin p) (Fin n) ℝ) :
    Matrix (Fin r) (Fin n) ℝ :=
  (spikeCols hA hrp)ᵀ * scaledZ Z

lemma spikeData_def {p r n : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) (hrp : r ≤ p) (Z : Matrix (Fin p) (Fin n) ℝ) :
    spikeData hA hrp Z = (spikeCols hA hrp)ᵀ * scaledZ Z := rfl

/-- Bulk colored data matrix `Y₂ = B^{1/2} * ((√n)⁻¹ • Z)`. -/
@[expose] noncomputable def bulkData {p n : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) (r : ℕ) (Z : Matrix (Fin p) (Fin n) ℝ) :
    Matrix (Fin p) (Fin n) ℝ :=
  CFC.sqrt (bulkMat hA r) * scaledZ Z

lemma bulkData_def {p n : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) (r : ℕ) (Z : Matrix (Fin p) (Fin n) ℝ) :
    bulkData hA r Z = CFC.sqrt (bulkMat hA r) * scaledZ Z := rfl

/-- Complex `r × r` secular quadratic form matrix `W_r(z) = X₁ (Y₂ᵀ Y₂ - z I_n)⁻¹ X₁ᵀ`. -/
@[expose] noncomputable def secW {p r n : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) (hrp : r ≤ p) (Z : Matrix (Fin p) (Fin n) ℝ) (z : ℂ) :
    Matrix (Fin r) (Fin r) ℂ :=
  ofRealMat (spikeData hA hrp Z) *
    (ofRealMat ((bulkData hA r Z)ᵀ * bulkData hA r Z) - z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ *
    (ofRealMat (spikeData hA hrp Z))ᵀ

lemma secW_def {p r n : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) (hrp : r ≤ p) (Z : Matrix (Fin p) (Fin n) ℝ) (z : ℂ) :
    secW hA hrp Z z =
      ofRealMat (spikeData hA hrp Z) *
        (ofRealMat ((bulkData hA r Z)ᵀ * bulkData hA r Z) -
          z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ *
        (ofRealMat (spikeData hA hrp Z))ᵀ := rfl

/-- Real `r × r` secular quadratic form matrix `W_r(x) = X₁ (Y₂ᵀ Y₂ - x I_n)⁻¹ X₁ᵀ`. -/
@[expose] noncomputable def secWReal {p r n : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) (hrp : r ≤ p) (Z : Matrix (Fin p) (Fin n) ℝ) (x : ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  spikeData hA hrp Z *
    ((bulkData hA r Z)ᵀ * bulkData hA r Z - x • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *
    (spikeData hA hrp Z)ᵀ

lemma secWReal_def {p r n : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) (hrp : r ≤ p) (Z : Matrix (Fin p) (Fin n) ℝ) (x : ℝ) :
    secWReal hA hrp Z x =
      spikeData hA hrp Z *
        ((bulkData hA r Z)ᵀ * bulkData hA r Z - x • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *
        (spikeData hA hrp Z)ᵀ := rfl

lemma cfc_sqrt_mul_scaledZ_mul_transpose {p n : ℕ}
    (M : Matrix (Fin p) (Fin p) ℝ) (Z : Matrix (Fin p) (Fin n) ℝ) :
    (CFC.sqrt M * scaledZ Z) * (CFC.sqrt M * scaledZ Z)ᵀ =
      Matrix.anisotropicSampleCovariance M Z := by
  have hsqrt_t : (CFC.sqrt M)ᵀ = CFC.sqrt M := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq
  have hinv_sq : (Real.sqrt n : ℝ)⁻¹ * (Real.sqrt n : ℝ)⁻¹ = (n : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  rw [Matrix.anisotropicSampleCovariance_def, Matrix.sampleCovariance_def, scaledZ_def,
    Matrix.mul_smul, Matrix.transpose_smul, Matrix.transpose_mul, hsqrt_t,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, hinv_sq,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_smul, Matrix.smul_mul]
  simp only [Matrix.mul_assoc, Fintype.card_fin, one_div]

lemma bulkData_mul_transpose {p n : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) (r : ℕ) (Z : Matrix (Fin p) (Fin n) ℝ) :
    bulkData hA r Z * (bulkData hA r Z)ᵀ =
      Matrix.anisotropicSampleCovariance (bulkMat hA r) Z :=
  cfc_sqrt_mul_scaledZ_mul_transpose (bulkMat hA r) Z

lemma l2_opNorm_transpose_mul_self_eq_mul_transpose {p n : ℕ} (Y : Matrix (Fin p) (Fin n) ℝ) :
    ‖Yᵀ * Y‖ = ‖Y * Yᵀ‖ := by
  have h1 : ‖Yᵀ * Y‖ = ‖Y‖ ^ 2 := by
    simpa [sq, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.l2_opNorm_conjTranspose_mul_self Y
  have h2 : ‖Y * Yᵀ‖ = ‖Yᵀ‖ ^ 2 := by
    simpa [sq, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.l2_opNorm_conjTranspose_mul_self Yᵀ
  have h3 : ‖Yᵀ‖ = ‖Y‖ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose Y
  rw [h1, h2, h3]

lemma l2_opNorm_bulkData_transpose_mul_self {p n : ℕ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian) (r : ℕ) (Z : Matrix (Fin p) (Fin n) ℝ) :
    ‖(bulkData hA r Z)ᵀ * bulkData hA r Z‖ =
      ‖Matrix.anisotropicSampleCovariance (bulkMat hA r) Z‖ := by
  rw [l2_opNorm_transpose_mul_self_eq_mul_transpose, bulkData_mul_transpose hA r Z]

lemma isUnit_det_hermitian_sub_smul_one_complex {m : ℕ}
    {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.IsHermitian) {z : ℂ} (hz : 0 < z.im) :
    IsUnit (H - z • (1 : Matrix (Fin m) (Fin m) ℂ)).det := by
  let U : Matrix (Fin m) (Fin m) ℂ := hH.eigenvectorUnitary
  have hU_mul : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2
  have hU_star_mul : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2
  have hdiag : H - z • (1 : Matrix (Fin m) (Fin m) ℂ) =
      U * Matrix.diagonal (fun i : Fin m ↦ (hH.eigenvalues i : ℂ) - z) * Uᴴ := by
    have hH_eq : H = U * Matrix.diagonal (fun i : Fin m ↦ (hH.eigenvalues i : ℂ)) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
        hH.spectral_theorem
    have h1 : z • (1 : Matrix (Fin m) (Fin m) ℂ) =
        U * Matrix.diagonal (fun _ : Fin m ↦ z) * Uᴴ := by
      rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU_mul]
    conv_lhs => rw [hH_eq, h1]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  rw [hdiag, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  have hUdet : IsUnit U.det := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one (b := Uᴴ.det)
    (by rw [← Matrix.det_mul, hU_mul, Matrix.det_one]))
  have hUhdet : IsUnit Uᴴ.det := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one (b := U.det)
    (by rw [← Matrix.det_mul, hU_star_mul, Matrix.det_one]))
  refine (hUdet.mul (IsUnit.mk0 _ ?_)).mul hUhdet
  rw [Finset.prod_ne_zero_iff]
  intro i _ h0
  have him := congrArg Complex.im h0
  simp at him
  linarith

private lemma push_through_resolvent_complex {p n : ℕ}
    (Y : Matrix (Fin p) (Fin n) ℂ) {z : ℂ} (hz : 0 < z.im) :
    -z • (Y * Yᴴ - z • (1 : Matrix (Fin p) (Fin p) ℂ))⁻¹ =
      (1 : Matrix (Fin p) (Fin p) ℂ) -
        Y * (Yᴴ * Y - z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ * Yᴴ := by
  have hH₁ : (Y * Yᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hH₂ : (Yᴴ * Y).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hu₁ := isUnit_det_hermitian_sub_smul_one_complex hH₁ hz
  have hu₂ := isUnit_det_hermitian_sub_smul_one_complex hH₂ hz
  set M₁ := Y * Yᴴ - z • (1 : Matrix (Fin p) (Fin p) ℂ)
  set M₂ := Yᴴ * Y - z • (1 : Matrix (Fin n) (Fin n) ℂ)
  have hM₁_inv : M₁⁻¹ * M₁ = 1 := Matrix.nonsing_inv_mul M₁ hu₁
  have hM₂_inv : M₂ * M₂⁻¹ = 1 := Matrix.mul_nonsing_inv M₂ hu₂
  have hcomm : M₁ * Y = Y * M₂ := by
    simp only [M₁, M₂, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  have hpush : Y * M₂⁻¹ = M₁⁻¹ * Y := by
    calc Y * M₂⁻¹ = (M₁⁻¹ * M₁) * (Y * M₂⁻¹) := by rw [hM₁_inv, Matrix.one_mul]
      _ = M₁⁻¹ * (M₁ * Y) * M₂⁻¹ := by simp only [Matrix.mul_assoc]
      _ = M₁⁻¹ * (Y * M₂) * M₂⁻¹ := by rw [hcomm]
      _ = M₁⁻¹ * Y * (M₂ * M₂⁻¹) := by simp only [Matrix.mul_assoc]
      _ = M₁⁻¹ * Y := by rw [hM₂_inv, Matrix.mul_one]
  have hYY : Y * M₂⁻¹ * Yᴴ = 1 + z • M₁⁻¹ := by
    calc Y * M₂⁻¹ * Yᴴ = M₁⁻¹ * (Y * Yᴴ) := by rw [hpush, Matrix.mul_assoc]
      _ = M₁⁻¹ * (M₁ + z • (1 : Matrix (Fin p) (Fin p) ℂ)) := by
          congr 1; simp [M₁]
      _ = M₁⁻¹ * M₁ + z • (M₁⁻¹ * 1) := by rw [Matrix.mul_add, Matrix.mul_smul]
      _ = 1 + z • M₁⁻¹ := by rw [hM₁_inv, Matrix.mul_one]
  rw [hYY, sub_add_cancel_left, neg_smul]

/-- **Shifted-bulk Woodbury identity**: for every PSD `A`, `r ≤ p`, `0 < n`, and `z ∈ ℂ⁺`,
`(1 + W_r(z)) * (-z • U₁ᵀ R_{B₁}(z) U₁) = 1`. -/
theorem one_add_secW_mul_shiftedBulkResolvent {p r n : ℕ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (hrp : r ≤ p)
    (Z : Matrix (Fin p) (Fin n) ℝ) {z : ℂ} (hz : 0 < z.im) :
    ((1 : Matrix (Fin r) (Fin r) ℂ) + secW hA.isHermitian hrp Z z) *
      (-z • ((ofRealMat (spikeCols hA.isHermitian hrp))ᵀ *
        anisotropicResolvent (shiftedBulkMat hA.isHermitian r) Z z *
        ofRealMat (spikeCols hA.isHermitian hrp))) = 1 := by
  let U₁ := spikeCols hA.isHermitian hrp
  let X₁ := spikeData hA.isHermitian hrp Z
  let Y₂ := bulkData hA.isHermitian r Z
  let Y₁ := CFC.sqrt (shiftedBulkMat hA.isHermitian r) * scaledZ Z
  have hU₁Y₂ : U₁ᵀ * Y₂ = 0 := by
    have hsqrt_t : (CFC.sqrt (bulkMat hA.isHermitian r))ᵀ =
        CFC.sqrt (bulkMat hA.isHermitian r) := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.nonneg_iff_posSemidef.mp
          (CFC.sqrt_nonneg (bulkMat hA.isHermitian r))).isHermitian.eq
    have h0 : U₁ᵀ * CFC.sqrt (bulkMat hA.isHermitian r) = 0 := by
      have ht := congrArg Matrix.transpose (cfc_sqrt_bulkMat_mul_spikeCols hA hrp)
      simpa [U₁, Matrix.transpose_mul, hsqrt_t] using ht
    calc U₁ᵀ * Y₂ = (U₁ᵀ * CFC.sqrt (bulkMat hA.isHermitian r)) * scaledZ Z := by
          simp only [Y₂, bulkData_def, Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.zero_mul]
  have hY₂tU₁ : Y₂ᵀ * U₁ = 0 := by
    have ht := congrArg Matrix.transpose hU₁Y₂
    simpa [Matrix.transpose_mul] using ht
  have hY₁_eq : Y₁ = U₁ * X₁ + Y₂ := by
    dsimp only [Y₁, U₁, X₁, Y₂]
    rw [cfc_sqrt_shiftedBulkMat_eq hA hrp, Matrix.add_mul, spikeData_def, bulkData_def]
    simp only [Matrix.mul_assoc]
  have hU₁tY₁ : U₁ᵀ * Y₁ = X₁ := by
    rw [hY₁_eq, Matrix.mul_add, ← Matrix.mul_assoc, spikeCols_transpose_mul_self hA.isHermitian hrp,
      Matrix.one_mul, hU₁Y₂, add_zero]
  have hY₁tY₁ : Y₁ᵀ * Y₁ = X₁ᵀ * X₁ + Y₂ᵀ * Y₂ := by
    rw [hY₁_eq, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.transpose_mul]
    have h1 : X₁ᵀ * U₁ᵀ * (U₁ * X₁) = X₁ᵀ * X₁ := by
      calc X₁ᵀ * U₁ᵀ * (U₁ * X₁) = X₁ᵀ * (U₁ᵀ * U₁) * X₁ := by simp only [Matrix.mul_assoc]
        _ = X₁ᵀ * X₁ := by
            rw [spikeCols_transpose_mul_self hA.isHermitian hrp, Matrix.mul_one]
    have h2 : X₁ᵀ * U₁ᵀ * Y₂ = 0 := by
      rw [Matrix.mul_assoc, hU₁Y₂, Matrix.mul_zero]
    have h3 : Y₂ᵀ * (U₁ * X₁) = 0 := by
      rw [← Matrix.mul_assoc, hY₂tU₁, Matrix.zero_mul]
    rw [h1, h2, h3, add_zero, zero_add]
  have hY₁Y₁t : Y₁ * Y₁ᵀ = Matrix.anisotropicSampleCovariance (shiftedBulkMat hA.isHermitian r) Z :=
    cfc_sqrt_mul_scaledZ_mul_transpose (shiftedBulkMat hA.isHermitian r) Z
  let U₁c := ofRealMat U₁
  let X₁c := ofRealMat X₁
  let Y₁c := ofRealMat Y₁
  let Q_c := ofRealMat (Y₂ᵀ * Y₂) - z • (1 : Matrix (Fin n) (Fin n) ℂ)
  let M_c := ofRealMat (Y₁ᵀ * Y₁) - z • (1 : Matrix (Fin n) (Fin n) ℂ)
  have hQ_herm : (ofRealMat (Y₂ᵀ * Y₂)).IsHermitian := by
    rw [Matrix.IsHermitian, ← ofRealMat_conjTranspose, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have hM_herm : (ofRealMat (Y₁ᵀ * Y₁)).IsHermitian := by
    rw [Matrix.IsHermitian, ← ofRealMat_conjTranspose, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have hQ_unit := isUnit_det_hermitian_sub_smul_one_complex hQ_herm hz
  have hM_unit := isUnit_det_hermitian_sub_smul_one_complex hM_herm hz
  have hQ_inv : Q_c⁻¹ * Q_c = 1 := Matrix.nonsing_inv_mul Q_c hQ_unit
  have hM_inv : M_c * M_c⁻¹ = 1 := Matrix.mul_nonsing_inv M_c hM_unit
  have hMQ : M_c - Q_c = X₁cᵀ * X₁c := by
    dsimp only [M_c, Q_c, X₁c]
    rw [hY₁tY₁, ofRealMat_add, ofRealMat_mul, ofRealMat_transpose]
    abel
  have hY₁c_conj : Y₁cᴴ = (ofRealMat Y₁)ᵀ := by
    rw [← ofRealMat_conjTranspose, ofRealMat_transpose]
  have hU₁tY₁c : U₁cᵀ * Y₁c = X₁c := by
    dsimp only [U₁c, Y₁c, X₁c]
    rw [← ofRealMat_transpose, ← ofRealMat_mul, hU₁tY₁]
  have hY₁cHU₁ : Y₁cᴴ * U₁c = X₁cᵀ := by
    rw [hY₁c_conj, ← ofRealMat_transpose, ← ofRealMat_mul,
      show Y₁ᵀ * U₁ = X₁ᵀ from by
        simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hU₁tY₁,
      ofRealMat_transpose]
  have hU₁c_orth : U₁cᵀ * U₁c = 1 := by
    dsimp only [U₁c]
    rw [← ofRealMat_transpose, ← ofRealMat_mul, spikeCols_transpose_mul_self hA.isHermitian hrp,
      ofRealMat_one]
  have hpush : -z • anisotropicResolvent (shiftedBulkMat hA.isHermitian r) Z z =
      1 - Y₁c * M_c⁻¹ * Y₁cᴴ := by
    rw [anisotropicResolvent_def, ← hY₁Y₁t, ofRealMat_mul, ofRealMat_transpose, ← hY₁c_conj]
    have hM_eq : Y₁cᴴ * Y₁c - z • (1 : Matrix (Fin n) (Fin n) ℂ) = M_c := by
      dsimp only [M_c, Y₁c]
      rw [hY₁c_conj, ← ofRealMat_transpose, ← ofRealMat_mul]
    rw [← hM_eq]
    exact push_through_resolvent_complex Y₁c hz
  have hblock : -z • (U₁cᵀ * anisotropicResolvent (shiftedBulkMat hA.isHermitian r) Z z * U₁c) =
      1 - X₁c * M_c⁻¹ * X₁cᵀ := by
    calc -z • (U₁cᵀ * anisotropicResolvent (shiftedBulkMat hA.isHermitian r) Z z * U₁c)
        = U₁cᵀ * (-z • anisotropicResolvent (shiftedBulkMat hA.isHermitian r) Z z) * U₁c := by
          rw [Matrix.mul_smul, Matrix.smul_mul]
      _ = U₁cᵀ * (1 - Y₁c * M_c⁻¹ * Y₁cᴴ) * U₁c := by rw [hpush]
      _ = U₁cᵀ * U₁c - (U₁cᵀ * Y₁c) * M_c⁻¹ * (Y₁cᴴ * U₁c) := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = 1 - X₁c * M_c⁻¹ * X₁cᵀ := by rw [hU₁c_orth, hU₁tY₁c, hY₁cHU₁]
  change (1 + X₁c * Q_c⁻¹ * X₁cᵀ) *
    (-z • (U₁cᵀ * anisotropicResolvent (shiftedBulkMat hA.isHermitian r) Z z * U₁c)) = 1
  rw [hblock]
  have hmid : Q_c⁻¹ * (X₁cᵀ * X₁c) * M_c⁻¹ = Q_c⁻¹ - M_c⁻¹ := by
    rw [← hMQ, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hM_inv, Matrix.mul_one,
      hQ_inv, Matrix.one_mul]
  calc (1 + X₁c * Q_c⁻¹ * X₁cᵀ) * (1 - X₁c * M_c⁻¹ * X₁cᵀ)
      = 1 + X₁c * Q_c⁻¹ * X₁cᵀ - X₁c * M_c⁻¹ * X₁cᵀ -
          X₁c * (Q_c⁻¹ * (X₁cᵀ * X₁c) * M_c⁻¹) * X₁cᵀ := by
        rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
        simp only [Matrix.mul_assoc, Matrix.one_mul]
        abel
    _ = 1 + X₁c * Q_c⁻¹ * X₁cᵀ - X₁c * M_c⁻¹ * X₁cᵀ - X₁c * (Q_c⁻¹ - M_c⁻¹) * X₁cᵀ := by
        rw [hmid]
    _ = 1 := by
        rw [Matrix.mul_sub, Matrix.sub_mul]
        abel

/-- Exact deterministic block value on the shifted bulk:
`-z • (U₁ᵀ * (-z • (1 + m • B₁))⁻¹ * U₁) = (1 + m)⁻¹ • 1`. -/
theorem spikeCols_transpose_mul_detResolvent_mul_spikeCols {p r : ℕ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (hrp : r ≤ p)
    {z m : ℂ} (hz : z ≠ 0) (hm : 0 < m.im) :
    -z • ((ofRealMat (spikeCols hA.isHermitian hrp))ᵀ *
        (-z • ((1 : Matrix (Fin p) (Fin p) ℂ) +
          m • ofRealMat (shiftedBulkMat hA.isHermitian r)))⁻¹ *
        ofRealMat (spikeCols hA.isHermitian hrp)) =
      (1 + m)⁻¹ • (1 : Matrix (Fin r) (Fin r) ℂ) := by
  let U := ofRealMat (orderedUnitary hA.isHermitian)
  let d₁ : Fin p → ℝ := fun j ↦ if j.val < r then 1 else hA.isHermitian.nthEigenvalue j.val
  have hd₁_nn : ∀ j : Fin p, 0 ≤ d₁ j := fun j ↦ by
    dsimp only [d₁]; split_ifs
    · exact zero_le_one
    · exact hA.nthEigenvalue_nonneg j.val
  have h1m_ne : ∀ j : Fin p, 1 + m * (d₁ j : ℂ) ≠ 0 := fun j h0 ↦ by
    have him := congrArg Complex.im h0
    simp only [add_im, one_im, zero_add, mul_im, ofReal_re, ofReal_im, mul_zero,
      zero_im] at him
    rcases eq_or_lt_of_le (hd₁_nn j) with hd0 | hdpos
    · rw [← hd0] at h0; simp at h0
    · linarith [mul_pos hm hdpos]
  have hU_mul : U * Uᵀ = 1 := by
    dsimp only [U]
    rw [← ofRealMat_transpose, ← ofRealMat_mul, orderedUnitary_mul_transpose_self hA.isHermitian,
      ofRealMat_one]
  have hU_t_mul : Uᵀ * U = 1 := by
    dsimp only [U]
    rw [← ofRealMat_transpose, ← ofRealMat_mul, orderedUnitary_transpose_mul_self hA.isHermitian,
      ofRealMat_one]
  set M := -z • ((1 : Matrix (Fin p) (Fin p) ℂ) +
    m • ofRealMat (shiftedBulkMat hA.isHermitian r))
  set Minv := U * Matrix.diagonal (fun j : Fin p ↦ (-z * (1 + m * (d₁ j : ℂ)))⁻¹) * Uᵀ
  have hM_diag : M = U * Matrix.diagonal (fun j : Fin p ↦ -z * (1 + m * (d₁ j : ℂ))) * Uᵀ := by
    have hB₁ : ofRealMat (shiftedBulkMat hA.isHermitian r) =
        U * Matrix.diagonal (fun j : Fin p ↦ (d₁ j : ℂ)) * Uᵀ := by
      rw [shiftedBulkMat_def, ofRealMat_mul, ofRealMat_mul, ofRealMat_transpose]
      congr 1; congr 1; ext i j; simp only [ofRealMat_apply, Matrix.diagonal_apply, d₁]
      split_ifs <;> simp
    dsimp only [M]
    have h1 : (1 : Matrix (Fin p) (Fin p) ℂ) =
        U * Matrix.diagonal (fun _ : Fin p ↦ (1 : ℂ)) * Uᵀ := by
      rw [Matrix.diagonal_one, Matrix.mul_one, hU_mul]
    rw [hB₁, h1, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul,
      ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add, ← Matrix.smul_mul,
      ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    rfl
  have hM_Minv : M * Minv = 1 := by
    rw [hM_diag]
    calc (U * Matrix.diagonal (fun j ↦ -z * (1 + m * (d₁ j : ℂ))) * Uᵀ) *
          (U * Matrix.diagonal (fun j ↦ (-z * (1 + m * (d₁ j : ℂ)))⁻¹) * Uᵀ)
        = U * Matrix.diagonal (fun j ↦ -z * (1 + m * (d₁ j : ℂ))) * (Uᵀ * U) *
            Matrix.diagonal (fun j ↦ (-z * (1 + m * (d₁ j : ℂ)))⁻¹) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun _ : Fin p ↦ (1 : ℂ)) * Uᵀ := by
          rw [hU_t_mul, Matrix.mul_one, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]
          congr 1; congr 1; congr 1; ext j
          exact mul_inv_cancel₀ (mul_ne_zero (neg_ne_zero.mpr hz) (h1m_ne j))
      _ = 1 := by rw [Matrix.diagonal_one, Matrix.mul_one, hU_mul]
  have hMinv_eq : M⁻¹ = Minv := by
    have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one (b := Minv.det)
      (by rw [← Matrix.det_mul, hM_Minv, Matrix.det_one]))
    calc M⁻¹ = M⁻¹ * (M * Minv) := by rw [hM_Minv, Matrix.mul_one]
      _ = (M⁻¹ * M) * Minv := by rw [Matrix.mul_assoc]
      _ = Minv := by rw [Matrix.nonsing_inv_mul M hu, Matrix.one_mul]
  rw [hMinv_eq]
  ext a b
  have hUt_U1 : Uᵀ * ofRealMat (spikeCols hA.isHermitian hrp) =
      Matrix.of fun (j : Fin p) (c : Fin r) ↦ if j = Fin.castLE hrp c then (1 : ℂ) else 0 := by
    ext j c
    have hreal := congrFun (congrFun (orderedUnitary_transpose_mul_self hA.isHermitian) j)
      (Fin.castLE hrp c)
    rw [← ofRealMat_transpose, ← ofRealMat_mul, ofRealMat_apply]
    have hmul : ((orderedUnitary hA.isHermitian)ᵀ * spikeCols hA.isHermitian hrp) j c =
        if j = Fin.castLE hrp c then (1 : ℝ) else 0 := by
      simpa [spikeCols_def, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hreal
    rw [hmul, Matrix.of_apply]; split_ifs <;> simp
  have hU1t_U : (ofRealMat (spikeCols hA.isHermitian hrp))ᵀ * U =
      Matrix.of fun (c : Fin r) (j : Fin p) ↦ if Fin.castLE hrp c = j then (1 : ℂ) else 0 := by
    have ht := congrArg Matrix.transpose hUt_U1
    rw [Matrix.transpose_mul, Matrix.transpose_transpose] at ht
    rw [ht]; ext c j; simp [eq_comm]
  have hprod : (ofRealMat (spikeCols hA.isHermitian hrp))ᵀ * Minv *
      ofRealMat (spikeCols hA.isHermitian hrp) =
      Matrix.diagonal (fun c : Fin r ↦ (-z * (1 + m * (d₁ (Fin.castLE hrp c) : ℂ)))⁻¹) := by
    dsimp only [Minv]
    calc (ofRealMat (spikeCols hA.isHermitian hrp))ᵀ *
          (U * Matrix.diagonal (fun j ↦ (-z * (1 + m * (d₁ j : ℂ)))⁻¹) * Uᵀ) *
          ofRealMat (spikeCols hA.isHermitian hrp)
        = ((ofRealMat (spikeCols hA.isHermitian hrp))ᵀ * U) *
            Matrix.diagonal (fun j ↦ (-z * (1 + m * (d₁ j : ℂ)))⁻¹) *
            (Uᵀ * ofRealMat (spikeCols hA.isHermitian hrp)) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun c : Fin r ↦ (-z * (1 + m * (d₁ (Fin.castLE hrp c) : ℂ)))⁻¹) := by
          rw [hU1t_U, hUt_U1]
          ext c d
          rw [Matrix.mul_apply, Matrix.diagonal_apply]
          simp only [Matrix.mul_diagonal, Matrix.of_apply, ite_mul, one_mul, zero_mul,
            mul_ite, mul_one, mul_zero]
          by_cases hcd : c = d
          · subst hcd; simp
          · simp [hcd]
  rw [hprod]
  simp only [Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, mul_one, d₁, Fin.val_castLE, a.isLt, Complex.ofReal_one, mul_one]
    have h1m : 1 + m ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp at him; linarith
    field_simp [hz, h1m]
  · simp [hab]

/-- Inversion stability around a scalar matrix: if `P * Q = 1` and `‖Q - c⁻¹ • 1‖ ≤ η ≤ (2 ‖c‖)⁻¹`,
then `‖P - c • 1‖ ≤ 2 ‖c‖² η`. -/
lemma l2_opNorm_sub_smul_one_of_mul_eq_one {r : ℕ} {P Q : Matrix (Fin r) (Fin r) ℂ}
    (hPQ : P * Q = 1) {c : ℂ} (hc : c ≠ 0) {η : ℝ}
    (hQ : ‖Q - c⁻¹ • (1 : Matrix (Fin r) (Fin r) ℂ)‖ ≤ η) (hη : η ≤ (2 * ‖c‖)⁻¹) :
    ‖P - c • (1 : Matrix (Fin r) (Fin r) ℂ)‖ ≤ 2 * ‖c‖ ^ 2 * η := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have h1_le : ‖(1 : Matrix (Fin r) (Fin r) ℂ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
  have hcQ : ‖c • Q - (1 : Matrix (Fin r) (Fin r) ℂ)‖ ≤ ‖c‖ * η := by
    have heq : c • Q - (1 : Matrix (Fin r) (Fin r) ℂ) =
        c • (Q - c⁻¹ • (1 : Matrix (Fin r) (Fin r) ℂ)) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hc, one_smul]
    rw [heq, norm_smul]
    exact mul_le_mul_of_nonneg_left hQ hc_pos.le
  have hcQ_half : ‖c • Q - (1 : Matrix (Fin r) (Fin r) ℂ)‖ ≤ 1 / 2 := by
    calc ‖c • Q - (1 : Matrix (Fin r) (Fin r) ℂ)‖
        ≤ ‖c‖ * η := hcQ
      _ ≤ ‖c‖ * (2 * ‖c‖)⁻¹ := mul_le_mul_of_nonneg_left hη hc_pos.le
      _ = 1 / 2 := by field_simp [hc_pos.ne']
  have hdiff : P - c • (1 : Matrix (Fin r) (Fin r) ℂ) =
      -(P * (c • Q - (1 : Matrix (Fin r) (Fin r) ℂ))) := by
    rw [Matrix.mul_sub, Matrix.mul_smul, hPQ, Matrix.mul_one, neg_sub]
  have hP_le : ‖P‖ ≤ 2 * ‖c‖ := by
    have htri : ‖P‖ - ‖c • (1 : Matrix (Fin r) (Fin r) ℂ)‖ ≤
        ‖P - c • (1 : Matrix (Fin r) (Fin r) ℂ)‖ := norm_sub_norm_le _ _
    have hbd : ‖P - c • (1 : Matrix (Fin r) (Fin r) ℂ)‖ ≤ ‖P‖ * (1 / 2) := by
      rw [hdiff, norm_neg]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hcQ_half (norm_nonneg _))
    have hc1 : ‖c • (1 : Matrix (Fin r) (Fin r) ℂ)‖ ≤ ‖c‖ := by
      rw [norm_smul]; exact mul_le_of_le_one_right hc_pos.le h1_le
    linarith
  calc ‖P - c • (1 : Matrix (Fin r) (Fin r) ℂ)‖
      = ‖P * (c • Q - (1 : Matrix (Fin r) (Fin r) ℂ))‖ := by rw [hdiff, norm_neg]
    _ ≤ ‖P‖ * ‖c • Q - (1 : Matrix (Fin r) (Fin r) ℂ)‖ := norm_mul_le _ _
    _ ≤ (2 * ‖c‖) * (‖c‖ * η) := mul_le_mul hP_le hcQ (norm_nonneg _) (by positivity)
    _ = 2 * ‖c‖ ^ 2 * η := by ring

/-- Entrywise bound implies `L²` operator norm bound `‖M‖ ≤ r * δ` on `r × r` complex matrices. -/
lemma l2_opNorm_le_card_mul_of_entry_le {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hM : ∀ a b : Fin r, ‖M a b‖ ≤ δ) :
    ‖M‖ ≤ (r : ℝ) * δ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  change ‖M.toEuclideanLin x‖ ≤ (r : ℝ) * δ * ‖x‖
  have hsq : ‖M.toEuclideanLin x‖ ^ 2 ≤ ((r : ℝ) * δ * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hrow : ∀ a : Fin r, ‖(M.toEuclideanLin x) a‖ ^ 2 ≤ (r : ℝ) * δ ^ 2 * ‖x‖ ^ 2 := fun a ↦ by
      have hsum : (M.toEuclideanLin x) a = ∑ b : Fin r, M a b * x b := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [hsum]
      calc ‖∑ b : Fin r, M a b * x b‖ ^ 2
          ≤ (∑ b : Fin r, ‖M a b * x b‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ ≤ (∑ b : Fin r, δ * ‖x b‖) ^ 2 := by
            gcongr with b
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hM a b) (norm_nonneg _)
        _ = δ ^ 2 * (∑ b : Fin r, ‖x b‖) ^ 2 := by rw [← Finset.mul_sum, mul_pow]
        _ ≤ δ ^ 2 * ((r : ℝ) * ∑ b : Fin r, ‖x b‖ ^ 2) := by
            gcongr
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r))
              (fun _ ↦ (1 : ℝ)) (fun b ↦ ‖x b‖)
            simpa [Finset.card_univ, Fintype.card_fin] using hcs
        _ = (r : ℝ) * δ ^ 2 * ‖x‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; ring
    calc ∑ a : Fin r, ‖(M.toEuclideanLin x) a‖ ^ 2
        ≤ ∑ _a : Fin r, ((r : ℝ) * δ ^ 2 * ‖x‖ ^ 2) := Finset.sum_le_sum fun a _ ↦ hrow a
      _ = ((r : ℝ) * δ * ‖x‖) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  nlinarith [norm_nonneg (M.toEuclideanLin x), mul_nonneg (mul_nonneg (Nat.cast_nonneg r) hδ)
    (norm_nonneg x)]

end ShiftedBulkWoodbury

end ProbabilityTheory
