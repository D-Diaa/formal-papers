module

public import PaperLib.Statistics.GaussianProcess.SequentialKriging.Kernel

/-!
# Rank-1 Sequential Kriging Updates, Variance Monotonicity, and Site Interpolation

This module develops 1-step `Fin.snoc` updates, variance monotonicity, and exact observation-site
interpolation for Gaussian process conditional means, covariances, and standard deviations:

1. **Rank-1 Recursive Updates**: 1-step Schur-complement update
   `ProbabilityTheory.gpKrigingCov_snoc` and 1-step conditional mean update
   `ProbabilityTheory.gpKrigingMean_snoc_of_eq` / `ProbabilityTheory.gpKrigingMean_snoc`.
2. **Monotonicity Under Conditioning**: 1-step monotonicity
   `ProbabilityTheory.gpKrigingCov_antitone_snoc` and
   `ProbabilityTheory.gpKrigingStd_antitone_snoc`,
   arbitrary site pullback monotonicity `ProbabilityTheory.gpKrigingCov_comp_le`, and
   sample-horizon antitonicity `ProbabilityTheory.gpKrigingCov_antitone` and
   `ProbabilityTheory.gpKrigingStd_antitone`.
3. **Exact Site Interpolation**: vanishing conditional variance and covariance at observed sites
   (`ProbabilityTheory.gpKrigingCov_eq_zero_of_mem`,
   `ProbabilityTheory.gpKrigingCov_eq_zero_of_mem_right`,
   `ProbabilityTheory.gpKrigingStd_eq_zero_of_mem`)
   and exact conditional mean interpolation for consistent observations
   (`ProbabilityTheory.gpKrigingMean_self`, `ProbabilityTheory.gpKrigingMean_eq_of_mem`,
   `ProbabilityTheory.gpKrigingMean_eq_of_mem_of_posDef`).

## Main declarations

* `ProbabilityTheory.gpKrigingCov_snoc`, `ProbabilityTheory.gpKrigingMean_snoc_of_eq`,
  `ProbabilityTheory.gpKrigingMean_snoc`: 1-step rank-1 kriging covariance and mean updates.
* `ProbabilityTheory.gpKrigingCov_antitone_snoc`, `ProbabilityTheory.gpKrigingStd_antitone_snoc`,
  `ProbabilityTheory.gpKrigingCov_comp_le`, `ProbabilityTheory.gpKrigingCov_antitone`,
  `ProbabilityTheory.gpKrigingStd_antitone`: kriging variance and standard deviation monotonicity.
* `ProbabilityTheory.gpKrigingCov_eq_zero_of_mem`,
  `ProbabilityTheory.gpKrigingCov_eq_zero_of_mem_right`,
  `ProbabilityTheory.gpKrigingStd_eq_zero_of_mem`, `ProbabilityTheory.gpKrigingMean_self`,
  `ProbabilityTheory.gpKrigingMean_eq_of_mem`,
  `ProbabilityTheory.gpKrigingMean_eq_of_mem_of_posDef`:
  exact site interpolation.
-/

@[expose] public section

open Finset Matrix MeasureTheory ProbabilityTheory WithLp
open scoped MatrixOrder RealInnerProductSpace

namespace ProbabilityTheory

section RecursiveUpdates

variable {T : Type*}

private lemma covariancePseudoInverse_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Matrix β β ℝ) (e : α ≃ β) :
    (A.submatrix e e).covariancePseudoInverse = A.covariancePseudoInverse.submatrix e e := by
  by_cases hA : A.PosSemidef
  · have hsub : (A.submatrix e e).PosSemidef := hA.submatrix e
    refine (Matrix.eq_covariancePseudoInverse_of_penrose hsub ?_ ?_ ?_ ?_).symm
    · rw [← Matrix.submatrix_mul _ _ _ _ _ e.bijective,
        ← Matrix.submatrix_mul _ _ _ _ _ e.bijective,
        Matrix.mul_covariancePseudoInverse_mul hA]
    · rw [← Matrix.submatrix_mul _ _ _ _ _ e.bijective,
        ← Matrix.submatrix_mul _ _ _ _ _ e.bijective,
        Matrix.covariancePseudoInverse_mul_self_mul A]
    · rw [← Matrix.submatrix_mul _ _ _ _ _ e.bijective]
      exact (Matrix.isHermitian_mul_covariancePseudoInverse A).submatrix e
    · rw [← Matrix.submatrix_mul _ _ _ _ _ e.bijective]
      exact (Matrix.isHermitian_covariancePseudoInverse_mul A).submatrix e
  · have hsub : ¬ (A.submatrix e e).PosSemidef := fun h ↦ hA (by
      have heq : A = (A.submatrix e e).submatrix e.symm e.symm := by
        ext i j; simp
      exact heq ▸ h.submatrix e.symm)
    rw [Matrix.covariancePseudoInverse_of_not_posSemidef hsub,
      Matrix.covariancePseudoInverse_of_not_posSemidef hA]
    ext; simp

private def finSnocEquiv (n : ℕ) : Fin n ⊕ Unit ≃ Fin (n + 1) where
  toFun := Sum.elim Fin.castSucc (fun _ ↦ Fin.last n)
  invFun := Fin.lastCases (Sum.inr ()) Sum.inl
  left_inv x := by rcases x with i | ⟨⟩ <;> simp
  right_inv i := by induction i using Fin.lastCases <;> simp

private lemma kernelGramMatrix_snoc_submatrix {n : ℕ} (K : T → T → ℝ) (x : Fin n → T) (t : T) :
    (kernelGramMatrix K (Fin.snoc x t)).submatrix (finSnocEquiv n) (finSnocEquiv n) =
      Matrix.fromBlocks (kernelGramMatrix K x)
        (Matrix.replicateCol Unit fun i ↦ K (x i) t)
        (Matrix.replicateRow Unit fun j ↦ K t (x j))
        (Matrix.of fun _ _ ↦ K t t) := by
  ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [finSnocEquiv]

private lemma snoc_block_posSemidef {n : ℕ} {K : T → T → ℝ} (hK : IsCovarianceKernel K)
    (x : Fin n → T) (t : T) :
    (Matrix.fromBlocks (kernelGramMatrix K x)
      (Matrix.replicateCol Unit fun i ↦ K (x i) t)
      (Matrix.replicateRow Unit fun i ↦ K (x i) t)
      (Matrix.of fun _ _ ↦ K t t)).PosSemidef := by
  have hB_eq : Matrix.fromBlocks (kernelGramMatrix K x)
      (Matrix.replicateCol Unit fun i ↦ K (x i) t)
      (Matrix.replicateRow Unit fun i ↦ K (x i) t)
      (Matrix.of fun _ _ ↦ K t t) =
      (kernelGramMatrix K (Fin.snoc x t)).submatrix (finSnocEquiv n) (finSnocEquiv n) := by
    rw [kernelGramMatrix_snoc_submatrix]
    have hrow : Matrix.replicateRow Unit (fun j ↦ K t (x j)) =
        Matrix.replicateRow Unit (fun j ↦ K (x j) t) := by
      ext _ j
      exact hK.symm t (x j)
    rw [hrow]
  rw [hB_eq]
  exact (hK.posSemidef_kernelGramMatrix (Fin.snoc x t)).submatrix (finSnocEquiv n)

private lemma dotProduct_snoc_equiv {n : ℕ} (a b : Fin (n + 1) → ℝ)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    a ⬝ᵥ (A *ᵥ b) = (a ∘ finSnocEquiv n) ⬝ᵥ
      ((A.submatrix (finSnocEquiv n) (finSnocEquiv n)) *ᵥ (b ∘ finSnocEquiv n)) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply]
  rw [← Fintype.sum_equiv (finSnocEquiv n) _ _ (fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  exact (Fintype.sum_equiv (finSnocEquiv n) _ _ (fun _ ↦ rfl)).symm

private lemma gpKrigingSnoc_quad_of_pos {n : ℕ} {K : T → T → ℝ} (hK : IsCovarianceKernel K)
    (x : Fin n → T) (t : T) (hpos : gpKrigingCov K x t t ≠ 0)
    (p₁ q₁ : Fin n → ℝ) (p₀ q₀ : ℝ) :
    (Sum.elim p₁ (fun _ : Unit ↦ p₀) ∘ (finSnocEquiv n).symm) ⬝ᵥ
      ((kernelGramMatrix K (Fin.snoc x t)).covariancePseudoInverse *ᵥ
        (Sum.elim q₁ (fun _ : Unit ↦ q₀) ∘ (finSnocEquiv n).symm)) =
      p₁ ⬝ᵥ ((kernelGramMatrix K x).covariancePseudoInverse *ᵥ q₁) +
        (gpKrigingCov K x t t)⁻¹ *
          (p₁ ⬝ᵥ ((kernelGramMatrix K x).covariancePseudoInverse *ᵥ fun i ↦ K (x i) t) - p₀) *
          (((kernelGramMatrix K x).covariancePseudoInverse *ᵥ fun i ↦ K (x i) t) ⬝ᵥ q₁ - q₀) := by
  let G := kernelGramMatrix K x
  have hG_psd : G.PosSemidef := hK.posSemidef_kernelGramMatrix x
  have hG_symm : G.IsSymm := hK.isSymm_kernelGramMatrix x
  have hGp_symm : G.covariancePseudoInverse.IsSymm :=
    (Matrix.posSemidef_covariancePseudoInverse G).isHermitian.isSymm
  let k : Fin n → ℝ := fun i ↦ K (x i) t
  let w : Fin n → ℝ := G.covariancePseudoInverse *ᵥ k
  let σSq : ℝ := gpKrigingCov K x t t
  have hk_eq : (fun i ↦ K t (x i)) = k := funext fun i ↦ hK.symm t (x i)
  have hσSq : σSq = K t t - k ⬝ᵥ w := by
    simp only [σSq, gpKrigingCov_def, k, w, G]
    rw [hk_eq]
  have hGk : G *ᵥ w = k := by
    simpa [G, w, k, hk_eq] using kernelGramMatrix_mulVec_covariancePseudoInverse hK x t
  let B := Matrix.fromBlocks G (Matrix.replicateCol Unit k)
    (Matrix.replicateRow Unit k) (Matrix.of fun _ _ ↦ K t t)
  have hB_eq : B = (kernelGramMatrix K (Fin.snoc x t)).submatrix
      (finSnocEquiv n) (finSnocEquiv n) := by
    rw [kernelGramMatrix_snoc_submatrix]
    have hrow : Matrix.replicateRow Unit (fun j ↦ K t (x j)) = Matrix.replicateRow Unit k := by
      ext _ j; exact hK.symm t (x j)
    rw [hrow]
  have hB_psd : B.PosSemidef := snoc_block_posSemidef hK x t
  let M : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
    Matrix.fromBlocks (G.covariancePseudoInverse + σSq⁻¹ • Matrix.vecMulVec w w)
      (Matrix.replicateCol Unit (-(σSq⁻¹ • w)))
      (Matrix.replicateRow Unit (-(σSq⁻¹ • w)))
      (Matrix.of fun _ _ ↦ σSq⁻¹)
  have hGpj_mul : ∀ j : Fin n, ∑ l, w l * G l j = k j := by
    intro j
    have h := congrFun hGk j
    simpa [Matrix.mulVec, dotProduct, mul_comm, hG_symm.apply] using h
  have hMB : M * B = Matrix.fromBlocks (G.covariancePseudoInverse * G) 0 0 1 := by
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
        Matrix.replicateCol_apply, Matrix.replicateRow_apply, Pi.neg_apply, Pi.smul_apply,
        smul_eq_mul, Finset.univ_unique, Finset.sum_singleton]
      have hterm : ∑ l, (G.covariancePseudoInverse i l + σSq⁻¹ * (w i * w l)) * G l j =
          (∑ l, G.covariancePseudoInverse i l * G l j) +
            σSq⁻¹ * (w i * ∑ l, w l * G l j) := by
        calc
          ∑ l, (G.covariancePseudoInverse i l + σSq⁻¹ * (w i * w l)) * G l j
            = ∑ l, (G.covariancePseudoInverse i l * G l j + (σSq⁻¹ * w i) * (w l * G l j)) := by
              refine Finset.sum_congr rfl fun l _ ↦ by ring
          _ = (∑ l, G.covariancePseudoInverse i l * G l j) +
                (σSq⁻¹ * w i) * ∑ l, w l * G l j := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          _ = (∑ l, G.covariancePseudoInverse i l * G l j) +
                σSq⁻¹ * (w i * ∑ l, w l * G l j) := by ring
      rw [hterm, hGpj_mul j]
      ring
    · ext i _
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
        Matrix.replicateCol_apply, Matrix.of_apply, Pi.neg_apply, Pi.smul_apply,
        smul_eq_mul, Finset.univ_unique, Finset.sum_singleton, Matrix.zero_apply]
      have hwk : ∑ l, (G.covariancePseudoInverse i l + σSq⁻¹ * (w i * w l)) * k l =
          w i + σSq⁻¹ * (w i * (k ⬝ᵥ w)) := by
        calc
          ∑ l, (G.covariancePseudoInverse i l + σSq⁻¹ * (w i * w l)) * k l
            = ∑ l, (G.covariancePseudoInverse i l * k l + (σSq⁻¹ * w i) * (k l * w l)) := by
              refine Finset.sum_congr rfl fun l _ ↦ by ring
          _ = (∑ l, G.covariancePseudoInverse i l * k l) + (σSq⁻¹ * w i) * ∑ l, k l * w l := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          _ = w i + σSq⁻¹ * (w i * (k ⬝ᵥ w)) := by
              simp only [w, Matrix.mulVec, dotProduct]
              ring
      rw [hwk, show K t t = σSq + k ⬝ᵥ w by linarith [hσSq]]
      calc
        w i + σSq⁻¹ * (w i * (k ⬝ᵥ w)) + -(σSq⁻¹ * w i) * (σSq + k ⬝ᵥ w) =
            w i - (σSq⁻¹ * σSq) * w i := by ring
        _ = 0 := by rw [inv_mul_cancel₀ hpos, one_mul, sub_self]
    · ext _ j
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.replicateRow_apply, Matrix.of_apply,
        Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Finset.univ_unique, Finset.sum_singleton,
        Matrix.zero_apply]
      have hsum : ∑ l, -(σSq⁻¹ * w l) * G l j = -(σSq⁻¹ * ∑ l, w l * G l j) := by
        have hrew : ∀ l, -(σSq⁻¹ * w l) * G l j = -σSq⁻¹ * (w l * G l j) := fun l ↦ by ring
        simp_rw [hrew, ← Finset.mul_sum]
        ring
      rw [hsum, hGpj_mul j]
      ring
    · ext _ _
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.replicateRow_apply,
        Matrix.replicateCol_apply, Matrix.of_apply, Pi.neg_apply, Pi.smul_apply,
        smul_eq_mul, Finset.univ_unique, Finset.sum_singleton, Matrix.one_apply_eq]
      have hsum : ∑ l, -(σSq⁻¹ * w l) * k l = -(σSq⁻¹ * (k ⬝ᵥ w)) := by
        simp only [dotProduct]
        have hrew : ∀ l, -(σSq⁻¹ * w l) * k l = -σSq⁻¹ * (k l * w l) := fun l ↦ by ring
        simp_rw [hrew, ← Finset.mul_sum]
        ring
      rw [hsum, show K t t = σSq + k ⬝ᵥ w by linarith [hσSq]]
      calc
        -(σSq⁻¹ * (k ⬝ᵥ w)) + σSq⁻¹ * (σSq + k ⬝ᵥ w) = σSq⁻¹ * σSq := by ring
        _ = 1 := inv_mul_cancel₀ hpos
  have hM_symm : M.IsSymm := by
    ext (i | ⟨⟩) (j | ⟨⟩)
    · simp only [M, Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁]
      change G.covariancePseudoInverse j i + σSq⁻¹ * (w j * w i) =
        G.covariancePseudoInverse i j + σSq⁻¹ * (w i * w j)
      rw [hGp_symm.apply i j, mul_comm (w j) (w i)]
    · simp [M]
    · simp [M]
    · simp [M]
  have hB_symm : B.IsSymm := hB_psd.isHermitian.isSymm
  have hBM : B * M = Matrix.fromBlocks (G * G.covariancePseudoInverse) 0 0 1 := by
    have hT := congrArg Matrix.transpose hMB
    rw [Matrix.transpose_mul, hB_symm.eq, hM_symm.eq, Matrix.fromBlocks_transpose,
      Matrix.transpose_mul, hGp_symm.eq, hG_symm.eq] at hT
    simpa using hT
  have hw2 : (G.covariancePseudoInverse * G) *ᵥ w = w := by
    have hmul : (G.covariancePseudoInverse * G) *ᵥ w =
        (G.covariancePseudoInverse * G * G.covariancePseudoInverse) *ᵥ k := by
      simp only [w, ← Matrix.mulVec_mulVec]
    rw [hmul, Matrix.covariancePseudoInverse_mul_self_mul G]
  have hBp_eq : B.covariancePseudoInverse = M := by
    refine (Matrix.eq_covariancePseudoInverse_of_penrose hB_psd ?_ ?_ ?_ ?_).symm
    · rw [hBM, Matrix.fromBlocks_multiply]
      congr 1
      · simp [Matrix.mul_covariancePseudoInverse_mul hG_psd]
      · ext i _
        simp only [Matrix.add_apply, Matrix.zero_mul, Matrix.zero_apply, add_zero, Matrix.mul_apply,
          Matrix.replicateCol_apply]
        have h := congrFun hGk i
        simp only [Matrix.mulVec, dotProduct, w] at h
        have hsum : ∑ j, (∑ l, G i l * G.covariancePseudoInverse l j) * k j =
            ∑ x, G i x * ∑ y, G.covariancePseudoInverse x y * k y := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
        rw [hsum, h]
      · simp
      · simp
    · rw [hMB, Matrix.fromBlocks_multiply]
      congr 1
      · ext i j
        have hGpG : (G.covariancePseudoInverse * G * G.covariancePseudoInverse) i j =
            G.covariancePseudoInverse i j :=
          congrArg (fun N : Matrix (Fin n) (Fin n) ℝ ↦ N i j)
            (Matrix.covariancePseudoInverse_mul_self_mul G)
        have hmul : (G.covariancePseudoInverse * G) * Matrix.vecMulVec w w =
            Matrix.vecMulVec w w := by
          rw [Matrix.mul_vecMulVec]
          congr 1
        have hmul_ij := congrArg (fun N : Matrix (Fin n) (Fin n) ℝ ↦ N i j) hmul
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_add, Matrix.mul_smul,
          Matrix.vecMulVec_apply, Matrix.zero_mul, smul_eq_mul] at hmul_ij ⊢
        rw [hmul_ij, hGpG]
        simp
      · ext i _
        have hGpGw := congrFun hw2 i
        simp only [Matrix.mulVec, dotProduct] at hGpGw
        simp only [Matrix.add_apply, Matrix.zero_mul, Matrix.zero_apply, add_zero, Matrix.mul_apply,
          Matrix.replicateCol_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
        have hsum : ∑ j, (∑ l, G.covariancePseudoInverse i l * G l j) * -(σSq⁻¹ * w j) =
            -(σSq⁻¹ * ∑ j, (G.covariancePseudoInverse * G) i j * w j) := by
          have hrew : ∀ j, (∑ l, G.covariancePseudoInverse i l * G l j) * -(σSq⁻¹ * w j) =
              -σSq⁻¹ * ((G.covariancePseudoInverse * G) i j * w j) := by
            intro j; simp only [Matrix.mul_apply]; ring
          simp_rw [hrew, ← Finset.mul_sum]
          ring
        rw [hsum, hGpGw]
      · simp
      · simp
    · rw [hBM]
      exact (Matrix.isHermitian_fromBlocks_iff).2
        ⟨Matrix.isHermitian_mul_covariancePseudoInverse G, rfl, rfl, Matrix.isHermitian_one⟩
    · rw [hMB]
      exact (Matrix.isHermitian_fromBlocks_iff).2
        ⟨Matrix.isHermitian_covariancePseudoInverse_mul G, rfl, rfl, Matrix.isHermitian_one⟩
  rw [dotProduct_snoc_equiv, ← covariancePseudoInverse_submatrix_equiv, ← hB_eq, hBp_eq]
  have hcomp : ∀ (r₁ : Fin n → ℝ) (r₀ : ℝ),
      (Sum.elim r₁ (fun _ : Unit ↦ r₀) ∘ (finSnocEquiv n).symm) ∘ finSnocEquiv n =
        Sum.elim r₁ (fun _ : Unit ↦ r₀) := fun r₁ r₀ ↦ by ext i; simp
  rw [hcomp p₁ p₀, hcomp q₁ q₀]
  have hsum_split : (Sum.elim p₁ (fun _ : Unit ↦ p₀)) ⬝ᵥ
      (M *ᵥ Sum.elim q₁ (fun _ : Unit ↦ q₀)) =
      (∑ i : Fin n, p₁ i * (M *ᵥ Sum.elim q₁ (fun _ : Unit ↦ q₀)) (Sum.inl i)) +
        p₀ * (M *ᵥ Sum.elim q₁ (fun _ : Unit ↦ q₀)) (Sum.inr ()) := by
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique]
  rw [hsum_split]
  have hmul_inl : ∀ i : Fin n, (M *ᵥ Sum.elim q₁ (fun _ : Unit ↦ q₀)) (Sum.inl i) =
      (G.covariancePseudoInverse *ᵥ q₁) i + σSq⁻¹ * (w ⬝ᵥ q₁) * w i - σSq⁻¹ * w i * q₀ := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Fintype.sum_unique, M, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.replicateCol_apply,
      Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    have hrew : ∀ j : Fin n,
        (G.covariancePseudoInverse i j + σSq⁻¹ * (w i * w j)) * q₁ j =
          G.covariancePseudoInverse i j * q₁ j + (σSq⁻¹ * w i) * (w j * q₁ j) := fun j ↦ by ring
    simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hmul_inr : (M *ᵥ Sum.elim q₁ (fun _ : Unit ↦ q₀)) (Sum.inr ()) =
      -(σSq⁻¹ * (w ⬝ᵥ q₁)) + σSq⁻¹ * q₀ := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Fintype.sum_unique, M, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.replicateRow_apply, Matrix.of_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    have hrew : ∀ j : Fin n, -(σSq⁻¹ * w j) * q₁ j = -σSq⁻¹ * (w j * q₁ j) := fun j ↦ by ring
    simp_rw [hrew, ← Finset.mul_sum]
    ring
  simp only [hmul_inl, hmul_inr]
  have hsum1 : ∑ i : Fin n, p₁ i *
      ((G.covariancePseudoInverse *ᵥ q₁) i + σSq⁻¹ * (w ⬝ᵥ q₁) * w i - σSq⁻¹ * w i * q₀) =
      p₁ ⬝ᵥ (G.covariancePseudoInverse *ᵥ q₁) +
        σSq⁻¹ * (w ⬝ᵥ q₁) * (p₁ ⬝ᵥ w) - σSq⁻¹ * (p₁ ⬝ᵥ w) * q₀ := by
    simp only [dotProduct]
    have hrew : ∀ i : Fin n,
        p₁ i * ((G.covariancePseudoInverse *ᵥ q₁) i + σSq⁻¹ * (∑ j, w j * q₁ j) * w i -
          σSq⁻¹ * w i * q₀) =
          p₁ i * (G.covariancePseudoInverse *ᵥ q₁) i +
            (σSq⁻¹ * ∑ j, w j * q₁ j) * (p₁ i * w i) - (σSq⁻¹ * q₀) * (p₁ i * w i) :=
      fun i ↦ by ring
    simp_rw [hrew, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hsum1, dotProduct_comm p₁ w]
  ring

private lemma gpKrigingCov_snoc_of_pos {n : ℕ} {K : T → T → ℝ} (hK : IsCovarianceKernel K)
    (x : Fin n → T) (t s u : T) (hpos : gpKrigingCov K x t t ≠ 0) :
    gpKrigingCov K (Fin.snoc x t) s u =
      gpKrigingCov K x s u -
        (gpKrigingCov K x s t * gpKrigingCov K x t u) / gpKrigingCov K x t t := by
  let G := kernelGramMatrix K x
  have hGp_symm : G.covariancePseudoInverse.IsSymm :=
    (Matrix.posSemidef_covariancePseudoInverse G).isHermitian.isSymm
  let w : Fin n → ℝ := G.covariancePseudoInverse *ᵥ fun i ↦ K (x i) t
  rw [gpKrigingCov_def, gpKrigingCov_def]
  have hleft : (fun i ↦ K s (Fin.snoc (α := fun _ ↦ T) x t i)) =
      Sum.elim (fun i ↦ K s (x i)) (fun _ : Unit ↦ K s t) ∘ (finSnocEquiv n).symm := by
    ext i; induction i using Fin.lastCases <;> simp [finSnocEquiv]
  have hright : (fun j ↦ K (Fin.snoc (α := fun _ ↦ T) x t j) u) =
      Sum.elim (fun j ↦ K (x j) u) (fun _ : Unit ↦ K t u) ∘ (finSnocEquiv n).symm := by
    ext j; induction j using Fin.lastCases <;> simp [finSnocEquiv]
  rw [hleft, hright, gpKrigingSnoc_quad_of_pos hK x t hpos
    (fun i ↦ K s (x i)) (fun j ↦ K (x j) u) (K s t) (K t u)]
  have hst : (fun i ↦ K s (x i)) ⬝ᵥ w - K s t = -gpKrigingCov K x s t := by
    rw [gpKrigingCov_def]
    linarith
  have htu : w ⬝ᵥ (fun j ↦ K (x j) u) - K t u = -gpKrigingCov K x t u := by
    rw [gpKrigingCov_def]
    have hwk : w ⬝ᵥ (fun j ↦ K (x j) u) =
        (fun i ↦ K t (x i)) ⬝ᵥ (G.covariancePseudoInverse *ᵥ fun j ↦ K (x j) u) := by
      simp only [w, dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hij : G.covariancePseudoInverse j i = G.covariancePseudoInverse i j :=
        (hGp_symm.apply j i).symm
      rw [hij, hK.symm (x j) t]
      ring
    linarith
  change K s u - ((fun i ↦ K s (x i)) ⬝ᵥ (G.covariancePseudoInverse *ᵥ fun j ↦ K (x j) u) +
      (gpKrigingCov K x t t)⁻¹ * ((fun i ↦ K s (x i)) ⬝ᵥ w - K s t) *
        (w ⬝ᵥ (fun j ↦ K (x j) u) - K t u)) =
    K s u - (fun i ↦ K s (x i)) ⬝ᵥ (G.covariancePseudoInverse *ᵥ fun j ↦ K (x j) u) -
      gpKrigingCov K x s t * gpKrigingCov K x t u / gpKrigingCov K x t t
  rw [hst, htu, div_eq_inv_mul]
  ring

private lemma gpKrigingCov_snoc_of_zero {n : ℕ} {K : T → T → ℝ} (hK : IsCovarianceKernel K)
    (x : Fin n → T) (t s u : T) (hzero : gpKrigingCov K x t t = 0) :
    gpKrigingCov K (Fin.snoc x t) s u = gpKrigingCov K x s u := by
  obtain ⟨φ, W, hW_eq, hinner, _, hcov_snoc⟩ :=
    gpKrigingCov_eq_inner_starProjection hK (fun i : Fin 2 ↦ if i = 0 then s else u) (Fin.snoc x t)
  let W_x : Submodule ℝ (EuclideanSpace ℝ (Fin 2 ⊕ Fin (n + 1))) :=
    Submodule.span ℝ (Set.range fun i : Fin n ↦ φ (Sum.inr i.castSucc))
  have hWx_le : W_x ≤ W := by
    rw [hW_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨i.castSucc, rfl⟩
  let G := kernelGramMatrix K x
  let w_t : EuclideanSpace ℝ (Fin 2 ⊕ Fin (n + 1)) :=
    ∑ i : Fin n, (G.covariancePseudoInverse *ᵥ fun j ↦ K t (x j)) i • φ (Sum.inr i.castSucc)
  have hwt_mem : w_t ∈ W_x :=
    Submodule.sum_mem W_x fun i _ ↦ Submodule.smul_mem W_x _ (Submodule.subset_span ⟨i, rfl⟩)
  have hwt_orth : φ (Sum.inr (Fin.last n)) - w_t ∈ W_xᗮ := by
    rw [Submodule.mem_orthogonal']
    intro v hv
    dsimp only [W_x] at hv
    rw [Submodule.mem_span_range_iff_exists_fun] at hv
    rcases hv with ⟨c, rfl⟩
    rw [inner_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [real_inner_smul_right, inner_sub_left, sum_inner,
      hinner (Sum.inr (Fin.last n)) (Sum.inr j.castSucc),
      Sum.elim_inr, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc]
    have h0 := congrFun (kernelGramMatrix_mulVec_covariancePseudoInverse hK x t) j
    simp only [Matrix.mulVec, kernelGramMatrix_apply, dotProduct] at h0
    have hsum : ∑ i : Fin n,
        ⟪(G.covariancePseudoInverse *ᵥ fun l ↦ K t (x l)) i • φ (Sum.inr i.castSucc),
          φ (Sum.inr j.castSucc)⟫ = K t (x j) := by
      simp only [real_inner_smul_left, hinner (Sum.inr _) (Sum.inr _), Sum.elim_inr,
        Fin.snoc_castSucc]
      convert h0 using 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hK.symm (x j) (x i), mul_comm]
      rfl
    rw [hsum, sub_self, mul_zero]
  have hproj_t : W_x.starProjection (φ (Sum.inr (Fin.last n))) = w_t :=
    Submodule.eq_starProjection_of_mem_orthogonal hwt_mem hwt_orth
  have hnorm_t : ‖W_xᗮ.starProjection (φ (Sum.inr (Fin.last n)))‖ ^ 2 = 0 := by
    rw [Submodule.starProjection_orthogonal_val, hproj_t, ← real_inner_self_eq_norm_sq]
    have horth : ⟪w_t, φ (Sum.inr (Fin.last n)) - w_t⟫ = 0 :=
      (W_x.mem_orthogonal _).1 hwt_orth w_t hwt_mem
    calc
      ⟪φ (Sum.inr (Fin.last n)) - w_t, φ (Sum.inr (Fin.last n)) - w_t⟫
        = ⟪φ (Sum.inr (Fin.last n)), φ (Sum.inr (Fin.last n))⟫ -
            ⟪φ (Sum.inr (Fin.last n)), w_t⟫ := by
          rw [inner_sub_left, horth, sub_zero, inner_sub_right]
      _ = gpKrigingCov K x t t := by
          rw [inner_sum, hinner (Sum.inr (Fin.last n)) (Sum.inr (Fin.last n)), Sum.elim_inr,
            Fin.snoc_last, gpKrigingCov_def]
          congr 1
          dsimp only [G]
          simp only [real_inner_smul_right, hinner (Sum.inr (Fin.last n)) (Sum.inr _),
            Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc, dotProduct, Matrix.mulVec]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hK.symm t (x j)]
          ring
      _ = 0 := hzero
  have hvt_mem : φ (Sum.inr (Fin.last n)) ∈ W_x := by
    have h0 : W_xᗮ.starProjection (φ (Sum.inr (Fin.last n))) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_t)
    rw [Submodule.starProjection_orthogonal_val, sub_eq_zero] at h0
    rw [h0]
    exact Submodule.coe_mem _
  have hW_eq_Wx : W = W_x := by
    refine le_antisymm ?_ hWx_le
    rw [hW_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    induction j using Fin.lastCases with
    | last => simpa using hvt_mem
    | cast i => exact Submodule.subset_span ⟨i, rfl⟩
  have hcov_x : ⟪W_xᗮ.starProjection (φ (Sum.inl 0)),
      W_xᗮ.starProjection (φ (Sum.inl 1))⟫ = gpKrigingCov K x s u := by
    let w_u : EuclideanSpace ℝ (Fin 2 ⊕ Fin (n + 1)) :=
      ∑ i : Fin n, (G.covariancePseudoInverse *ᵥ fun j ↦ K u (x j)) i • φ (Sum.inr i.castSucc)
    have hwu_orth : φ (Sum.inl 1) - w_u ∈ W_xᗮ := by
      rw [Submodule.mem_orthogonal']
      intro v hv
      dsimp only [W_x] at hv
      rw [Submodule.mem_span_range_iff_exists_fun] at hv
      rcases hv with ⟨c, rfl⟩
      rw [inner_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [real_inner_smul_right, inner_sub_left, sum_inner,
        hinner (Sum.inl 1) (Sum.inr j.castSucc), Sum.elim_inl, Sum.elim_inr, Fin.snoc_castSucc]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
      have h0 := congrFun (kernelGramMatrix_mulVec_covariancePseudoInverse hK x u) j
      simp only [Matrix.mulVec, kernelGramMatrix_apply, dotProduct] at h0
      have hsum : ∑ i : Fin n,
          ⟪(G.covariancePseudoInverse *ᵥ fun l ↦ K u (x l)) i • φ (Sum.inr i.castSucc),
            φ (Sum.inr j.castSucc)⟫ = K u (x j) := by
        simp only [real_inner_smul_left, hinner (Sum.inr _) (Sum.inr _), Sum.elim_inr,
          Fin.snoc_castSucc]
        convert h0 using 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hK.symm (x j) (x i), mul_comm]
        rfl
      rw [hsum, sub_self, mul_zero]
    have hpu : W_x.starProjection (φ (Sum.inl 1)) = w_u :=
      Submodule.eq_starProjection_of_mem_orthogonal
        (Submodule.sum_mem W_x fun i _ ↦ Submodule.smul_mem W_x _ (Submodule.subset_span ⟨i, rfl⟩))
        hwu_orth
    rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_orthogonal_val]
    have horth : ⟪W_x.starProjection (φ (Sum.inl 0)),
        φ (Sum.inl 1) - W_x.starProjection (φ (Sum.inl 1))⟫ = 0 :=
      (W_x.mem_orthogonal _).1 (W_x.sub_starProjection_mem_orthogonal _) _ (Submodule.coe_mem _)
    calc
      ⟪φ (Sum.inl 0) - W_x.starProjection (φ (Sum.inl 0)),
          φ (Sum.inl 1) - W_x.starProjection (φ (Sum.inl 1))⟫
        = ⟪φ (Sum.inl 0), φ (Sum.inl 1)⟫ -
            ⟪φ (Sum.inl 0), W_x.starProjection (φ (Sum.inl 1))⟫ := by
          rw [inner_sub_left, horth, sub_zero, inner_sub_right]
      _ = gpKrigingCov K x s u := by
          rw [hpu, inner_sum, hinner (Sum.inl 0) (Sum.inl 1), Sum.elim_inl]
          simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, real_inner_smul_right,
            hinner (Sum.inl 0) (Sum.inr _), Sum.elim_inl, Sum.elim_inr, Fin.snoc_castSucc,
            gpKrigingCov_def, dotProduct, Matrix.mulVec]
          congr 1
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hK.symm u (x j)]
          ring
  have h01 := hcov_snoc 0 1
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq] at h01
  rw [← h01, hW_eq_Wx, hcov_x]

/-- **1-step rank-1 kriging covariance update**: conditioning on `Fin.snoc x t` updates
`gpKrigingCov` by the Schur-complement rank-1 downdate
`gpKrigingCov K x s u - (gpKrigingCov K x s t * gpKrigingCov K x t u) / gpKrigingCov K x t t`
(under Lean's `a / 0 = 0` division convention). -/
theorem gpKrigingCov_snoc {n : ℕ} {K : T → T → ℝ} (hK : IsCovarianceKernel K)
    (x : Fin n → T) (t s u : T) :
    gpKrigingCov K (Fin.snoc x t) s u =
      gpKrigingCov K x s u -
        (gpKrigingCov K x s t * gpKrigingCov K x t u) / gpKrigingCov K x t t := by
  by_cases h0 : gpKrigingCov K x t t = 0
  · simp [h0, gpKrigingCov_snoc_of_zero hK x t s u h0]
  · exact gpKrigingCov_snoc_of_pos hK x t s u h0

private lemma gpKrigingMean_snoc_of_pos {n : ℕ} (m : T → ℝ) {K : T → T → ℝ}
    (hK : IsCovarianceKernel K) (x : Fin n → T) (t : T) (y : Fin n → ℝ) (y_new : ℝ)
    (hpos : gpKrigingCov K x t t ≠ 0) (s : T) :
    gpKrigingMean m K (Fin.snoc x t) (Fin.snoc y y_new) s =
      gpKrigingMean m K x y s +
        (gpKrigingCov K x s t / gpKrigingCov K x t t) * (y_new - gpKrigingMean m K x y t) := by
  let G := kernelGramMatrix K x
  have hGp_symm : G.covariancePseudoInverse.IsSymm :=
    (Matrix.posSemidef_covariancePseudoInverse G).isHermitian.isSymm
  let w : Fin n → ℝ := G.covariancePseudoInverse *ᵥ fun i ↦ K (x i) t
  rw [gpKrigingMean_def, gpKrigingMean_def]
  have hleft : (fun i ↦ K s (Fin.snoc (α := fun _ ↦ T) x t i)) =
      Sum.elim (fun i ↦ K s (x i)) (fun _ : Unit ↦ K s t) ∘ (finSnocEquiv n).symm := by
    ext i; induction i using Fin.lastCases <;> simp [finSnocEquiv]
  have hright : (fun i ↦ Fin.snoc (α := fun _ ↦ ℝ) y y_new i -
      m (Fin.snoc (α := fun _ ↦ T) x t i)) =
      Sum.elim (fun i ↦ y i - m (x i)) (fun _ : Unit ↦ y_new - m t) ∘ (finSnocEquiv n).symm := by
    ext i; induction i using Fin.lastCases <;> simp [finSnocEquiv]
  rw [hleft, hright, gpKrigingSnoc_quad_of_pos hK x t hpos
    (fun i ↦ K s (x i)) (fun i ↦ y i - m (x i)) (K s t) (y_new - m t)]
  have hst : (fun i ↦ K s (x i)) ⬝ᵥ w - K s t = -gpKrigingCov K x s t := by
    rw [gpKrigingCov_def]
    linarith
  have hmt : w ⬝ᵥ (fun i ↦ y i - m (x i)) - (y_new - m t) = -(y_new - gpKrigingMean m K x y t) := by
    rw [gpKrigingMean_def]
    have hkw : w ⬝ᵥ (fun i ↦ y i - m (x i)) =
        (fun i ↦ K t (x i)) ⬝ᵥ (G.covariancePseudoInverse *ᵥ fun i ↦ y i - m (x i)) := by
      simp only [w, dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hij : G.covariancePseudoInverse j i = G.covariancePseudoInverse i j :=
        (hGp_symm.apply j i).symm
      rw [hij, hK.symm (x j) t]
      ring
    linarith
  change m s + ((fun i ↦ K s (x i)) ⬝ᵥ (G.covariancePseudoInverse *ᵥ fun i ↦ y i - m (x i)) +
      (gpKrigingCov K x t t)⁻¹ * ((fun i ↦ K s (x i)) ⬝ᵥ w - K s t) *
        (w ⬝ᵥ (fun i ↦ y i - m (x i)) - (y_new - m t))) =
    m s + (fun i ↦ K s (x i)) ⬝ᵥ (G.covariancePseudoInverse *ᵥ fun i ↦ y i - m (x i)) +
      gpKrigingCov K x s t / gpKrigingCov K x t t * (y_new - gpKrigingMean m K x y t)
  rw [hst, hmt, div_eq_inv_mul]
  ring

private lemma gpKrigingMean_snoc_of_zero {n : ℕ} (m : T → ℝ) {K : T → T → ℝ}
    (hK : IsCovarianceKernel K) (x : Fin n → T) (t : T) (y : Fin n → ℝ) (y_new : ℝ)
    (hzero : gpKrigingCov K x t t = 0) (hy : y_new = gpKrigingMean m K x y t) (s : T) :
    gpKrigingMean m K (Fin.snoc x t) (Fin.snoc y y_new) s = gpKrigingMean m K x y s := by
  let G := kernelGramMatrix K x
  have hG_psd : G.PosSemidef := hK.posSemidef_kernelGramMatrix x
  have hG_symm : G.IsSymm := hK.isSymm_kernelGramMatrix x
  have hGp_symm : G.covariancePseudoInverse.IsSymm :=
    (Matrix.posSemidef_covariancePseudoInverse G).isHermitian.isSymm
  let k : Fin n → ℝ := fun i ↦ K (x i) t
  let w : Fin n → ℝ := G.covariancePseudoInverse *ᵥ k
  have hGk : G *ᵥ w = k := by
    have hk_eq : (fun i ↦ K t (x i)) = k := funext fun i ↦ hK.symm t (x i)
    simpa [G, w, k, hk_eq] using kernelGramMatrix_mulVec_covariancePseudoInverse hK x t
  let u : Fin n → ℝ := G.covariancePseudoInverse *ᵥ fun j ↦ K s (x j)
  have hGu : G *ᵥ u = fun i ↦ K s (x i) :=
    kernelGramMatrix_mulVec_covariancePseudoInverse hK x s
  let B := Matrix.fromBlocks G (Matrix.replicateCol Unit k)
    (Matrix.replicateRow Unit k) (Matrix.of fun _ _ ↦ K t t)
  have hB_eq : B = (kernelGramMatrix K (Fin.snoc x t)).submatrix
      (finSnocEquiv n) (finSnocEquiv n) := by
    rw [kernelGramMatrix_snoc_submatrix]
    have hrow : Matrix.replicateRow Unit (fun j ↦ K t (x j)) = Matrix.replicateRow Unit k := by
      ext _ j; exact hK.symm t (x j)
    rw [hrow]
  have hB_psd : B.PosSemidef := snoc_block_posSemidef hK x t
  let r : Fin n → ℝ := fun i ↦ y i - m (x i)
  let v : Fin n → ℝ := G.covariancePseudoInverse *ᵥ r
  let r_perp : Fin n → ℝ := r - G *ᵥ v
  have hG_mulVec_cancel : ∀ z : Fin n → ℝ,
      G *ᵥ (G.covariancePseudoInverse *ᵥ (G *ᵥ z)) = G *ᵥ z := by
    intro z
    rw [Matrix.mulVec_mulVec (G *ᵥ z) G G.covariancePseudoInverse,
      Matrix.mulVec_mulVec z (G * G.covariancePseudoInverse) G,
      Matrix.mul_covariancePseudoInverse_mul hG_psd]
  have hst0 : gpKrigingCov K x s t = 0 := by
    have hcs := gpKrigingCov_sq_le_mul_diag hK x s t
    rw [hzero, mul_zero] at hcs
    exact abs_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _)))
  have hku : k ⬝ᵥ u = K s t := by
    have h0 := hst0
    rw [gpKrigingCov_def] at h0
    have hdot : k ⬝ᵥ u = (fun i ↦ K s (x i)) ⬝ᵥ
        (G.covariancePseudoInverse *ᵥ fun j ↦ K (x j) t) := by
      simp only [k, u, dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hij : G.covariancePseudoInverse j i = G.covariancePseudoInverse i j :=
        (hGp_symm.apply j i).symm
      rw [hij]
      ring
    linarith
  have hB_elim : ∀ a : Fin n → ℝ,
      B *ᵥ Sum.elim a (fun _ : Unit ↦ 0) = Sum.elim (G *ᵥ a) (fun _ : Unit ↦ k ⬝ᵥ a) := by
    intro a
    ext (i | ⟨⟩)
    · simp only [B, Matrix.fromBlocks_mulVec, Sum.elim_inl]
      have h0 : (Matrix.replicateCol Unit k *ᵥ
          ((Sum.elim a (fun _ : Unit ↦ (0 : ℝ))) ∘ Sum.inr)) = 0 := by
        ext j; simp [Matrix.mulVec]
      rw [h0, Pi.add_apply, Pi.zero_apply, add_zero]
      rfl
    · simp only [B, Matrix.fromBlocks_mulVec, Sum.elim_inr]
      have h0 : (Matrix.of (fun _ _ : Unit ↦ K t t) *ᵥ
          ((Sum.elim a (fun _ : Unit ↦ (0 : ℝ))) ∘ Sum.inr)) = 0 := by
        ext j; simp [Matrix.mulVec]
      rw [h0, Pi.add_apply, Pi.zero_apply, add_zero]
      rfl
  have hkerB : B *ᵥ Sum.elim r_perp (fun _ : Unit ↦ 0) = 0 := by
    have hrperp : G *ᵥ r_perp = 0 := by
      dsimp only [r_perp, v]
      rw [Matrix.mulVec_sub]
      have hcomm : G *ᵥ (G.covariancePseudoInverse *ᵥ r) =
          G.covariancePseudoInverse *ᵥ (G *ᵥ r) := by
        rw [Matrix.mulVec_mulVec r G G.covariancePseudoInverse,
          Matrix.mulVec_mulVec r G.covariancePseudoInverse G,
          (Matrix.commute_covariancePseudoInverse G).eq]
      rw [hcomm, hG_mulVec_cancel r, sub_self]
    rw [hB_elim]
    ext (i | ⟨⟩)
    · simpa using congrFun hrperp i
    · change k ⬝ᵥ r_perp = 0
      rw [← hGk]
      have hGw : (G *ᵥ w) ⬝ᵥ r_perp = w ⬝ᵥ (G *ᵥ r_perp) := by
        have h1 : G *ᵥ w = Gᵀ *ᵥ w := by rw [hG_symm.eq]
        rw [h1, Matrix.mulVec_transpose, dotProduct_mulVec]
      rw [hGw, hrperp, dotProduct_zero]
  have hBp_ker : B.covariancePseudoInverse *ᵥ Sum.elim r_perp (fun _ : Unit ↦ 0) = 0 := by
    have h2 : B.covariancePseudoInverse =
        (B.covariancePseudoInverse * B.covariancePseudoInverse) * B := by
      have h := Matrix.covariancePseudoInverse_mul_self_mul B
      rw [Matrix.mul_assoc, (Matrix.commute_covariancePseudoInverse B).eq, ← Matrix.mul_assoc] at h
      exact h.symm
    rw [h2, ← Matrix.mulVec_mulVec, hkerB, Matrix.mulVec_zero]
  have hobs_decomp : Sum.elim r (fun _ : Unit ↦ y_new - m t) =
      B *ᵥ Sum.elim v (fun _ : Unit ↦ 0) + Sum.elim r_perp (fun _ : Unit ↦ 0) := by
    rw [hB_elim]
    ext (i | ⟨⟩)
    · simp only [Pi.add_apply, Sum.elim_inl, r_perp, Pi.sub_apply]
      ring
    · simp only [Pi.add_apply, Sum.elim_inr, add_zero]
      rw [hy, gpKrigingMean_def]
      have hdot : k ⬝ᵥ v = (fun i ↦ K t (x i)) ⬝ᵥ (G.covariancePseudoInverse *ᵥ r) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change K (x i) t * v i = K t (x i) * v i
        rw [hK.symm (x i) t]
      linarith
  have hs_col : Sum.elim (fun i ↦ K s (x i)) (fun _ : Unit ↦ K s t) =
      B *ᵥ Sum.elim u (fun _ : Unit ↦ 0) := by
    rw [hB_elim]
    ext (i | ⟨⟩)
    · simp [hGu]
    · simp [hku]
  rw [gpKrigingMean_def, gpKrigingMean_def]
  have hleft : (fun i ↦ K s (Fin.snoc (α := fun _ ↦ T) x t i)) =
      Sum.elim (fun i ↦ K s (x i)) (fun _ : Unit ↦ K s t) ∘ (finSnocEquiv n).symm := by
    ext i; induction i using Fin.lastCases <;> simp [finSnocEquiv]
  have hright : (fun i ↦ Fin.snoc (α := fun _ ↦ ℝ) y y_new i -
      m (Fin.snoc (α := fun _ ↦ T) x t i)) =
      Sum.elim r (fun _ : Unit ↦ y_new - m t) ∘ (finSnocEquiv n).symm := by
    ext i; induction i using Fin.lastCases <;> simp [finSnocEquiv, r]
  rw [hleft, hright, dotProduct_snoc_equiv, ← covariancePseudoInverse_submatrix_equiv, ← hB_eq]
  have hcomp : ∀ (a₁ : Fin n → ℝ) (a₀ : ℝ),
      (Sum.elim a₁ (fun _ : Unit ↦ a₀) ∘ (finSnocEquiv n).symm) ∘ finSnocEquiv n =
        Sum.elim a₁ (fun _ : Unit ↦ a₀) := fun a₁ a₀ ↦ by ext i; simp
  rw [hcomp, hcomp, hobs_decomp, Matrix.mulVec_add, hBp_ker, add_zero, hs_col]
  have hB_symm : B.IsSymm := hB_psd.isHermitian.isSymm
  have hpen : (B *ᵥ Sum.elim u (fun _ : Unit ↦ 0)) ⬝ᵥ
      (B.covariancePseudoInverse *ᵥ (B *ᵥ Sum.elim v (fun _ : Unit ↦ 0))) =
      Sum.elim u (fun _ : Unit ↦ 0) ⬝ᵥ (B *ᵥ Sum.elim v (fun _ : Unit ↦ 0)) := by
    have h1 : B *ᵥ Sum.elim u (fun _ : Unit ↦ 0) = Bᵀ *ᵥ Sum.elim u (fun _ : Unit ↦ 0) := by
      rw [hB_symm.eq]
    rw [h1, Matrix.mulVec_transpose, ← dotProduct_mulVec,
      Matrix.mulVec_mulVec (B *ᵥ Sum.elim v (fun _ : Unit ↦ 0)) B B.covariancePseudoInverse,
      Matrix.mulVec_mulVec (Sum.elim v (fun _ : Unit ↦ 0)) (B * B.covariancePseudoInverse) B,
      Matrix.mul_covariancePseudoInverse_mul hB_psd]
  rw [hpen, hB_elim]
  have huv : (Sum.elim u (fun _ : Unit ↦ 0)) ⬝ᵥ Sum.elim (G *ᵥ v) (fun _ : Unit ↦ k ⬝ᵥ v) =
      u ⬝ᵥ (G *ᵥ v) := by
    simp [dotProduct, Fintype.sum_sum_type]
  have hguv : u ⬝ᵥ (G *ᵥ v) = (G *ᵥ u) ⬝ᵥ v := by
    have h1 : G *ᵥ u = Gᵀ *ᵥ u := by rw [hG_symm.eq]
    rw [h1, Matrix.mulVec_transpose, dotProduct_mulVec]
  rw [huv, hguv, hGu]

/-- **1-step rank-1 kriging mean update (sharp zero-variance form)**: when
`gpKrigingCov K x t t = 0 → y_new = gpKrigingMean m K x y t`, conditioning on
`(Fin.snoc x t, Fin.snoc y y_new)` updates `gpKrigingMean` by
`gpKrigingMean m K x y s + (gpKrigingCov K x s t / gpKrigingCov K x t t) *`
`(y_new - gpKrigingMean m K x y t)`. -/
theorem gpKrigingMean_snoc_of_eq {n : ℕ} (m : T → ℝ) {K : T → T → ℝ}
    (hK : IsCovarianceKernel K) (x : Fin n → T) (t : T) (y : Fin n → ℝ) (y_new : ℝ)
    (hcons : gpKrigingCov K x t t = 0 → y_new = gpKrigingMean m K x y t) (s : T) :
    gpKrigingMean m K (Fin.snoc x t) (Fin.snoc y y_new) s =
      gpKrigingMean m K x y s +
        (gpKrigingCov K x s t / gpKrigingCov K x t t) * (y_new - gpKrigingMean m K x y t) := by
  by_cases h0 : gpKrigingCov K x t t = 0
  · simp [h0, gpKrigingMean_snoc_of_zero m hK x t y y_new h0 (hcons h0) s]
  · exact gpKrigingMean_snoc_of_pos m hK x t y y_new h0 s

/-- **1-step rank-1 kriging mean update (consistent observations)**: when
`Fin.snoc y y_new - m ∘ Fin.snoc x t` lies in the column space of
`kernelGramMatrix K (Fin.snoc x t)`, conditioning on `(Fin.snoc x t, Fin.snoc y y_new)` updates
`gpKrigingMean` by `gpKrigingMean m K x y s + (gpKrigingCov K x s t / gpKrigingCov K x t t) *`
`(y_new - gpKrigingMean m K x y t)`. -/
theorem gpKrigingMean_snoc {n : ℕ} (m : T → ℝ) {K : T → T → ℝ}
    (hK : IsCovarianceKernel K) (x : Fin n → T) (t : T) (y : Fin n → ℝ) (y_new : ℝ)
    (hcons : ∃ c : Fin (n + 1) → ℝ,
      Fin.snoc y y_new - m ∘ Fin.snoc x t = kernelGramMatrix K (Fin.snoc x t) *ᵥ c) (s : T) :
    gpKrigingMean m K (Fin.snoc x t) (Fin.snoc y y_new) s =
      gpKrigingMean m K x y s +
        (gpKrigingCov K x s t / gpKrigingCov K x t t) * (y_new - gpKrigingMean m K x y t) := by
  refine gpKrigingMean_snoc_of_eq m hK x t y y_new (fun h0 ↦ ?_) s
  rcases hcons with ⟨c, hc⟩
  let G := kernelGramMatrix K x
  have hGp_symm : G.covariancePseudoInverse.IsSymm :=
    (Matrix.posSemidef_covariancePseudoInverse G).isHermitian.isSymm
  let k : Fin n → ℝ := fun i ↦ K (x i) t
  let w : Fin n → ℝ := G.covariancePseudoInverse *ᵥ k
  have hGk : G *ᵥ w = k := by
    have hk_eq : (fun i ↦ K t (x i)) = k := funext fun i ↦ hK.symm t (x i)
    simpa [G, w, k, hk_eq] using kernelGramMatrix_mulVec_covariancePseudoInverse hK x t
  have hkw : k ⬝ᵥ w = K t t := by
    have h := h0
    rw [gpKrigingCov_def] at h
    have hk_eq : k = fun i ↦ K t (x i) := funext fun i ↦ hK.symm (x i) t
    rw [← hk_eq] at h
    linarith
  let c₁ : Fin n → ℝ := fun i ↦ c i.castSucc
  let c₀ : ℝ := c (Fin.last n)
  have hy_vec : (fun i : Fin n ↦ y i - m (x i)) = G *ᵥ c₁ + c₀ • k := by
    ext i
    have hci := congrFun hc i.castSucc
    simp only [Pi.sub_apply, Function.comp_apply, Fin.snoc_castSucc, Matrix.mulVec,
      kernelGramMatrix_apply, dotProduct] at hci
    rw [Fin.sum_univ_castSucc] at hci
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at hci
    simp only [Pi.add_apply, Matrix.mulVec, G, kernelGramMatrix_apply, Pi.smul_apply, smul_eq_mul,
      k, c₁, c₀, dotProduct]
    linarith
  have hy_new : y_new - m t = k ⬝ᵥ c₁ + c₀ * K t t := by
    have hcn := congrFun hc (Fin.last n)
    simp only [Pi.sub_apply, Function.comp_apply, Fin.snoc_last, Matrix.mulVec,
      kernelGramMatrix_apply, dotProduct] at hcn
    rw [Fin.sum_univ_castSucc] at hcn
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at hcn
    simp only [dotProduct, k, c₁, c₀]
    have hsym : ∑ j : Fin n, K t (x j) * c j.castSucc = ∑ j : Fin n, K (x j) t * c j.castSucc :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hK.symm t (x j)]
    linarith
  rw [gpKrigingMean_def]
  have hdot : (fun i ↦ K t (x i)) ⬝ᵥ (G.covariancePseudoInverse *ᵥ fun i ↦ y i - m (x i)) =
      w ⬝ᵥ (G *ᵥ c₁ + c₀ • k) := by
    rw [← hy_vec]
    simp only [w, dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpull : (∑ i : Fin n, K t (x i) * (G.covariancePseudoInverse i j * (y j - m (x j)))) =
        (∑ i : Fin n, K t (x i) * G.covariancePseudoInverse i j) * (y j - m (x j)) := by
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul]
    rw [hpull]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hij : G.covariancePseudoInverse i j = G.covariancePseudoInverse j i :=
      hGp_symm.apply j i
    rw [hij, hK.symm t (x i), mul_comm]
  have hGT : Gᵀ = G := (hK.isSymm_kernelGramMatrix x).eq
  have hmul : w ⬝ᵥ (G *ᵥ c₁) = k ⬝ᵥ c₁ := by
    have h1 : w ⬝ᵥ (G *ᵥ c₁) = (w ᵥ* G) ⬝ᵥ c₁ := dotProduct_mulVec w G c₁
    have h2 : w ᵥ* G = G *ᵥ w := by rw [← Matrix.vecMul_transpose, hGT]
    rw [h1, h2, hGk]
  rw [hdot, dotProduct_add, dotProduct_smul, hmul, smul_eq_mul, dotProduct_comm w k, hkw, ← hy_new]
  ring

/-- **1-step kriging variance monotonicity**: appending an observation point `t` does not
increase conditional variance `gpKrigingCov K (Fin.snoc x t) s s ≤ gpKrigingCov K x s s`. -/
theorem gpKrigingCov_antitone_snoc {n : ℕ} {K : T → T → ℝ} (hK : IsCovarianceKernel K)
    (x : Fin n → T) (t s : T) :
    gpKrigingCov K (Fin.snoc x t) s s ≤ gpKrigingCov K x s s := by
  rw [gpKrigingCov_snoc hK x t s s, gpKrigingCov_symm hK x t s]
  have hdiv : 0 ≤ (gpKrigingCov K x s t * gpKrigingCov K x s t) / gpKrigingCov K x t t :=
    div_nonneg (mul_self_nonneg _) (gpKrigingCov_nonneg hK x t)
  linarith

/-- **1-step kriging standard deviation monotonicity**: appending an observation point `t` does
not increase conditional standard deviation
`gpKrigingStd K (Fin.snoc x t) s ≤ gpKrigingStd K x s`. -/
theorem gpKrigingStd_antitone_snoc {n : ℕ} {K : T → T → ℝ} (hK : IsCovarianceKernel K)
    (x : Fin n → T) (t s : T) :
    gpKrigingStd K (Fin.snoc x t) s ≤ gpKrigingStd K x s :=
  Real.sqrt_le_sqrt (gpKrigingCov_antitone_snoc hK x t s)

/-- Pulling back conditioning sites along any map `f : ι → κ` does not decrease conditional
variance: `gpKrigingCov K y s s ≤ gpKrigingCov K (y ∘ f) s s`. -/
theorem gpKrigingCov_comp_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {K : T → T → ℝ} (hK : IsCovarianceKernel K) (y : κ → T) (f : ι → κ) (s : T) :
    gpKrigingCov K y s s ≤ gpKrigingCov K (y ∘ f) s s := by
  obtain ⟨φ, W, hW_eq, hinner, _, hcov⟩ :=
    gpKrigingCov_eq_inner_starProjection hK (fun _ : Unit ↦ s) y
  let W_f : Submodule ℝ (EuclideanSpace ℝ (Unit ⊕ κ)) :=
    Submodule.span ℝ (Set.range fun i : ι ↦ φ (Sum.inr (f i)))
  have hWf_le : W_f ≤ W := by
    rw [hW_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨f i, rfl⟩
  have hle_norm : ‖Wᗮ.starProjection (φ (Sum.inl ()))‖ ≤
      ‖W_fᗮ.starProjection (φ (Sum.inl ()))‖ := by
    have hbdd : BddBelow (Set.range fun v : W ↦ ‖φ (Sum.inl ()) - v‖) :=
      ⟨0, fun _ ⟨v, hv⟩ ↦ hv ▸ norm_nonneg _⟩
    have hmin := ciInf_le hbdd
      ⟨W_f.starProjection (φ (Sum.inl ())), hWf_le (Submodule.coe_mem _)⟩
    rw [← W.starProjection_minimal] at hmin
    simpa only [← Submodule.starProjection_orthogonal_val] using hmin
  have hsq : ‖Wᗮ.starProjection (φ (Sum.inl ()))‖ ^ 2 = gpKrigingCov K y s s := by
    rw [← real_inner_self_eq_norm_sq, hcov () ()]
  let Gf := kernelGramMatrix K (y ∘ f)
  let w_f : EuclideanSpace ℝ (Unit ⊕ κ) :=
    ∑ i : ι, (Gf.covariancePseudoInverse *ᵥ fun j ↦ K s (y (f j))) i • φ (Sum.inr (f i))
  have hwf_mem : w_f ∈ W_f :=
    Submodule.sum_mem W_f fun i _ ↦ Submodule.smul_mem W_f _ (Submodule.subset_span ⟨i, rfl⟩)
  have hwf_orth : φ (Sum.inl ()) - w_f ∈ W_fᗮ := by
    rw [Submodule.mem_orthogonal']
    intro v hv
    dsimp only [W_f] at hv
    rw [Submodule.mem_span_range_iff_exists_fun] at hv
    rcases hv with ⟨c, rfl⟩
    rw [inner_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [real_inner_smul_right]
    have hj : ⟪φ (Sum.inl ()) - w_f, φ (Sum.inr (f j))⟫ = 0 := by
      rw [inner_sub_left, sum_inner, hinner (Sum.inl ()) (Sum.inr (f j)), Sum.elim_inl,
        Sum.elim_inr]
      have h0 := congrFun (kernelGramMatrix_mulVec_covariancePseudoInverse hK (y ∘ f) s) j
      simp only [Matrix.mulVec, kernelGramMatrix_apply, Function.comp_apply, dotProduct] at h0
      have hsum : ∑ i : ι, (Gf.covariancePseudoInverse *ᵥ fun l ↦ K s (y (f l))) i *
          ⟪φ (Sum.inr (f i)), φ (Sum.inr (f j))⟫ = K s (y (f j)) := by
        simp only [hinner (Sum.inr _) (Sum.inr _), Sum.elim_inr]
        convert h0 using 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hK.symm (y (f j)) (y (f i)), mul_comm]
        rfl
      simp only [real_inner_smul_left]
      rw [hsum, sub_self]
    rw [hj, mul_zero]
  have hproj_f : W_f.starProjection (φ (Sum.inl ())) = w_f :=
    Submodule.eq_starProjection_of_mem_orthogonal hwf_mem hwf_orth
  have hsq_f : ‖W_fᗮ.starProjection (φ (Sum.inl ()))‖ ^ 2 = gpKrigingCov K (y ∘ f) s s := by
    rw [Submodule.starProjection_orthogonal_val, hproj_f, ← real_inner_self_eq_norm_sq]
    have horth : ⟪w_f, φ (Sum.inl ()) - w_f⟫ = 0 :=
      (W_f.mem_orthogonal _).1 hwf_orth w_f hwf_mem
    calc
      ⟪φ (Sum.inl ()) - w_f, φ (Sum.inl ()) - w_f⟫
        = ⟪φ (Sum.inl ()), φ (Sum.inl ())⟫ - ⟪φ (Sum.inl ()), w_f⟫ := by
          rw [inner_sub_left, horth, sub_zero, inner_sub_right]
      _ = gpKrigingCov K (y ∘ f) s s := by
          rw [inner_sum, hinner (Sum.inl ()) (Sum.inl ()), Sum.elim_inl, gpKrigingCov_def]
          congr 1
          dsimp only [Gf]
          simp only [real_inner_smul_right, hinner (Sum.inl ()) (Sum.inr _), Sum.elim_inl,
            Sum.elim_inr, Function.comp_apply, dotProduct, Matrix.mulVec]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hK.symm s (y (f j))]
          ring
  rw [← hsq, ← hsq_f]
  exact sq_le_sq' (by linarith [norm_nonneg (Wᗮ.starProjection (φ (Sum.inl ())))]) hle_norm

/-- Sequential kriging conditional variance is antitone in the sample horizon `n`:
for `m ≤ n`,
`gpKrigingCov K (fun k : Fin n ↦ z k) s s ≤ gpKrigingCov K (fun k : Fin m ↦ z k) s s`. -/
theorem gpKrigingCov_antitone {K : T → T → ℝ} (hK : IsCovarianceKernel K) (z : ℕ → T) (s : T) :
    Antitone (fun n : ℕ ↦ gpKrigingCov K (fun k : Fin n ↦ z k) s s) :=
  fun _ _ hmn ↦ gpKrigingCov_comp_le hK (fun k ↦ z k.1) (Fin.castLE hmn) s

/-- Sequential kriging conditional standard deviation is antitone in the sample horizon `n`:
for `m ≤ n`, `gpKrigingStd K (fun k : Fin n ↦ z k) s ≤ gpKrigingStd K (fun k : Fin m ↦ z k) s`. -/
theorem gpKrigingStd_antitone {K : T → T → ℝ} (hK : IsCovarianceKernel K) (z : ℕ → T) (s : T) :
    Antitone (fun n : ℕ ↦ gpKrigingStd K (fun k : Fin n ↦ z k) s) :=
  fun _ _ hmn ↦ Real.sqrt_le_sqrt (gpKrigingCov_antitone hK z s hmn)

/-- Exact site interpolation for conditional covariance (left argument): if `s ∈ Set.range x`,
then `gpKrigingCov K x s t = 0` for every `t : T`. -/
theorem gpKrigingCov_eq_zero_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : T → T → ℝ} (hK : IsCovarianceKernel K) (x : ι → T) {s t : T}
    (hs : s ∈ Set.range x) :
    gpKrigingCov K x s t = 0 := by
  rcases hs with ⟨i, rfl⟩
  have hdiag : gpKrigingCov K x (x i) (x i) = 0 := by
    have hle : gpKrigingCov K x (x i) (x i) ≤
        gpKrigingCov K (x ∘ fun _ : Unit ↦ i) (x i) (x i) :=
      gpKrigingCov_comp_le hK x (fun _ : Unit ↦ i) (x i)
    have h1 : gpKrigingCov K (x ∘ fun _ : Unit ↦ i) (x i) (x i) = 0 := by
      have hmul := congrFun (kernelGramMatrix_mulVec_covariancePseudoInverse hK
        (x ∘ fun _ : Unit ↦ i) (x i)) ()
      simp only [Matrix.mulVec, kernelGramMatrix_apply, Function.comp_apply] at hmul
      have hdot : (fun _ : Unit ↦ K (x i) (x i)) ⬝ᵥ
          ((kernelGramMatrix K (x ∘ fun _ : Unit ↦ i)).covariancePseudoInverse *ᵥ
            fun _ : Unit ↦ K (x i) (x i)) = K (x i) (x i) := by
        simpa [dotProduct] using hmul
      rw [gpKrigingCov_def]
      convert sub_self (K (x i) (x i)) using 1
      rw [← hdot]
      rfl
    exact le_antisymm (hle.trans_eq h1) (gpKrigingCov_nonneg hK x (x i))
  have hcs := gpKrigingCov_sq_le_mul_diag hK x (x i) t
  rw [hdiag, zero_mul] at hcs
  exact abs_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _)))

/-- Exact site interpolation for conditional covariance (right argument): if `t ∈ Set.range x`,
then `gpKrigingCov K x s t = 0` for every `s : T`. -/
theorem gpKrigingCov_eq_zero_of_mem_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : T → T → ℝ} (hK : IsCovarianceKernel K) (x : ι → T) {s t : T}
    (ht : t ∈ Set.range x) :
    gpKrigingCov K x s t = 0 := by
  rw [gpKrigingCov_symm hK x s t]
  exact gpKrigingCov_eq_zero_of_mem hK x ht

/-- Exact site interpolation for conditional standard deviation: if `s ∈ Set.range x`, then
`gpKrigingStd K x s = 0`. -/
theorem gpKrigingStd_eq_zero_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : T → T → ℝ} (hK : IsCovarianceKernel K) (x : ι → T) {s : T}
    (hs : s ∈ Set.range x) :
    gpKrigingStd K x s = 0 := by
  rw [gpKrigingStd_def, gpKrigingCov_eq_zero_of_mem hK x hs, Real.sqrt_zero]

/-- Exact site interpolation at index `i : ι` for consistent observations: when
`y - m ∘ x = kernelGramMatrix K x *ᵥ c`, `gpKrigingMean m K x y (x i) = y i`. -/
theorem gpKrigingMean_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : T → ℝ) {K : T → T → ℝ} (hK : IsCovarianceKernel K)
    (x : ι → T) (y : ι → ℝ)
    (hcons : ∃ c : ι → ℝ, y - m ∘ x = kernelGramMatrix K x *ᵥ c) (i : ι) :
    gpKrigingMean m K x y (x i) = y i := by
  rcases hcons with ⟨c, hc⟩
  let G := kernelGramMatrix K x
  have hG_psd : G.PosSemidef := hK.posSemidef_kernelGramMatrix x
  have hGT : Gᵀ = G := (hK.isSymm_kernelGramMatrix x).eq
  have hy_eq : (fun j ↦ y j - m (x j)) = G *ᵥ c := hc
  rw [gpKrigingMean_def, hy_eq, Matrix.mulVec_mulVec]
  have hrow : (fun j ↦ K (x i) (x j)) = G *ᵥ Pi.single i 1 := by
    ext j
    simp [G, Matrix.mulVec_single, hK.symm (x i) (x j)]
  have hmul_id : (G *ᵥ Pi.single i 1) ⬝ᵥ ((G.covariancePseudoInverse * G) *ᵥ c) =
      Pi.single i (1 : ℝ) ⬝ᵥ (G *ᵥ c) := by
    have h1 : G *ᵥ Pi.single i (1 : ℝ) = Gᵀ *ᵥ Pi.single i 1 := by rw [hGT]
    rw [h1, Matrix.mulVec_transpose, ← dotProduct_mulVec, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc, Matrix.mul_covariancePseudoInverse_mul hG_psd]
  rw [hrow]
  change m (x i) + (G *ᵥ Pi.single i 1) ⬝ᵥ ((G.covariancePseudoInverse * G) *ᵥ c) = y i
  rw [hmul_id, single_dotProduct, one_mul]
  have hci := congrFun hc i
  simp only [Pi.sub_apply, Function.comp_apply] at hci
  linarith

/-- Exact site interpolation for consistent observations: when
`y - m ∘ x = kernelGramMatrix K x *ᵥ c` and `s ∈ Set.range x`,
`gpKrigingMean m K x y s = y hs.choose`. -/
theorem gpKrigingMean_eq_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : T → ℝ) {K : T → T → ℝ} (hK : IsCovarianceKernel K)
    (x : ι → T) (y : ι → ℝ)
    (hcons : ∃ c : ι → ℝ, y - m ∘ x = kernelGramMatrix K x *ᵥ c)
    {s : T} (hs : s ∈ Set.range x) :
    gpKrigingMean m K x y s = y hs.choose := by
  have h := gpKrigingMean_self m hK x y hcons hs.choose
  rwa [hs.choose_spec] at h

/-- Exact site interpolation when `(kernelGramMatrix K x).PosDef`: for any observations `y : ι → ℝ`
and `s ∈ Set.range x`, `gpKrigingMean m K x y s = y hs.choose`. -/
theorem gpKrigingMean_eq_of_mem_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : T → ℝ) {K : T → T → ℝ} (hK : IsCovarianceKernel K)
    (x : ι → T) (hpd : (kernelGramMatrix K x).PosDef) (y : ι → ℝ)
    {s : T} (hs : s ∈ Set.range x) :
    gpKrigingMean m K x y s = y hs.choose := by
  refine gpKrigingMean_eq_of_mem m hK x y ⟨(kernelGramMatrix K x)⁻¹ *ᵥ (y - m ∘ x), ?_⟩ hs
  have hdet : IsUnit (kernelGramMatrix K x).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

end RecursiveUpdates

end ProbabilityTheory
