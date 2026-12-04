module

public import PaperLib.LinearAlgebra.TensorProduct.TuckerOperator
public import PaperLib.LinearAlgebra.Matrix.MatrixSpectral

/-!
# Multilinear Spectral Contraction Bounds, Tensor Mahalanobis Metrics, and Graph Laplacians

This module develops multilinear Frobenius-spectral contraction bounds for heterogeneous rectangular
matrix families, tensor Mahalanobis transforms and distances with Euclidean recovery and Lipschitz
perturbation stability, symmetric real graph Laplacian quadratic/trace forms, Kronecker-lifted
Laplacian positivity, and smooth matrix congruence actions inside `namespace PaperLib.Matrix`.

## Main declarations

* `PaperLib.Matrix.IsOrthonormalCols.maxSingularValue_le_one`,
  `PaperLib.Matrix.maxSingularValue_submatrix_equiv`,
  `PaperLib.Matrix.sq_frobeniusNorm_multilinearContract_le`,
  `PaperLib.Matrix.frobeniusNorm_multilinearContract_le`,
  `PaperLib.Matrix.frobeniusNorm_multilinearContract_le_l2OpNorm`,
  `PaperLib.Matrix.frobeniusNorm_modeEndo_le`, `PaperLib.Matrix.frobeniusNorm_modeProd_le`,
  `PaperLib.Matrix.frobeniusNorm_seqModeProd_le`, `PaperLib.Matrix.multilinearContract_injective`.
* `PaperLib.Matrix.tensorMahalanobisDist`, `PaperLib.Matrix.tensorMahalanobisSq`,
  `PaperLib.Matrix.tensorMahalanobisDist_of_isOrthonormalCols`,
  `PaperLib.Matrix.tensorMahalanobisDist_of_mem_orthogonalGroup`,
  `PaperLib.Matrix.tensorMahalanobisDist_eq_zero_iff_of_injective`,
  `PaperLib.Matrix.tensorMahalanobisDist_eq_zero_iff_of_isUnit_det`,
  `PaperLib.Matrix.abs_tensorMahalanobisSq_sub_le`,
  `PaperLib.Matrix.lipschitzWith_tensorMahalanobisDist`,
  `PaperLib.Matrix.lipschitzOnWith_tensorMahalanobisSq_closedBall`,
  `PaperLib.Matrix.lipschitzOnWith_tensorMahalanobisSq_of_bounded`,
  `PaperLib.Matrix.locallyLipschitz_tensorMahalanobisSq`.
* `PaperLib.Matrix.weightedGraphLaplacian`,
  `PaperLib.Matrix.trace_transpose_mul_weightedGraphLaplacian_mul`,
  `PaperLib.Matrix.posSemidef_weightedGraphLaplacian_of_nonneg`,
  `PaperLib.Matrix.trace_modeKronOp`,
  `PaperLib.Matrix.posSemidef_modeKronOp_weightedGraphLaplacian`,
  `PaperLib.Matrix.trace_transpose_mul_modeKronOp_weightedGraphLaplacian_nonneg`,
  `PaperLib.Matrix.trace_transpose_modeKronOp_mul_modeKronOp_weightedGraphLaplacian`,
  `PaperLib.Matrix.congrAction`, `PaperLib.Matrix.PosSemidef.congrAction`,
  `PaperLib.Matrix.PosSemidef.trace_congrAction_nonneg`,
  `PaperLib.Matrix.contDiff_trace_congrAction`,
  `PaperLib.Matrix.contDiff_sq_frobeniusNorm_multilinearContract`.
* `PaperLib.Matrix.orthogonal_vs_diag_tensorMahalanobisDist_fin_two`,
  `PaperLib.Matrix.abs_tensorMahalanobisSq_sub_eq_fin_two`,
  `PaperLib.Matrix.trace_transpose_mul_weightedGraphLaplacian_mul_fin_two`,
  `PaperLib.Matrix.exists_not_posSemidef_weightedGraphLaplacian_fin_two`.
-/

public section

open scoped InnerProductSpace NNReal

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Multilinear spectral-norm inequality and injectivity transfer -/

section SpectralContraction

private lemma isOrthonormalCols_norm_toEuclideanLin {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {Q : Matrix m n ℝ} (hQ : Q.IsOrthonormalCols) (v : EuclideanSpace ℝ n) :
    ‖Q.toEuclideanLin v‖ = ‖v‖ := by
  have hsq : ‖Q.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    have hdot : (∑ i : m, (Q.toEuclideanLin v).ofLp i ^ 2) =
        (Q *ᵥ v.ofLp) ⬝ᵥ (Q *ᵥ v.ofLp) := by simp only [dotProduct, sq]; rfl
    rw [hdot, dotProduct_mulVec, ← Matrix.mulVec_transpose, mulVec_mulVec,
      isOrthonormalCols_iff.mp hQ, one_mulVec]
    simp only [dotProduct, sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- A matrix with orthonormal columns has largest singular value at most `1`. -/
theorem IsOrthonormalCols.maxSingularValue_le_one {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {Q : Matrix m n ℝ} (hQ : Q.IsOrthonormalCols) : maxSingularValue Q ≤ 1 := by
  rw [maxSingularValue_eq_opNorm]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]; exact (isOrthonormalCols_norm_toEuclideanLin hQ v).le

private lemma norm_toEuclideanLin_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (v : EuclideanSpace ℝ n) :
    ‖A.toEuclideanLin v‖ ≤ maxSingularValue A * ‖v‖ := by
  rw [maxSingularValue_eq_opNorm]
  exact (LinearMap.toContinuousLinearMap A.toEuclideanLin).le_opNorm v

/-- Over a nonempty column index type, `Q.IsOrthonormalCols` implies `maxSingularValue Q = 1`. -/
theorem IsOrthonormalCols.maxSingularValue_eq_one {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Nonempty n] {Q : Matrix m n ℝ} (hQ : Q.IsOrthonormalCols) :
    maxSingularValue Q = 1 := by
  refine le_antisymm (IsOrthonormalCols.maxSingularValue_le_one hQ) ?_
  obtain ⟨j₀⟩ := ‹Nonempty n›
  let e : EuclideanSpace ℝ n := EuclideanSpace.single j₀ 1
  have he : ‖e‖ = 1 := by simp [e]
  have hle := norm_toEuclideanLin_le Q e
  rwa [isOrthonormalCols_norm_toEuclideanLin hQ e, he, mul_one] at hle

private lemma maxSingularValue_submatrix_equiv_le {α₁ α₂ β₁ β₂ : Type*}
    [Fintype α₁] [Fintype α₂] [DecidableEq α₂] [Fintype β₁] [Fintype β₂] [DecidableEq β₂]
    (e₁ : α₁ ≃ β₁) (e₂ : α₂ ≃ β₂) (A : Matrix β₁ β₂ ℝ) :
    maxSingularValue (A.submatrix e₁ e₂) ≤ maxSingularValue A := by
  rw [maxSingularValue_eq_opNorm]
  refine ContinuousLinearMap.opNorm_le_bound _ (maxSingularValue_nonneg A) fun v ↦ ?_
  let w : EuclideanSpace ℝ β₂ := WithLp.toLp 2 (fun b ↦ v (e₂.symm b))
  have hw : ‖w‖ = ‖v‖ := by
    have hsq : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact e₂.symm.sum_comp (fun a ↦ ‖v a‖ ^ 2)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hnorm : ‖(A.submatrix e₁ e₂).toEuclideanLin v‖ = ‖A.toEuclideanLin w‖ := by
    have hsq : ‖(A.submatrix e₁ e₂).toEuclideanLin v‖ ^ 2 = ‖A.toEuclideanLin w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← e₁.sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcoord : ((A.submatrix e₁ e₂).toEuclideanLin v).ofLp i =
          (A.toEuclideanLin w).ofLp (e₁ i) := by
        change ∑ j : α₂, A (e₁ i) (e₂ j) * v.ofLp j = ∑ b : β₂, A (e₁ i) b * v.ofLp (e₂.symm b)
        rw [← e₂.sum_comp]; refine Finset.sum_congr rfl fun j _ ↦ by simp
      rw [hcoord]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  simpa [hnorm, hw] using norm_toEuclideanLin_le A w

/-- Reindexing rows and columns of a real matrix by equivalences preserves `maxSingularValue`. -/
theorem maxSingularValue_submatrix_equiv {α₁ α₂ β₁ β₂ : Type*}
    [Fintype α₁] [Fintype α₂] [DecidableEq α₂] [Fintype β₁] [Fintype β₂] [DecidableEq β₂]
    (e₁ : α₁ ≃ β₁) (e₂ : α₂ ≃ β₂) (A : Matrix β₁ β₂ ℝ) :
    maxSingularValue (A.submatrix e₁ e₂) = maxSingularValue A := by
  refine le_antisymm (maxSingularValue_submatrix_equiv_le e₁ e₂ A) ?_
  have heq : (A.submatrix e₁ e₂).submatrix e₁.symm e₂.symm = A := by ext i j; simp
  simpa only [heq] using maxSingularValue_submatrix_equiv_le e₁.symm e₂.symm (A.submatrix e₁ e₂)

private def finConsEquiv {d : ℕ} (Δ : Fin (d + 1) → Type*) :
    Δ 0 × ((j : Fin d) → Δ j.succ) ≃ ((j : Fin (d + 1)) → Δ j) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, fun j ↦ f j.succ)
  left_inv p := by ext <;> simp
  right_inv f := by ext j; cases j using Fin.cases <;> rfl

private def fiberContract {α β γ R : Type*} [Fintype β] [Mul R] [AddCommMonoid R]
    (M : Matrix α β R) (T : β × γ → R) : α × γ → R :=
  fun p ↦ ∑ b : β, M p.1 b * T (b, p.2)

private lemma sum_sq_fiberContract_le {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [Fintype γ] (M : Matrix α β ℝ) (T : β × γ → ℝ) :
    ∑ p : α × γ, fiberContract M T p ^ 2 ≤
      maxSingularValue M ^ 2 * ∑ q : β × γ, T q ^ 2 := by
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  let v : EuclideanSpace ℝ β := WithLp.toLp 2 (fun b ↦ T (b, c))
  have hlhs : ∑ a : α, fiberContract M T (a, c) ^ 2 = ‖M.toEuclideanLin v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have ha : fiberContract M T (a, c) = (M.toEuclideanLin v).ofLp a := rfl
    rw [ha, Real.norm_eq_abs, sq_abs]
  have hrhs : ∑ b : β, T (b, c) ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  rw [hlhs, hrhs, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_le M v) 2

private lemma multilinearContract_fin_succ {d : ℕ} {Θ Ω : Fin (d + 1) → Type*}
    [∀ j, Fintype (Θ j)] {R : Type*} [CommSemiring R]
    (U : (j : Fin (d + 1)) → Matrix (Ω j) (Θ j) R) (G : ((j : Fin (d + 1)) → Θ j) → R)
    (w₀ : Ω 0) (w' : (j : Fin d) → Ω j.succ) :
    multilinearContract U G (Fin.cons w₀ w') =
      multilinearContract (fun j : Fin d ↦ U j.succ)
        (fun θ' ↦ ∑ θ₀ : Θ 0, U 0 w₀ θ₀ * G (Fin.cons θ₀ θ')) w' := by
  rw [multilinearContract_apply, multilinearContract_apply,
    ← (finConsEquiv Θ).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun θ' _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ₀ _ ↦ ?_
  simp only [finConsEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

private lemma sq_frobeniusNorm_multilinearContract_fin_le :
    ∀ {d : ℕ} {Θ Ω : Fin d → Type*} [∀ k, Fintype (Θ k)] [∀ k, DecidableEq (Θ k)]
      [∀ k, Fintype (Ω k)] (U : (k : Fin d) → Matrix (Ω k) (Θ k) ℝ)
      (G : ((k : Fin d) → Θ k) → ℝ),
      frobeniusNorm (multilinearContract U G) ^ 2 ≤
        (∏ k : Fin d, maxSingularValue (U k) ^ 2) * frobeniusNorm G ^ 2
  | 0, Θ, Ω, _, _, _, U, G => by
    have huniqΘ : Unique ((k : Fin 0) → Θ k) :=
      ⟨⟨fun k ↦ Fin.elim0 k⟩, fun f ↦ funext fun k ↦ Fin.elim0 k⟩
    have huniqΩ : Unique ((k : Fin 0) → Ω k) :=
      ⟨⟨fun k ↦ Fin.elim0 k⟩, fun f ↦ funext fun k ↦ Fin.elim0 k⟩
    have heq : frobeniusNorm (multilinearContract U G) ^ 2 = frobeniusNorm G ^ 2 := by
      rw [sq_frobeniusNorm, sq_frobeniusNorm, frobeniusInner_def, frobeniusInner_def,
        Fintype.sum_unique, Fintype.sum_unique, multilinearContract_apply, Fintype.sum_unique,
        Fin.prod_univ_zero, one_mul]
    rw [heq, Fin.prod_univ_zero, one_mul]
  | d + 1, Θ, Ω, _, _, _, U, G => by
    let T : Θ 0 × ((j : Fin d) → Θ j.succ) → ℝ := fun p ↦ G (Fin.cons p.1 p.2)
    let G₁ : Ω 0 × ((j : Fin d) → Θ j.succ) → ℝ := fiberContract (U 0) T
    have hlhs : frobeniusNorm (multilinearContract U G) ^ 2 =
        ∑ w₀ : Ω 0, frobeniusNorm (multilinearContract (fun j : Fin d ↦ U j.succ)
          (fun θ' ↦ G₁ (w₀, θ'))) ^ 2 := by
      rw [sq_frobeniusNorm, frobeniusInner_def, ← (finConsEquiv Ω).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun w₀ _ ↦ ?_
      rw [sq_frobeniusNorm, frobeniusInner_def]
      refine Finset.sum_congr rfl fun w' _ ↦ ?_
      change multilinearContract U G (Fin.cons w₀ w') * multilinearContract U G (Fin.cons w₀ w') = _
      rw [multilinearContract_fin_succ]; rfl
    have hrhs : frobeniusNorm G ^ 2 = ∑ q : Θ 0 × ((j : Fin d) → Θ j.succ), T q ^ 2 := by
      rw [sq_frobeniusNorm, frobeniusInner_def, ← (finConsEquiv Θ).sum_comp]
      exact Finset.sum_congr rfl fun q _ ↦ by simp only [T, finConsEquiv, Equiv.coe_fn_mk, sq]
    rw [hlhs, Fin.prod_univ_succ]
    calc ∑ w₀ : Ω 0, frobeniusNorm (multilinearContract (fun j : Fin d ↦ U j.succ)
            (fun θ' ↦ G₁ (w₀, θ'))) ^ 2
        ≤ ∑ w₀ : Ω 0, (∏ j : Fin d, maxSingularValue (U j.succ) ^ 2) *
            frobeniusNorm (fun θ' ↦ G₁ (w₀, θ')) ^ 2 :=
          Finset.sum_le_sum fun w₀ _ ↦
            sq_frobeniusNorm_multilinearContract_fin_le (fun j ↦ U j.succ) _
      _ = (∏ j : Fin d, maxSingularValue (U j.succ) ^ 2) *
            ∑ p : Ω 0 × ((j : Fin d) → Θ j.succ), G₁ p ^ 2 := by
          rw [← Finset.mul_sum, Fintype.sum_prod_type]
          refine congr_arg (_ * ·) (Finset.sum_congr rfl fun w₀ _ ↦ ?_)
          rw [sq_frobeniusNorm, frobeniusInner_def]
          exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
      _ ≤ (∏ j : Fin d, maxSingularValue (U j.succ) ^ 2) *
            (maxSingularValue (U 0) ^ 2 * ∑ q : Θ 0 × ((j : Fin d) → Θ j.succ), T q ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_sq_fiberContract_le (U 0) T)
            (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
      _ = (maxSingularValue (U 0) ^ 2 * ∏ j : Fin d, maxSingularValue (U j.succ) ^ 2) *
            frobeniusNorm G ^ 2 := by rw [hrhs]; ring

private lemma multilinearContract_permuteModes {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] {Θ Ω : ι → Type*} [∀ k, Fintype (Θ k)] {R : Type*}
    [CommSemiring R] (e : ι' ≃ ι) (U : (k : ι) → Matrix (Ω k) (Θ k) R)
    (G : ((k : ι) → Θ k) → R) :
    permuteModes R e (multilinearContract U G) =
      multilinearContract (fun k' ↦ U (e k')) (permuteModes R e G) := by
  ext w'
  rw [permuteModes_apply, multilinearContract_apply, multilinearContract_apply]
  let piEquiv : ((k' : ι') → Θ (e k')) ≃ ((k : ι) → Θ k) := Equiv.piCongrLeft Θ e
  refine (Fintype.sum_equiv piEquiv _ _ fun θ' ↦ ?_).symm
  have hprod : (∏ k' : ι', U (e k') (w' k') (θ' k')) =
      ∏ k : ι, U k (Equiv.piCongrLeft Ω e w' k) (piEquiv θ' k) :=
    (Finset.prod_congr rfl fun k' _ ↦ by simp [piEquiv, Equiv.piCongrLeft_apply_apply]).trans
      (e.prod_comp fun k ↦ U k (Equiv.piCongrLeft Ω e w' k) (piEquiv θ' k))
  rw [hprod, permuteModes_apply]

/-- **Squared multilinear spectral-norm inequality**: contracting `G` along modes `k : ι` by
heterogeneous rectangular matrices `U k : Matrix (Ω k) (Θ k) ℝ` scales the squared Frobenius norm
by at most `(∏ k, maxSingularValue (U k)) ^ 2`. -/
theorem sq_frobeniusNorm_multilinearContract_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ Ω : ι → Type*} [∀ k, Fintype (Θ k)] [∀ k, DecidableEq (Θ k)] [∀ k, Fintype (Ω k)]
    (U : (k : ι) → Matrix (Ω k) (Θ k) ℝ) (G : ((k : ι) → Θ k) → ℝ) :
    frobeniusNorm (multilinearContract U G) ^ 2 ≤
      (∏ k : ι, maxSingularValue (U k)) ^ 2 * frobeniusNorm G ^ 2 := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  rw [← frobeniusNorm_permuteModes e (multilinearContract U G),
    ← frobeniusNorm_permuteModes e G, multilinearContract_permuteModes, ← Finset.prod_pow,
    ← e.prod_comp (fun k ↦ maxSingularValue (U k) ^ 2)]
  exact sq_frobeniusNorm_multilinearContract_fin_le (fun j ↦ U (e j)) (permuteModes ℝ e G)

/-- **Multilinear spectral-norm inequality**: for heterogeneous rectangular real matrices
`U : (k : ι) → Matrix (Ω k) (Θ k) ℝ` and `G : ((k : ι) → Θ k) → ℝ`,
`frobeniusNorm (multilinearContract U G) ≤ (∏ k, maxSingularValue (U k)) * frobeniusNorm G`. -/
theorem frobeniusNorm_multilinearContract_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ Ω : ι → Type*} [∀ k, Fintype (Θ k)] [∀ k, DecidableEq (Θ k)] [∀ k, Fintype (Ω k)]
    (U : (k : ι) → Matrix (Ω k) (Θ k) ℝ) (G : ((k : ι) → Θ k) → ℝ) :
    frobeniusNorm (multilinearContract U G) ≤
      (∏ k : ι, maxSingularValue (U k)) * frobeniusNorm G := by
  have hprod : 0 ≤ ∏ k : ι, maxSingularValue (U k) :=
    Finset.prod_nonneg fun k _ ↦ maxSingularValue_nonneg (U k)
  rw [← sq_le_sq₀ (frobeniusNorm_nonneg _) (mul_nonneg hprod (frobeniusNorm_nonneg G)), mul_pow]
  exact sq_frobeniusNorm_multilinearContract_le U G

open scoped Matrix.Norms.L2Operator in
/-- Squared multilinear spectral-norm inequality with `Matrix.Norms.L2Operator` norms `‖U k‖`. -/
theorem sq_frobeniusNorm_multilinearContract_le_l2OpNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ Ω : ι → Type*} [∀ k, Fintype (Θ k)] [∀ k, DecidableEq (Θ k)] [∀ k, Fintype (Ω k)]
    (U : (k : ι) → Matrix (Ω k) (Θ k) ℝ) (G : ((k : ι) → Θ k) → ℝ) :
    frobeniusNorm (multilinearContract U G) ^ 2 ≤ (∏ k : ι, ‖U k‖) ^ 2 * frobeniusNorm G ^ 2 := by
  simpa only [maxSingularValue_eq_l2OpNorm] using sq_frobeniusNorm_multilinearContract_le U G

open scoped Matrix.Norms.L2Operator in
/-- Multilinear spectral-norm inequality with `Matrix.Norms.L2Operator` norms `‖U k‖`. -/
theorem frobeniusNorm_multilinearContract_le_l2OpNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ Ω : ι → Type*} [∀ k, Fintype (Θ k)] [∀ k, DecidableEq (Θ k)] [∀ k, Fintype (Ω k)]
    (U : (k : ι) → Matrix (Ω k) (Θ k) ℝ) (G : ((k : ι) → Θ k) → ℝ) :
    frobeniusNorm (multilinearContract U G) ≤ (∏ k : ι, ‖U k‖) * frobeniusNorm G := by
  simpa only [maxSingularValue_eq_l2OpNorm] using frobeniusNorm_multilinearContract_le U G

private lemma maxSingularValue_one_le {α : Type*} [Fintype α] [DecidableEq α] :
    maxSingularValue (1 : Matrix α α ℝ) ≤ 1 := by
  open scoped Matrix.Norms.L2Operator in
  rw [maxSingularValue_eq_l2OpNorm]; exact l2_opNorm_one_le

/-- Single-mode square endomorphism spectral bound:
`frobeniusNorm (modeEndo k P X) ≤ maxSingularValue P * frobeniusNorm X`. -/
theorem frobeniusNorm_modeEndo_le {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ k, Fintype (Ω k)] [∀ k, DecidableEq (Ω k)] (k : ι)
    (P : Matrix (Ω k) (Ω k) ℝ) (X : ((d : ι) → Ω d) → ℝ) :
    frobeniusNorm (modeEndo k P X) ≤ maxSingularValue P * frobeniusNorm X := by
  rw [modeEndo_def]
  refine (frobeniusNorm_multilinearContract_le (singleModeEndo k P) X).trans ?_
  have hprod : (∏ d : ι, maxSingularValue (singleModeEndo k P d)) ≤ maxSingularValue P := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), singleModeEndo_same]
    refine mul_le_of_le_one_right (maxSingularValue_nonneg P)
      (Finset.prod_le_one₀ (fun d _ ↦ maxSingularValue_nonneg _) fun d hd ↦ ?_)
    rw [singleModeEndo_ne k P (Finset.ne_of_mem_erase hd)]
    exact maxSingularValue_one_le
  exact mul_le_mul_of_nonneg_right hprod (frobeniusNorm_nonneg X)

private lemma frobeniusNorm_castDimTensor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n₁ n₂ : ι → ℕ} (h : n₁ = n₂) (G : ((d : ι) → Fin (n₁ d)) → ℝ) :
    frobeniusNorm (castDimTensor h G) = frobeniusNorm G := by
  rw [frobeniusNorm_def, frobeniusNorm_def, frobeniusInner_def, frobeniusInner_def]
  let e : ((d : ι) → Fin (n₂ d)) ≃ ((d : ι) → Fin (n₁ d)) :=
    Equiv.piCongrRight fun d ↦ finCongr (congr_fun h.symm d)
  have hsum : ∑ i : (d : ι) → Fin (n₂ d), castDimTensor h G i * castDimTensor h G i =
      ∑ j : (d : ι) → Fin (n₁ d), G j * G j :=
    Fintype.sum_equiv e _ _ fun i ↦ by rw [castDimTensor_apply]; rfl
  rw [hsum]

/-- Single-mode rectangular contraction spectral bound for `Matrix.modeProd`:
`frobeniusNorm (modeProd k M G) ≤ maxSingularValue M * frobeniusNorm G`. -/
theorem frobeniusNorm_modeProd_le {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
    (k : ι) {m : ℕ} (M : Matrix (Fin m) (Fin (n k)) ℝ) (G : ((d : ι) → Fin (n d)) → ℝ) :
    frobeniusNorm (modeProd k M G) ≤ maxSingularValue M * frobeniusNorm G := by
  rw [modeProd_def]
  refine (frobeniusNorm_multilinearContract_le (singleModeMatrix n k M) G).trans ?_
  have hsame : maxSingularValue (singleModeMatrix n k M k) = maxSingularValue M := by
    let e₁ : Fin (Function.update n k m k) ≃ Fin m := finCongr (Function.update_self k m n)
    have hsub : singleModeMatrix n k M k = M.submatrix e₁ (Equiv.refl (Fin (n k))) := by
      ext a b; simp [singleModeMatrix_def, e₁]
    rw [hsub]; exact maxSingularValue_submatrix_equiv e₁ (Equiv.refl _) M
  have hne : ∀ d ∈ Finset.univ.erase k, maxSingularValue (singleModeMatrix n k M d) ≤ 1 := by
    intro d hd
    have hdk : d ≠ k := Finset.ne_of_mem_erase hd
    let e₁ : Fin (Function.update n k m d) ≃ Fin (n d) := finCongr (Function.update_of_ne hdk m n)
    have hsub : singleModeMatrix n k M d =
        (1 : Matrix (Fin (n d)) (Fin (n d)) ℝ).submatrix e₁ (Equiv.refl (Fin (n d))) := by
      ext a b; simp [singleModeMatrix_def, hdk, Matrix.one_apply, Fin.ext_iff, e₁]
    rw [hsub, maxSingularValue_submatrix_equiv e₁ (Equiv.refl _) 1]; exact maxSingularValue_one_le
  have hprod : (∏ d : ι, maxSingularValue (singleModeMatrix n k M d)) ≤ maxSingularValue M := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), hsame]
    exact mul_le_of_le_one_right (maxSingularValue_nonneg M)
      (Finset.prod_le_one₀ (fun d _ ↦ maxSingularValue_nonneg _) hne)
  exact mul_le_mul_of_nonneg_right hprod (frobeniusNorm_nonneg G)

/-- Prefix spectral bound for sequential folding `Matrix.seqModeProd` at step `r ≤ d`. -/
theorem frobeniusNorm_seqModeProd_prefix_le {d : ℕ} {n m : Fin d → ℕ}
    (U : (k : Fin d) → Matrix (Fin (m k)) (Fin (n k)) ℝ)
    (G : ((k : Fin d) → Fin (n k)) → ℝ) (r : ℕ) (hr : r ≤ d) :
    frobeniusNorm (seqModeProd U G r hr) ≤
      (∏ k ∈ Finset.univ.filter (fun k : Fin d ↦ k.1 < r), maxSingularValue (U k)) *
        frobeniusNorm G := by
  induction r with
  | zero =>
    rw [seqModeProd_zero, frobeniusNorm_castDimTensor]
    have hfilt : Finset.univ.filter (fun k : Fin d ↦ k.1 < 0) = ∅ := by ext k; simp
    rw [hfilt, Finset.prod_empty, one_mul]
  | succ r ih =>
    rw [seqModeProd_succ, frobeniusNorm_castDimTensor]
    have hsub : maxSingularValue ((U ⟨r, hr⟩).submatrix id
        (Fin.cast (seqModeProdDim_apply_ge n m (Nat.lt_irrefl r)))) =
        maxSingularValue (U ⟨r, hr⟩) :=
      maxSingularValue_submatrix_equiv (Equiv.refl _)
        (finCongr (seqModeProdDim_apply_ge n m (Nat.lt_irrefl r))) (U ⟨r, hr⟩)
    have hfilter : Finset.univ.filter (fun k : Fin d ↦ k.1 < r + 1) =
        insert ⟨r, hr⟩ (Finset.univ.filter (fun k : Fin d ↦ k.1 < r)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]
      omega
    have hnot : (⟨r, hr⟩ : Fin d) ∉ Finset.univ.filter (fun k : Fin d ↦ k.1 < r) := by simp
    calc frobeniusNorm (modeProd ⟨r, hr⟩
            ((U ⟨r, hr⟩).submatrix id (Fin.cast (seqModeProdDim_apply_ge n m (Nat.lt_irrefl r))))
            (seqModeProd U G r (Nat.le_of_succ_le hr)))
        ≤ maxSingularValue ((U ⟨r, hr⟩).submatrix id
            (Fin.cast (seqModeProdDim_apply_ge n m (Nat.lt_irrefl r)))) *
            frobeniusNorm (seqModeProd U G r (Nat.le_of_succ_le hr)) :=
          frobeniusNorm_modeProd_le _ _ _
      _ = maxSingularValue (U ⟨r, hr⟩) *
            frobeniusNorm (seqModeProd U G r (Nat.le_of_succ_le hr)) := by rw [hsub]
      _ ≤ maxSingularValue (U ⟨r, hr⟩) *
            ((∏ k ∈ Finset.univ.filter (fun k : Fin d ↦ k.1 < r), maxSingularValue (U k)) *
              frobeniusNorm G) :=
          mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hr)) (maxSingularValue_nonneg _)
      _ = (∏ k ∈ Finset.univ.filter (fun k : Fin d ↦ k.1 < r + 1), maxSingularValue (U k)) *
            frobeniusNorm G := by rw [hfilter, Finset.prod_insert hnot, mul_assoc]

/-- Complete `d`-mode spectral bound for `Matrix.seqModeProd U G d le_rfl`. -/
theorem frobeniusNorm_seqModeProd_le {d : ℕ} {n m : Fin d → ℕ}
    (U : (k : Fin d) → Matrix (Fin (m k)) (Fin (n k)) ℝ)
    (G : ((k : Fin d) → Fin (n k)) → ℝ) :
    frobeniusNorm (seqModeProd U G d le_rfl) ≤
      (∏ k : Fin d, maxSingularValue (U k)) * frobeniusNorm G := by
  have hall : Finset.univ.filter (fun k : Fin d ↦ k.1 < d) = Finset.univ := by ext k; simp
  simpa only [hall] using frobeniusNorm_seqModeProd_prefix_le U G d le_rfl

private lemma fiberContract_injective {α β γ R : Type*} [Fintype β] [Semiring R]
    {M : Matrix α β R} (hM : Function.Injective M.mulVec) :
    Function.Injective (fiberContract M (γ := γ)) := by
  intro T₁ T₂ hT; ext ⟨b, c⟩
  have hcol : M *ᵥ (fun b' ↦ T₁ (b', c)) = M *ᵥ (fun b' ↦ T₂ (b', c)) := by
    ext a; exact congr_fun hT (a, c)
  exact congr_fun (hM hcol) b

private lemma multilinearContract_fin_injective {R : Type*} [CommSemiring R] :
    ∀ {d : ℕ} {Θ Ω : Fin d → Type*} [∀ k, Fintype (Θ k)]
      {U : (k : Fin d) → Matrix (Ω k) (Θ k) R},
      (∀ k : Fin d, Function.Injective (U k).mulVec) →
      Function.Injective (multilinearContract U)
  | 0, Θ, Ω, _, U, _, G₁, G₂, hG => by
    ext θ
    have h0 := congr_fun hG (fun k ↦ Fin.elim0 k)
    simp only [multilinearContract_apply, Fintype.sum_unique, Fin.prod_univ_zero, one_mul] at h0
    simpa only [show θ = default from Subsingleton.elim _ _] using h0
  | d + 1, Θ, Ω, _, U, hU, G₁, G₂, hG => by
    have hfib : fiberContract (U 0) (fun p ↦ G₁ (Fin.cons p.1 p.2)) =
        fiberContract (U 0) (fun p ↦ G₂ (Fin.cons p.1 p.2)) := by
      ext ⟨w₀, θ'⟩
      have hsub : multilinearContract (fun j : Fin d ↦ U j.succ)
          (fun t' ↦ ∑ θ₀ : Θ 0, U 0 w₀ θ₀ * G₁ (Fin.cons θ₀ t')) =
          multilinearContract (fun j : Fin d ↦ U j.succ)
            (fun t' ↦ ∑ θ₀ : Θ 0, U 0 w₀ θ₀ * G₂ (Fin.cons θ₀ t')) := by
        ext w'; rw [← multilinearContract_fin_succ, ← multilinearContract_fin_succ, hG]
      exact congr_fun (multilinearContract_fin_injective (fun j ↦ hU j.succ) hsub) θ'
    have hT := fiberContract_injective (hU 0) hfib
    ext θ; rw [← (finConsEquiv Θ).apply_symm_apply θ]
    exact congr_fun hT ((finConsEquiv Θ).symm θ)

/-- **Injectivity transfer for `Matrix.multilinearContract`**: over any commutative semiring `R`,
if `(U k).mulVec` is injective in every mode `k`, then `multilinearContract U` is injective. -/
theorem multilinearContract_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ Ω : ι → Type*} [∀ k, Fintype (Θ k)] {R : Type*} [CommSemiring R]
    {U : (k : ι) → Matrix (Ω k) (Θ k) R} (hU : ∀ k : ι, Function.Injective (U k).mulVec) :
    Function.Injective (multilinearContract U) := by
  intro G₁ G₂ hG
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hperm : multilinearContract (fun j ↦ U (e j)) (permuteModes R e G₁) =
      multilinearContract (fun j ↦ U (e j)) (permuteModes R e G₂) := by
    rw [← multilinearContract_permuteModes, ← multilinearContract_permuteModes, hG]
  exact (permuteModes R e).injective (multilinearContract_fin_injective (fun j ↦ hU (e j)) hperm)

end SpectralContraction

/-! ### 2. Tensor Mahalanobis transform, distance, recovery, definiteness, and stability -/

section TensorMahalanobis

section BasicAPI
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ Ω : ι → Type*}
  [∀ k, Fintype (Θ k)] [∀ k, Fintype (Ω k)]

/-- The **tensor Mahalanobis distance** `‖multilinearContract L (X - S)‖_F` between tensors `X`
and `S` induced by factorwise transforms `L k : Matrix (Ω k) (Θ k) ℝ`. -/
@[expose] noncomputable def tensorMahalanobisDist (L : (k : ι) → Matrix (Ω k) (Θ k) ℝ)
    (X S : ((k : ι) → Θ k) → ℝ) : ℝ := frobeniusNorm (multilinearContract L (X - S))

/-- Definitional expansion of `PaperLib.Matrix.tensorMahalanobisDist`. -/
theorem tensorMahalanobisDist_def (L : (k : ι) → Matrix (Ω k) (Θ k) ℝ)
    (X S : ((k : ι) → Θ k) → ℝ) :
    tensorMahalanobisDist L X S = frobeniusNorm (multilinearContract L (X - S)) := rfl

/-- The **squared tensor Mahalanobis distance** `tensorMahalanobisDist L X S ^ 2`. -/
@[expose] noncomputable def tensorMahalanobisSq (L : (k : ι) → Matrix (Ω k) (Θ k) ℝ)
    (X S : ((k : ι) → Θ k) → ℝ) : ℝ := tensorMahalanobisDist L X S ^ 2

/-- Definitional expansion of `PaperLib.Matrix.tensorMahalanobisSq`. -/
theorem tensorMahalanobisSq_def (L : (k : ι) → Matrix (Ω k) (Θ k) ℝ)
    (X S : ((k : ι) → Θ k) → ℝ) :
    tensorMahalanobisSq L X S = tensorMahalanobisDist L X S ^ 2 := rfl

/-- `PaperLib.Matrix.tensorMahalanobisSq` equals `frobeniusNorm (multilinearContract L (X - S)) ^
2`. -/
theorem tensorMahalanobisSq_eq_sq_frobeniusNorm (L : (k : ι) → Matrix (Ω k) (Θ k) ℝ)
    (X S : ((k : ι) → Θ k) → ℝ) :
    tensorMahalanobisSq L X S = frobeniusNorm (multilinearContract L (X - S)) ^ 2 := rfl

/-- `PaperLib.Matrix.tensorMahalanobisSq` expressed as the self Frobenius inner product. -/
theorem tensorMahalanobisSq_eq_frobeniusInner (L : (k : ι) → Matrix (Ω k) (Θ k) ℝ)
    (X S : ((k : ι) → Θ k) → ℝ) :
    tensorMahalanobisSq L X S =
      frobeniusInner (multilinearContract L (X - S)) (multilinearContract L (X - S)) := by
  rw [tensorMahalanobisSq_eq_sq_frobeniusNorm, sq_frobeniusNorm]

/-- Kronecker-quadratic representation of `PaperLib.Matrix.tensorMahalanobisSq`. -/
theorem tensorMahalanobisSq_eq_dotProduct_modeKronOp (L : (k : ι) → Matrix (Ω k) (Θ k) ℝ)
    (X S : ((k : ι) → Θ k) → ℝ) :
    tensorMahalanobisSq L X S =
      (X - S) ⬝ᵥ (modeKronOp (fun k ↦ (L k)ᵀ * L k) *ᵥ (X - S)) := by
  rw [tensorMahalanobisSq_eq_frobeniusInner, frobeniusInner_multilinearContract_left,
    multilinearContract_multilinearContract, modeKronOp_mulVec, frobeniusInner_eq_dotProduct]

/-- Nonnegativity of `PaperLib.Matrix.tensorMahalanobisDist`. -/
theorem tensorMahalanobisDist_nonneg (L : (k : ι) → Matrix (Ω k) (Θ k) ℝ)
    (X S : ((k : ι) → Θ k) → ℝ) : 0 ≤ tensorMahalanobisDist L X S := frobeniusNorm_nonneg _

/-- Nonnegativity of `PaperLib.Matrix.tensorMahalanobisSq`. -/
theorem tensorMahalanobisSq_nonneg (L : (k : ι) → Matrix (Ω k) (Θ k) ℝ)
    (X S : ((k : ι) → Θ k) → ℝ) : 0 ≤ tensorMahalanobisSq L X S := sq_nonneg _

@[simp, grind =] theorem tensorMahalanobisDist_self (L : (k : ι) → Matrix (Ω k) (Θ k) ℝ)
    (X : ((k : ι) → Θ k) → ℝ) : tensorMahalanobisDist L X X = 0 := by
  simp [tensorMahalanobisDist_def]

@[simp, grind =] theorem tensorMahalanobisSq_self (L : (k : ι) → Matrix (Ω k) (Θ k) ℝ)
    (X : ((k : ι) → Θ k) → ℝ) : tensorMahalanobisSq L X X = 0 := by
  simp [tensorMahalanobisSq_def]

/-- Symmetry of `PaperLib.Matrix.tensorMahalanobisDist`: `d_L(X, S) = d_L(S, X)`. -/
theorem tensorMahalanobisDist_symm (L : (k : ι) → Matrix (Ω k) (Θ k) ℝ)
    (X S : ((k : ι) → Θ k) → ℝ) :
    tensorMahalanobisDist L X S = tensorMahalanobisDist L S X := by
  rw [tensorMahalanobisDist_def, tensorMahalanobisDist_def, ← neg_sub S X,
    multilinearContract_neg, frobeniusNorm_neg]

/-- Symmetry of `PaperLib.Matrix.tensorMahalanobisSq`. -/
theorem tensorMahalanobisSq_symm (L : (k : ι) → Matrix (Ω k) (Θ k) ℝ)
    (X S : ((k : ι) → Θ k) → ℝ) :
    tensorMahalanobisSq L X S = tensorMahalanobisSq L S X := by
  rw [tensorMahalanobisSq_def, tensorMahalanobisSq_def, tensorMahalanobisDist_symm]

@[simp, grind =] theorem tensorMahalanobisDist_translate_right
    (L : (k : ι) → Matrix (Ω k) (Θ k) ℝ) (X S A : ((k : ι) → Θ k) → ℝ) :
    tensorMahalanobisDist L (X + A) (S + A) = tensorMahalanobisDist L X S := by
  simp [tensorMahalanobisDist_def, add_sub_add_right_eq_sub]

@[simp, grind =] theorem tensorMahalanobisDist_translate_left
    (L : (k : ι) → Matrix (Ω k) (Θ k) ℝ) (A X S : ((k : ι) → Θ k) → ℝ) :
    tensorMahalanobisDist L (A + X) (A + S) = tensorMahalanobisDist L X S := by
  simp [tensorMahalanobisDist_def, add_sub_add_left_eq_sub]

@[simp, grind =] theorem tensorMahalanobisSq_translate_right
    (L : (k : ι) → Matrix (Ω k) (Θ k) ℝ) (X S A : ((k : ι) → Θ k) → ℝ) :
    tensorMahalanobisSq L (X + A) (S + A) = tensorMahalanobisSq L X S := by
  simp [tensorMahalanobisSq_def]

@[simp, grind =] theorem tensorMahalanobisSq_translate_left
    (L : (k : ι) → Matrix (Ω k) (Θ k) ℝ) (A X S : ((k : ι) → Θ k) → ℝ) :
    tensorMahalanobisSq L (A + X) (A + S) = tensorMahalanobisSq L X S := by
  simp [tensorMahalanobisSq_def]

/-- Absolute scaling homogeneity of `PaperLib.Matrix.tensorMahalanobisDist` in the tensors. -/
theorem tensorMahalanobisDist_smul (L : (k : ι) → Matrix (Ω k) (Θ k) ℝ) (c : ℝ)
    (X S : ((k : ι) → Θ k) → ℝ) :
    tensorMahalanobisDist L (c • X) (c • S) = |c| * tensorMahalanobisDist L X S := by
  rw [tensorMahalanobisDist_def, tensorMahalanobisDist_def, ← smul_sub,
    multilinearContract_smul, frobeniusNorm_smul]

/-- Quadratic scaling homogeneity of `PaperLib.Matrix.tensorMahalanobisSq` in the tensors. -/
theorem tensorMahalanobisSq_smul (L : (k : ι) → Matrix (Ω k) (Θ k) ℝ) (c : ℝ)
    (X S : ((k : ι) → Θ k) → ℝ) :
    tensorMahalanobisSq L (c • X) (c • S) = c ^ 2 * tensorMahalanobisSq L X S := by
  rw [tensorMahalanobisSq_def, tensorMahalanobisDist_smul, mul_pow, sq_abs, tensorMahalanobisSq_def]

/-- Multilinear scaling homogeneity of `PaperLib.Matrix.tensorMahalanobisDist` under mode-matrix
scaling. -/
theorem tensorMahalanobisDist_smul_factor (c : ι → ℝ) (L : (k : ι) → Matrix (Ω k) (Θ k) ℝ)
    (X S : ((k : ι) → Θ k) → ℝ) :
    tensorMahalanobisDist (fun k ↦ c k • L k) X S =
      (∏ k : ι, |c k|) * tensorMahalanobisDist L X S := by
  have hmc : multilinearContract (fun k ↦ c k • L k) (X - S) =
      (∏ k : ι, c k) • multilinearContract L (X - S) := by
    funext w
    simp only [multilinearContract_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
      Pi.smul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun θ _ ↦ by ring
  rw [tensorMahalanobisDist_def, hmc, frobeniusNorm_smul, Finset.abs_prod,
    tensorMahalanobisDist_def]

/-- Triangle inequality for `PaperLib.Matrix.tensorMahalanobisDist`. -/
theorem tensorMahalanobisDist_triangle (L : (k : ι) → Matrix (Ω k) (Θ k) ℝ)
    (X Y Z : ((k : ι) → Θ k) → ℝ) :
    tensorMahalanobisDist L X Z ≤ tensorMahalanobisDist L X Y + tensorMahalanobisDist L Y Z := by
  rw [tensorMahalanobisDist_def, tensorMahalanobisDist_def, tensorMahalanobisDist_def,
    show X - Z = (X - Y) + (Y - Z) by abel, multilinearContract_add]
  exact frobeniusNorm_add_le _ _

/-- Left reverse-triangle inequality for `PaperLib.Matrix.tensorMahalanobisDist`. -/
theorem abs_tensorMahalanobisDist_sub_le (L : (k : ι) → Matrix (Ω k) (Θ k) ℝ)
    (X Y Z : ((k : ι) → Θ k) → ℝ) :
    |tensorMahalanobisDist L X Z - tensorMahalanobisDist L Y Z| ≤
      tensorMahalanobisDist L X Y := by
  rw [abs_sub_le_iff]
  exact ⟨by linarith [tensorMahalanobisDist_triangle L X Y Z],
    by linarith [tensorMahalanobisDist_triangle L Y X Z, tensorMahalanobisDist_symm L X Y]⟩

/-- Right reverse-triangle inequality for `PaperLib.Matrix.tensorMahalanobisDist`. -/
theorem abs_tensorMahalanobisDist_sub_right_le (L : (k : ι) → Matrix (Ω k) (Θ k) ℝ)
    (X Y Z : ((k : ι) → Θ k) → ℝ) :
    |tensorMahalanobisDist L X Y - tensorMahalanobisDist L X Z| ≤
      tensorMahalanobisDist L Y Z := by
  simpa only [tensorMahalanobisDist_symm L X Y, tensorMahalanobisDist_symm L X Z] using
    abs_tensorMahalanobisDist_sub_le L Y Z X

/-- Squaring `PaperLib.Matrix.tensorMahalanobisDist` gives `PaperLib.Matrix.tensorMahalanobisSq`. -/
theorem tensorMahalanobisDist_sq (L : (k : ι) → Matrix (Ω k) (Θ k) ℝ)
    (X S : ((k : ι) → Θ k) → ℝ) : tensorMahalanobisDist L X S ^ 2 = tensorMahalanobisSq L X S := rfl

@[simp, grind =] theorem sqrt_tensorMahalanobisSq (L : (k : ι) → Matrix (Ω k) (Θ k) ℝ)
    (X S : ((k : ι) → Θ k) → ℝ) :
    Real.sqrt (tensorMahalanobisSq L X S) = tensorMahalanobisDist L X S :=
  Real.sqrt_sq (tensorMahalanobisDist_nonneg L X S)

/-- Spectral upper bound on `PaperLib.Matrix.tensorMahalanobisDist` in terms of `frobeniusNorm (X -
S)`. -/
theorem tensorMahalanobisDist_le_frobeniusNorm [∀ k, DecidableEq (Θ k)]
    (L : (k : ι) → Matrix (Ω k) (Θ k) ℝ) (X S : ((k : ι) → Θ k) → ℝ) :
    tensorMahalanobisDist L X S ≤
      (∏ k : ι, maxSingularValue (L k)) * frobeniusNorm (X - S) :=
  frobeniusNorm_multilinearContract_le L (X - S)

/-- Squared spectral upper bound on `PaperLib.Matrix.tensorMahalanobisSq`. -/
theorem tensorMahalanobisSq_le_frobeniusNorm_sq [∀ k, DecidableEq (Θ k)]
    (L : (k : ι) → Matrix (Ω k) (Θ k) ℝ) (X S : ((k : ι) → Θ k) → ℝ) :
    tensorMahalanobisSq L X S ≤
      (∏ k : ι, maxSingularValue (L k)) ^ 2 * frobeniusNorm (X - S) ^ 2 :=
  sq_frobeniusNorm_multilinearContract_le L (X - S)

/-- Definiteness of `PaperLib.Matrix.tensorMahalanobisDist` under modewise `mulVec` injectivity. -/
theorem tensorMahalanobisDist_eq_zero_iff_of_injective
    {L : (k : ι) → Matrix (Ω k) (Θ k) ℝ} (hL : ∀ k : ι, Function.Injective (L k).mulVec)
    (X S : ((k : ι) → Θ k) → ℝ) : tensorMahalanobisDist L X S = 0 ↔ X = S := by
  rw [tensorMahalanobisDist_def, frobeniusNorm_eq_zero]
  refine ⟨fun h ↦ sub_eq_zero.mp (multilinearContract_injective hL ?_), fun h ↦ by subst h; simp⟩
  simpa only [multilinearContract_zero] using h

/-- Definiteness of `PaperLib.Matrix.tensorMahalanobisSq` under modewise `mulVec` injectivity. -/
theorem tensorMahalanobisSq_eq_zero_iff_of_injective
    {L : (k : ι) → Matrix (Ω k) (Θ k) ℝ} (hL : ∀ k : ι, Function.Injective (L k).mulVec)
    (X S : ((k : ι) → Θ k) → ℝ) : tensorMahalanobisSq L X S = 0 ↔ X = S := by
  rw [tensorMahalanobisSq_def, sq_eq_zero_iff, tensorMahalanobisDist_eq_zero_iff_of_injective hL]

/-- Strict positivity of `PaperLib.Matrix.tensorMahalanobisDist` for distinct tensors under
injectivity. -/
theorem tensorMahalanobisDist_pos_iff_of_injective
    {L : (k : ι) → Matrix (Ω k) (Θ k) ℝ} (hL : ∀ k : ι, Function.Injective (L k).mulVec)
    (X S : ((k : ι) → Θ k) → ℝ) : 0 < tensorMahalanobisDist L X S ↔ X ≠ S := by
  rw [lt_iff_le_and_ne, and_iff_right (tensorMahalanobisDist_nonneg L X S), ne_comm, not_iff_not,
    tensorMahalanobisDist_eq_zero_iff_of_injective hL]

end BasicAPI

section EuclideanAndDefiniteness
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ Ω : ι → Type*}
  [∀ k, Fintype (Θ k)] [∀ k, DecidableEq (Θ k)] [∀ k, Fintype (Ω k)]

/-- Euclidean recovery: if every mode matrix `L k` has orthonormal columns, then
`tensorMahalanobisDist L X S = frobeniusNorm (X - S)`. -/
theorem tensorMahalanobisDist_of_isOrthonormalCols {L : (k : ι) → Matrix (Ω k) (Θ k) ℝ}
    (hL : ∀ k : ι, (L k).IsOrthonormalCols) (X S : ((k : ι) → Θ k) → ℝ) :
    tensorMahalanobisDist L X S = frobeniusNorm (X - S) :=
  frobeniusNorm_multilinearContract_of_isOrthonormalCols hL (X - S)

/-- Euclidean recovery for squared distance under orthonormal columns. -/
theorem tensorMahalanobisSq_of_isOrthonormalCols {L : (k : ι) → Matrix (Ω k) (Θ k) ℝ}
    (hL : ∀ k : ι, (L k).IsOrthonormalCols) (X S : ((k : ι) → Θ k) → ℝ) :
    tensorMahalanobisSq L X S = frobeniusNorm (X - S) ^ 2 := by
  rw [tensorMahalanobisSq_def, tensorMahalanobisDist_of_isOrthonormalCols hL]

/-- Euclidean recovery when every square mode factor lies in `Matrix.orthogonalGroup (Θ k) ℝ`. -/
theorem tensorMahalanobisDist_of_mem_orthogonalGroup
    {L : (k : ι) → Matrix (Θ k) (Θ k) ℝ} (hL : ∀ k : ι, L k ∈ Matrix.orthogonalGroup (Θ k) ℝ)
    (X S : ((k : ι) → Θ k) → ℝ) :
    tensorMahalanobisDist L X S = frobeniusNorm (X - S) :=
  tensorMahalanobisDist_of_isOrthonormalCols
    (fun k ↦ isOrthonormalCols_iff.mpr ((Matrix.mem_orthogonalGroup_iff' (Θ k) ℝ).mp (hL k))) X S

/-- Euclidean recovery for squared distance under `Matrix.orthogonalGroup`. -/
theorem tensorMahalanobisSq_of_mem_orthogonalGroup
    {L : (k : ι) → Matrix (Θ k) (Θ k) ℝ} (hL : ∀ k : ι, L k ∈ Matrix.orthogonalGroup (Θ k) ℝ)
    (X S : ((k : ι) → Θ k) → ℝ) :
    tensorMahalanobisSq L X S = frobeniusNorm (X - S) ^ 2 := by
  rw [tensorMahalanobisSq_def, tensorMahalanobisDist_of_mem_orthogonalGroup hL]

@[simp, grind =] theorem tensorMahalanobisDist_one (X S : ((k : ι) → Θ k) → ℝ) :
    tensorMahalanobisDist (fun k ↦ (1 : Matrix (Θ k) (Θ k) ℝ)) X S = frobeniusNorm (X - S) :=
  tensorMahalanobisDist_of_isOrthonormalCols (fun _ ↦ isOrthonormalCols_one) X S

@[simp, grind =] theorem tensorMahalanobisSq_one (X S : ((k : ι) → Θ k) → ℝ) :
    tensorMahalanobisSq (fun k ↦ (1 : Matrix (Θ k) (Θ k) ℝ)) X S = frobeniusNorm (X - S) ^ 2 :=
  tensorMahalanobisSq_of_isOrthonormalCols (fun _ ↦ isOrthonormalCols_one) X S

/-- Metric coincidence for nonsingular square mode factors (`∀ k, IsUnit (L k).det`). -/
theorem tensorMahalanobisDist_eq_zero_iff_of_isUnit_det
    {L : (k : ι) → Matrix (Θ k) (Θ k) ℝ} (hL : ∀ k : ι, IsUnit (L k).det)
    (X S : ((k : ι) → Θ k) → ℝ) : tensorMahalanobisDist L X S = 0 ↔ X = S :=
  tensorMahalanobisDist_eq_zero_iff_of_injective
    (fun k ↦ Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det (L k)).mpr
      (hL k))) X S

/-- Metric coincidence for squared Mahalanobis distance with nonsingular square mode factors. -/
theorem tensorMahalanobisSq_eq_zero_iff_of_isUnit_det
    {L : (k : ι) → Matrix (Θ k) (Θ k) ℝ} (hL : ∀ k : ι, IsUnit (L k).det)
    (X S : ((k : ι) → Θ k) → ℝ) : tensorMahalanobisSq L X S = 0 ↔ X = S :=
  tensorMahalanobisSq_eq_zero_iff_of_injective
    (fun k ↦ Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det (L k)).mpr
      (hL k))) X S

/-- Metric coincidence for rectangular mode factors with orthonormal columns. -/
theorem tensorMahalanobisDist_eq_zero_iff_of_isOrthonormalCols
    {L : (k : ι) → Matrix (Ω k) (Θ k) ℝ} (hL : ∀ k : ι, (L k).IsOrthonormalCols)
    (X S : ((k : ι) → Θ k) → ℝ) : tensorMahalanobisDist L X S = 0 ↔ X = S :=
  tensorMahalanobisDist_eq_zero_iff_of_injective (fun k ↦ (hL k).mulVec_injective) X S

/-- Metric coincidence for squared Mahalanobis distance with orthonormal-column mode factors. -/
theorem tensorMahalanobisSq_eq_zero_iff_of_isOrthonormalCols
    {L : (k : ι) → Matrix (Ω k) (Θ k) ℝ} (hL : ∀ k : ι, (L k).IsOrthonormalCols)
    (X S : ((k : ι) → Θ k) → ℝ) : tensorMahalanobisSq L X S = 0 ↔ X = S :=
  tensorMahalanobisSq_eq_zero_iff_of_injective (fun k ↦ (hL k).mulVec_injective) X S

end EuclideanAndDefiniteness

section PerturbationAndLipschitz
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ Ω : ι → Type*}
  [∀ k, Fintype (Θ k)] [∀ k, Fintype (Ω k)]

/-- **Perturbation bound for squared tensor Mahalanobis distance**: perturbing `S` by `E` changes
`tensorMahalanobisSq L X S` by at most `2 * C * √(tensorMahalanobisSq L X S) * ‖E‖_F + C² * ‖E‖_F²`,
where `C = ∏ k, maxSingularValue (L k)`. -/
theorem abs_tensorMahalanobisSq_sub_le [∀ k, DecidableEq (Θ k)]
    (L : (k : ι) → Matrix (Ω k) (Θ k) ℝ) (X S E : ((k : ι) → Θ k) → ℝ) :
    |tensorMahalanobisSq L X (S + E) - tensorMahalanobisSq L X S| ≤
      2 * (∏ k : ι, maxSingularValue (L k)) * Real.sqrt (tensorMahalanobisSq L X S) *
        frobeniusNorm E +
        (∏ k : ι, maxSingularValue (L k)) ^ 2 * frobeniusNorm E ^ 2 := by
  let u := multilinearContract L (X - S)
  let v := multilinearContract L E
  let C := ∏ k : ι, maxSingularValue (L k)
  have hsub : multilinearContract L (X - (S + E)) = u - v := by
    rw [show X - (S + E) = (X - S) - E by abel, multilinearContract_sub]
  have hexp : tensorMahalanobisSq L X (S + E) - tensorMahalanobisSq L X S =
      frobeniusNorm v ^ 2 - 2 * frobeniusInner u v := by
    rw [tensorMahalanobisSq_eq_frobeniusInner, tensorMahalanobisSq_eq_frobeniusInner, hsub,
      frobeniusInner_sub_left, frobeniusInner_sub_right, frobeniusInner_sub_right,
      frobeniusInner_comm v u, ← sq_frobeniusNorm u, ← sq_frobeniusNorm v]
    ring
  have hv_le : frobeniusNorm v ≤ C * frobeniusNorm E := frobeniusNorm_multilinearContract_le L E
  have hcs : |frobeniusInner u v| ≤ frobeniusNorm u * frobeniusNorm v :=
    abs_frobeniusInner_le_mul_frobeniusNorm u v
  have hu_eq : frobeniusNorm u = Real.sqrt (tensorMahalanobisSq L X S) :=
    (sqrt_tensorMahalanobisSq L X S).symm
  calc |tensorMahalanobisSq L X (S + E) - tensorMahalanobisSq L X S|
      = |frobeniusNorm v ^ 2 - 2 * frobeniusInner u v| := by rw [hexp]
    _ ≤ |frobeniusNorm v ^ 2| + |2 * frobeniusInner u v| := abs_sub _ _
    _ = frobeniusNorm v ^ 2 + 2 * |frobeniusInner u v| := by
        rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_nonneg (by norm_num)]
    _ ≤ (C * frobeniusNorm E) ^ 2 + 2 * (frobeniusNorm u * (C * frobeniusNorm E)) :=
        add_le_add (pow_le_pow_left₀ (frobeniusNorm_nonneg _) hv_le 2)
          (mul_le_mul_of_nonneg_left
            (hcs.trans (mul_le_mul_of_nonneg_left hv_le (frobeniusNorm_nonneg u))) (by norm_num))
    _ = 2 * C * Real.sqrt (tensorMahalanobisSq L X S) * frobeniusNorm E +
          C ^ 2 * frobeniusNorm E ^ 2 := by rw [hu_eq]; ring

/-- Perturbation bound for squared tensor Mahalanobis distance when perturbing `X` by `E`. -/
theorem abs_tensorMahalanobisSq_add_sub_le [∀ k, DecidableEq (Θ k)]
    (L : (k : ι) → Matrix (Ω k) (Θ k) ℝ) (X S E : ((k : ι) → Θ k) → ℝ) :
    |tensorMahalanobisSq L (X + E) S - tensorMahalanobisSq L X S| ≤
      2 * (∏ k : ι, maxSingularValue (L k)) * Real.sqrt (tensorMahalanobisSq L X S) *
        frobeniusNorm E +
        (∏ k : ι, maxSingularValue (L k)) ^ 2 * frobeniusNorm E ^ 2 := by
  simpa only [tensorMahalanobisSq_symm L _ S] using abs_tensorMahalanobisSq_sub_le L S X E

/-- Global Lipschitz continuity of `S ↦ tensorMahalanobisDist L X (tensorEuclideanEquiv.symm S)`
on `EuclideanSpace ℝ ((k : ι) → Θ k)`. -/
theorem lipschitzWith_tensorMahalanobisDist [∀ k, DecidableEq (Θ k)]
    (L : (k : ι) → Matrix (Ω k) (Θ k) ℝ) (X : ((k : ι) → Θ k) → ℝ) :
    LipschitzWith (Real.toNNReal (∏ k : ι, maxSingularValue (L k)))
      (fun S : EuclideanSpace ℝ ((k : ι) → Θ k) ↦
        tensorMahalanobisDist L X (tensorEuclideanEquiv.symm S)) := by
  refine LipschitzWith.of_dist_le' fun S₁ S₂ ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  refine (abs_tensorMahalanobisDist_sub_right_le L X (tensorEuclideanEquiv.symm S₁)
    (tensorEuclideanEquiv.symm S₂)).trans ?_
  refine (tensorMahalanobisDist_le_frobeniusNorm L _ _).trans_eq ?_
  rw [frobeniusNorm_eq_norm, map_sub, tensorEuclideanEquiv.apply_symm_apply,
    tensorEuclideanEquiv.apply_symm_apply]

/-- Explicit Lipschitz continuity of `S ↦ tensorMahalanobisSq L X (tensorEuclideanEquiv.symm S)`
on `Metric.closedBall 0 R`. -/
theorem lipschitzOnWith_tensorMahalanobisSq_closedBall [∀ k, DecidableEq (Θ k)]
    (L : (k : ι) → Matrix (Ω k) (Θ k) ℝ) (X : ((k : ι) → Θ k) → ℝ) (R : ℝ) :
    LipschitzOnWith
      (Real.toNNReal (2 * (∏ k : ι, maxSingularValue (L k)) ^ 2 * (frobeniusNorm X + R)))
      (fun S : EuclideanSpace ℝ ((k : ι) → Θ k) ↦
        tensorMahalanobisSq L X (tensorEuclideanEquiv.symm S))
      (Metric.closedBall 0 R) := by
  refine LipschitzOnWith.of_dist_le' fun S₁ hS₁ S₂ hS₂ ↦ ?_
  let C := ∏ k : ι, maxSingularValue (L k)
  have hC : 0 ≤ C := Finset.prod_nonneg fun k _ ↦ maxSingularValue_nonneg (L k)
  let d₁ := tensorMahalanobisDist L X (tensorEuclideanEquiv.symm S₁)
  let d₂ := tensorMahalanobisDist L X (tensorEuclideanEquiv.symm S₂)
  have hS₁_norm : ‖S₁‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hS₁
  have hS₂_norm : ‖S₂‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hS₂
  have hd_bound (S : EuclideanSpace ℝ ((k : ι) → Θ k)) (hS : ‖S‖ ≤ R) :
      tensorMahalanobisDist L X (tensorEuclideanEquiv.symm S) ≤ C * (frobeniusNorm X + R) := by
    refine (tensorMahalanobisDist_le_frobeniusNorm L X (tensorEuclideanEquiv.symm S)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hC
    rw [frobeniusNorm_eq_norm, map_sub, tensorEuclideanEquiv.apply_symm_apply]
    refine (norm_sub_le (tensorEuclideanEquiv X) S).trans ?_
    rw [norm_tensorEuclideanEquiv]; linarith
  have hd_sub : |d₁ - d₂| ≤ C * dist S₁ S₂ := by
    refine (abs_tensorMahalanobisDist_sub_right_le L X (tensorEuclideanEquiv.symm S₁)
      (tensorEuclideanEquiv.symm S₂)).trans ?_
    refine (tensorMahalanobisDist_le_frobeniusNorm L _ _).trans_eq ?_
    rw [frobeniusNorm_eq_norm, map_sub, tensorEuclideanEquiv.apply_symm_apply,
      tensorEuclideanEquiv.apply_symm_apply, dist_eq_norm]
  rw [Real.dist_eq, tensorMahalanobisSq_def, tensorMahalanobisSq_def,
    show d₁ ^ 2 - d₂ ^ 2 = (d₁ + d₂) * (d₁ - d₂) by ring, abs_mul,
    abs_of_nonneg (add_nonneg (tensorMahalanobisDist_nonneg _ _ _)
      (tensorMahalanobisDist_nonneg _ _ _))]
  calc (d₁ + d₂) * |d₁ - d₂|
      ≤ (2 * C * (frobeniusNorm X + R)) * (C * dist S₁ S₂) :=
        mul_le_mul (by linarith [hd_bound S₁ hS₁_norm, hd_bound S₂ hS₂_norm]) hd_sub (abs_nonneg _)
          (mul_nonneg (mul_nonneg (by norm_num) hC)
            (add_nonneg (frobeniusNorm_nonneg X) (le_trans (norm_nonneg S₁) hS₁_norm)))
    _ = (2 * C ^ 2 * (frobeniusNorm X + R)) * dist S₁ S₂ := by ring

/-- Lipschitz continuity of `S ↦ tensorMahalanobisSq L X (tensorEuclideanEquiv.symm S)` on any
bounded subset `B` of `EuclideanSpace ℝ ((k : ι) → Θ k)`. -/
theorem lipschitzOnWith_tensorMahalanobisSq_of_bounded
    (L : (k : ι) → Matrix (Ω k) (Θ k) ℝ) (X : ((k : ι) → Θ k) → ℝ)
    {B : Set (EuclideanSpace ℝ ((k : ι) → Θ k))} (hB : Bornology.IsBounded B) :
    ∃ K : ℝ≥0, LipschitzOnWith K
      (fun S : EuclideanSpace ℝ ((k : ι) → Θ k) ↦
        tensorMahalanobisSq L X (tensorEuclideanEquiv.symm S)) B := by
  classical
  obtain ⟨R, hBR⟩ := hB.subset_closedBall (0 : EuclideanSpace ℝ ((k : ι) → Θ k))
  exact ⟨_, (lipschitzOnWith_tensorMahalanobisSq_closedBall L X R).mono hBR⟩

/-- Local Lipschitz continuity of `S ↦ tensorMahalanobisSq L X (tensorEuclideanEquiv.symm S)` on
`EuclideanSpace ℝ ((k : ι) → Θ k)`. -/
theorem locallyLipschitz_tensorMahalanobisSq (L : (k : ι) → Matrix (Ω k) (Θ k) ℝ)
    (X : ((k : ι) → Θ k) → ℝ) :
    LocallyLipschitz (fun S : EuclideanSpace ℝ ((k : ι) → Θ k) ↦
      tensorMahalanobisSq L X (tensorEuclideanEquiv.symm S)) := by
  classical
  intro S₀
  refine ⟨Real.toNNReal (2 * (∏ k : ι, maxSingularValue (L k)) ^ 2 *
    (frobeniusNorm X + (‖S₀‖ + 1))), Metric.ball S₀ 1, Metric.ball_mem_nhds S₀ zero_lt_one, ?_⟩
  refine (lipschitzOnWith_tensorMahalanobisSq_closedBall L X (‖S₀‖ + 1)).mono fun S hS ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  rw [Metric.mem_ball, dist_eq_norm] at hS
  linarith [norm_sub_norm_le S S₀]

/-- Continuity of `S ↦ tensorMahalanobisSq L X (tensorEuclideanEquiv.symm S)`. -/
@[fun_prop] theorem continuous_tensorMahalanobisSq (L : (k : ι) → Matrix (Ω k) (Θ k) ℝ)
    (X : ((k : ι) → Θ k) → ℝ) :
    Continuous (fun S : EuclideanSpace ℝ ((k : ι) → Θ k) ↦
      tensorMahalanobisSq L X (tensorEuclideanEquiv.symm S)) :=
  (locallyLipschitz_tensorMahalanobisSq L X).continuous

/-- Continuity of `S ↦ tensorMahalanobisDist L X (tensorEuclideanEquiv.symm S)`. -/
@[fun_prop] theorem continuous_tensorMahalanobisDist (L : (k : ι) → Matrix (Ω k) (Θ k) ℝ)
    (X : ((k : ι) → Θ k) → ℝ) :
    Continuous (fun S : EuclideanSpace ℝ ((k : ι) → Θ k) ↦
      tensorMahalanobisDist L X (tensorEuclideanEquiv.symm S)) := by
  classical
  exact (lipschitzWith_tensorMahalanobisDist L X).continuous

end PerturbationAndLipschitz

end TensorMahalanobis

/-! ### 3. Graph Laplacian quadratic forms, congruence action, and smoothness -/

section GraphLaplacianAndCongruence

section GraphLaplacian
variable {m r : Type*} [Fintype m] [DecidableEq m]

/-- The real weighted **graph Laplacian** `diag(i ↦ ∑ j, S i j) - S` of `S : Matrix m m ℝ`. -/
@[expose] def weightedGraphLaplacian (S : Matrix m m ℝ) : Matrix m m ℝ :=
  Matrix.diagonal (fun i ↦ ∑ j, S i j) - S

/-- Definitional expansion of `PaperLib.Matrix.weightedGraphLaplacian`. -/
theorem weightedGraphLaplacian_def (S : Matrix m m ℝ) :
    weightedGraphLaplacian S = Matrix.diagonal (fun i ↦ ∑ j, S i j) - S := rfl

@[simp, grind =] theorem weightedGraphLaplacian_apply (S : Matrix m m ℝ) (i j : m) :
    weightedGraphLaplacian S i j = (if i = j then ∑ k, S i k else 0) - S i j := by
  simp [weightedGraphLaplacian_def, Matrix.diagonal_apply]

@[simp, grind =] theorem weightedGraphLaplacian_zero :
    weightedGraphLaplacian (0 : Matrix m m ℝ) = 0 := by
  ext i j; simp

/-- Additivity of `PaperLib.Matrix.weightedGraphLaplacian`. -/
theorem weightedGraphLaplacian_add (S₁ S₂ : Matrix m m ℝ) :
    weightedGraphLaplacian (S₁ + S₂) = weightedGraphLaplacian S₁ + weightedGraphLaplacian S₂ := by
  ext i j; by_cases h : i = j <;> simp [h, Finset.sum_add_distrib] <;> ring

/-- Scalar homogeneity of `PaperLib.Matrix.weightedGraphLaplacian`. -/
theorem weightedGraphLaplacian_smul (c : ℝ) (S : Matrix m m ℝ) :
    weightedGraphLaplacian (c • S) = c • weightedGraphLaplacian S := by
  ext i j
  simp only [weightedGraphLaplacian_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  split_ifs <;> ring

/-- Constant vectors lie in the kernel of `PaperLib.Matrix.weightedGraphLaplacian S`. -/
theorem weightedGraphLaplacian_mulVec_const (S : Matrix m m ℝ) (c : ℝ) :
    weightedGraphLaplacian S *ᵥ (fun _ ↦ c) = 0 := by
  ext i
  simp only [mulVec, dotProduct, weightedGraphLaplacian_apply, sub_mul, ite_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    ← Finset.sum_mul, sub_self, Pi.zero_apply]

@[simp] theorem weightedGraphLaplacian_mulVec_one (S : Matrix m m ℝ) :
    weightedGraphLaplacian S *ᵥ (1 : m → ℝ) = 0 := weightedGraphLaplacian_mulVec_const S 1

/-- Transposing a symmetric weight matrix fixes `PaperLib.Matrix.weightedGraphLaplacian`. -/
theorem weightedGraphLaplacian_transpose {S : Matrix m m ℝ} (hS : Sᵀ = S) :
    (weightedGraphLaplacian S)ᵀ = weightedGraphLaplacian S := by
  rw [weightedGraphLaplacian_def, transpose_sub, diagonal_transpose, hS]

/-- Symmetry of `S` transfers to `PaperLib.Matrix.weightedGraphLaplacian S`. -/
theorem IsSymm.weightedGraphLaplacian {S : Matrix m m ℝ} (hS : S.IsSymm) :
    (weightedGraphLaplacian S).IsSymm := weightedGraphLaplacian_transpose hS.eq

/-- **Dirichlet quadratic form identity** for symmetric `S` (`Sᵀ = S`):
`x ⬝ᵥ (weightedGraphLaplacian S *ᵥ x) = (1 / 2) * ∑ i, ∑ j, S i j * (x i - x j) ^ 2`. -/
theorem dotProduct_weightedGraphLaplacian_mulVec {S : Matrix m m ℝ} (hS : Sᵀ = S) (x : m → ℝ) :
    x ⬝ᵥ (weightedGraphLaplacian S *ᵥ x) =
      (1 / 2 : ℝ) * ∑ i : m, ∑ j : m, S i j * (x i - x j) ^ 2 := by
  have hexp : ∑ i : m, ∑ j : m, S i j * (x i - x j) ^ 2 =
      2 * (x ⬝ᵥ (weightedGraphLaplacian S *ᵥ x)) := by
    have hpt : ∀ i j : m,
        S i j * (x i - x j) ^ 2 =
          S i j * x i ^ 2 - 2 * (S i j * x i * x j) + S i j * x j ^ 2 := fun i j ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ i : m, ∑ j : m, S i j * x i ^ 2 = ∑ i : m, (∑ j : m, S i j) * x i ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
    have h2 : ∑ i : m, ∑ j : m, 2 * (S i j * x i * x j) =
        2 * ∑ i : m, ∑ j : m, S i j * x i * x j := by simp_rw [← Finset.mul_sum]
    have h3 : ∑ i : m, ∑ j : m, S i j * x j ^ 2 = ∑ j : m, (∑ i : m, S j i) * x j ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_mul]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ (congr_fun (congr_fun hS i) j).symm
    have hdot : x ⬝ᵥ (weightedGraphLaplacian S *ᵥ x) =
        ∑ i : m, (∑ j : m, S i j) * x i ^ 2 - ∑ i : m, ∑ j : m, S i j * x i * x j := by
      simp only [dotProduct, mulVec, weightedGraphLaplacian_apply, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      trans ∑ j : m, ((if i = j then (∑ k, S i k) * x i ^ 2 else 0) - S i j * x i * x j)
      · exact Finset.sum_congr rfl fun j _ ↦ by by_cases h : i = j <;> simp [h] <;> ring
      · simp [Finset.sum_sub_distrib]
    rw [h1, h2, h3, hdot]; ring
  linarith

/-- **Dirichlet trace identity** for symmetric `S` (`Sᵀ = S`) and arbitrary `U : Matrix m r ℝ`:
`(Uᵀ * weightedGraphLaplacian S * U).trace =
  (1 / 2) * ∑ i, ∑ j, S i j * ‖rowVec U i - rowVec U j‖ ^ 2`. -/
theorem trace_transpose_mul_weightedGraphLaplacian_mul [Fintype r] {S : Matrix m m ℝ} (hS : Sᵀ = S)
    (U : Matrix m r ℝ) :
    (Uᵀ * weightedGraphLaplacian S * U).trace =
      (1 / 2 : ℝ) * ∑ i : m, ∑ j : m, S i j * ‖rowVec U i - rowVec U j‖ ^ 2 := by
  have hlhs : (Uᵀ * weightedGraphLaplacian S * U).trace =
      ∑ k : r, (fun i ↦ U i k) ⬝ᵥ (weightedGraphLaplacian S *ᵥ fun i ↦ U i k) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, transpose_apply,
      dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hnorm : ∀ i j : m, ‖rowVec U i - rowVec U j‖ ^ 2 = ∑ k : r, (U i k - U j k) ^ 2 := by
    intro i j; rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]; rfl
  rw [hlhs]; simp_rw [dotProduct_weightedGraphLaplacian_mulVec hS, ← Finset.mul_sum]
  congr 1; simp_rw [hnorm, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]

/-- Nonnegativity of `(Uᵀ * weightedGraphLaplacian S * U).trace` for symmetric nonnegative `S`. -/
theorem trace_transpose_mul_weightedGraphLaplacian_mul_nonneg [Fintype r] {S : Matrix m m ℝ}
    (hS : Sᵀ = S) (hnn : ∀ i j, 0 ≤ S i j) (U : Matrix m r ℝ) :
    0 ≤ (Uᵀ * weightedGraphLaplacian S * U).trace := by
  rw [trace_transpose_mul_weightedGraphLaplacian_mul hS U]
  exact mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hnn i j) (sq_nonneg _))

/-- Every symmetric entrywise-nonnegative `S` has positive-semidefinite
`PaperLib.Matrix.weightedGraphLaplacian S`. -/
theorem posSemidef_weightedGraphLaplacian_of_nonneg {S : Matrix m m ℝ} (hS : Sᵀ = S)
    (hnn : ∀ i j, 0 ≤ S i j) : (weightedGraphLaplacian S).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [isHermitian_iff_isSymm, IsSymm]; exact weightedGraphLaplacian_transpose hS
  · rw [star_trivial, dotProduct_weightedGraphLaplacian_mulVec hS x]
    exact mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hnn i j) (sq_nonneg _))

/-- Over a nonempty index set `m`, `PaperLib.Matrix.weightedGraphLaplacian S` is never positive
definite. -/
theorem not_posDef_weightedGraphLaplacian [Nonempty m] (S : Matrix m m ℝ) :
    ¬ (weightedGraphLaplacian S).PosDef := by
  intro hpd
  have hne : (1 : m → ℝ) ≠ 0 := by
    obtain ⟨i₀⟩ := ‹Nonempty m›
    intro h; have h0 := congr_fun h i₀; norm_num at h0
  have hpos := hpd.dotProduct_mulVec_pos hne
  rw [weightedGraphLaplacian_mulVec_one, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

end GraphLaplacian

section KroneckerLaplacian
variable {ι : Type*} [Fintype ι]

/-- The trace of `Matrix.modeKronOp A` equals `∏ k, (A k).trace`. -/
theorem trace_modeKronOp [DecidableEq ι] {Θ : ι → Type*} [∀ k, Fintype (Θ k)] {R : Type*}
    [CommSemiring R] (A : (k : ι) → Matrix (Θ k) (Θ k) R) :
    (modeKronOp A).trace = ∏ k : ι, (A k).trace := by
  simp only [Matrix.trace, Matrix.diag_apply]
  have h : (∑ i : (k : ι) → Θ k, modeKronOp A i i) =
      ∑ i : (k : ι) → Θ k, outerProd (fun k j ↦ A k j j) i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [modeKronOp_apply, outerProd_apply]
  rw [h, sum_outerProd]

/-- Over `ℝ`, `modeKronOp (fun k ↦ weightedGraphLaplacian (S k))` is positive semidefinite for
symmetric entrywise-nonnegative `S k`. -/
theorem posSemidef_modeKronOp_weightedGraphLaplacian {Θ : ι → Type*}
    [∀ k, Fintype (Θ k)] [∀ k, DecidableEq (Θ k)]
    {S : (k : ι) → Matrix (Θ k) (Θ k) ℝ} (hS : ∀ k, (S k)ᵀ = S k)
    (hnn : ∀ k i j, 0 ≤ S k i j) :
    (modeKronOp (fun k ↦ weightedGraphLaplacian (S k))).PosSemidef := by
  classical
  exact PosSemidef.modeKronOp fun k ↦ posSemidef_weightedGraphLaplacian_of_nonneg (hS k) (hnn k)

/-- Nonnegativity of `(Uᵀ * modeKronOp (fun k ↦ weightedGraphLaplacian (S k)) * U).trace` for any
`U : Matrix ((k : ι) → Θ k) ρ ℝ`. -/
theorem trace_transpose_mul_modeKronOp_weightedGraphLaplacian_nonneg [DecidableEq ι]
    {Θ : ι → Type*} {ρ : Type*} [∀ k, Fintype (Θ k)] [∀ k, DecidableEq (Θ k)] [Fintype ρ]
    {S : (k : ι) → Matrix (Θ k) (Θ k) ℝ} (hS : ∀ k, (S k)ᵀ = S k)
    (hnn : ∀ k i j, 0 ≤ S k i j) (U : Matrix ((k : ι) → Θ k) ρ ℝ) :
    0 ≤ (Uᵀ * modeKronOp (fun k ↦ weightedGraphLaplacian (S k)) * U).trace := by
  have hpsd : (Uᵀ * modeKronOp (fun k ↦ weightedGraphLaplacian (S k)) * U).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_modeKronOp_weightedGraphLaplacian hS hnn).conjTranspose_mul_mul_same U
  exact hpsd.trace_nonneg

/-- Factored Dirichlet trace formula for `modeKronOp U` against `modeKronOp` of symmetric
weighted graph Laplacians. -/
theorem trace_transpose_modeKronOp_mul_modeKronOp_weightedGraphLaplacian [DecidableEq ι]
    {Θ r : ι → Type*} [∀ k, Fintype (Θ k)] [∀ k, DecidableEq (Θ k)] [∀ k, Fintype (r k)]
    {S : (k : ι) → Matrix (Θ k) (Θ k) ℝ} (hS : ∀ k, (S k)ᵀ = S k)
    (U : (k : ι) → Matrix (Θ k) (r k) ℝ) :
    ((modeKronOp U)ᵀ * modeKronOp (fun k ↦ weightedGraphLaplacian (S k)) *
        modeKronOp U).trace =
      ∏ k : ι, ((1 / 2 : ℝ) * ∑ i : Θ k, ∑ j : Θ k,
        S k i j * ‖rowVec (U k) i - rowVec (U k) j‖ ^ 2) := by
  rw [modeKronOp_transpose, modeKronOp_mul, modeKronOp_mul, trace_modeKronOp]
  exact Finset.prod_congr rfl fun k _ ↦ trace_transpose_mul_weightedGraphLaplacian_mul (hS k) (U k)

/-- Nonnegativity of the factored Kronecker weighted graph Laplacian trace. -/
theorem trace_transpose_modeKronOp_mul_modeKronOp_weightedGraphLaplacian_nonneg [DecidableEq ι]
    {Θ r : ι → Type*} [∀ k, Fintype (Θ k)] [∀ k, DecidableEq (Θ k)] [∀ k, Fintype (r k)]
    {S : (k : ι) → Matrix (Θ k) (Θ k) ℝ} (hS : ∀ k, (S k)ᵀ = S k)
    (hnn : ∀ k i j, 0 ≤ S k i j) (U : (k : ι) → Matrix (Θ k) (r k) ℝ) :
    0 ≤ ((modeKronOp U)ᵀ * modeKronOp (fun k ↦ weightedGraphLaplacian (S k)) *
      modeKronOp U).trace := by
  rw [trace_transpose_modeKronOp_mul_modeKronOp_weightedGraphLaplacian hS U]
  refine Finset.prod_nonneg fun k _ ↦ mul_nonneg (by norm_num) ?_
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hnn k i j) (sq_nonneg _)

/-- Nonnegativity of the Cartesian sum of single-mode weighted graph Laplacians under congruence
by `U`. -/
theorem trace_transpose_mul_sepKronOp_singleMode_weightedGraphLaplacian_nonneg [DecidableEq ι]
    {Θ : ι → Type*} {ρ : Type*} [∀ k, Fintype (Θ k)] [∀ k, DecidableEq (Θ k)] [Fintype ρ]
    {S : (k : ι) → Matrix (Θ k) (Θ k) ℝ} (hS : ∀ k, (S k)ᵀ = S k)
    (hnn : ∀ k i j, 0 ≤ S k i j) (U : Matrix ((k : ι) → Θ k) ρ ℝ) :
    0 ≤ (Uᵀ * sepKronOp (fun k₀ : ι ↦
      singleModeEndo k₀ (weightedGraphLaplacian (S k₀))) * U).trace := by
  have hsingle : ∀ k₀ k : ι,
      (singleModeEndo k₀ (weightedGraphLaplacian (S k₀)) k).PosSemidef := fun k₀ k ↦ by
    by_cases hk : k = k₀
    · subst hk; rw [singleModeEndo_same]
      exact posSemidef_weightedGraphLaplacian_of_nonneg (hS k) (hnn k)
    · rw [singleModeEndo_ne k₀ _ hk]
      exact PosSemidef.of_dotProduct_mulVec_nonneg isHermitian_one fun x ↦ by
        simpa only [one_mulVec, star_trivial, dotProduct] using
          Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
  have hsep : (sepKronOp (fun k₀ : ι ↦
      singleModeEndo k₀ (weightedGraphLaplacian (S k₀)))).PosSemidef :=
    posSemidef_sepKronOp hsingle
  have hcongr : (Uᵀ * sepKronOp (fun k₀ : ι ↦
      singleModeEndo k₀ (weightedGraphLaplacian (S k₀))) * U).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hsep.conjTranspose_mul_mul_same U
  exact hcongr.trace_nonneg

end KroneckerLaplacian

section CongruenceAction
variable {p m q R : Type*}

/-- Matrix congruence action `A * B * Aᵀ` sending `B : Matrix m m R` to `Matrix p p R`. -/
@[expose] def congrAction [Fintype m] [Mul R] [AddCommMonoid R]
    (A : Matrix p m R) (B : Matrix m m R) : Matrix p p R := A * B * Aᵀ

/-- Definitional expansion of `PaperLib.Matrix.congrAction`. -/
theorem congrAction_def [Fintype m] [Mul R] [AddCommMonoid R]
    (A : Matrix p m R) (B : Matrix m m R) : congrAction A B = A * B * Aᵀ := rfl

@[simp, grind =] theorem congrAction_apply [Fintype m] [Mul R] [AddCommMonoid R]
    (A : Matrix p m R) (B : Matrix m m R) (i j : p) :
    congrAction A B i j = ∑ k : m, (∑ l : m, A i l * B l k) * A j k := by
  simp [congrAction_def, Matrix.mul_apply, transpose_apply]

@[simp, grind =] theorem congrAction_zero_left [Fintype m] [NonUnitalNonAssocSemiring R]
    (B : Matrix m m R) : congrAction (0 : Matrix p m R) B = 0 := by simp [congrAction_def]

@[simp, grind =] theorem congrAction_zero_right [Fintype m] [NonUnitalNonAssocSemiring R]
    (A : Matrix p m R) : congrAction A (0 : Matrix m m R) = 0 := by simp [congrAction_def]

@[simp, grind =] theorem congrAction_one [Fintype m] [DecidableEq m] [Semiring R]
    (B : Matrix m m R) : congrAction (1 : Matrix m m R) B = B := by simp [congrAction_def]

/-- Associativity of `PaperLib.Matrix.congrAction` under matrix multiplication. -/
theorem congrAction_mul [Fintype m] [Fintype q] [CommSemiring R]
    (A₁ : Matrix p q R) (A₂ : Matrix q m R) (B : Matrix m m R) :
    congrAction (A₁ * A₂) B = congrAction A₁ (congrAction A₂ B) := by
  simp only [congrAction_def, transpose_mul, Matrix.mul_assoc]

/-- Additivity of `PaperLib.Matrix.congrAction` in the inner matrix `B`. -/
theorem congrAction_add_right [Fintype m] [NonUnitalNonAssocSemiring R]
    (A : Matrix p m R) (B₁ B₂ : Matrix m m R) :
    congrAction A (B₁ + B₂) = congrAction A B₁ + congrAction A B₂ := by
  simp [congrAction_def, Matrix.mul_add, Matrix.add_mul]

/-- Scalar homogeneity of `PaperLib.Matrix.congrAction` in the inner matrix `B`. -/
theorem congrAction_smul_right [Fintype m] [CommSemiring R]
    (A : Matrix p m R) (c : R) (B : Matrix m m R) :
    congrAction A (c • B) = c • congrAction A B := by
  simp [congrAction_def, Matrix.mul_smul, Matrix.smul_mul]

@[simp, grind =] theorem congrAction_transpose [Fintype m] [CommSemiring R]
    (A : Matrix p m R) (B : Matrix m m R) :
    (congrAction A B)ᵀ = congrAction A Bᵀ := by
  simp [congrAction_def, transpose_mul, Matrix.mul_assoc]

/-- Symmetry is preserved by `PaperLib.Matrix.congrAction`. -/
theorem IsSymm.congrAction [Fintype m] [CommSemiring R]
    {B : Matrix m m R} (hB : B.IsSymm) (A : Matrix p m R) : (congrAction A B).IsSymm := by
  rw [IsSymm, congrAction_transpose, hB.eq]

/-- Over `ℝ`, positive semidefiniteness is preserved by `PaperLib.Matrix.congrAction`. -/
theorem PosSemidef.congrAction [Fintype m]
    {B : Matrix m m ℝ} (hB : B.PosSemidef) (A : Matrix p m ℝ) :
    (congrAction A B).PosSemidef := by
  rw [congrAction_def]
  simpa only [conjTranspose_eq_transpose_of_trivial] using hB.mul_mul_conjTranspose_same A

/-- Over `ℝ`, positive definiteness is preserved by `PaperLib.Matrix.congrAction` when `A.vecMul`
is injective. -/
theorem PosDef.congrAction [Fintype p] [Fintype m]
    {B : Matrix m m ℝ} (hB : B.PosDef) {A : Matrix p m ℝ} (hA : Function.Injective A.vecMul) :
    (congrAction A B).PosDef := by
  rw [congrAction_def]
  simpa only [conjTranspose_eq_transpose_of_trivial] using hB.mul_mul_conjTranspose_same hA

/-- For positive-semidefinite `B : Matrix m m ℝ`, `(congrAction A B).trace ≥ 0`. -/
theorem PosSemidef.trace_congrAction_nonneg [Fintype p] [Fintype m]
    {B : Matrix m m ℝ} (hB : B.PosSemidef) (A : Matrix p m ℝ) :
    0 ≤ (PaperLib.Matrix.congrAction A B).trace := (PosSemidef.congrAction hB A).trace_nonneg

end CongruenceAction

section Smoothness
open scoped ContDiff

private lemma contDiff_finset_prod {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞ω} (s : Finset κ) (f : κ → E → ℝ) (hf : ∀ k ∈ s, ContDiff ℝ n (f k)) :
    ContDiff ℝ n (fun x ↦ ∏ k ∈ s, f k x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [contDiff_const]
  | @insert k s hk ih =>
    have hmul : (fun x ↦ ∏ j ∈ insert k s, f j x) = fun x ↦ f k x * ∏ j ∈ s, f j x := by
      ext x; exact Finset.prod_insert hk
    rw [hmul]
    exact (hf k (Finset.mem_insert_self k s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma contDiff_trace_congrAction_of_entry {E p m : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype p] [Fintype m] {n : ℕ∞ω}
    (f : E → Matrix p m ℝ) (hf : ∀ i j, ContDiff ℝ n (fun x ↦ f x i j)) (B : Matrix m m ℝ) :
    ContDiff ℝ n (fun x ↦ (congrAction (f x) B).trace) := by
  have hform : (fun x ↦ (congrAction (f x) B).trace) =
      fun x ↦ ∑ i : p, ∑ k : m, ∑ l : m, f x i l * B l k * f x i k := by
    ext x; simp only [Matrix.trace, Matrix.diag_apply, congrAction_apply, Finset.sum_mul]
  rw [hform]
  refine ContDiff.sum fun i _ ↦ ContDiff.sum fun k _ ↦ ContDiff.sum fun l _ ↦ ?_
  exact ((hf i l).mul contDiff_const).mul (hf i k)

private lemma contDiff_sq_frobeniusNorm_multilinearContract_of_coord {E ι : Type*}
    [Fintype ι] [DecidableEq ι] {Θ Ω : ι → Type*} [∀ k, Fintype (Θ k)] [∀ k, Fintype (Ω k)]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞ω}
    (Z : E → ((k : ι) → Θ k) → ℝ) (U : E → (k : ι) → Matrix (Ω k) (Θ k) ℝ)
    (hZ : ∀ θ, ContDiff ℝ n (fun x ↦ Z x θ))
    (hU : ∀ k i j, ContDiff ℝ n (fun x ↦ U x k i j)) :
    ContDiff ℝ n (fun x ↦ frobeniusNorm (multilinearContract (U x) (Z x)) ^ 2) := by
  have hform : (fun x ↦ frobeniusNorm (multilinearContract (U x) (Z x)) ^ 2) =
      fun x ↦ ∑ w : (k : ι) → Ω k,
        (∑ θ : (k : ι) → Θ k, (∏ k : ι, U x k (w k) (θ k)) * Z x θ) ^ 2 := by
    ext x; rw [sq_frobeniusNorm, frobeniusInner_def]
    refine Finset.sum_congr rfl fun w _ ↦ ?_; rw [multilinearContract_apply, sq]
  rw [hform]
  refine ContDiff.sum fun w _ ↦ ContDiff.pow ?_ 2
  refine ContDiff.sum fun θ _ ↦ ContDiff.mul ?_ (hZ θ)
  exact contDiff_finset_prod Finset.univ (fun k x ↦ U x k (w k) (θ k)) fun k _ ↦ hU k (w k) (θ k)

private def matrixEntryLinearMap (p m : Type*) (i : p) (j : m) : Matrix p m ℝ →ₗ[ℝ] ℝ where
  toFun A := A i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section FrobeniusSmoothness
open scoped Matrix.Norms.Frobenius

private noncomputable def frobeniusEntryCLM {p m : Type*} [Fintype p] [Fintype m]
    (i : p) (j : m) : Matrix p m ℝ →L[ℝ] ℝ :=
  (matrixEntryLinearMap p m i j).mkContinuous 1 fun A ↦ by
    change ‖A i j‖ ≤ 1 * ‖A‖; rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm A i j

private lemma contDiff_frobeniusEntry {p m : Type*} [Fintype p] [Fintype m] {n : ℕ∞ω}
    (i : p) (j : m) : ContDiff ℝ n (fun A : Matrix p m ℝ ↦ A i j) :=
  (frobeniusEntryCLM i j).contDiff

/-- Under `Matrix.Norms.Frobenius`, `A ↦ (congrAction A B).trace` is `C^n` (including
`ContDiff ℝ ⊤`). -/
theorem contDiff_trace_congrAction {p m : Type*} [Fintype p] [Fintype m] {n : ℕ∞ω}
    (B : Matrix m m ℝ) : ContDiff ℝ n (fun A : Matrix p m ℝ ↦ (congrAction A B).trace) :=
  contDiff_trace_congrAction_of_entry id (fun i j ↦ contDiff_frobeniusEntry i j) B

/-- Under `Matrix.Norms.Frobenius`, `(Z, U) ↦ frobeniusNorm (multilinearContract U Z) ^ 2` is
`C^n` (including `ContDiff ℝ ⊤`). -/
theorem contDiff_sq_frobeniusNorm_multilinearContract {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ Ω : ι → Type*} [∀ k, Fintype (Θ k)] [∀ k, Fintype (Ω k)] {n : ℕ∞ω} :
    ContDiff ℝ n (fun p : (((k : ι) → Θ k) → ℝ) × ((k : ι) → Matrix (Ω k) (Θ k) ℝ) ↦
      frobeniusNorm (multilinearContract p.2 p.1) ^ 2) :=
  contDiff_sq_frobeniusNorm_multilinearContract_of_coord Prod.fst Prod.snd
    (fun θ ↦ (contDiff_apply ℝ _ θ).comp contDiff_fst)
    (fun k i j ↦ (contDiff_frobeniusEntry i j).comp ((contDiff_apply ℝ _ k).comp contDiff_snd))

/-- `EuclideanSpace`-domain variant of
`PaperLib.Matrix.contDiff_sq_frobeniusNorm_multilinearContract` under
`Matrix.Norms.Frobenius`. -/
theorem contDiff_sq_frobeniusNorm_multilinearContract_euclidean {ι : Type*} [Fintype ι]
    [DecidableEq ι] {Θ Ω : ι → Type*} [∀ k, Fintype (Θ k)] [∀ k, Fintype (Ω k)] {n : ℕ∞ω} :
    ContDiff ℝ n (fun p : EuclideanSpace ℝ ((k : ι) → Θ k) ×
        ((k : ι) → Matrix (Ω k) (Θ k) ℝ) ↦
      frobeniusNorm (multilinearContract p.2 (tensorEuclideanEquiv.symm p.1)) ^ 2) := by
  refine contDiff_sq_frobeniusNorm_multilinearContract_of_coord
    (E := EuclideanSpace ℝ ((k : ι) → Θ k) × ((k : ι) → Matrix (Ω k) (Θ k) ℝ))
    (fun p ↦ tensorEuclideanEquiv.symm p.1) Prod.snd (fun θ ↦ ?_) fun k i j ↦ ?_
  · have hθ : (fun p : EuclideanSpace ℝ ((k : ι) → Θ k) × ((k : ι) → Matrix (Ω k) (Θ k) ℝ) ↦
        tensorEuclideanEquiv.symm p.1 θ) =
        fun p ↦ (EuclideanSpace.equiv ((k : ι) → Θ k) ℝ p.1) θ :=
      funext fun p ↦ tensorEuclideanEquiv_symm_apply p.1 θ
    rw [hθ]
    exact (contDiff_apply ℝ _ θ).comp
      ((EuclideanSpace.equiv ((k : ι) → Θ k) ℝ).contDiff.comp contDiff_fst)
  · exact (contDiff_frobeniusEntry i j).comp ((contDiff_apply ℝ _ k).comp contDiff_snd)

end FrobeniusSmoothness

section ElementwiseSmoothness
open scoped Matrix.Norms.Elementwise

private lemma contDiff_elementwiseEntry {p m : Type*} [Fintype p] [Fintype m] {n : ℕ∞ω}
    (i : p) (j : m) : ContDiff ℝ n (fun A : Matrix p m ℝ ↦ A i j) := by
  let f : Matrix p m ℝ →L[ℝ] ℝ :=
    (matrixEntryLinearMap p m i j).mkContinuous 1 fun A ↦ by
      change ‖A i j‖ ≤ 1 * ‖A‖; rw [one_mul]; exact Matrix.norm_apply_le_norm A
  exact f.contDiff

/-- Under `Matrix.Norms.Elementwise` (Pi norm), `A ↦ (congrAction A B).trace` is `C^n`. -/
theorem contDiff_trace_congrAction_elementwise {p m : Type*} [Fintype p] [Fintype m] {n : ℕ∞ω}
    (B : Matrix m m ℝ) : ContDiff ℝ n (fun A : Matrix p m ℝ ↦ (congrAction A B).trace) :=
  contDiff_trace_congrAction_of_entry id (fun i j ↦ contDiff_elementwiseEntry i j) B

/-- Under `Matrix.Norms.Elementwise` (Pi norm),
`(Z, U) ↦ frobeniusNorm (multilinearContract U Z) ^ 2` is `C^n`. -/
theorem contDiff_sq_frobeniusNorm_multilinearContract_elementwise {ι : Type*} [Fintype ι]
    [DecidableEq ι] {Θ Ω : ι → Type*} [∀ k, Fintype (Θ k)] [∀ k, Fintype (Ω k)] {n : ℕ∞ω} :
    ContDiff ℝ n (fun p : (((k : ι) → Θ k) → ℝ) × ((k : ι) → Matrix (Ω k) (Θ k) ℝ) ↦
      frobeniusNorm (multilinearContract p.2 p.1) ^ 2) :=
  contDiff_sq_frobeniusNorm_multilinearContract_of_coord Prod.fst Prod.snd
    (fun θ ↦ (contDiff_apply ℝ _ θ).comp contDiff_fst)
    (fun k i j ↦ (contDiff_elementwiseEntry i j).comp ((contDiff_apply ℝ _ k).comp contDiff_snd))

end ElementwiseSmoothness

end Smoothness

end GraphLaplacianAndCongruence

/-! ### 4. Concrete `Fin 2` witnesses -/

section Witnesses

private lemma fin_two_cases (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp

private lemma maxSingularValue_diagTwoThree :
    maxSingularValue (Matrix.diagonal ![2, 3] : Matrix (Fin 2) (Fin 2) ℝ) = 3 := by
  open scoped Matrix.Norms.L2Operator in
  rw [maxSingularValue_eq_l2OpNorm, Matrix.l2_opNorm_diagonal]
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (by norm_num)]; intro i; fin_cases i <;> norm_num
  · calc (3 : ℝ) = ‖(![2, 3] : Fin 2 → ℝ) 1‖ := by norm_num
      _ ≤ ‖(![2, 3] : Fin 2 → ℝ)‖ := norm_le_pi_norm _ 1

private lemma frobeniusNorm_outerProd_unit (v : Fin 2 → ℝ) (hv : v 0 ^ 2 + v 1 ^ 2 = 1) :
    frobeniusNorm (outerProd (fun _ : Fin 2 ↦ v)) = 1 := by
  rw [frobeniusNorm_outerProd, Fin.prod_univ_two]
  simp only [dotProduct, Fin.sum_univ_two, ← sq, hv, Real.sqrt_one, one_pow]

private lemma multilinearContract_diagTwoThree_basis (b : Fin 2) :
    let v : Fin 2 → ℝ := fun j ↦ if j = b then 1 else 0
    multilinearContract (fun _ : Fin 2 ↦ (Matrix.diagonal ![2, 3] : Matrix (Fin 2) (Fin 2) ℝ))
      (outerProd (fun _ : Fin 2 ↦ v)) =
      (if b = 0 then (4 : ℝ) else 9) • outerProd (fun _ : Fin 2 ↦ v) := by
  intro v
  rw [multilinearContract_outerProd]
  ext i
  simp only [outerProd_apply, Pi.smul_apply, smul_eq_mul, Fin.prod_univ_two, mulVec_diagonal]
  fin_cases b <;> rcases fin_two_cases (i 0) with h0 | h0 <;>
    rcases fin_two_cases (i 1) with h1 | h1 <;> simp [v, h0, h1] <;> norm_num

/-- **Orthogonal vs. general tensor Mahalanobis witness on `Fin 2`** using `Matrix.givensFinTwo`
and `Matrix.diagonal ![2, 3]`. -/
theorem orthogonal_vs_diag_tensorMahalanobisDist_fin_two :
    let Q : (k : Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ givensFinTwo
    let L : (k : Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![2, 3]
    let M : (k : Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun k ↦ if k = 0 then givensFinTwo else Matrix.diagonal ![2, 3]
    let X₀ : (Fin 2 → Fin 2) → ℝ := outerProd (fun _ j ↦ if j = 0 then 1 else 0)
    let X₁ : (Fin 2 → Fin 2) → ℝ := outerProd (fun _ j ↦ if j = 1 then 1 else 0)
    (∀ k, Q k ∈ Matrix.orthogonalGroup (Fin 2) ℝ) ∧ Q 0 0 1 ≠ 0 ∧
      tensorMahalanobisDist Q X₁ 0 = frobeniusNorm (X₁ - 0) ∧
      multilinearContract Q X₁ ≠ X₁ ∧
      (∀ k, IsUnit (L k).det) ∧ (∏ k : Fin 2, maxSingularValue (L k)) = 9 ∧
      tensorMahalanobisDist L X₁ 0 = 9 ∧ tensorMahalanobisDist L X₀ 0 = 4 ∧
      (∏ k : Fin 2, maxSingularValue (M k)) = 3 ∧
      tensorMahalanobisDist M X₁ 0 = 3 ∧ tensorMahalanobisDist M X₀ 0 = 2 := by
  intro Q L M X₀ X₁
  have hQmem : ∀ k, Q k ∈ Matrix.orthogonalGroup (Fin 2) ℝ := fun _ ↦
    (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mpr (isOrthonormalCols_iff.mp
      isOrthonormalCols_givensFinTwo)
  have hQrot : multilinearContract Q X₁ ≠ X₁ := by
    intro heq; have h00 := congr_fun heq (fun _ ↦ 0); rw [multilinearContract_outerProd] at h00
    simp only [Q, X₁, outerProd_apply, Fin.prod_univ_two, mulVec, dotProduct, Fin.sum_univ_two,
      givensFinTwo_def, Matrix.of_apply] at h00
    norm_num at h00
  have hLdet : ∀ k, IsUnit (L k).det := fun _ ↦ by simp [L, Matrix.det_diagonal, Fin.prod_univ_two]
  have hLprod : (∏ k : Fin 2, maxSingularValue (L k)) = 9 := by
    rw [Fin.prod_univ_two]; simp only [L, maxSingularValue_diagTwoThree]; norm_num
  have h10 : ((1 : Fin 2) ≠ (0 : Fin 2)) := by decide
  have hMprod : (∏ k : Fin 2, maxSingularValue (M k)) = 3 := by
    rw [Fin.prod_univ_two]
    simp only [M, ↓reduceIte, h10,
      IsOrthonormalCols.maxSingularValue_eq_one isOrthonormalCols_givensFinTwo,
      maxSingularValue_diagTwoThree, one_mul]
  have he0 : frobeniusNorm X₀ = 1 := frobeniusNorm_outerProd_unit _ (by norm_num)
  have he1 : frobeniusNorm X₁ = 1 := frobeniusNorm_outerProd_unit _ (by norm_num)
  have hLX₁ : tensorMahalanobisDist L X₁ 0 = 9 := by
    have hmc := multilinearContract_diagTwoThree_basis 1; simp only [h10, ↓reduceIte] at hmc
    rw [tensorMahalanobisDist_def, sub_zero, hmc, frobeniusNorm_smul, he1]; norm_num
  have hLX₀ : tensorMahalanobisDist L X₀ 0 = 4 := by
    have hmc := multilinearContract_diagTwoThree_basis 0; simp only [↓reduceIte] at hmc
    rw [tensorMahalanobisDist_def, sub_zero, hmc, frobeniusNorm_smul, he0]; norm_num
  have hG0 : frobeniusNorm (outerProd fun k : Fin 2 ↦
      if k = 0 then givensFinTwo *ᵥ (fun j ↦ if j = 0 then 1 else 0)
      else (fun j ↦ if j = 0 then 1 else 0)) = 1 := by
    rw [frobeniusNorm_outerProd, Fin.prod_univ_two]
    simp [dotProduct, mulVec, Fin.sum_univ_two, givensFinTwo_def]; norm_num
  have hG1 : frobeniusNorm (outerProd fun k : Fin 2 ↦
      if k = 0 then givensFinTwo *ᵥ (fun j ↦ if j = 1 then 1 else 0)
      else (fun j ↦ if j = 1 then 1 else 0)) = 1 := by
    rw [frobeniusNorm_outerProd, Fin.prod_univ_two]
    simp [dotProduct, mulVec, Fin.sum_univ_two, givensFinTwo_def]; norm_num
  have hMX₁ : tensorMahalanobisDist M X₁ 0 = 3 := by
    rw [tensorMahalanobisDist_def, sub_zero, multilinearContract_outerProd]
    have hmc : outerProd (fun k ↦ M k *ᵥ (fun j ↦ if j = 1 then 1 else 0)) =
        (3 : ℝ) • outerProd (fun k ↦
          if k = 0 then givensFinTwo *ᵥ (fun j ↦ if j = 1 then 1 else 0)
          else (fun j ↦ if j = 1 then 1 else 0)) := by
      ext i; simp only [M, outerProd_apply, Pi.smul_apply, smul_eq_mul, Fin.prod_univ_two,
        ↓reduceIte, h10, mulVec_diagonal]
      rcases fin_two_cases (i 1) with h1 | h1 <;> simp [h1]; ring
    rw [hmc, frobeniusNorm_smul, hG1]; norm_num
  have hMX₀ : tensorMahalanobisDist M X₀ 0 = 2 := by
    rw [tensorMahalanobisDist_def, sub_zero, multilinearContract_outerProd]
    have hmc : outerProd (fun k ↦ M k *ᵥ (fun j ↦ if j = 0 then 1 else 0)) =
        (2 : ℝ) • outerProd (fun k ↦
          if k = 0 then givensFinTwo *ᵥ (fun j ↦ if j = 0 then 1 else 0)
          else (fun j ↦ if j = 0 then 1 else 0)) := by
      ext i; simp only [M, outerProd_apply, Pi.smul_apply, smul_eq_mul, Fin.prod_univ_two,
        ↓reduceIte, h10, mulVec_diagonal]
      rcases fin_two_cases (i 1) with h1 | h1 <;> simp [h1]; ring
    rw [hmc, frobeniusNorm_smul, hG0]; norm_num
  exact ⟨hQmem, givensFinTwo_offDiag_ne_zero,
    tensorMahalanobisDist_of_mem_orthogonalGroup hQmem X₁ 0,
    hQrot, hLdet, hLprod, hLX₁, hLX₀, hMprod, hMX₁, hMX₀⟩

/-- **Sharp perturbation bound equality witness on `Fin 2`**: equality holds in
`PaperLib.Matrix.abs_tensorMahalanobisSq_sub_le` with `L = fun _ ↦ diagonal ![2, 3]`, attaining
`243`. -/
theorem abs_tensorMahalanobisSq_sub_eq_fin_two :
    let L : (k : Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![2, 3]
    let e : (Fin 2 → Fin 2) → ℝ := outerProd (fun _ j ↦ if j = 1 then 1 else 0)
    let X : (Fin 2 → Fin 2) → ℝ := (2 : ℝ) • e
    let S : (Fin 2 → Fin 2) → ℝ := e
    let E : (Fin 2 → Fin 2) → ℝ := -e
    |tensorMahalanobisSq L X (S + E) - tensorMahalanobisSq L X S| =
      2 * (∏ k : Fin 2, maxSingularValue (L k)) * Real.sqrt (tensorMahalanobisSq L X S) *
        frobeniusNorm E +
        (∏ k : Fin 2, maxSingularValue (L k)) ^ 2 * frobeniusNorm E ^ 2 ∧
      |tensorMahalanobisSq L X (S + E) - tensorMahalanobisSq L X S| = 243 := by
  intro L e X S E
  have he_norm : frobeniusNorm e = 1 := frobeniusNorm_outerProd_unit _ (by norm_num)
  have hE_norm : frobeniusNorm E = 1 := by simpa [E] using he_norm
  have hLprod : (∏ k : Fin 2, maxSingularValue (L k)) = 9 := by
    rw [Fin.prod_univ_two]; simp only [L, maxSingularValue_diagTwoThree]; norm_num
  have h10 : ((1 : Fin 2) ≠ (0 : Fin 2)) := by decide
  have hmc := multilinearContract_diagTwoThree_basis 1; simp only [h10, ↓reduceIte] at hmc
  have hsqS : tensorMahalanobisSq L X S = 81 := by
    have hXS : X - S = e := by ext i; simp [X, S, two_smul]
    rw [tensorMahalanobisSq_eq_sq_frobeniusNorm, hXS, hmc, frobeniusNorm_smul, he_norm]; norm_num
  have hsqSE : tensorMahalanobisSq L X (S + E) = 324 := by
    have hXSE : X - (S + E) = (2 : ℝ) • e := by ext i; simp [X, S, E]
    rw [tensorMahalanobisSq_eq_sq_frobeniusNorm, hXSE, multilinearContract_smul, hmc, smul_smul,
      frobeniusNorm_smul, he_norm]
    norm_num
  have hsqrt : Real.sqrt 81 = 9 := by
    rw [show (81 : ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqSE, hsqS, hLprod, hE_norm, hsqrt]; norm_num

/-- **Symmetric Laplacian trace identity witness on `Fin 2`**: for symmetric nonnegative weights
`S = [[1, 2], [2, 3]]` and `U = [[1, 2], [4, 6]]`,
`(Uᵀ * weightedGraphLaplacian S * U).trace = 50`. -/
theorem trace_transpose_mul_weightedGraphLaplacian_mul_fin_two :
    let S : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else 3) else 2
    let U : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 2) else (if j = 0 then 4 else 6)
    Sᵀ = S ∧ (∀ i j, 0 ≤ S i j) ∧ (weightedGraphLaplacian S).PosSemidef ∧
      ¬ (weightedGraphLaplacian S).PosDef ∧
      (Uᵀ * weightedGraphLaplacian S * U).trace =
        (1 / 2 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2, S i j * ‖rowVec U i - rowVec U j‖ ^ 2 ∧
      (Uᵀ * weightedGraphLaplacian S * U).trace = 50 := by
  intro S U
  have hS : Sᵀ = S := by ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  have hnn : ∀ i j, 0 ≤ S i j := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [S]
  have htr := trace_transpose_mul_weightedGraphLaplacian_mul hS U
  have h50 : (Uᵀ * weightedGraphLaplacian S * U).trace = 50 := by
    rw [htr]
    have h01 : ‖rowVec U 0 - rowVec U 1‖ ^ 2 = 25 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [U, Real.norm_eq_abs]; norm_num
    have h10 : ‖rowVec U 1 - rowVec U 0‖ ^ 2 = 25 := by
      rw [← neg_sub (rowVec U 0) (rowVec U 1), norm_neg, h01]
    simp [Fin.sum_univ_two, h01, h10, S]; norm_num
  exact ⟨hS, hnn, posSemidef_weightedGraphLaplacian_of_nonneg hS hnn,
    not_posDef_weightedGraphLaplacian S, htr, h50⟩

/-- Negative sharpness witness for `PaperLib.Matrix.posSemidef_weightedGraphLaplacian_of_nonneg`: a
symmetric
weight matrix with negative off-diagonal entry `-1` produces a non-PSD `weightedGraphLaplacian`. -/
theorem exists_not_posSemidef_weightedGraphLaplacian_fin_two :
    ∃ S : Matrix (Fin 2) (Fin 2) ℝ, Sᵀ = S ∧ ¬ (weightedGraphLaplacian S).PosSemidef := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else -1
  refine ⟨S, by ext i j; fin_cases i <;> fin_cases j <;> simp [S], fun hpsd ↦ ?_⟩
  have hnn := hpsd.dotProduct_mulVec_nonneg ![1, 0]
  simp only [star_trivial, dotProduct, mulVec, weightedGraphLaplacian_apply, Fin.sum_univ_two,
    S] at hnn
  norm_num at hnn
end Witnesses
end PaperLib.Matrix
