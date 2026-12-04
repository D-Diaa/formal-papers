module

public import PaperLib.LinearAlgebra.TensorProduct.TuckerTangentProjection
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation

/-!
# First-Order Left Singular Subspace Expansion and HOSVD Perturbation Bounds

First-order matrix left singular subspace projector expansion and second-order residual bounds for
truncated Higher-Order Singular Value Decomposition (`Matrix.hosvd`) under additive tensor
perturbations inside `namespace Matrix`:

* `Matrix.matrix_proj_sub_mul_approx`: first-order matrix left singular projector expansion
  `‖(Uhat * Uhatᵀ - U * Uᵀ) * A - (1 - U * Uᵀ) * E * rowProj A‖_F ≤
    ((16 / 7) * √r + 48 / 7) * (‖E‖_2 * ‖E‖_F / σ_min)`.
* `Matrix.hosvdPerturbConst`, `Matrix.hosvdPerturbConst_def`, `Matrix.hosvdPerturbConst_apply`:
  dimension-dependent constant `10 * d + 9 * 2 ^ d` with definitional and `@[simp]` API lemmas.
* `Matrix.frobeniusNorm_hosvd_add_sub_le`: first-order HOSVD perturbation bound
  `‖hosvd(T_star + D) - T_star‖_F ≤ ‖D‖_F + (10 * d + 9 * 2 ^ d) * √(sup r) * ‖D‖_F ^ 2 / σ_min`.
* `Matrix.exists_hosvd_add_sub_bound_fin_two`: concrete `2 × 2` rank-`(1, 1)` non-vacuity witness.
-/

public section

namespace Matrix

open scoped InnerProductSpace

/-! ### 1. Private Matrix, Projector, Kronecker, and Mode-Unfolding Helpers -/

section PrivateHelpers

private lemma mul_toEuclideanLin_apply {l m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

private lemma inner_toEuclideanLin_transpose {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  have hconj : Aᵀ = Aᴴ := rfl
  rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

private lemma inner_transpose_toEuclideanLin_left {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (x : EuclideanSpace ℝ m) (y : EuclideanSpace ℝ n) :
    ⟪Aᵀ.toEuclideanLin x, y⟫_ℝ = ⟪x, A.toEuclideanLin y⟫_ℝ := by
  rw [real_inner_comm, ← inner_toEuclideanLin_transpose, real_inner_comm]

private lemma matrixFrobNorm_modeUnfold {d : ℕ} {n : Fin d → ℕ} (k : Fin d)
    (X : ((j : Fin d) → Fin (n j)) → ℝ) :
    matrixFrobNorm (modeUnfold k X) = frobeniusNorm X := by
  refine (sq_eq_sq₀ (matrixFrobNorm_nonneg _) (frobeniusNorm_nonneg _)).mp ?_
  rw [matrixFrobNorm_sq, ← sq_frobeniusNorm_modeUnfold k X]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [Real.norm_eq_abs, sq_abs]

private lemma frobeniusNorm_sum_le {κ ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : ι → Type*}
    [∀ k, Fintype (Θ k)] (s : Finset κ) (f : κ → ((k : ι) → Θ k) → ℝ) :
    frobeniusNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, frobeniusNorm (f i) := by
  rw [frobeniusNorm_eq_norm, map_sum]
  simpa only [← frobeniusNorm_eq_norm] using (norm_sum_le s fun i ↦ tensorEuclideanEquiv (f i))

private lemma frobeniusInner_eq_trace_transpose_mul_modeUnfold {d : ℕ} {n : Fin d → ℕ} (k : Fin d)
    (A B : ((j : Fin d) → Fin (n j)) → ℝ) :
    frobeniusInner A B = ((modeUnfold k A)ᵀ * modeUnfold k B).trace := by
  rw [← frobeniusInner_modeUnfold k A B, Matrix.trace, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]

private lemma matrixFrobNorm_mul_three_le {l m n p : Type*} [Fintype l] [Fintype m] [DecidableEq m]
    [Fintype n] [Fintype p] [DecidableEq p]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) (C : Matrix n p ℝ) :
    matrixFrobNorm (A * B * C) ≤ spectralNorm A * matrixFrobNorm B * spectralNorm C :=
  (matrixFrobNorm_mul_le_mul_l2_opNorm (A * B) C).trans
    (mul_le_mul_of_nonneg_right (matrixFrobNorm_mul_le_l2_opNorm_mul A B) (spectralNorm_nonneg C))

private lemma proj_mul_colProj_eq_of_eq_mul {m n r : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {U : Matrix m r ℝ} (hU : U.IsOrthonormalCols) {L : Matrix m n ℝ} {M : Matrix r n ℝ}
    (hL : L = U * M) :
    (U * Uᵀ) * colProj L = colProj L ∧ colProj L * (U * Uᵀ) = colProj L := by
  have h1 : (U * Uᵀ) * colProj L = colProj L := by
    apply Matrix.toEuclideanLin.injective; apply LinearMap.ext; intro x
    rw [mul_toEuclideanLin_apply]
    change (LinearMap.toContinuousLinearMap (U * Uᵀ).toEuclideanLin)
      ((colProj L).toEuclideanLin x) = _
    rw [hU.toEuclideanLin_mul_transpose_eq_starProjection]
    refine Submodule.starProjection_eq_self_iff.mpr ?_
    have hmem : (colProj L).toEuclideanLin x ∈ LinearMap.range L.toEuclideanLin := by
      rw [toEuclideanLin_colProj]
      exact (LinearMap.range L.toEuclideanLin).starProjection_apply_mem x
    obtain ⟨y, hy⟩ := hmem
    rw [← hy, hL, mul_toEuclideanLin_apply]; exact ⟨M.toEuclideanLin y, rfl⟩
  have hsymm1 : (U * Uᵀ)ᵀ = U * Uᵀ := by simp [Matrix.transpose_mul]
  have hsymm2 : (colProj L)ᵀ = colProj L := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using conjTranspose_colProj L
  exact ⟨h1, by rw [← hsymm2, ← hsymm1, ← Matrix.transpose_mul, h1, hsymm2]⟩

private lemma multilinearContract_add_modes {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω Θ : ι → Type*} [∀ k, Fintype (Θ k)]
    (U V : (k : ι) → Matrix (Ω k) (Θ k) ℝ) (G : ((k : ι) → Θ k) → ℝ) :
    multilinearContract (fun k ↦ U k + V k) G =
      ∑ S : Finset ι, multilinearContract (fun k ↦ if k ∈ S then V k else U k) G := by
  ext ω; simp only [multilinearContract_apply, Matrix.add_apply, Finset.sum_apply]
  have hprod : ∀ θ : (k : ι) → Θ k, (∏ k : ι, (U k (ω k) (θ k) + V k (ω k) (θ k))) =
      ∑ S : Finset ι, ∏ k : ι, (if k ∈ S then V k (ω k) (θ k) else U k (ω k) (θ k)) := fun θ ↦ by
    rw [Finset.prod_add (f := fun k ↦ U k (ω k) (θ k)) (g := fun k ↦ V k (ω k) (θ k)) Finset.univ]
    refine Finset.sum_bij (fun (S : Finset ι) _ ↦ Finset.univ \ S)
      (fun S _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ _))
      (fun (S₁ : Finset ι) _ (S₂ : Finset ι) _ h ↦ by
        simpa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] using
          congrArg (fun T : Finset ι ↦ Finset.univ \ T) h)
      (fun (S : Finset ι) _ ↦
        ⟨Finset.univ \ S, Finset.mem_univ _, Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)⟩)
      fun (S : Finset ι) _ ↦ ?_
    rw [mul_comm,
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k ↦ k ∈ Finset.univ \ S)]
    congr 1
    · refine Finset.prod_congr ?_ fun k hk ↦ ?_
      · ext k; simp [Finset.mem_sdiff]
      · exact (ite_eq_left_iff.mpr fun h ↦ False.elim (h (Finset.mem_filter.mp hk).2)).symm
    · refine Finset.prod_congr ?_ fun k hk ↦ ?_
      · ext k; simp [Finset.mem_sdiff]
      · exact (ite_eq_right_iff.mpr fun h ↦ False.elim ((Finset.mem_filter.mp hk).2 h)).symm
  simp_rw [hprod, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun θ _ ↦
    congrArg (· * G θ) (Finset.prod_congr rfl fun k _ ↦ by split_ifs <;> rfl)

private lemma spectralNorm_singleModeOp_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ : ι → Type*} [∀ k, Fintype (Θ k)] [∀ k, DecidableEq (Θ k)]
    (k : ι) (M : Matrix (Θ k) (Θ k) ℝ) :
    spectralNorm (modeKronOp (Function.update (fun j ↦ (1 : Matrix (Θ j) (Θ j) ℝ)) k M)) ≤
      spectralNorm M := by
  let A := modeKronOp (Function.update (fun j ↦ (1 : Matrix (Θ j) (Θ j) ℝ)) k M)
  refine (spectralNorm_le_iff (spectralNorm_nonneg M)).mpr fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (spectralNorm_nonneg M) (norm_nonneg x))).mp ?_
  let e := Equiv.piSplitAt k Θ
  let slice : ((j : {j : ι // j ≠ k}) → Θ j) → EuclideanSpace ℝ (Θ k) :=
    fun rest ↦ WithLp.toLp 2 fun t ↦ x.ofLp (e.symm (t, rest))
  have hnorm_Ax : ‖A.toEuclideanLin x‖ ^ 2 =
      ∑ rest : (j : {j : ι // j ≠ k}) → Θ j, ‖M.toEuclideanLin (slice rest)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine (Fintype.sum_equiv e (fun y ↦ ‖(A.toEuclideanLin x) y‖ ^ 2)
      (fun p ↦ ‖(A.toEuclideanLin x) (e.symm p)‖ ^ 2) fun y ↦ by simp).trans ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun rest _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun t _ ↦ congrArg (fun z : ℝ ↦ ‖z‖ ^ 2) ?_
    change (A *ᵥ x.ofLp) (e.symm (t, rest)) = (M *ᵥ (slice rest).ofLp) t
    simp only [A, Matrix.mulVec, dotProduct, modeKronOp_apply]
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_eq_single rest]
    · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
        Function.update_self,
        Finset.prod_eq_one (fun j hj ↦ by
          have hjk : j ≠ k := Finset.ne_of_mem_erase hj
          simp [e, Equiv.piSplitAt_symm_apply, hjk]), mul_one]
      simp [e, Equiv.piSplitAt_symm_apply, slice]
    · intro rest' _ hne
      obtain ⟨⟨j, hjk⟩, hj⟩ := Function.ne_iff.mp hne
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by
        simp [e, Equiv.piSplitAt_symm_apply, hjk, hj.symm]), zero_mul]
    · exact fun h ↦ False.elim (h (Finset.mem_univ rest))
  have hnorm_x : ‖x‖ ^ 2 = ∑ rest : (j : {j : ι // j ≠ k}) → Θ j, ‖slice rest‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine (Fintype.sum_equiv e (fun y ↦ ‖x y‖ ^ 2) (fun p ↦ ‖x (e.symm p)‖ ^ 2)
      fun y ↦ by simp).trans ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun rest _ ↦ by rw [EuclideanSpace.norm_sq_eq]
  rw [hnorm_Ax, mul_pow, hnorm_x, Finset.mul_sum]
  exact Finset.sum_le_sum fun rest _ ↦ by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_toEuclideanLin_le_spectralNorm M _) 2

private lemma spectralNorm_modeKronOp_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω Θ : ι → Type*} [∀ k, Fintype (Ω k)] [∀ k, Fintype (Θ k)] [∀ k, DecidableEq (Θ k)]
    (A : (k : ι) → Matrix (Ω k) (Θ k) ℝ) :
    spectralNorm (modeKronOp A) ≤ ∏ k : ι, spectralNorm (A k) := by
  have hsq : ∀ B : (k : ι) → Matrix (Θ k) (Θ k) ℝ,
      spectralNorm (modeKronOp B) ≤ ∏ k : ι, spectralNorm (B k) := fun B ↦ by
    have hpart : ∀ s : Finset ι,
        spectralNorm (modeKronOp (fun k ↦ if k ∈ s then B k else 1)) ≤
          ∏ k ∈ s, spectralNorm (B k) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.notMem_empty, ↓reduceIte, modeKronOp_one, Finset.prod_empty]
        refine (spectralNorm_le_iff zero_le_one).mpr fun x ↦ ?_
        have hx1 : (1 : Matrix ((k : ι) → Θ k) ((k : ι) → Θ k) ℝ).toEuclideanLin x = x := by
          ext i; change ((1 : Matrix _ _ ℝ) *ᵥ x.ofLp) i = x.ofLp i; simp
        rw [hx1, one_mul]
      | insert k s hk ih =>
        have hfac : modeKronOp (fun j ↦ if j ∈ insert k s then B j else 1) =
            modeKronOp (Function.update (fun j ↦ (1 : Matrix (Θ j) (Θ j) ℝ)) k (B k)) *
              modeKronOp (fun j ↦ if j ∈ s then B j else 1) := by
          rw [modeKronOp_mul]
          exact congrArg modeKronOp (funext fun j ↦ by
            by_cases hjk : j = k
            · subst hjk; simp [hk]
            · simp [hjk])
        rw [hfac, Finset.prod_insert hk]
        exact (spectralNorm_mul_le _ _).trans
          (mul_le_mul (spectralNorm_singleModeOp_le k (B k)) ih (spectralNorm_nonneg _)
            (spectralNorm_nonneg _))
    simpa using hpart Finset.univ
  refine (sq_le_sq₀ (spectralNorm_nonneg _)
    (Finset.prod_nonneg fun k _ ↦ spectralNorm_nonneg (A k))).mp ?_
  rw [← spectralNorm_transpose_mul_self, modeKronOp_transpose, modeKronOp_mul, ← Finset.prod_pow]
  exact (hsq (fun k ↦ (A k)ᵀ * A k)).trans_eq
    (Finset.prod_congr rfl fun k _ ↦ spectralNorm_transpose_mul_self (A k))

private lemma prod_le_one_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (mul_le_mul_of_nonneg_right (h1 a (Finset.mem_insert_self a s))
      (Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))).trans
      ((one_mul _).trans_le (ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))))

private lemma spectralNorm_modeKronOp_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω Θ : ι → Type*} [∀ k, Fintype (Ω k)] [∀ k, Fintype (Θ k)] [∀ k, DecidableEq (Θ k)]
    {A : (k : ι) → Matrix (Ω k) (Θ k) ℝ} (hA : ∀ k : ι, spectralNorm (A k) ≤ 1) :
    spectralNorm (modeKronOp A) ≤ 1 :=
  (spectralNorm_modeKronOp_le A).trans
    (prod_le_one_of_nonneg Finset.univ _ (fun k _ ↦ spectralNorm_nonneg (A k)) fun k _ ↦ hA k)

private lemma spectralNorm_modeKronOp_le_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω Θ : ι → Type*} [∀ k, Fintype (Ω k)] [∀ k, Fintype (Θ k)] [∀ k, DecidableEq (Θ k)]
    {A : (k : ι) → Matrix (Ω k) (Θ k) ℝ} (hA : ∀ k : ι, spectralNorm (A k) ≤ 1) (k₀ : ι) :
    spectralNorm (modeKronOp A) ≤ spectralNorm (A k₀) := by
  refine (spectralNorm_modeKronOp_le A).trans ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ spectralNorm (A k)) (Finset.mem_univ k₀)]
  exact mul_le_of_le_one_right (spectralNorm_nonneg _)
    (prod_le_one_of_nonneg _ _ (fun k _ ↦ spectralNorm_nonneg (A k)) fun k _ ↦ hA k)

private lemma rank_and_minPosSingularValue_of_sv_ge {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] {M : Matrix m n ℝ} {r : ℕ} {σ_min : ℝ} (hσ : 0 < σ_min)
    (hrk : M.rank ≤ r) (hsv : σ_min ≤ M.singularValue (r - 1)) :
    1 ≤ r ∧ M.rank = r ∧ 0 < M.rank ∧ σ_min ≤ M.minPosSingularValue := by
  have hlt : r - 1 < M.rank := (singularValue_pos_iff M (r - 1)).mp (lt_of_lt_of_le hσ hsv)
  have hr1 : 1 ≤ r := by omega
  have hMeq : M.rank = r := by omega
  have hMpos : 0 < M.rank := by omega
  have hmin : M.minPosSingularValue = M.singularValue (r - 1) := by
    rw [minPosSingularValue_eq_rthSingularValue_rank hMpos,
      rthSingularValue_of_one_le (hMeq ▸ hr1), singularValue_def, hMeq]
  exact ⟨hr1, hMeq, hMpos, hmin ▸ hsv⟩

end PrivateHelpers

/-! ### 2. First-Order Left Singular Subspace Expansion and HOSVD Perturbation Bound -/

section HosvdPerturbation

private lemma exists_polar_right_basis {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {B : Matrix m n ℝ} {r : ℕ} (hr : 1 ≤ r)
    {U : Matrix m (Fin r) ℝ} (hU : IsTopLeftSingularBasis B r U)
    (hσ : 0 < B.singularValue (r - 1)) :
    ∃ (V : Matrix n (Fin r) ℝ) (S_sqrt S_inv_sqrt : Matrix (Fin r) (Fin r) ℝ),
      V.IsOrthonormalCols ∧ B * V = U * S_sqrt ∧ Bᵀ * U = V * S_sqrt ∧
      S_sqrt * S_inv_sqrt = 1 ∧ S_inv_sqrtᵀ = S_inv_sqrt ∧
      (∀ v : EuclideanSpace ℝ (Fin r), B.singularValue (r - 1) * ‖v‖ ≤
        ‖S_sqrt.toEuclideanLin v‖) := by
  have hr0 : r ≠ 0 := by omega
  set S : Matrix (Fin r) (Fin r) ℝ := Uᵀ * B * Bᵀ * U
  have hS_symm : Sᵀ = S := by simp [S, transpose_mul, Matrix.mul_assoc]
  have hS_quad : ∀ x : EuclideanSpace ℝ (Fin r),
      B.singularValue (r - 1) ^ 2 * ‖x‖ ^ 2 ≤ ⟪x, S.toEuclideanLin x⟫_ℝ := fun x ↦ by
    have hinner : ⟪x, S.toEuclideanLin x⟫_ℝ = ‖Bᵀ.toEuclideanLin (U.toEuclideanLin x)‖ ^ 2 := by
      simp only [S, Matrix.mul_assoc, mul_toEuclideanLin_apply]
      rw [real_inner_comm, inner_toEuclideanLin_transpose, inner_toEuclideanLin_transpose,
        transpose_transpose, real_inner_self_eq_norm_sq]
    rw [hinner, ← hU.1.norm_toEuclideanLin x]
    have hlow := hU.2.2.1 (U.toEuclideanLin x) ⟨x, rfl⟩
    simp only [hr0, ↓reduceIte] at hlow
    exact (mul_pow _ _ _).symm.trans_le (pow_le_pow_left₀ (by positivity) hlow 2)
  obtain ⟨S_sqrt, S_inv_sqrt, _, _, hSis_symm, hS_mul, _, hSs_mul, hSis_mul, hSis_S, _, _,
    hS_low⟩ := exists_sqrt_inv_of_quad_ge hσ hS_symm hS_quad
  let V : Matrix n (Fin r) ℝ := Bᵀ * U * S_inv_sqrt
  have hV_orth : V.IsOrthonormalCols := isOrthonormalCols_iff.mpr <| by
    simpa only [V, S, transpose_mul, transpose_transpose, Matrix.mul_assoc] using hSis_S
  have hUU_BB : U * Uᵀ * (B * Bᵀ * U) = B * Bᵀ * U := by
    refine Matrix.toEuclideanLin.injective (LinearMap.ext fun x ↦ ?_)
    have hmem : (B * Bᵀ * U).toEuclideanLin x ∈ LinearMap.range U.toEuclideanLin := by
      simpa only [mul_toEuclideanLin_apply] using hU.2.1 (U.toEuclideanLin x) ⟨x, rfl⟩
    rw [mul_toEuclideanLin_apply]
    change (LinearMap.toContinuousLinearMap (U * Uᵀ).toEuclideanLin) _ = _
    rw [hU.1.toEuclideanLin_mul_transpose_eq_starProjection]
    exact Submodule.starProjection_eq_self_iff.mpr hmem
  refine ⟨V, S_sqrt, S_inv_sqrt, hV_orth, ?_, ?_, hSs_mul, hSis_symm, hS_low⟩
  · calc B * V = (B * Bᵀ * U) * S_inv_sqrt := by simp only [V, Matrix.mul_assoc]
      _ = U * Uᵀ * (B * Bᵀ * U) * S_inv_sqrt := by rw [hUU_BB]
      _ = U * (S * S_inv_sqrt) := by simp only [S, Matrix.mul_assoc]
      _ = U * S_sqrt := by rw [hS_mul]
  · simp only [V, Matrix.mul_assoc, hSis_mul, Matrix.mul_one]

private lemma proj_mul_eq_mul_proj_of_isTopLeftSingularBasis
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {B : Matrix m n ℝ} {r : ℕ} (hr : 1 ≤ r)
    {Uhat : Matrix m (Fin r) ℝ} (hUhat : IsTopLeftSingularBasis B r Uhat)
    {Vhat : Matrix n (Fin r) ℝ} (hVhat : IsTopLeftSingularBasis Bᵀ r Vhat)
    (hgap : B.singularValue r < B.singularValue (r - 1)) :
    Uhat * Uhatᵀ * B = B * Vhat * Vhatᵀ := by
  have hr0 : r ≠ 0 := by omega
  have hσ : 0 < B.singularValue (r - 1) := lt_of_le_of_lt (B.singularValue_nonneg r) hgap
  obtain ⟨V₀, S_sqrt, S_inv_sqrt, hV₀_orth, hBV₀, hBtU, hSs_inv, hSis_symm, hS_low⟩ :=
    exists_polar_right_basis hr hUhat hσ
  have hV₀_top : IsTopLeftSingularBasis Bᵀ r V₀ := by
    refine (isTopLeftSingularBasis_def Bᵀ r V₀).mpr ⟨hV₀_orth, ?_, ?_, ?_⟩
    · rintro _ ⟨c, rfl⟩
      have hBB : (Bᵀ * Bᵀᵀ) * V₀ = V₀ * (S_sqrt * S_sqrt) := by
        rw [transpose_transpose, Matrix.mul_assoc, hBV₀, ← Matrix.mul_assoc, hBtU, Matrix.mul_assoc]
      rw [← mul_toEuclideanLin_apply, hBB, mul_toEuclideanLin_apply]; exact ⟨_, rfl⟩
    · rintro _ ⟨c, rfl⟩
      simp only [hr0, ↓reduceIte, singularValue_transpose, transpose_transpose,
        hV₀_orth.norm_toEuclideanLin]
      rw [← mul_toEuclideanLin_apply, hBV₀, mul_toEuclideanLin_apply, hUhat.1.norm_toEuclideanLin]
      exact hS_low c
    · intro y hy
      rw [singularValue_transpose, transpose_transpose]
      have hBy_orth : B.toEuclideanLin y ∈ (LinearMap.range Uhat.toEuclideanLin)ᗮ := by
        rintro _ ⟨c, rfl⟩
        rw [← inner_transpose_toEuclideanLin_left, ← mul_toEuclideanLin_apply, hBtU,
          mul_toEuclideanLin_apply]
        exact Submodule.inner_right_of_mem_orthogonal
          (LinearMap.mem_range.mpr ⟨S_sqrt.toEuclideanLin c, rfl⟩) hy
      set w := B.toEuclideanLin y
      have hsq : ‖w‖ ^ 2 ≤ (B.singularValue r * ‖y‖) * ‖w‖ := by
        calc ‖w‖ ^ 2 = ⟪w, w⟫_ℝ := (real_inner_self_eq_norm_sq w).symm
          _ = ⟪y, Bᵀ.toEuclideanLin w⟫_ℝ := inner_toEuclideanLin_transpose B y w
          _ ≤ ‖y‖ * ‖Bᵀ.toEuclideanLin w‖ := real_inner_le_norm _ _
          _ ≤ ‖y‖ * (B.singularValue r * ‖w‖) :=
              mul_le_mul_of_nonneg_left (hUhat.2.2.2 w hBy_orth) (norm_nonneg y)
          _ = (B.singularValue r * ‖y‖) * ‖w‖ := by ring
      rcases eq_or_lt_of_le (norm_nonneg w) with hw0 | hw_pos
      · rw [← hw0]; exact mul_nonneg (B.singularValue_nonneg r) (norm_nonneg y)
      · exact le_of_mul_le_mul_right (by simpa only [sq] using hsq) hw_pos
  have hgap' : 0 < Bᵀ.singularValue (r - 1) - Bᵀ.singularValue r - spectralNorm (Bᵀ - Bᵀ) := by
    simp only [singularValue_transpose, sub_self, spectralNorm_zero, sub_zero, sub_pos]; exact hgap
  have hwedin := wedin_sinTheta_bound hr hV₀_top hVhat hgap'
  simp only [sub_self, spectralNorm_zero, zero_div] at hwedin
  have hVV : V₀ * V₀ᵀ = Vhat * Vhatᵀ :=
    sub_eq_zero.mp ((spectralNorm_eq_zero_iff _).mp (le_antisymm hwedin (spectralNorm_nonneg _)))
  have hV₀T : V₀ᵀ = S_inv_sqrt * Uhatᵀ * B := by
    calc V₀ᵀ = (V₀ * (1 : Matrix (Fin r) (Fin r) ℝ))ᵀ := by rw [Matrix.mul_one]
      _ = (V₀ * (S_sqrt * S_inv_sqrt))ᵀ := by rw [hSs_inv]
      _ = ((Bᵀ * Uhat) * S_inv_sqrt)ᵀ := by rw [← Matrix.mul_assoc, ← hBtU]
      _ = S_inv_sqrtᵀ * (Bᵀ * Uhat)ᵀ := by rw [transpose_mul]
      _ = S_inv_sqrt * Uhatᵀ * B := by
          rw [hSis_symm, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  calc Uhat * Uhatᵀ * B = Uhat * (S_sqrt * S_inv_sqrt) * Uhatᵀ * B := by
        rw [hSs_inv, Matrix.mul_one]
    _ = (Uhat * S_sqrt) * (S_inv_sqrt * Uhatᵀ * B) := by simp only [Matrix.mul_assoc]
    _ = B * (V₀ * V₀ᵀ) := by rw [← hBV₀, ← hV₀T, Matrix.mul_assoc]
    _ = B * Vhat * Vhatᵀ := by rw [hVV, ← Matrix.mul_assoc]

private lemma rowProj_eq_mul_transpose_of_isTopLeftSingularBasis
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {r : ℕ} (hArank : A.rank = r)
    {V : Matrix n (Fin r) ℝ} (hV : IsTopLeftSingularBasis Aᵀ r V) : V * Vᵀ = rowProj A := by
  have hVtA : V * Vᵀ * Aᵀ = Aᵀ :=
    (isTopLeftSingularBasis_iff_of_rank_eq (by rw [rank_transpose, hArank]) V).1 hV |>.2
  have hrange : LinearMap.range V.toEuclideanLin = LinearMap.range Aᵀ.toEuclideanLin :=
    (Submodule.eq_of_le_of_finrank_eq
      (by rintro _ ⟨x, rfl⟩
          exact ⟨(Vᵀ * Aᵀ).toEuclideanLin x, by rw [← mul_toEuclideanLin_apply, ← Matrix.mul_assoc,
            hVtA]⟩)
      (by rw [← Matrix.rank_eq_finrank_range_toEuclideanLin,
        ← Matrix.rank_eq_finrank_range_toEuclideanLin, rank_transpose, hArank,
        hV.1.rank_eq_card, Fintype.card_fin])).symm
  apply Matrix.toEuclideanLin.injective
  change (V * Vᵀ).toEuclideanLin = (colProj Aᴴ).toEuclideanLin
  have hA : Aᴴ = Aᵀ := rfl; rw [hA, toEuclideanLin_colProj]
  apply LinearMap.ext; intro x
  have h1 : (V * Vᵀ).toEuclideanLin x = (LinearMap.range V.toEuclideanLin).starProjection x :=
    DFunLike.congr_fun hV.1.toEuclideanLin_mul_transpose_eq_starProjection x
  have hsp : (LinearMap.range V.toEuclideanLin).starProjection x =
      (LinearMap.range Aᵀ.toEuclideanLin).starProjection x :=
    DFunLike.congr_fun (congrArg (fun S : Submodule ℝ (EuclideanSpace ℝ n) ↦
      (S.starProjection : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n)) hrange) x
  exact h1.trans hsp

private lemma spectralNorm_one_sub_proj_mul_le_singularValue
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {B : Matrix m n ℝ} {r : ℕ} {U : Matrix m (Fin r) ℝ} (hU : IsTopLeftSingularBasis B r U) :
    spectralNorm ((1 - U * Uᵀ) * B) ≤ B.singularValue r := by
  rw [← spectralNorm_transpose, Matrix.transpose_mul,
    show (1 - U * Uᵀ)ᵀ = 1 - U * Uᵀ by simp [Matrix.transpose_mul]]
  refine (spectralNorm_le_iff (B.singularValue_nonneg r)).mpr fun x ↦ ?_
  rw [mul_toEuclideanLin_apply]
  have hmem : (1 - U * Uᵀ).toEuclideanLin x ∈ (LinearMap.range U.toEuclideanLin)ᗮ := by
    change (LinearMap.toContinuousLinearMap (1 - U * Uᵀ).toEuclideanLin) x ∈ _
    rw [hU.1.toEuclideanLin_one_sub_mul_transpose_eq_starProjection]
    exact (LinearMap.range U.toEuclideanLin)ᗮ.starProjection_apply_mem x
  exact (hU.2.2.2 _ hmem).trans (mul_le_mul_of_nonneg_left
    ((norm_toEuclideanLin_le_spectralNorm _ x).trans
      (mul_le_of_le_one_left (norm_nonneg x) hU.1.spectralNorm_one_sub_mul_transpose_self_le_one))
    (B.singularValue_nonneg r))

private lemma matrixFrobNorm_proj_sub_mul_approx
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {r : ℕ} (hr : 1 ≤ r) {A E : Matrix m n ℝ} (hArank : A.rank = r)
    {U Uhat : Matrix m (Fin r) ℝ} (hU : IsTopLeftSingularBasis A r U)
    (hUhat : IsTopLeftSingularBasis (A + E) r Uhat) {σ_min : ℝ} (hσ : 0 < σ_min)
    (hmin : σ_min ≤ A.singularValue (r - 1)) (hE : 8 * spectralNorm E ≤ σ_min) :
    let P := U * Uᵀ; let Phat := Uhat * Uhatᵀ; let Q := rowProj A
    matrixFrobNorm ((Phat - P) * A - (1 - P) * E * Q) ≤
      ((16 / 7 : ℝ) * Real.sqrt r + 48 / 7) * (spectralNorm E * matrixFrobNorm E / σ_min) := by
  intro P Phat Q
  set Ahat := A + E
  have hPA : P * A = A := (isTopLeftSingularBasis_iff_of_rank_eq hArank U).1 hU |>.2
  have h1PA : (1 - P) * A = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPA, sub_self]
  have hPP : P * P = P := by
    dsimp only [P]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U Uᵀ, isOrthonormalCols_iff.mp hU.1, Matrix.one_mul]
  have h1Phat_idem : (1 - Phat) * (1 - Phat) = 1 - Phat := by
    have hPh : Phat * Phat = Phat := by
      dsimp only [Phat]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uhatᵀ Uhat Uhatᵀ, isOrthonormalCols_iff.mp hUhat.1,
        Matrix.one_mul]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPh]; abel
  have h1PP : (1 - P) * P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPP, sub_self]
  have hAr_zero : A.singularValue r = 0 := singularValue_eq_zero_of_rank_le hArank.le
  have hweyl_r : Ahat.singularValue r ≤ spectralNorm E := by
    have hw := abs_singularValue_sub_le Ahat A r
    rw [show Ahat - A = E by simp [Ahat], hAr_zero, sub_zero,
      abs_of_nonneg (Ahat.singularValue_nonneg r)] at hw; exact hw
  have hweyl_r1 : (7 / 8 : ℝ) * σ_min ≤ Ahat.singularValue (r - 1) := by
    have hw := (abs_sub_le_iff.mp (abs_singularValue_sub_le A Ahat (r - 1))).1
    rw [show A - Ahat = -E by simp [Ahat], spectralNorm_neg] at hw; linarith
  have hr_le_n : r ≤ Fintype.card n := hArank ▸ A.rank_le_card_width
  obtain ⟨V, hV⟩ := exists_isTopLeftSingularBasis Aᵀ hr_le_n
  obtain ⟨Vhat, hVhat⟩ := exists_isTopLeftSingularBasis Ahatᵀ hr_le_n
  have hQ_eq : Q = V * Vᵀ := (rowProj_eq_mul_transpose_of_isTopLeftSingularBasis hArank hV).symm
  let Qhat := Vhat * Vhatᵀ
  have hPhat_Ahat : Phat * Ahat = Ahat * Qhat :=
    (proj_mul_eq_mul_proj_of_isTopLeftSingularBasis hr hUhat hVhat (by linarith)).trans
      (Matrix.mul_assoc Ahat Vhat Vhatᵀ)
  have hP_diff : spectralNorm (P - Phat) ≤ (8 / 7 : ℝ) * spectralNorm E / σ_min := by
    have hgapA : 0 < A.singularValue (r - 1) - A.singularValue r - spectralNorm (Ahat - A) := by
      rw [show Ahat - A = E by simp [Ahat], hAr_zero]; linarith
    refine (wedin_sinTheta_bound hr hU hUhat hgapA).trans ?_
    rw [show Ahat - A = E by simp [Ahat], hAr_zero, sub_zero, div_le_div_iff₀ (by linarith) hσ]
    nlinarith [spectralNorm_nonneg E]
  have hQ_diff : spectralNorm (Qhat - Q) ≤ (8 / 7 : ℝ) * spectralNorm E / σ_min := by
    have hgapAt :
        0 < Aᵀ.singularValue (r - 1) - Aᵀ.singularValue r - spectralNorm (Ahatᵀ - Aᵀ) := by
      rw [singularValue_transpose, singularValue_transpose, ← Matrix.transpose_sub,
        spectralNorm_transpose, show Ahat - A = E by simp [Ahat], hAr_zero]; linarith
    rw [hQ_eq, spectralNorm_sub_rev]
    refine (wedin_sinTheta_bound hr hV hVhat hgapAt).trans ?_
    rw [singularValue_transpose, singularValue_transpose, ← Matrix.transpose_sub,
      spectralNorm_transpose, show Ahat - A = E by simp [Ahat], hAr_zero, sub_zero,
      div_le_div_iff₀ (by linarith) hσ]
    nlinarith [spectralNorm_nonneg E]
  have hP_1Phat : P * (1 - Phat) = P * (P - Phat) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sub, hPP]
  have h1P_Phat : (1 - P) * Phat = (1 - P) * (Phat - P) := by rw [Matrix.mul_sub, h1PP, sub_zero]
  have hsplit : (Phat - P) * A - (1 - P) * E * Q =
      (- (P * (1 - Phat) * Ahat) + P * (1 - Phat) * E) +
        ((1 - P) * E * (Qhat - Q) + - ((1 - P) * Phat * E)) := by
    have hA_eq : A = Ahat - E := by simp [Ahat]
    have h1 : P * (Phat - P) * A = - (P * (1 - Phat) * Ahat) + P * (1 - Phat) * E := by
      rw [Matrix.mul_sub, hPP, show P * Phat - P = - (P * (1 - Phat)) by
        rw [Matrix.mul_sub, Matrix.mul_one, neg_sub]]
      conv_lhs => rhs; rw [hA_eq]
      simp only [Matrix.neg_mul, Matrix.mul_sub]; abel
    have h2 : (1 - P) * (Phat - P) * A - (1 - P) * E * Q =
        (1 - P) * E * (Qhat - Q) + - ((1 - P) * Phat * E) := by
      rw [Matrix.mul_sub, h1PP, sub_zero]
      conv_lhs => lhs; rhs; rw [hA_eq]
      rw [Matrix.mul_sub ((1 - P) * Phat), Matrix.mul_assoc (1 - P) Phat Ahat, hPhat_Ahat,
        show Ahat = A + E from rfl, Matrix.add_mul, Matrix.mul_add (1 - P),
        ← Matrix.mul_assoc (1 - P) A Qhat, h1PA, Matrix.zero_mul, zero_add]
      simp only [Matrix.mul_sub, Matrix.mul_assoc]; abel
    calc (Phat - P) * A - (1 - P) * E * Q
        = ((P + (1 - P)) * (Phat - P)) * A - (1 - P) * E * Q := by
          rw [add_sub_cancel, Matrix.one_mul]
      _ = P * (Phat - P) * A + ((1 - P) * (Phat - P) * A - (1 - P) * E * Q) := by
          simp only [Matrix.add_mul]; abel
      _ = (- (P * (1 - Phat) * Ahat) + P * (1 - Phat) * E) +
            ((1 - P) * E * (Qhat - Q) + - ((1 - P) * Phat * E)) := by rw [h1, h2]
  have hP_norm : spectralNorm P ≤ 1 := hU.1.spectralNorm_mul_transpose_self_le_one
  have h1P_norm : spectralNorm (1 - P) ≤ 1 := hU.1.spectralNorm_one_sub_mul_transpose_self_le_one
  have hPrank : P.rank ≤ r :=
    (Matrix.rank_mul_le_left U Uᵀ).trans_eq (by rw [hU.1.rank_eq_card, Fintype.card_fin])
  have h_nn : 0 ≤ (8 / 7 : ℝ) * spectralNorm E / σ_min :=
    div_nonneg (mul_nonneg (by norm_num) (spectralNorm_nonneg E)) hσ.le
  have hEF_nn : 0 ≤ spectralNorm E * matrixFrobNorm E / σ_min :=
    div_nonneg (mul_nonneg (spectralNorm_nonneg E) (matrixFrobNorm_nonneg E)) hσ.le
  have hterm1 : matrixFrobNorm (- (P * (1 - Phat) * Ahat)) ≤
      (8 / 7 : ℝ) * Real.sqrt r * (spectralNorm E * matrixFrobNorm E / σ_min) := by
    have hfac : P * (1 - Phat) * Ahat = P * (P - Phat) * ((1 - Phat) * Ahat) := by
      calc P * (1 - Phat) * Ahat = P * ((1 - Phat) * (1 - Phat) * Ahat) := by
            rw [h1Phat_idem]; simp only [Matrix.mul_assoc]
        _ = P * (P - Phat) * ((1 - Phat) * Ahat) := by
            rw [← hP_1Phat]; simp only [Matrix.mul_assoc]
    rw [matrixFrobNorm_neg, hfac]
    have hrk_le : (P * (P - Phat) * ((1 - Phat) * Ahat)).rank ≤ r :=
      (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_left P _).trans hPrank)
    have hspec : spectralNorm (P * (P - Phat) * ((1 - Phat) * Ahat)) ≤
        ((8 / 7 : ℝ) * spectralNorm E / σ_min) * matrixFrobNorm E :=
      ((spectralNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (spectralNorm_mul_le _ _)
        (spectralNorm_nonneg _))).trans ((mul_le_mul (mul_le_mul hP_norm hP_diff
        (spectralNorm_nonneg _) zero_le_one) (spectralNorm_one_sub_proj_mul_le_singularValue hUhat)
        (spectralNorm_nonneg _) (mul_nonneg zero_le_one h_nn)).trans (by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left
            (hweyl_r.trans (l2_opNorm_le_matrixFrobNorm E)) h_nn))
    calc matrixFrobNorm (P * (P - Phat) * ((1 - Phat) * Ahat))
        ≤ Real.sqrt (P * (P - Phat) * ((1 - Phat) * Ahat)).rank *
            spectralNorm (P * (P - Phat) * ((1 - Phat) * Ahat)) :=
          matrixFrobNorm_le_sqrt_rank_mul_l2_opNorm _
      _ ≤ Real.sqrt r * (((8 / 7 : ℝ) * spectralNorm E / σ_min) * matrixFrobNorm E) :=
          mul_le_mul (Real.sqrt_le_sqrt (Nat.cast_le.mpr hrk_le)) hspec
            (spectralNorm_nonneg _) (Real.sqrt_nonneg _)
      _ = (8 / 7 : ℝ) * Real.sqrt r * (spectralNorm E * matrixFrobNorm E / σ_min) := by ring
  have hterm2 : matrixFrobNorm (P * (1 - Phat) * E) ≤
      (8 / 7 : ℝ) * (spectralNorm E * matrixFrobNorm E / σ_min) := by
    rw [hP_1Phat, Matrix.mul_assoc]
    exact ((matrixFrobNorm_mul_le_l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left
      (matrixFrobNorm_mul_le_l2_opNorm_mul _ _) (spectralNorm_nonneg _))).trans
      ((mul_le_mul hP_norm (mul_le_mul_of_nonneg_right hP_diff (matrixFrobNorm_nonneg _))
        (mul_nonneg (spectralNorm_nonneg _) (matrixFrobNorm_nonneg _)) zero_le_one).trans_eq
        (by ring))
  have hterm3 : matrixFrobNorm ((1 - P) * E * (Qhat - Q)) ≤
      (8 / 7 : ℝ) * (spectralNorm E * matrixFrobNorm E / σ_min) :=
    ((matrixFrobNorm_mul_le_mul_l2_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (matrixFrobNorm_mul_le_l2_opNorm_mul _ _) (spectralNorm_nonneg _))).trans
      ((mul_le_mul (mul_le_mul_of_nonneg_right h1P_norm (matrixFrobNorm_nonneg _)) hQ_diff
        (spectralNorm_nonneg _)
          (mul_nonneg zero_le_one (matrixFrobNorm_nonneg _))).trans_eq (by ring))
  have hterm4 : matrixFrobNorm (- ((1 - P) * Phat * E)) ≤
      (8 / 7 : ℝ) * (spectralNorm E * matrixFrobNorm E / σ_min) := by
    rw [matrixFrobNorm_neg, h1P_Phat, Matrix.mul_assoc]
    have hP_diff' : spectralNorm (Phat - P) ≤ (8 / 7 : ℝ) * spectralNorm E / σ_min := by
      rw [spectralNorm_sub_rev]; exact hP_diff
    exact ((matrixFrobNorm_mul_le_l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left
      (matrixFrobNorm_mul_le_l2_opNorm_mul _ _) (spectralNorm_nonneg _))).trans
      ((mul_le_mul h1P_norm (mul_le_mul_of_nonneg_right hP_diff' (matrixFrobNorm_nonneg _))
        (mul_nonneg (spectralNorm_nonneg _) (matrixFrobNorm_nonneg _)) zero_le_one).trans_eq
        (by ring))
  have hsum : matrixFrobNorm ((Phat - P) * A - (1 - P) * E * Q) ≤
      ((8 / 7 : ℝ) * Real.sqrt r + 24 / 7) * (spectralNorm E * matrixFrobNorm E / σ_min) := by
    rw [hsplit]
    exact ((matrixFrobNorm_add_le _ _).trans (add_le_add (matrixFrobNorm_add_le _ _)
      (matrixFrobNorm_add_le _ _))).trans (by linarith [hterm1, hterm2, hterm3, hterm4])
  exact hsum.trans (mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg r]) hEF_nn)

open scoped Matrix.Norms.Frobenius in
/-- **First-order left singular subspace projection expansion**: for a rank-`r` matrix `A`
(`1 ≤ r`) with `σ_{r - 1}(A) ≥ σ_min > 0`, top-`r` left singular basis `U`, and perturbation
`E` satisfying `8 * spectralNorm E ≤ σ_min`, any top-`r` left singular basis `Uhat` of `A + E`
satisfies
`‖(Uhat * Uhatᵀ - U * Uᵀ) * A - (1 - U * Uᵀ) * E * rowProj A‖ ≤
  ((16 / 7 : ℝ) * Real.sqrt r + 48 / 7) * (spectralNorm E * ‖E‖ / σ_min)`
in the matrix Frobenius norm. -/
theorem matrix_proj_sub_mul_approx
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {r : ℕ} (hr : 1 ≤ r)
    {A E : Matrix m n ℝ} (hArank : A.rank = r)
    {U Uhat : Matrix m (Fin r) ℝ}
    (hU : IsTopLeftSingularBasis A r U)
    (hUhat : IsTopLeftSingularBasis (A + E) r Uhat)
    {σ_min : ℝ} (hσ : 0 < σ_min)
    (hmin : σ_min ≤ A.singularValue (r - 1))
    (hE : 8 * spectralNorm E ≤ σ_min) :
    let P := U * Uᵀ
    let Phat := Uhat * Uhatᵀ
    let Q := rowProj A
    ‖(Phat - P) * A - (1 - P) * E * Q‖ ≤
      ((16 / 7 : ℝ) * Real.sqrt r + 48 / 7) * (spectralNorm E * ‖E‖ / σ_min) := by
  intro P Phat Q
  rw [← matrixFrobNorm_eq_frobenius_norm ((Phat - P) * A - (1 - P) * E * Q),
    ← matrixFrobNorm_eq_frobenius_norm E]
  exact matrixFrobNorm_proj_sub_mul_approx hr hArank hU hUhat hσ hmin hE

/-- Dimension-dependent constant `10 * d + 9 * 2 ^ d` governing the second-order residual in
truncated HOSVD perturbation bounds. -/
@[expose] def hosvdPerturbConst (d : ℕ) : ℝ := 10 * (d : ℝ) + 9 * (2 : ℝ) ^ d

/-- Definitional expansion of `Matrix.hosvdPerturbConst`. -/
theorem hosvdPerturbConst_def :
    hosvdPerturbConst = fun d : ℕ ↦ 10 * (d : ℝ) + 9 * (2 : ℝ) ^ d := rfl

/-- Pointwise evaluation of `Matrix.hosvdPerturbConst`. -/
@[simp, grind =]
theorem hosvdPerturbConst_apply (d : ℕ) :
    hosvdPerturbConst d = 10 * (d : ℝ) + 9 * (2 : ℝ) ^ d := rfl

private lemma isTopLeftSingularBasis_submatrix_cast {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {B : Matrix m n ℝ} {r₁ r₂ : ℕ} (h : r₁ = r₂)
    {U : Matrix m (Fin r₁) ℝ} (hU : IsTopLeftSingularBasis B r₁ U) :
    IsTopLeftSingularBasis B r₂ (U.submatrix id (Fin.cast h.symm)) := by
  subst h; simpa using hU

private lemma submatrix_cast_mul_transpose {m : Type*} {r₁ r₂ : ℕ} (h : r₁ = r₂)
    (U : Matrix m (Fin r₁) ℝ) :
    (U.submatrix id (Fin.cast h.symm)) * (U.submatrix id (Fin.cast h.symm))ᵀ = U * Uᵀ := by
  subst h; simp

private lemma multilinearContract_proj_eq_self_of_modeUnfold {d : ℕ} {n : Fin d → ℕ}
    {P : (k : Fin d) → Matrix (Fin (n k)) (Fin (n k)) ℝ}
    {T_star : ((k : Fin d) → Fin (n k)) → ℝ}
    (hP : ∀ k : Fin d, P k * modeUnfold k T_star = modeUnfold k T_star) :
    multilinearContract P T_star = T_star := by
  have hprefix : ∀ m : ℕ, m ≤ d →
      multilinearContract (fun k : Fin d ↦ if k.1 < m then P k else 1) T_star = T_star := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      let k₀ : Fin d := ⟨m, hm⟩
      let F₀ : (k : Fin d) → Matrix (Fin (n k)) (Fin (n k)) ℝ :=
        fun k ↦ if k.1 < m then P k else 1
      let F₁ : (k : Fin d) → Matrix (Fin (n k)) (Fin (n k)) ℝ :=
        fun k ↦ if k.1 < m + 1 then P k else 1
      have h_unf : modeUnfold k₀ (multilinearContract F₁ T_star) =
          modeUnfold k₀ (multilinearContract F₀ T_star) := by
        rw [modeUnfold_multilinearContract, modeUnfold_multilinearContract]
        have hF1 : F₁ k₀ = P k₀ := ite_eq_left_iff.mpr fun h ↦ False.elim (h (Nat.lt_succ_self m))
        have hF0 : F₀ k₀ = 1 := ite_eq_right_iff.mpr fun h ↦ False.elim (Nat.lt_irrefl m h)
        have hsub : (fun j : {j : Fin d // j ≠ k₀} ↦ F₁ j.1) =
            fun j : {j : Fin d // j ≠ k₀} ↦ F₀ j.1 := by
          refine funext fun ⟨j, hj⟩ ↦ ?_
          have hne : j.1 ≠ m := fun h ↦ hj (Fin.ext h)
          have hiff : j.1 < m + 1 ↔ j.1 < m := by omega
          simp only [F₁, F₀, hiff]
        rw [hF1, hF0, Matrix.one_mul, hP k₀, hsub]
      rw [← modeFold_modeUnfold k₀ (multilinearContract F₁ T_star), h_unf,
        modeFold_modeUnfold, ih (Nat.le_of_succ_le hm)]
  simpa using hprefix d le_rfl

private lemma spectralNorm_kron_sub_transpose_le {d : ℕ} {n : Fin d → ℕ}
    {P S : (k : Fin d) → Matrix (Fin (n k)) (Fin (n k)) ℝ}
    (hP : ∀ k, spectralNorm (P k) ≤ 1) (hS : ∀ k, spectralNorm (S k) ≤ 1)
    (I : Finset (Fin d)) (k₁ : Fin d) :
    spectralNorm (modeKronOp (fun j : {j : Fin d // j ≠ k₁} ↦
      if j.1 ∈ I then S j.1 else P j.1))ᵀ ≤ 1 ∧
    (∀ k₂ ∈ I, k₁ ≠ k₂ → spectralNorm (modeKronOp (fun j : {j : Fin d // j ≠ k₁} ↦
      if j.1 ∈ I then S j.1 else P j.1))ᵀ ≤ spectralNorm (S k₂)) := by
  rw [modeKronOp_transpose]
  have hle : ∀ j : {j : Fin d // j ≠ k₁},
      spectralNorm (if j.1 ∈ I then S j.1 else P j.1)ᵀ ≤ 1 := fun j ↦ by
    rw [spectralNorm_transpose]; split_ifs <;> [exact hS j.1; exact hP j.1]
  refine ⟨spectralNorm_modeKronOp_le_one hle, fun k₂ hk₂ hk12 ↦ ?_⟩
  refine (spectralNorm_modeKronOp_le_of_mem hle ⟨k₂, hk12.symm⟩).trans ?_
  simp only [hk₂, ↓reduceIte, spectralNorm_transpose, le_rfl]

private lemma linear_term_frobeniusNorm_le {d : ℕ} {n : Fin d → ℕ}
    {P : (k : Fin d) → Matrix (Fin (n k)) (Fin (n k)) ℝ}
    (hPsymm : ∀ k : Fin d, (P k)ᵀ = P k) (hPidem : ∀ k : Fin d, P k * P k = P k)
    (Q : (k : Fin d) → Matrix ((j : {j : Fin d // j ≠ k}) → Fin (n j))
      ((j : {j : Fin d // j ≠ k}) → Fin (n j)) ℝ)
    (hQsymm : ∀ k : Fin d, (Q k)ᵀ = Q k) (hQidem : ∀ k : Fin d, Q k * Q k = Q k)
    (hQabs : ∀ k : Fin d, Q k * modeKronOp (fun j : {j : Fin d // j ≠ k} ↦ P j.1) = Q k)
    (D : ((k : Fin d) → Fin (n k)) → ℝ) :
    let X₀ := multilinearContract P D
    let X : Fin d → ((k : Fin d) → Fin (n k)) → ℝ :=
      fun k ↦ modeFold k ((1 - P k) * modeUnfold k D * Q k)
    frobeniusNorm (X₀ + ∑ k : Fin d, X k) ≤ frobeniusNorm D := by
  intro X₀ X
  let L := X₀ + ∑ k : Fin d, X k
  have h1P_symm : ∀ k : Fin d, (1 - P k)ᵀ = 1 - P k := fun k ↦ by
    simp [Matrix.transpose_sub, hPsymm k]
  have h1P_idem : ∀ k : Fin d, (1 - P k) * (1 - P k) = 1 - P k := fun k ↦ by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPidem k]; abel
  have h1P_P : ∀ k : Fin d, (1 - P k) * P k = 0 := fun k ↦ by
    rw [Matrix.sub_mul, Matrix.one_mul, hPidem k, sub_self]
  have hDX0 : frobeniusInner D X₀ = frobeniusInner X₀ X₀ := by
    dsimp only [X₀]
    rw [frobeniusInner_multilinearContract_left, multilinearContract_multilinearContract,
      show (fun k : Fin d ↦ (P k)ᵀ * P k) = P from funext fun k ↦ by rw [hPsymm k, hPidem k],
      frobeniusInner_comm]
  have hXkX0 : ∀ k : Fin d, frobeniusInner (X k) X₀ = 0 := fun k ↦ by
    rw [frobeniusInner_eq_trace_transpose_mul_modeUnfold k, modeUnfold_modeFold]
    dsimp only [X₀]; rw [modeUnfold_multilinearContract]
    set M₁ := modeUnfold k D * Q k
    set M₂ := modeUnfold k D * (modeKronOp (fun j : {j : Fin d // j ≠ k} ↦ P j.1))ᵀ
    have hprod : ((1 - P k) * M₁)ᵀ * (P k * M₂) = 0 := by
      rw [Matrix.transpose_mul, h1P_symm k, Matrix.mul_assoc M₁ᵀ,
        ← Matrix.mul_assoc (1 - P k), h1P_P k, Matrix.zero_mul, Matrix.mul_zero]
    rw [Matrix.mul_assoc (1 - P k) (modeUnfold k D) (Q k),
      Matrix.mul_assoc (P k) (modeUnfold k D) _, hprod, Matrix.trace_zero]
  have hDXk : ∀ k : Fin d, frobeniusInner D (X k) = frobeniusInner (X k) (X k) := fun k ↦ by
    rw [frobeniusInner_eq_trace_transpose_mul_modeUnfold k,
      frobeniusInner_eq_trace_transpose_mul_modeUnfold k, modeUnfold_modeFold]
    set E := modeUnfold k D; set H := (1 - P k) * E * Q k
    have h1PH : (1 - P k) * H = H := by
      dsimp only [H]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1P_idem k]
    have hHQ : H * Q k = H := by dsimp only [H]; rw [Matrix.mul_assoc, hQidem k]
    calc (Eᵀ * H).trace = (Eᵀ * (H * Q k)).trace := by rw [hHQ]
      _ = (Q k * (Eᵀ * H)).trace := by rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = (Q k * (Eᵀ * ((1 - P k) * H))).trace := by rw [h1PH]
      _ = (Hᵀ * H).trace := by
          have hHT : Hᵀ = Q k * Eᵀ * (1 - P k) := by
            dsimp only [H]
            rw [Matrix.transpose_mul, Matrix.transpose_mul, hQsymm k, h1P_symm k, Matrix.mul_assoc]
          rw [hHT]; simp only [Matrix.mul_assoc]
  have hXjXk : ∀ j k : Fin d, j ≠ k → frobeniusInner (X j) (X k) = 0 := fun j k hjk ↦ by
    have hXk_eq : X k = multilinearContract (Function.update P k 1) (X k) := by
      rw [← modeFold_modeUnfold k (multilinearContract (Function.update P k 1) (X k))]
      refine congrArg (modeFold k) ?_
      have hsubm : (fun m : {m : Fin d // m ≠ k} ↦ Function.update P k 1 m.1) =
          fun m : {m : Fin d // m ≠ k} ↦ P m.1 := funext fun m ↦ Function.update_of_ne m.2 1 P
      have hsymm_m : (fun m : {m : Fin d // m ≠ k} ↦ (P m.1)ᵀ) =
          fun m : {m : Fin d // m ≠ k} ↦ P m.1 := funext fun m ↦ hPsymm m.1
      rw [modeUnfold_multilinearContract, Function.update_self, Matrix.one_mul, hsubm,
        modeUnfold_modeFold, modeKronOp_transpose, hsymm_m,
        Matrix.mul_assoc ((1 - P k) * modeUnfold k D), hQabs k]
    rw [frobeniusInner_eq_trace_transpose_mul_modeUnfold j, modeUnfold_modeFold]
    conv_lhs => rhs; rw [hXk_eq, modeUnfold_multilinearContract, Function.update_of_ne hjk]
    set M₁ := modeUnfold j D * Q j
    set M₂ := modeUnfold j (X k) *
      (modeKronOp (fun m : {m : Fin d // m ≠ j} ↦ Function.update P k 1 m.1))ᵀ
    have hprod : ((1 - P j) * M₁)ᵀ * (P j * M₂) = 0 := by
      rw [Matrix.transpose_mul, h1P_symm j, Matrix.mul_assoc M₁ᵀ,
        ← Matrix.mul_assoc (1 - P j), h1P_P j, Matrix.zero_mul, Matrix.mul_zero]
    rw [Matrix.mul_assoc (1 - P j) (modeUnfold j D) (Q j),
      Matrix.mul_assoc (P j) (modeUnfold j (X k)) _, hprod, Matrix.trace_zero]
  have horth : frobeniusInner (D - L) L = 0 := by
    have hL0 : frobeniusInner (D - L) X₀ = 0 := by
      rw [show D - L = (D - X₀) - ∑ k : Fin d, X k by dsimp only [L]; abel,
        frobeniusInner_sub_left, frobeniusInner_sub_left, hDX0, sub_self, frobeniusInner_sum_left,
        Finset.sum_eq_zero fun k _ ↦ hXkX0 k, sub_zero]
    have hLk : ∀ k : Fin d, frobeniusInner (D - L) (X k) = 0 := fun k ↦ by
      rw [show D - L = (D - X₀) - ∑ j : Fin d, X j by dsimp only [L]; abel,
        frobeniusInner_sub_left, frobeniusInner_sub_left, frobeniusInner_comm X₀ (X k), hXkX0 k,
        sub_zero, frobeniusInner_sum_left,
        Finset.sum_eq_single k (fun j _ hjk ↦ hXjXk j k hjk)
          (fun hk ↦ False.elim (hk (Finset.mem_univ k))), hDXk k, sub_self]
    dsimp only [L]
    rw [frobeniusInner_add_right, frobeniusInner_sum_right, hL0,
      Finset.sum_eq_zero fun k _ ↦ hLk k, add_zero]
  refine (sq_le_sq₀ (frobeniusNorm_nonneg L) (frobeniusNorm_nonneg D)).mp ?_
  have hpyth : frobeniusNorm D ^ 2 = frobeniusNorm L ^ 2 + frobeniusNorm (D - L) ^ 2 := by
    have hLL : frobeniusInner L L = frobeniusNorm L ^ 2 := (sq_frobeniusNorm L).symm
    have hDL : frobeniusInner (D - L) (D - L) = frobeniusNorm (D - L) ^ 2 :=
      (sq_frobeniusNorm (D - L)).symm
    conv_lhs => rw [show D = L + (D - L) by abel]
    rw [sq_frobeniusNorm, frobeniusInner_add_left, frobeniusInner_add_right L L (D - L),
      frobeniusInner_add_right (D - L) L (D - L), frobeniusInner_comm L (D - L), horth,
      hLL, hDL, add_zero, zero_add]
  linarith [sq_nonneg (frobeniusNorm (D - L))]

/-- **First-order HOSVD perturbation bound**: if `T_star` has mode-`k` unfolding ranks at most
`r k` with `σ_{r k - 1}(modeUnfold k T_star) ≥ σ_min > 0`, and a perturbation tensor `D`
satisfies `8 * spectralNorm (modeUnfold k D) ≤ σ_min` for all `k`, then
`frobeniusNorm ((hosvd (T_star + D) r).eval - T_star) ≤
  frobeniusNorm D +
    hosvdPerturbConst d * Real.sqrt ((Finset.univ.sup r : ℕ) : ℝ) *
      frobeniusNorm D ^ 2 / σ_min`. -/
theorem frobeniusNorm_hosvd_add_sub_le
    {d : ℕ} {n r : Fin d → ℕ}
    {T_star D : ((k : Fin d) → Fin (n k)) → ℝ}
    {σ_min : ℝ} (hσ : 0 < σ_min)
    (h_rank : ∀ k : Fin d, (modeUnfold k T_star).rank ≤ r k)
    (h_sv : ∀ k : Fin d, σ_min ≤ (modeUnfold k T_star).singularValue (r k - 1))
    (hD : ∀ k : Fin d, 8 * spectralNorm (modeUnfold k D) ≤ σ_min) :
    frobeniusNorm ((hosvd (T_star + D) r).eval - T_star) ≤
      frobeniusNorm D +
        hosvdPerturbConst d * Real.sqrt ((Finset.univ.sup r : ℕ) : ℝ) *
          frobeniusNorm D ^ 2 / σ_min := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have heval : (hosvd (T_star + D) r).eval = T_star + D := by
      rw [hosvd_eval_eq_multilinearContract,
        show (fun k : Fin 0 ↦ hosvdFactor (T_star + D) r k * (hosvdFactor (T_star + D) r k)ᵀ) =
          fun k ↦ 1 from funext fun k ↦ Fin.elim0 k, multilinearContract_one]
    rw [heval, add_sub_cancel_left]
    have hconst : 0 ≤ hosvdPerturbConst 0 := by simp [hosvdPerturbConst]
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (mul_nonneg hconst (Real.sqrt_nonneg _))
      (sq_nonneg (frobeniusNorm D))) hσ.le)
  · have hr1 : ∀ k : Fin d, 1 ≤ r k :=
      fun k ↦ (rank_and_minPosSingularValue_of_sv_ge hσ (h_rank k) (h_sv k)).1
    have hAk_rank : ∀ k : Fin d, (modeUnfold k T_star).rank = r k :=
      fun k ↦ (rank_and_minPosSingularValue_of_sv_ge hσ (h_rank k) (h_sv k)).2.1
    have hrk_le_nk : ∀ k : Fin d, r k ≤ n k := fun k ↦ by
      have hcard := (modeUnfold k T_star).rank_le_card_height
      rw [hAk_rank k, Fintype.card_fin] at hcard; exact hcard
    have hrk_card : ∀ k : Fin d, r k ≤ Fintype.card (Fin (n k)) := fun k ↦ by
      rw [Fintype.card_fin]; exact hrk_le_nk k
    choose U hU using fun k : Fin d ↦ exists_isTopLeftSingularBasis (modeUnfold k T_star)
      (hrk_card k)
    let Uhat : (k : Fin d) → Matrix (Fin (n k)) (Fin (r k)) ℝ :=
      fun k ↦ (hosvdFactor (T_star +
        D) r k).submatrix id (Fin.cast (Nat.min_eq_left (hrk_le_nk k)).symm)
    have hUhat : ∀ k : Fin d, IsTopLeftSingularBasis (modeUnfold k (T_star + D)) (r k) (Uhat k) :=
      fun k ↦ isTopLeftSingularBasis_submatrix_cast (Nat.min_eq_left (hrk_le_nk k))
        (isTopLeftSingularBasis_hosvdFactor (T_star + D) r k)
    let P : (k : Fin d) → Matrix (Fin (n k)) (Fin (n k)) ℝ := fun k ↦ U k * (U k)ᵀ
    let Phat : (k : Fin d) → Matrix (Fin (n k)) (Fin (n k)) ℝ := fun k ↦ Uhat k * (Uhat k)ᵀ
    let S : (k : Fin d) → Matrix (Fin (n k)) (Fin (n k)) ℝ := fun k ↦ Phat k - P k
    let Q : (k : Fin d) → Matrix ((j : {j : Fin d // j ≠ k}) → Fin (n j))
        ((j : {j : Fin d // j ≠ k}) → Fin (n j)) ℝ := fun k ↦ rowProj (modeUnfold k T_star)
    have hPsymm : ∀ k : Fin d, (P k)ᵀ = P k := fun k ↦ by simp [P, Matrix.transpose_mul]
    have hPidem : ∀ k : Fin d, P k * P k = P k := fun k ↦ by
      dsimp only [P]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (U k)ᵀ (U k) (U k)ᵀ,
        isOrthonormalCols_iff.mp (hU k).1, Matrix.one_mul]
    have hPnorm : ∀ k : Fin d, spectralNorm (P k) ≤ 1 :=
      fun k ↦ (hU k).1.spectralNorm_mul_transpose_self_le_one
    have hPA : ∀ k : Fin d, P k * modeUnfold k T_star = modeUnfold k T_star :=
      fun k ↦ (isTopLeftSingularBasis_iff_of_rank_eq (hAk_rank k) (U k)).1 (hU k) |>.2
    have hP_Tstar : multilinearContract P T_star = T_star :=
      multilinearContract_proj_eq_self_of_modeUnfold hPA
    have hQsymm : ∀ k : Fin d, (Q k)ᵀ = Q k := fun k ↦ by
      simpa [Q, Matrix.conjTranspose_eq_transpose_of_trivial] using
        conjTranspose_rowProj (modeUnfold k T_star)
    have hQidem : ∀ k : Fin d, Q k * Q k = Q k := fun k ↦ rowProj_mul_self (modeUnfold k T_star)
    have hQabs : ∀ k : Fin d,
        Q k * modeKronOp (fun j : {j : Fin d // j ≠ k} ↦ P j.1) = Q k := fun k ↦ by
      let Rest := (j : {j : Fin d // j ≠ k}) → Fin (n j)
      let U_rest : Matrix Rest ((j : {j : Fin d // j ≠ k}) → Fin (r j)) ℝ :=
        modeKronOp (fun j ↦ U j.1)
      have hU_rest : U_rest.IsOrthonormalCols := IsOrthonormalCols.modeKronOp fun j ↦ (hU j.1).1
      have hPrest : modeKronOp (fun j : {j : Fin d // j ≠ k} ↦ P j.1) = U_rest * U_restᵀ := by
        rw [modeKronOp_transpose, modeKronOp_mul]
      have hAt_eq : (modeUnfold k T_star)ᵀ = U_rest * (U_restᵀ * (modeUnfold k T_star)ᵀ) := by
        have hunf : modeUnfold k T_star =
            P k * modeUnfold k T_star * (modeKronOp (fun j : {j : Fin d // j ≠ k} ↦ P j.1))ᵀ := by
          conv_lhs => rw [← hP_Tstar, modeUnfold_multilinearContract]
        have hPs_sub : (fun j : {j : Fin d // j ≠ k} ↦ (P j.1)ᵀ) =
            fun j : {j : Fin d // j ≠ k} ↦ P j.1 := funext fun j ↦ hPsymm j.1
        rw [hPA k, modeKronOp_transpose, hPs_sub, hPrest] at hunf
        have hT := congrArg transpose hunf
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] at hT
        exact hT
      rw [hPrest]; exact (proj_mul_colProj_eq_of_eq_mul hU_rest hAt_eq).2
    have hEk_sub : ∀ k : Fin d, modeUnfold k (T_star + D) - modeUnfold k T_star = modeUnfold k D :=
      fun k ↦ by ext i rest; simp
    have hEk_add : ∀ k : Fin d, modeUnfold k (T_star + D) = modeUnfold k T_star + modeUnfold k D :=
      fun k ↦ by ext i rest; simp
    have hS_spec : ∀ k : Fin d,
        spectralNorm (S k) ≤ (8 / 7 : ℝ) * spectralNorm (modeUnfold k D) / σ_min := fun k ↦ by
      have hAr0 : (modeUnfold k T_star).singularValue (r k) = 0 :=
        singularValue_eq_zero_of_rank_le (hAk_rank k).le
      have hgap : 0 < (modeUnfold k T_star).singularValue (r k - 1) -
          (modeUnfold k T_star).singularValue (r k) -
          spectralNorm (modeUnfold k (T_star + D) - modeUnfold k T_star) := by
        rw [hEk_sub k, hAr0]; linarith [h_sv k, hD k]
      have hwedin := wedin_sinTheta_bound (hr1 k) (hU k) (hUhat k) hgap
      rw [spectralNorm_sub_rev, hEk_sub k, hAr0, sub_zero] at hwedin
      refine hwedin.trans ?_
      rw [div_le_div_iff₀ (by linarith [h_sv k, hD k]) hσ]
      nlinarith [h_sv k, hD k, spectralNorm_nonneg (modeUnfold k D)]
    have hS_frob : ∀ k : Fin d, spectralNorm (S k) ≤ (8 / 7 : ℝ) * frobeniusNorm D / σ_min :=
      fun k ↦ (hS_spec k).trans (by
        have hED : spectralNorm (modeUnfold k D) ≤ frobeniusNorm D := by
          rw [spectralNorm_eq_l2OpNorm]
          exact (l2_opNorm_le_matrixFrobNorm (modeUnfold k D)).trans_eq
            (matrixFrobNorm_modeUnfold k D)
        gcongr)
    have hS_one : ∀ k : Fin d, spectralNorm (S k) ≤ 1 := fun k ↦
      (hS_spec k).trans ((div_le_one hσ).mpr (by linarith [hD k]))
    let r_max : ℕ := Finset.univ.sup r
    have hr_sup : 1 ≤ Real.sqrt (r_max : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr ((hr1 ⟨0, hd⟩).trans
        (Finset.le_sup (Finset.mem_univ (⟨0, hd⟩ : Fin d)))))
    have hr_le_sup : ∀ k : Fin d, Real.sqrt (r k : ℝ) ≤ Real.sqrt (r_max : ℝ) :=
      fun k ↦ Real.sqrt_le_sqrt (Nat.cast_le.mpr (Finset.le_sup (Finset.mem_univ k)))
    have hA : 0 ≤ Real.sqrt (r_max : ℝ) * frobeniusNorm D ^ 2 / σ_min :=
      div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg (frobeniusNorm D))) hσ.le
    let X₀ := multilinearContract P D
    let X : Fin d → ((k : Fin d) → Fin (n k)) → ℝ :=
      fun k ↦ modeFold k ((1 - P k) * modeUnfold k D * Q k)
    let R : Fin d → ((k : Fin d) → Fin (n k)) → ℝ :=
      fun k ↦ multilinearContract (Function.update P k (S k)) T_star - X k
    let termT : Finset (Fin d) → ((k : Fin d) → Fin (n k)) → ℝ :=
      fun I ↦ multilinearContract (fun k ↦ if k ∈ I then S k else P k) T_star
    let termD : Finset (Fin d) → ((k : Fin d) → Fin (n k)) → ℝ :=
      fun I ↦ multilinearContract (fun k ↦ if k ∈ I then S k else P k) D
    let F₂ := (Finset.univ.erase (∅ : Finset (Fin d))).filter
      (fun I : Finset (Fin d) ↦ ¬ I.card = 1)
    have hPhat_eq : Phat = fun k ↦ P k + S k := funext fun k ↦ (add_sub_cancel (P k) (Phat k)).symm
    have h_eval_exp : (hosvd (T_star + D) r).eval - T_star =
        (X₀ + ∑ k : Fin d, X k) + ∑ k : Fin d, R k + ∑ I ∈ F₂, termT I +
          ∑ I ∈ Finset.univ.erase (∅ : Finset (Fin d)), termD I := by
      have heval_Phat : (hosvd (T_star + D) r).eval =
          multilinearContract Phat T_star + multilinearContract Phat D := by
        rw [hosvd_eval_eq_multilinearContract,
          show (fun k ↦ hosvdFactor (T_star + D) r k * (hosvdFactor (T_star + D) r k)ᵀ) = Phat from
            funext fun k ↦ (submatrix_cast_mul_transpose (Nat.min_eq_left (hrk_le_nk k)) _).symm,
          multilinearContract_add]
      have hT_exp : multilinearContract Phat T_star =
          T_star + (∑ k : Fin d, (X k + R k)) + ∑ I ∈ F₂, termT I := by
        rw [hPhat_eq, multilinearContract_add_modes P S T_star,
          ← Finset.add_sum_erase Finset.univ termT (Finset.mem_univ ∅),
          ← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase (∅ : Finset (Fin d)))
            (fun I : Finset (Fin d) ↦ I.card = 1)]
        have hT0 : termT ∅ = T_star := by
          simpa only [termT, Finset.notMem_empty, ↓reduceIte] using hP_Tstar
        have hT1 : ∑ I ∈ (Finset.univ.erase (∅ : Finset (Fin d))).filter
            (fun I : Finset (Fin d) ↦ I.card = 1), termT I = ∑ k : Fin d, (X k + R k) := by
          refine (Finset.sum_bij (fun k _ ↦ ({k} : Finset (Fin d)))
            (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
              ⟨Finset.singleton_ne_empty k, Finset.mem_univ _⟩, Finset.card_singleton k⟩)
            (fun a _ b _ h ↦ Finset.singleton_injective h)
            (fun I hI ↦ by
              obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hI).2
              exact ⟨k, Finset.mem_univ _, rfl⟩)
            fun k _ ↦ ?_).symm
          rw [show termT {k} = multilinearContract (Function.update P k (S k)) T_star from
            congrArg (fun M ↦ multilinearContract M T_star) (funext fun j ↦ by
              by_cases hjk : j = k
              · subst hjk; simp
              · simp [hjk])]
          simp only [R, add_sub_cancel]
        rw [hT0, hT1, add_assoc]
      have hD_exp : multilinearContract Phat D =
          X₀ + ∑ I ∈ Finset.univ.erase (∅ : Finset (Fin d)), termD I := by
        rw [hPhat_eq, multilinearContract_add_modes P S D,
          ← Finset.add_sum_erase Finset.univ termD (Finset.mem_univ ∅)]
        simp only [termD, Finset.notMem_empty, ↓reduceIte, X₀]
      rw [heval_Phat, hT_exp, hD_exp, Finset.sum_add_distrib]; abel
    have hRk_approx : ∀ k : Fin d,
        matrixFrobNorm (S k * modeUnfold k T_star - (1 - P k) * modeUnfold k D * Q k) ≤
          ((16 / 7 : ℝ) * Real.sqrt (r k) + 48 / 7) *
            (spectralNorm (modeUnfold k D) * frobeniusNorm D / σ_min) := fun k ↦ by
      rw [← matrixFrobNorm_modeUnfold k D]
      exact matrixFrobNorm_proj_sub_mul_approx (hr1 k) (hAk_rank k) (hU k)
        (hEk_add k ▸ hUhat k) hσ (h_sv k) (hD k)
    have hRk_le : ∀ k : Fin d,
        frobeniusNorm (R k) ≤ 10 * Real.sqrt (r_max : ℝ) * frobeniusNorm D ^ 2 / σ_min := fun k ↦ by
      let P_rest : Matrix ((j : {j : Fin d // j ≠ k}) → Fin (n j))
          ((j : {j : Fin d // j ≠ k}) → Fin (n j)) ℝ := modeKronOp (fun j ↦ P j.1)
      have hPrest_symm : P_restᵀ = P_rest := by
        rw [modeKronOp_transpose]; exact congrArg modeKronOp (funext fun j ↦ hPsymm j.1)
      have hPrest_norm : spectralNorm P_rest ≤ 1 :=
        spectralNorm_modeKronOp_le_one fun j ↦ hPnorm j.1
      have hunf_R : modeUnfold k (R k) =
          (S k * modeUnfold k T_star - (1 - P k) * modeUnfold k D * Q k) * P_rest := by
        have hsub : modeUnfold k (R k) =
            modeUnfold k (multilinearContract (Function.update P k (S k)) T_star) -
              modeUnfold k (X k) := by ext i rest; simp [R]
        have hsubm : (fun j : {j : Fin d // j ≠ k} ↦ Function.update P k (S k) j.1) =
            fun j : {j : Fin d // j ≠ k} ↦ P j.1 :=
          funext fun j ↦ Function.update_of_ne j.2 (S k) P
        have hQP : Q k * P_rest = Q k := hQabs k
        rw [hsub, modeUnfold_multilinearContract, Function.update_self, hsubm,
          show (modeKronOp fun j : {j : Fin d // j ≠ k} ↦ P j.1)ᵀ = P_rest from hPrest_symm,
          modeUnfold_modeFold]
        conv_rhs => rw [Matrix.sub_mul]
        rw [Matrix.sub_mul]
        congr 1
        simp only [Matrix.mul_assoc, hQP]
      have hED : spectralNorm (modeUnfold k D) ≤ frobeniusNorm D := by
        rw [spectralNorm_eq_l2OpNorm]
        exact (l2_opNorm_le_matrixFrobNorm (modeUnfold k D)).trans_eq
          (matrixFrobNorm_modeUnfold k D)
      have hED_nn : 0 ≤ spectralNorm (modeUnfold k D) * frobeniusNorm D / σ_min :=
        div_nonneg (mul_nonneg (spectralNorm_nonneg _) (frobeniusNorm_nonneg D)) hσ.le
      have hC_nn : 0 ≤ (16 / 7 : ℝ) * Real.sqrt (r k) + 48 / 7 := by positivity
      have hCmax_nn : 0 ≤
          (16 / 7 : ℝ) * Real.sqrt (r_max : ℝ) + 48 / 7 * Real.sqrt (r_max : ℝ) := by
        positivity
      calc frobeniusNorm (R k)
          = matrixFrobNorm (modeUnfold k (R k)) := (matrixFrobNorm_modeUnfold k (R k)).symm
        _ ≤ matrixFrobNorm (S k * modeUnfold k T_star - (1 - P k) * modeUnfold k D * Q k) *
              spectralNorm P_rest := by rw [hunf_R]; exact matrixFrobNorm_mul_le_mul_l2_opNorm _ _
        _ ≤ (((16 / 7 : ℝ) * Real.sqrt (r k) + 48 / 7) *
              (spectralNorm (modeUnfold k D) * frobeniusNorm D / σ_min)) * 1 :=
            mul_le_mul (hRk_approx k) hPrest_norm (spectralNorm_nonneg _)
              (mul_nonneg hC_nn hED_nn)
        _ ≤ ((16 / 7 : ℝ) * Real.sqrt (r_max : ℝ) + 48 / 7 * Real.sqrt (r_max : ℝ)) *
              (frobeniusNorm D * frobeniusNorm D / σ_min) := by
            rw [mul_one]
            exact mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left (hr_le_sup k) (by norm_num))
              (by linarith)) (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hED (frobeniusNorm_nonneg D)) hσ.le) hED_nn hCmax_nn
        _ = (64 / 7 : ℝ) * (Real.sqrt (r_max : ℝ) * frobeniusNorm D ^ 2 / σ_min) := by ring
        _ ≤ (10 : ℝ) * (Real.sqrt (r_max : ℝ) * frobeniusNorm D ^ 2 / σ_min) :=
            mul_le_mul_of_nonneg_right (by norm_num) hA
        _ = 10 * Real.sqrt (r_max : ℝ) * frobeniusNorm D ^ 2 / σ_min := by ring
    have hF2_le : ∀ I ∈ F₂,
        frobeniusNorm (termT I) ≤ 3 * Real.sqrt (r_max : ℝ) * frobeniusNorm D ^ 2 / σ_min := by
      intro I hI
      have hne0 : I ≠ ∅ := (Finset.mem_erase.mp (Finset.mem_filter.mp hI).1).1
      have hne1 : I.card ≠ 1 := (Finset.mem_filter.mp hI).2
      have hpos : 0 < I.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne0)
      obtain ⟨k₁, hk₁, k₂, hk₂, hk12⟩ := Finset.one_lt_card.mp (lt_of_le_of_ne hpos (Ne.symm hne1))
      have hunf_I : modeUnfold k₁ (termT I) = (S k₁ * modeUnfold k₁ T_star) *
          (modeKronOp (fun j : {j : Fin d // j ≠ k₁} ↦ if j.1 ∈ I then S j.1 else P j.1))ᵀ := by
        dsimp only [termT]
        rw [modeUnfold_multilinearContract, ite_eq_left_iff.mpr fun h ↦ False.elim (h hk₁),
          Matrix.mul_assoc]
      have hSA_le : matrixFrobNorm (S k₁ * modeUnfold k₁ T_star) ≤
          (15 / 7 : ℝ) * Real.sqrt (r_max : ℝ) * frobeniusNorm D := by
        have hp1 : matrixFrobNorm
            (S k₁ * modeUnfold k₁ T_star - (1 - P k₁) * modeUnfold k₁ D * Q k₁) ≤
            ((2 / 7 : ℝ) * Real.sqrt (r_max : ℝ) + 6 / 7) * frobeniusNorm D := by
          refine (hRk_approx k₁).trans ?_
          have hED8 : spectralNorm (modeUnfold k₁ D) * frobeniusNorm D / σ_min ≤
              (1 / 8 : ℝ) * frobeniusNorm D := by
            rw [div_le_iff₀ hσ]
            linarith [mul_le_mul_of_nonneg_right (hD k₁) (frobeniusNorm_nonneg D)]
          have hED_nn : 0 ≤ spectralNorm (modeUnfold k₁ D) * frobeniusNorm D / σ_min :=
            div_nonneg (mul_nonneg (spectralNorm_nonneg _) (frobeniusNorm_nonneg D)) hσ.le
          have hCmax_nn : 0 ≤ (16 / 7 : ℝ) * Real.sqrt (r_max : ℝ) + 48 / 7 := by positivity
          calc ((16 / 7 : ℝ) * Real.sqrt (r k₁) + 48 / 7) *
                (spectralNorm (modeUnfold k₁ D) * frobeniusNorm D / σ_min)
              ≤ ((16 / 7 : ℝ) * Real.sqrt (r_max : ℝ) + 48 / 7) *
                  ((1 / 8 : ℝ) * frobeniusNorm D) :=
                mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left (hr_le_sup k₁) (by norm_num))
                  le_rfl) hED8 hED_nn hCmax_nn
            _ = ((2 / 7 : ℝ) * Real.sqrt (r_max : ℝ) + 6 / 7) * frobeniusNorm D := by ring
        have hp2 : matrixFrobNorm ((1 - P k₁) * modeUnfold k₁ D * Q k₁) ≤ frobeniusNorm D := by
          have h1 := matrixFrobNorm_mul_three_le (1 - P k₁) (modeUnfold k₁ D) (Q k₁)
          have h2 : spectralNorm (1 - P k₁) ≤ 1 :=
            (hU k₁).1.spectralNorm_one_sub_mul_transpose_self_le_one
          have h3 : spectralNorm (Q k₁) ≤ 1 := norm_rowProj_le_one (modeUnfold k₁ T_star)
          have h4 : matrixFrobNorm (modeUnfold k₁ D) = frobeniusNorm D :=
            matrixFrobNorm_modeUnfold k₁ D
          have h12 : spectralNorm (1 - P k₁) * matrixFrobNorm (modeUnfold k₁ D) ≤
              frobeniusNorm D := by
            rw [h4]; exact mul_le_of_le_one_left (frobeniusNorm_nonneg D) h2
          exact h1.trans ((mul_le_of_le_one_right
            (mul_nonneg (spectralNorm_nonneg _) (matrixFrobNorm_nonneg _)) h3).trans h12)
        have htri : matrixFrobNorm (S k₁ * modeUnfold k₁ T_star) ≤
            matrixFrobNorm (S k₁ * modeUnfold k₁ T_star - (1 - P k₁) * modeUnfold k₁ D * Q k₁) +
              matrixFrobNorm ((1 - P k₁) * modeUnfold k₁ D * Q k₁) := by
          conv_lhs => rw [← sub_add_cancel (S k₁ * modeUnfold k₁ T_star)
            ((1 - P k₁) * modeUnfold k₁ D * Q k₁)]
          exact matrixFrobNorm_add_le _ _
        calc matrixFrobNorm (S k₁ * modeUnfold k₁ T_star)
            ≤ ((2 / 7 : ℝ) * Real.sqrt (r_max : ℝ) + 6 / 7) * frobeniusNorm D +
                frobeniusNorm D := htri.trans (add_le_add hp1 hp2)
          _ ≤ (15 / 7 : ℝ) * Real.sqrt (r_max : ℝ) * frobeniusNorm D := by
              nlinarith [frobeniusNorm_nonneg D]
      have hKI_le : spectralNorm (modeKronOp (fun j : {j : Fin d // j ≠ k₁} ↦
          if j.1 ∈ I then S j.1 else P j.1))ᵀ ≤ (8 / 7 : ℝ) * frobeniusNorm D / σ_min :=
        ((spectralNorm_kron_sub_transpose_le hPnorm hS_one I k₁).2 k₂ hk₂ hk12).trans (hS_frob k₂)
      have hSA_nn : 0 ≤ (15 / 7 : ℝ) * Real.sqrt (r_max : ℝ) * frobeniusNorm D :=
        mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (frobeniusNorm_nonneg D)
      calc frobeniusNorm (termT I)
          = matrixFrobNorm (modeUnfold k₁ (termT I)) :=
            (matrixFrobNorm_modeUnfold k₁ (termT I)).symm
        _ ≤ matrixFrobNorm (S k₁ * modeUnfold k₁ T_star) * spectralNorm (modeKronOp
              (fun j : {j : Fin d // j ≠ k₁} ↦ if j.1 ∈ I then S j.1 else P j.1))ᵀ := by
            rw [hunf_I]; exact matrixFrobNorm_mul_le_mul_l2_opNorm _ _
        _ ≤ ((15 / 7 : ℝ) * Real.sqrt (r_max : ℝ) * frobeniusNorm D) *
              ((8 / 7 : ℝ) * frobeniusNorm D / σ_min) :=
            mul_le_mul hSA_le hKI_le (spectralNorm_nonneg _) hSA_nn
        _ = (120 / 49 : ℝ) * (Real.sqrt (r_max : ℝ) * frobeniusNorm D ^ 2 / σ_min) := by ring
        _ ≤ (3 : ℝ) * (Real.sqrt (r_max : ℝ) * frobeniusNorm D ^ 2 / σ_min) :=
            mul_le_mul_of_nonneg_right (by norm_num) hA
        _ = 3 * Real.sqrt (r_max : ℝ) * frobeniusNorm D ^ 2 / σ_min := by ring
    have hD_le : ∀ I ∈ Finset.univ.erase (∅ : Finset (Fin d)),
        frobeniusNorm (termD I) ≤ 2 * Real.sqrt (r_max : ℝ) * frobeniusNorm D ^ 2 / σ_min := by
      intro I hI
      obtain ⟨k₁, hk₁⟩ := Finset.nonempty_of_ne_empty (Finset.mem_erase.mp hI).1
      have hunf_I : modeUnfold k₁ (termD I) = S k₁ * modeUnfold k₁ D *
          (modeKronOp (fun j : {j : Fin d // j ≠ k₁} ↦ if j.1 ∈ I then S j.1 else P j.1))ᵀ := by
        dsimp only [termD]
        rw [modeUnfold_multilinearContract, ite_eq_left_iff.mpr fun h ↦ False.elim (h hk₁)]
      have hKI_norm : spectralNorm (modeKronOp (fun j : {j : Fin d // j ≠ k₁} ↦
          if j.1 ∈ I then S j.1 else P j.1))ᵀ ≤ 1 :=
        (spectralNorm_kron_sub_transpose_le hPnorm hS_one I k₁).1
      have hnn : 0 ≤ frobeniusNorm D ^ 2 / σ_min := div_nonneg (sq_nonneg (frobeniusNorm D)) hσ.le
      have hSf_nn : 0 ≤ ((8 / 7 : ℝ) * frobeniusNorm D / σ_min) * frobeniusNorm D :=
        mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (frobeniusNorm_nonneg D)) hσ.le)
          (frobeniusNorm_nonneg D)
      calc frobeniusNorm (termD I)
          = matrixFrobNorm (modeUnfold k₁ (termD I)) :=
            (matrixFrobNorm_modeUnfold k₁ (termD I)).symm
        _ ≤ spectralNorm (S k₁) * matrixFrobNorm (modeUnfold k₁ D) * spectralNorm (modeKronOp
              (fun j : {j : Fin d // j ≠ k₁} ↦ if j.1 ∈ I then S j.1 else P j.1))ᵀ := by
            rw [hunf_I]; exact matrixFrobNorm_mul_three_le _ _ _
        _ ≤ ((8 / 7 : ℝ) * frobeniusNorm D / σ_min) * frobeniusNorm D * 1 :=
            mul_le_mul (mul_le_mul (hS_frob k₁) (le_of_eq (matrixFrobNorm_modeUnfold k₁ D))
              (matrixFrobNorm_nonneg _)
              (div_nonneg (mul_nonneg (by norm_num) (frobeniusNorm_nonneg D)) hσ.le))
              hKI_norm (spectralNorm_nonneg _) hSf_nn
        _ = (8 / 7 : ℝ) * (frobeniusNorm D ^ 2 / σ_min) := by ring
        _ ≤ (2 * Real.sqrt (r_max : ℝ)) * (frobeniusNorm D ^ 2 / σ_min) :=
            mul_le_mul_of_nonneg_right (by linarith) hnn
        _ = 2 * Real.sqrt (r_max : ℝ) * frobeniusNorm D ^ 2 / σ_min := by ring
    have hF2_card : (F₂.card : ℝ) ≤ (2 : ℝ) ^ d := by
      have hle : F₂.card ≤ (Finset.univ : Finset (Finset (Fin d))).card := Finset.card_le_univ F₂
      rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at hle; exact_mod_cast hle
    have hE_card : ((Finset.univ.erase (∅ : Finset (Fin d))).card : ℝ) ≤ (2 : ℝ) ^ d := by
      have hle : (Finset.univ.erase (∅ : Finset (Fin d))).card ≤
          (Finset.univ : Finset (Finset (Fin d))).card := Finset.card_le_univ _
      rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at hle; exact_mod_cast hle
    have hsum_R : frobeniusNorm (∑ k : Fin d, R k) ≤
        10 * (d : ℝ) * Real.sqrt (r_max : ℝ) * frobeniusNorm D ^ 2 / σ_min :=
      (frobeniusNorm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ hRk_le k).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring))
    have hsum_F2 : frobeniusNorm (∑ I ∈ F₂, termT I) ≤
        3 * (2 : ℝ) ^ d * Real.sqrt (r_max : ℝ) * frobeniusNorm D ^ 2 / σ_min := by
      refine (frobeniusNorm_sum_le _ _).trans ((Finset.sum_le_sum hF2_le).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      calc (F₂.card : ℝ) * (3 * Real.sqrt (r_max : ℝ) * frobeniusNorm D ^ 2 / σ_min)
          ≤ (2 : ℝ) ^ d * (3 * Real.sqrt (r_max : ℝ) * frobeniusNorm D ^ 2 / σ_min) :=
            mul_le_mul_of_nonneg_right hF2_card (by positivity)
        _ = 3 * (2 : ℝ) ^ d * Real.sqrt (r_max : ℝ) * frobeniusNorm D ^ 2 / σ_min := by ring
    have hsum_D : frobeniusNorm (∑ I ∈ Finset.univ.erase (∅ : Finset (Fin d)), termD I) ≤
        2 * (2 : ℝ) ^ d * Real.sqrt (r_max : ℝ) * frobeniusNorm D ^ 2 / σ_min := by
      refine (frobeniusNorm_sum_le _ _).trans ((Finset.sum_le_sum hD_le).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      calc ((Finset.univ.erase (∅ : Finset (Fin d))).card : ℝ) *
            (2 * Real.sqrt (r_max : ℝ) * frobeniusNorm D ^ 2 / σ_min)
          ≤ (2 : ℝ) ^ d * (2 * Real.sqrt (r_max : ℝ) * frobeniusNorm D ^ 2 / σ_min) :=
            mul_le_mul_of_nonneg_right hE_card (by positivity)
        _ = 2 * (2 : ℝ) ^ d * Real.sqrt (r_max : ℝ) * frobeniusNorm D ^ 2 / σ_min := by ring
    have hlin_le : frobeniusNorm (X₀ + ∑ k : Fin d, X k) ≤ frobeniusNorm D :=
      linear_term_frobeniusNorm_le hPsymm hPidem Q hQsymm hQidem hQabs D
    have h2d : (0 : ℝ) ≤ (2 : ℝ) ^ d := by positivity
    have hle59 : (3 : ℝ) * (2 : ℝ) ^ d * Real.sqrt (r_max : ℝ) * frobeniusNorm D ^ 2 / σ_min +
        2 * (2 : ℝ) ^ d * Real.sqrt (r_max : ℝ) * frobeniusNorm D ^ 2 / σ_min ≤
        9 * (2 : ℝ) ^ d * Real.sqrt (r_max : ℝ) * frobeniusNorm D ^ 2 / σ_min := by
      calc (3 : ℝ) * (2 : ℝ) ^ d * Real.sqrt (r_max : ℝ) * frobeniusNorm D ^ 2 / σ_min +
            2 * (2 : ℝ) ^ d * Real.sqrt (r_max : ℝ) * frobeniusNorm D ^ 2 / σ_min
          = (5 : ℝ) * ((2 : ℝ) ^ d * Real.sqrt (r_max : ℝ) * frobeniusNorm D ^ 2 / σ_min) := by
            ring
        _ ≤ 9 * ((2 : ℝ) ^ d * Real.sqrt (r_max : ℝ) * frobeniusNorm D ^ 2 / σ_min) :=
            mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg (mul_nonneg (mul_nonneg h2d
              (Real.sqrt_nonneg _)) (sq_nonneg (frobeniusNorm D))) hσ.le)
        _ = 9 * (2 : ℝ) ^ d * Real.sqrt (r_max : ℝ) * frobeniusNorm D ^ 2 / σ_min := by ring
    calc frobeniusNorm ((hosvd (T_star + D) r).eval - T_star)
        ≤ frobeniusNorm (X₀ + ∑ k : Fin d, X k) + frobeniusNorm (∑ k : Fin d, R k) +
            frobeniusNorm (∑ I ∈ F₂, termT I) +
            frobeniusNorm (∑ I ∈ Finset.univ.erase (∅ : Finset (Fin d)), termD I) := by
          rw [h_eval_exp]
          exact (frobeniusNorm_add_le _ _).trans (add_le_add ((frobeniusNorm_add_le _ _).trans
            (add_le_add (frobeniusNorm_add_le _ _) le_rfl)) le_rfl)
      _ ≤ frobeniusNorm D +
            hosvdPerturbConst d * Real.sqrt (r_max : ℝ) * frobeniusNorm D ^ 2 / σ_min := by
          simp only [hosvdPerturbConst_apply, add_mul, add_div]
          linarith [hlin_le, hsum_R, hsum_F2, hsum_D, hle59]

end HosvdPerturbation

/-! ### 3. Concrete `2 × 2` Non-Vacuity Witness -/

section Witnesses

private def finTwoBasisVec : (k : Fin 2) → Fin (![2, 2] k) → ℝ :=
  fun _ j ↦ if (j : ℕ) = 0 then (1 : ℝ) else 0

private lemma fin_two_e0_modeUnfold_rank_and_sv
    (T_star : ((k : Fin 2) → Fin (![2, 2] k)) → ℝ) (hT : T_star = outerProd finTwoBasisVec) :
    (∀ k : Fin 2, (modeUnfold k T_star).rank ≤ ![1, 1] k) ∧
      (∀ k : Fin 2, (1 : ℝ) ≤ (modeUnfold k T_star).singularValue (![1, 1] k - 1)) := by
  subst hT
  refine ⟨fun k ↦ (rank_modeUnfold_le_cpRank k _).trans
    ((cpRank_outerProd_le_one _).trans_eq (by fin_cases k <;> rfl)), fun k ↦ ?_⟩
  have hsub : ![1, 1] k - 1 = 0 := by fin_cases k <;> rfl
  rw [hsub, singularValue_zero_eq_spectralNorm]
  let idx0 : (k : Fin 2) → Fin (![2, 2] k) := fun k ↦ ⟨0, by fin_cases k <;> decide⟩
  let rest₀ : (j : {j : Fin 2 // j ≠ k}) → Fin (![2, 2] j) := fun j ↦ idx0 j.1
  let x : EuclideanSpace ℝ ((j : {j : Fin 2 // j ≠ k}) → Fin (![2, 2] j)) :=
    WithLp.toLp 2 fun j ↦ if j = rest₀ then (1 : ℝ) else 0
  have hx : ‖x‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq]; simp [x]
  have hle : ‖(modeUnfold k (outerProd finTwoBasisVec)).toEuclideanLin x‖ ≤
      spectralNorm (modeUnfold k (outerProd finTwoBasisVec)) := by
    simpa [hx] using norm_toEuclideanLin_le_spectralNorm (modeUnfold k (outerProd finTwoBasisVec)) x
  have hcoord :
      ((modeUnfold k (outerProd finTwoBasisVec)).toEuclideanLin x).ofLp (idx0 k) = 1 := by
    change ((modeUnfold k (outerProd finTwoBasisVec)) *ᵥ x.ofLp) (idx0 k) = 1
    simp only [x, Matrix.mulVec, dotProduct, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, modeUnfold_apply, outerProd_apply, rest₀]
    fin_cases k <;> simp [Fin.prod_univ_two, finTwoBasisVec, idx0]
  have h1 : (1 : ℝ) ≤ ‖(modeUnfold k (outerProd finTwoBasisVec)).toEuclideanLin x‖ :=
    (by rw [hcoord]; norm_num :
      (1 : ℝ) =
        ‖((modeUnfold k (outerProd finTwoBasisVec)).toEuclideanLin x).ofLp (idx0 k)‖).trans_le
      (PiLp.norm_apply_le _ (idx0 k))
  exact h1.trans hle

/-- Concrete `2 × 2` rank-`(1, 1)` witness for `Matrix.frobeniusNorm_hosvd_add_sub_le`: for
`T_star = e₀ ⊗ e₀` (`σ_min = 1`) and nonzero perturbation `D = (1 / 16) • (e₁ ⊗ e₀)`, we have
`0 < frobeniusNorm ((hosvd (T_star + D) ![1, 1]).eval - T_star)` and the first-order HOSVD
perturbation bound holds. -/
theorem exists_hosvd_add_sub_bound_fin_two :
    ∃ (T_star D : ((k : Fin 2) → Fin (![2, 2] k)) → ℝ),
      D ≠ 0 ∧
      (∀ k : Fin 2, (modeUnfold k T_star).rank ≤ ![1, 1] k) ∧
      (∀ k : Fin 2, (1 : ℝ) ≤ (modeUnfold k T_star).singularValue (![1, 1] k - 1)) ∧
      (∀ k : Fin 2, 8 * spectralNorm (modeUnfold k D) ≤ 1) ∧
      0 < frobeniusNorm ((hosvd (T_star + D) ![1, 1]).eval - T_star) ∧
      frobeniusNorm ((hosvd (T_star + D) ![1, 1]).eval - T_star) ≤
        frobeniusNorm D +
          hosvdPerturbConst 2 * Real.sqrt ((Finset.univ.sup (![1, 1] : Fin 2 → ℕ) : ℕ) : ℝ) *
            frobeniusNorm D ^ 2 / 1 := by
  let T_star : ((k : Fin 2) → Fin (![2, 2] k)) → ℝ := outerProd finTwoBasisVec
  let vD : (k : Fin 2) → Fin (![2, 2] k) → ℝ := fun k j ↦
    if k = 0 then (if (j : ℕ) = 1 then (1 : ℝ) else 0) else (if (j : ℕ) = 0 then (1 : ℝ) else 0)
  let D : ((k : Fin 2) → Fin (![2, 2] k)) → ℝ := ((1 : ℝ) / 16) • outerProd vD
  have hvD : ∀ k : Fin 2, vD k ⬝ᵥ vD k = 1 := fun k ↦ by
    fin_cases k
    · change (∑ i : Fin 2, vD 0 i * vD 0 i) = 1
      simp [vD, Fin.sum_univ_two]
    · change (∑ i : Fin 2, vD 1 i * vD 1 i) = 1
      simp [vD]
  have hD_norm : frobeniusNorm D = 1 / 16 := by
    rw [frobeniusNorm_smul, abs_of_nonneg (by norm_num), frobeniusNorm_outerProd vD]
    simp [hvD]
  have hD_ne : D ≠ 0 := fun h ↦ by
    rw [h, frobeniusNorm_zero] at hD_norm; norm_num at hD_norm
  obtain ⟨hRk, hSv⟩ := fin_two_e0_modeUnfold_rank_and_sv T_star rfl
  have hD : ∀ k : Fin 2, 8 * spectralNorm (modeUnfold k D) ≤ 1 := fun k ↦ by
    have hle : spectralNorm (modeUnfold k D) ≤ frobeniusNorm D := by
      rw [spectralNorm_eq_l2OpNorm]
      exact (l2_opNorm_le_matrixFrobNorm (modeUnfold k D)).trans_eq (matrixFrobNorm_modeUnfold k D)
    linarith [hD_norm, hle]
  have heval : (hosvd (T_star + D) ![1, 1]).eval = T_star + D := by
    let u_sum : (k : Fin 2) → Fin (![2, 2] k) → ℝ := fun k j ↦
      if k = 0 then (if (j : ℕ) = 0 then (1 : ℝ) else 1 / 16)
      else (if (j : ℕ) = 0 then (1 : ℝ) else 0)
    have hsum_eq : T_star + D = outerProd u_sum := by
      ext i
      have h0 : (i 0 : ℕ) = 0 ∨ (i 0 : ℕ) = 1 := by
        have hlt : (i 0 : ℕ) < 2 := (i 0).isLt; omega
      have h1 : (i 1 : ℕ) = 0 ∨ (i 1 : ℕ) = 1 := by
        have hlt : (i 1 : ℕ) < 2 := (i 1).isLt; omega
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, outerProd_apply, Fin.prod_univ_two,
        T_star, D, vD, finTwoBasisVec, u_sum]
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> simp [h0, h1]
    have hrk_sum : ∀ k : Fin 2, (modeUnfold k (T_star + D)).rank ≤ ![1, 1] k := fun k ↦ by
      rw [hsum_eq]
      exact (rank_modeUnfold_le_cpRank k _).trans
        ((cpRank_outerProd_le_one _).trans_eq (by fin_cases k <;> rfl))
    have hsq := sq_frobeniusNorm_sub_hosvd_eval_le_mul_of_rank_le (T_star + D) hrk_sum
    rw [sub_self, frobeniusNorm_zero, zero_pow two_ne_zero, mul_zero] at hsq
    have hzero : frobeniusNorm ((T_star + D) - (hosvd (T_star + D) ![1, 1]).eval) = 0 := by
      refine le_antisymm ?_ (frobeniusNorm_nonneg _)
      have hn : 0 ≤ frobeniusNorm ((T_star + D) - (hosvd (T_star + D) ![1, 1]).eval) :=
        frobeniusNorm_nonneg _
      nlinarith
    exact (sub_eq_zero.mp ((frobeniusNorm_eq_zero
      ((T_star + D) - (hosvd (T_star + D) ![1, 1]).eval)).mp hzero)).symm
  have hpos : 0 < frobeniusNorm ((hosvd (T_star + D) ![1, 1]).eval - T_star) := by
    rw [heval, add_sub_cancel_left, hD_norm]; norm_num
  exact ⟨T_star, D, hD_ne, hRk, hSv, hD, hpos,
    frobeniusNorm_hosvd_add_sub_le zero_lt_one hRk hSv hD⟩

end Witnesses

end Matrix
