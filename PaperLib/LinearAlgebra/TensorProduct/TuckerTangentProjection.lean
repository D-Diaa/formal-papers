module

public import PaperLib.LinearAlgebra.TensorProduct.TuckerTangentSpace
public import PaperLib.LinearAlgebra.TensorProduct.Hosvd
public import PaperLib.Analysis.Matrix.LowRankTangent

/-!
# Quadratic Tangent-Space Normal Projection Bounds for Tucker Decompositions

Second-order tangent-space normal projection curvature bounds for orthogonal Tucker decompositions
and truncated Higher-Order Singular Value Decomposition (`Matrix.hosvd`) approximations inside
`namespace Matrix`:

* `Matrix.frobeniusNorm_sub_tuckerTangentProj_le_sq_div`: quadratic normal-projection curvature
  bound `‖T_star - P_{T_hat}(T_star)‖_F ≤ ((2 ^ d - 1) / σ_min) * ‖T_star - T_hat‖_F ^ 2` for an
  arbitrary orthogonal Tucker decomposition `T_hat`.
* `Matrix.frobeniusNorm_sub_tuckerTangentProj_hosvd_le`: specialized quadratic normal-projection
  curvature bound at the truncated HOSVD `hosvd T_hat r`.
* `Matrix.exists_tuckerTangentProj_quad_bound_fin_two`: concrete `2 × 2` rank-`(1, 1)`
  non-vacuity witness.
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

private lemma toEuclideanLin_mul {l m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    (A * B).toEuclideanLin = A.toEuclideanLin.comp B.toEuclideanLin :=
  LinearMap.ext (mul_toEuclideanLin_apply A B)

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

private lemma one_sub_proj_mul_one_sub_colProj {m n r : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {U : Matrix m r ℝ} (hU : U.IsOrthonormalCols) {L : Matrix m n ℝ} {M : Matrix r n ℝ}
    (hL : L = U * M) : (1 - U * Uᵀ) * (1 - colProj L) = 1 - U * Uᵀ := by
  rw [Matrix.mul_sub (1 - U * Uᵀ), Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul,
    (proj_mul_colProj_eq_of_eq_mul hU hL).1]; abel

private lemma spectralNorm_proj_sub_colProj_le_one {m n r : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {U : Matrix m r ℝ} (hU : U.IsOrthonormalCols) {L : Matrix m n ℝ} {M : Matrix r n ℝ}
    (hL : L = U * M) : spectralNorm (U * Uᵀ - colProj L) ≤ 1 := by
  obtain ⟨h1, h2⟩ := proj_mul_colProj_eq_of_eq_mul hU hL
  have hPidem : (U * Uᵀ) * (U * Uᵀ) = U * Uᵀ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U Uᵀ, isOrthonormalCols_iff.mp hU, Matrix.one_mul]
  have hPsymm : (U * Uᵀ)ᵀ = U * Uᵀ := by simp [Matrix.transpose_mul]
  have hCsymm : (colProj L)ᵀ = colProj L := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using conjTranspose_colProj L
  have hsq : spectralNorm (U * Uᵀ - colProj L) ^ 2 = spectralNorm (U * Uᵀ - colProj L) := by
    rw [← spectralNorm_transpose_mul_self, Matrix.transpose_sub, hPsymm, hCsymm,
      show (U * Uᵀ - colProj L) * (U * Uᵀ - colProj L) = U * Uᵀ - colProj L by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hPidem, h1, h2, colProj_mul_self]; abel]
  nlinarith [spectralNorm_nonneg (U * Uᵀ - colProj L)]

private lemma rowProj_eq_of_isOrthonormalCols_mul {m n r : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {U : Matrix m r ℝ} (hU : U.IsOrthonormalCols) (M : Matrix r n ℝ) :
    rowProj (U * M) = rowProj M := by
  have hrange : LinearMap.range (U * M)ᵀ.toEuclideanLin = LinearMap.range Mᵀ.toEuclideanLin :=
    le_antisymm
      (by rintro _ ⟨v, rfl⟩; rw [Matrix.transpose_mul, mul_toEuclideanLin_apply]; exact ⟨_, rfl⟩)
      (by rintro _ ⟨v, rfl⟩
          rw [show Mᵀ = (U * M)ᵀ * U by
            rw [Matrix.transpose_mul, Matrix.mul_assoc, isOrthonormalCols_iff.mp hU,
              Matrix.mul_one], mul_toEuclideanLin_apply]; exact ⟨_, rfl⟩)
  apply Matrix.toEuclideanLin.injective
  change (colProj (U * M)ᴴ).toEuclideanLin = (colProj Mᴴ).toEuclideanLin
  have h1 : (U * M)ᴴ = (U * M)ᵀ := rfl; have h2 : Mᴴ = Mᵀ := rfl
  rw [h1, h2, toEuclideanLin_colProj, toEuclideanLin_colProj]
  exact congrArg (fun S : Submodule ℝ (EuclideanSpace ℝ n) ↦
    (S.starProjection : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n)) hrange

private lemma moorePenroseInverse_mul_self_eq_rowProj {r q : Type*} [Fintype r] [DecidableEq r]
    [Fintype q] [DecidableEq q] (M : Matrix r q ℝ) :
    ((toEuclideanLin (n := r) (m := q) (𝕜 := ℝ)).symm M.toEuclideanLin.moorePenroseInverse) * M =
      rowProj M := by
  let Mplus : Matrix q r ℝ :=
    (toEuclideanLin (n := r) (m := q) (𝕜 := ℝ)).symm M.toEuclideanLin.moorePenroseInverse
  have hMP : M.toEuclideanLin.IsMoorePenroseInverse Mplus.toEuclideanLin := by
    simpa only [Mplus, LinearEquiv.apply_symm_apply] using
      M.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse
  have hsymm : (Mplus * M)ᵀ = Mplus * M := by
    apply Matrix.toEuclideanLin.injective; apply LinearMap.ext; intro x
    refine ext_inner_right ℝ fun y ↦ ?_
    rw [inner_transpose_toEuclideanLin_left, mul_toEuclideanLin_apply, mul_toEuclideanLin_apply]
    simpa [LinearMap.comp_apply] using (hMP.isSymmetric_comp' x y).symm
  have hcomp : Mplus * M * Mplus = Mplus := by
    apply Matrix.toEuclideanLin.injective; rw [toEuclideanLin_mul, toEuclideanLin_mul]
    exact hMP.comp_comp_self'
  have hself : M * Mplus * M = M := by
    apply Matrix.toEuclideanLin.injective; rw [toEuclideanLin_mul, toEuclideanLin_mul]
    exact hMP.comp_comp_self
  apply Matrix.toEuclideanLin.injective
  change (Mplus * M).toEuclideanLin = (colProj Mᴴ).toEuclideanLin
  have hM : Mᴴ = Mᵀ := rfl; rw [hM, toEuclideanLin_colProj]
  apply LinearMap.ext; intro x; symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · rw [show Mplus * M = Mᵀ * (Mplus * M * Mplus)ᵀ by
      rw [← Matrix.transpose_mul, hcomp, hsymm], mul_toEuclideanLin_apply]
    exact ⟨_, rfl⟩
  · rintro _ ⟨u, rfl⟩
    rw [real_inner_comm, inner_transpose_toEuclideanLin_left, map_sub, ← mul_toEuclideanLin_apply,
      ← Matrix.mul_assoc M Mplus M, hself, sub_self, inner_zero_right]

private lemma rowProj_mul_eq_zero_of_mul_eq_zero {m n p : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {L : Matrix m n ℝ} {K : Matrix n p ℝ} (hLK : L * K = 0) :
    rowProj L * K = 0 ∧ (1 - rowProj L) * K = K := by
  have h1 : rowProj L * K = 0 := by
    ext i j
    let v : Matrix n (Fin 1) ℝ := Matrix.of fun a _ ↦ K a j
    have hLv : L * v = 0 := by
      ext a _; simpa [v, Matrix.mul_apply] using congr_fun (congr_fun hLK a) j
    have hv : rowProj L * v = 0 := by
      apply Matrix.toEuclideanLin.injective; apply LinearMap.ext; intro w
      have hmem : v.toEuclideanLin w ∈ (LinearMap.range Lᵀ.toEuclideanLin)ᗮ := by
        rintro _ ⟨u, rfl⟩
        rw [inner_transpose_toEuclideanLin_left, ← mul_toEuclideanLin_apply, hLv, map_zero,
          LinearMap.zero_apply, inner_zero_right]
      rw [mul_toEuclideanLin_apply, map_zero]
      change ((colProj Lᴴ).toEuclideanLin (v.toEuclideanLin w)) = 0
      have hL : Lᴴ = Lᵀ := rfl; rw [hL, toEuclideanLin_colProj]
      have h0 : ((LinearMap.range Lᵀ.toEuclideanLin).starProjection (v.toEuclideanLin w) :
          EuclideanSpace ℝ n) = 0 :=
        Submodule.eq_starProjection_of_mem_of_inner_eq_zero
          (LinearMap.range Lᵀ.toEuclideanLin).zero_mem
          fun z hz ↦ by rw [sub_zero, real_inner_comm]; exact hmem z hz
      exact congrArg (fun z : EuclideanSpace ℝ n ↦ (z : EuclideanSpace ℝ n)) h0
    simpa [v, Matrix.mul_apply] using congr_fun (congr_fun hv i) 0
  exact ⟨h1, by rw [Matrix.sub_mul, Matrix.one_mul, h1, sub_zero]⟩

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

/-! ### 2. Quadratic Bound on Normal Projection onto Tucker Tangent Space -/

section TangentCurvature

private lemma frobeniusNorm_modeUnfold_perp_curv_le {d : ℕ} {n : Fin d → ℕ}
    {T_hat_eval T_star X : ((j : Fin d) → Fin (n j)) → ℝ} (k : Fin d)
    {P_perp : Matrix (Fin (n k)) (Fin (n k)) ℝ} (hPp : spectralNorm P_perp ≤ 1)
    {R_mat : Matrix ((j : {j : Fin d // j ≠ k}) → Fin (n j))
      ((j : {j : Fin d // j ≠ k}) → Fin (n j)) ℝ} (hR : spectralNorm R_mat ≤ 1)
    (habs : P_perp * (1 - colProj (modeUnfold k T_hat_eval)) = P_perp)
    (hR_abs : (1 - rowProj (modeUnfold k T_hat_eval)) * R_mat = R_mat)
    (hunf : modeUnfold k X = P_perp * modeUnfold k T_star * R_mat)
    (hpos : 0 < (modeUnfold k T_star).rank)
    {σ_min : ℝ} (hσ : 0 < σ_min) (hmin : σ_min ≤ (modeUnfold k T_star).minPosSingularValue) :
    frobeniusNorm X ≤ frobeniusNorm (T_star - T_hat_eval) ^ 2 / σ_min := by
  set A_k := modeUnfold k T_star; set L_k := modeUnfold k T_hat_eval
  have hunf' : modeUnfold k X = P_perp * (A_k - lowRankTangentProj L_k A_k) * R_mat := by
    calc modeUnfold k X = (P_perp * (1 - colProj L_k)) * A_k * ((1 - rowProj L_k) * R_mat) := by
          rw [hunf, habs, hR_abs]
      _ = P_perp * (A_k - lowRankTangentProj L_k A_k) * R_mat := by
          simp only [Matrix.mul_assoc, sub_lowRankTangentProj_eq]
  have hcurv := matrixFrobNorm_sub_lowRankTangentProj_le_sq_div_minPosSingularValue L_k hpos
  have hLA : matrixFrobNorm (L_k - A_k) = frobeniusNorm (T_star - T_hat_eval) := by
    rw [show L_k - A_k = modeUnfold k (T_hat_eval - T_star) by ext i rest; simp [L_k, A_k],
      matrixFrobNorm_modeUnfold, ← neg_sub T_star T_hat_eval, frobeniusNorm_neg]
  calc frobeniusNorm X
      = matrixFrobNorm (modeUnfold k X) := (matrixFrobNorm_modeUnfold k X).symm
    _ ≤ spectralNorm P_perp * matrixFrobNorm (A_k - lowRankTangentProj L_k A_k) *
          spectralNorm R_mat := by rw [hunf']; exact matrixFrobNorm_mul_three_le _ _ _
    _ ≤ 1 * (matrixFrobNorm (L_k - A_k) ^ 2 / A_k.minPosSingularValue) * 1 :=
        mul_le_mul (mul_le_mul hPp hcurv (matrixFrobNorm_nonneg _) zero_le_one) hR
          (spectralNorm_nonneg _) (mul_nonneg zero_le_one (div_nonneg (sq_nonneg _)
            A_k.minPosSingularValue_nonneg))
    _ ≤ frobeniusNorm (T_star - T_hat_eval) ^ 2 / σ_min := by
        rw [one_mul, mul_one, hLA]; exact div_le_div_of_nonneg_left (sq_nonneg _) hσ hmin

private lemma tuckerTangentProj_perp_term_le {d : ℕ} {n r : Fin d → ℕ}
    (T_hat : TuckerDecomp d n r ℝ) (hT_hat : T_hat.IsOrthogonal)
    {T_star : ((k : Fin d) → Fin (n k)) → ℝ} {σ_min : ℝ} (hσ : 0 < σ_min)
    (h_rank : ∀ k : Fin d, (modeUnfold k T_star).rank ≤ r k)
    (h_sv : ∀ k : Fin d, σ_min ≤ (modeUnfold k T_star).singularValue (r k - 1))
    {S : Finset (Fin d)} (hS : S.Nonempty) :
    let P : (k : Fin d) → Matrix (Fin (n k)) (Fin (n k)) ℝ :=
      fun k ↦ T_hat.factors k * (T_hat.factors k)ᵀ
    let P_perp : (k : Fin d) → Matrix (Fin (n k)) (Fin (n k)) ℝ := fun k ↦ 1 - P k
    let term := multilinearContract (fun k ↦ if k ∈ S then P_perp k else P k) T_star
    frobeniusNorm (term - tuckerTangentProj T_hat term) ≤
      frobeniusNorm (T_star - T_hat.eval) ^ 2 / σ_min := by
  intro P P_perp term
  have hP_symm : ∀ k : Fin d, (P k)ᵀ = P k := fun k ↦ by simp [P, Matrix.transpose_mul]
  have hPp_symm : ∀ k : Fin d, (P_perp k)ᵀ = P_perp k := fun k ↦ by
    simp [P_perp, Matrix.transpose_sub, hP_symm k]
  have hP_norm : ∀ k : Fin d, spectralNorm (P k) ≤ 1 :=
    fun k ↦ (hT_hat k).spectralNorm_mul_transpose_self_le_one
  have hPp_norm : ∀ k : Fin d, spectralNorm (P_perp k) ≤ 1 :=
    fun k ↦ (hT_hat k).spectralNorm_one_sub_mul_transpose_self_le_one
  have hPp_U : ∀ k : Fin d, P_perp k * T_hat.factors k = 0 := fun k ↦ by
    rw [show P_perp k = 1 - T_hat.factors k * (T_hat.factors k)ᵀ from rfl, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_assoc, isOrthonormalCols_iff.mp (hT_hat k), Matrix.mul_one,
      sub_self]
  rcases Nat.eq_or_lt_of_le (Finset.one_le_card.mpr hS) with hcard1 | hcard2
  · obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp hcard1.symm
    have hterm_eq : term = multilinearContract (Function.update P k (P_perp k)) T_star :=
      congrArg (fun M ↦ multilinearContract M T_star) (funext fun j ↦ by
        by_cases hjk : j = k
        · subst hjk; simp
        · simp [hjk])
    let Rest := (j : {j : Fin d // j ≠ k}) → Fin (n j)
    let U_rest : Matrix Rest ((j : {j : Fin d // j ≠ k}) → Fin (r j)) ℝ :=
      modeKronOp (fun j ↦ T_hat.factors j.1)
    let P_rest : Matrix Rest Rest ℝ := modeKronOp (fun j ↦ P j.1)
    have hU_rest : U_rest.IsOrthonormalCols := IsOrthonormalCols.modeKronOp fun j ↦ hT_hat j.1
    have hPrest_eq : P_rest = U_rest * U_restᵀ := by rw [modeKronOp_transpose, modeKronOp_mul]
    have hPrest_symm : P_restᵀ = P_rest := by
      rw [modeKronOp_transpose]; exact congrArg modeKronOp (funext fun j ↦ hP_symm j.1)
    let L_k := modeUnfold k T_hat.eval; let M_k := modeUnfold k T_hat.core * U_restᵀ
    have hLk_eq : L_k = T_hat.factors k * M_k := by
      dsimp only [L_k, M_k]
      rw [TuckerDecomp.eval_def, modeUnfold_multilinearContract, Matrix.mul_assoc]
    have hLkT_eq : L_kᵀ = U_rest * ((modeUnfold k T_hat.core)ᵀ * (T_hat.factors k)ᵀ) := by
      rw [hLk_eq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.mul_assoc]
    let M_kplus : Matrix Rest (Fin (r k)) ℝ :=
      (toEuclideanLin (n := Fin (r k)) (m := Rest) (𝕜 := ℝ)).symm
        M_k.toEuclideanLin.moorePenroseInverse
    let W := P_perp k * modeUnfold k T_star * M_kplus
    have hW_orth : Wᵀ * T_hat.factors k = 0 := by
      rw [show W = P_perp k * (modeUnfold k T_star * M_kplus) by simp only [W, Matrix.mul_assoc],
        Matrix.transpose_mul, Matrix.mul_assoc, hPp_symm k, hPp_U k, Matrix.mul_zero]
    let Y := singleModeCoreReplace T_hat k W
    have hY_mem : Y ∈ tuckerTangentSubspace T_hat :=
      tuckerModeTangentSubspace_le_tuckerTangentSubspace T_hat k
        (singleModeCoreReplace_mem_tuckerModeTangentSubspace T_hat hW_orth)
    have hY_unf : modeUnfold k Y = P_perp k * modeUnfold k T_star * rowProj L_k := by
      rw [modeUnfold_singleModeCoreReplace_self, Matrix.mul_assoc W]
      change W * M_k = _
      rw [show W * M_k = P_perp k * modeUnfold k T_star * (M_kplus * M_k) by
          simp only [W, Matrix.mul_assoc],
        moorePenroseInverse_mul_self_eq_rowProj M_k,
        ← rowProj_eq_of_isOrthonormalCols_mul (hT_hat k) M_k, ← hLk_eq]
    have hterm_unf : modeUnfold k term = P_perp k * modeUnfold k T_star * P_rest := by
      rw [hterm_eq, modeUnfold_multilinearContract, Function.update_self,
        show (fun j : {j : Fin d // j ≠ k} ↦ Function.update P k (P_perp k) j.1) =
          fun j : {j : Fin d // j ≠ k} ↦ P j.1 from
            funext fun j ↦ Function.update_of_ne j.2 (P_perp k) P, ← hPrest_symm]
    have hunf_diff : modeUnfold k (term - Y) =
        P_perp k * modeUnfold k T_star * (P_rest - rowProj L_k) := by
      have hsub : modeUnfold k (term - Y) = modeUnfold k term - modeUnfold k Y := by
        ext i rest; simp
      rw [hsub, hterm_unf, hY_unf, ← Matrix.mul_sub]
    have hrow_diff : (1 - rowProj L_k) * (P_rest - rowProj L_k) = P_rest - rowProj L_k := by
      have habs : rowProj L_k * P_rest = rowProj L_k := by
        change colProj L_kᴴ * P_rest = colProj L_kᴴ
        rw [show L_kᴴ = L_kᵀ from rfl, hPrest_eq]
        exact (proj_mul_colProj_eq_of_eq_mul hU_rest hLkT_eq).2
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, habs, rowProj_mul_self]; abel
    have hspec := rank_and_minPosSingularValue_of_sv_ge hσ (h_rank k) (h_sv k)
    exact (frobeniusNorm_sub_tuckerTangentProj_le T_hat term hY_mem).trans
      (frobeniusNorm_modeUnfold_perp_curv_le k (hPp_norm k)
        (hPrest_eq ▸ spectralNorm_proj_sub_colProj_le_one hU_rest hLkT_eq)
        (one_sub_proj_mul_one_sub_colProj (hT_hat k) hLk_eq) hrow_diff hunf_diff hspec.2.2.1 hσ
        hspec.2.2.2)
  · obtain ⟨k₁, hk₁, k₂, hk₂, hk12⟩ := Finset.one_lt_card.mp hcard2
    let Rest := (j : {j : Fin d // j ≠ k₁}) → Fin (n j)
    let U_rest : Matrix Rest ((j : {j : Fin d // j ≠ k₁}) → Fin (r j)) ℝ :=
      modeKronOp (fun j ↦ T_hat.factors j.1)
    let Q_sub : (j : {j : Fin d // j ≠ k₁}) → Matrix (Fin (n j.1)) (Fin (n j.1)) ℝ :=
      fun j ↦ if j.1 ∈ S then P_perp j.1 else P j.1
    let K_S : Matrix Rest Rest ℝ := modeKronOp Q_sub
    have hKS_symm : K_Sᵀ = K_S := by
      rw [modeKronOp_transpose]; refine congrArg modeKronOp (funext fun j ↦ ?_)
      dsimp only [Q_sub]; split_ifs <;> [exact hPp_symm j.1; exact hP_symm j.1]
    have hKS_norm : spectralNorm K_S ≤ 1 := by
      refine spectralNorm_modeKronOp_le_one fun j ↦ ?_
      dsimp only [Q_sub]; split_ifs <;> [exact hPp_norm j.1; exact hP_norm j.1]
    have hUrest_KS : U_restᵀ * K_S = 0 := by
      rw [modeKronOp_transpose, modeKronOp_mul]; ext a b; rw [modeKronOp_apply, Matrix.zero_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨k₂, hk12.symm⟩ : {j : Fin d // j ≠ k₁})) ?_
      simp only [Q_sub, hk₂, ↓reduceIte]
      have hzero : (T_hat.factors k₂)ᵀ * P_perp k₂ = 0 := by
        simpa [Matrix.transpose_mul, hPp_symm k₂] using congrArg transpose (hPp_U k₂)
      rw [hzero, Matrix.zero_apply]
    let L_k := modeUnfold k₁ T_hat.eval
    have hLk_eq : L_k = T_hat.factors k₁ * (modeUnfold k₁ T_hat.core * U_restᵀ) := by
      dsimp only [L_k]; rw [TuckerDecomp.eval_def, modeUnfold_multilinearContract, Matrix.mul_assoc]
    have hLK_zero : L_k * K_S = 0 := by
      rw [hLk_eq, Matrix.mul_assoc, Matrix.mul_assoc, hUrest_KS, Matrix.mul_zero, Matrix.mul_zero]
    have hunf_term : modeUnfold k₁ term = P_perp k₁ * modeUnfold k₁ T_star * K_S := by
      rw [show term = multilinearContract (fun k ↦ if k ∈ S then P_perp k else P k) T_star from rfl,
        modeUnfold_multilinearContract, ite_eq_left_iff.mpr fun h ↦ False.elim (h hk₁), hKS_symm]
    have hspec := rank_and_minPosSingularValue_of_sv_ge hσ (h_rank k₁) (h_sv k₁)
    refine (frobeniusNorm_sub_tuckerTangentProj_le T_hat term (Submodule.zero_mem _)).trans ?_
    rw [sub_zero]
    exact frobeniusNorm_modeUnfold_perp_curv_le k₁ (hPp_norm k₁) hKS_norm
      (one_sub_proj_mul_one_sub_colProj (hT_hat k₁) hLk_eq)
      (rowProj_mul_eq_zero_of_mul_eq_zero hLK_zero).2 hunf_term hspec.2.2.1 hσ hspec.2.2.2

/-- **Quadratic curvature bound for Tucker tangent-space normal projection**: if `T_hat` is an
orthogonal Tucker decomposition of multilinear rank `r`, `T_star` has mode-`k` unfolding ranks
at most `r k`, and every `r k`-th mode singular value of `T_star` is at least `σ_min > 0`, then
`frobeniusNorm (T_star - tuckerTangentProj T_hat T_star) ≤
  ((2 ^ d - 1 : ℕ) : ℝ) / σ_min * frobeniusNorm (T_star - T_hat.eval) ^ 2`. -/
theorem frobeniusNorm_sub_tuckerTangentProj_le_sq_div
    {d : ℕ} {n r : Fin d → ℕ} (T_hat : TuckerDecomp d n r ℝ)
    (hT_hat : T_hat.IsOrthogonal)
    {T_star : ((k : Fin d) → Fin (n k)) → ℝ}
    {σ_min : ℝ} (hσ : 0 < σ_min)
    (h_rank : ∀ k : Fin d, (modeUnfold k T_star).rank ≤ r k)
    (h_sv : ∀ k : Fin d, σ_min ≤ (modeUnfold k T_star).singularValue (r k - 1)) :
    frobeniusNorm (T_star - tuckerTangentProj T_hat T_star) ≤
      (((2 ^ d - 1 : ℕ) : ℝ) / σ_min) * frobeniusNorm (T_star - T_hat.eval) ^ 2 := by
  let P : (k : Fin d) → Matrix (Fin (n k)) (Fin (n k)) ℝ :=
    fun k ↦ T_hat.factors k * (T_hat.factors k)ᵀ
  let P_perp : (k : Fin d) → Matrix (Fin (n k)) (Fin (n k)) ℝ := fun k ↦ 1 - P k
  let term : Finset (Fin d) → ((k : Fin d) → Fin (n k)) → ℝ :=
    fun S ↦ multilinearContract (fun k ↦ if k ∈ S then P_perp k else P k) T_star
  have hTstar_exp : T_star = ∑ S : Finset (Fin d), term S := by
    have h1 : (fun k : Fin d ↦ (1 : Matrix (Fin (n k)) (Fin (n k)) ℝ)) =
        fun k ↦ P k + P_perp k := funext fun k ↦ (add_sub_cancel (P k) 1).symm
    conv_lhs => rw [← multilinearContract_one T_star, h1]
    exact multilinearContract_add_modes P P_perp T_star
  have h_empty_mem : term ∅ ∈ tuckerTangentSubspace T_hat := by
    have h_eq : term ∅ =
        multilinearContract T_hat.factors
          (multilinearContract (fun k ↦ (T_hat.factors k)ᵀ) T_star) := by
      simp only [term, Finset.notMem_empty, ↓reduceIte, multilinearContract_multilinearContract]
      rfl
    rw [h_eq]
    exact tuckerCoreSubspace_le_tuckerTangentSubspace T_hat
      (multilinearContract_mem_tuckerCoreSubspace T_hat _)
  have hdiff_eq : T_star - tuckerTangentProj T_hat T_star =
      ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin d)), (term S -
        tuckerTangentProj T_hat (term S)) := by
    rw [hTstar_exp, ← Finset.add_sum_erase Finset.univ term (Finset.mem_univ ∅),
      map_add, map_sum, (tuckerTangentProj_eq_self_iff T_hat (term ∅)).mpr h_empty_mem,
      add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  have hcard : (Finset.univ.erase (∅ : Finset (Fin d))).card = 2 ^ d - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ ∅), Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin]
  calc frobeniusNorm (T_star - tuckerTangentProj T_hat T_star)
      = frobeniusNorm (∑ S ∈ Finset.univ.erase (∅ : Finset (Fin d)),
          (term S - tuckerTangentProj T_hat (term S))) := by rw [hdiff_eq]
    _ ≤ ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin d)),
          frobeniusNorm (term S - tuckerTangentProj T_hat (term S)) := frobeniusNorm_sum_le _ _
    _ ≤ ∑ _S ∈ Finset.univ.erase (∅ : Finset (Fin d)),
          frobeniusNorm (T_star - T_hat.eval) ^ 2 / σ_min :=
        Finset.sum_le_sum fun S hS ↦ tuckerTangentProj_perp_term_le T_hat hT_hat hσ h_rank h_sv
          (Finset.nonempty_of_ne_empty (Finset.ne_of_mem_erase hS))
    _ = (((2 ^ d - 1 : ℕ) : ℝ) / σ_min) * frobeniusNorm (T_star - T_hat.eval) ^ 2 := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]; ring

/-- **Quadratic Tucker tangent-space normal projection bound at truncated HOSVD**: if `T_hat`
has mode-`k` unfolding ranks at most `r k`, `T_star` has mode-`k` unfolding ranks at most `r k`,
and every `r k`-th mode singular value of `T_star` is at least `σ_min > 0`, then
`frobeniusNorm (T_star - tuckerTangentProj (hosvd T_hat r) T_star) ≤
  ((2 ^ d - 1 : ℕ) : ℝ) / σ_min * frobeniusNorm (T_star - T_hat) ^ 2`. -/
theorem frobeniusNorm_sub_tuckerTangentProj_hosvd_le
    {d : ℕ} {n r : Fin d → ℕ}
    (T_hat : ((k : Fin d) → Fin (n k)) → ℝ)
    (hT_hat_rank : ∀ k : Fin d, (modeUnfold k T_hat).rank ≤ r k)
    {T_star : ((k : Fin d) → Fin (n k)) → ℝ}
    {σ_min : ℝ} (hσ : 0 < σ_min)
    (h_rank : ∀ k : Fin d, (modeUnfold k T_star).rank ≤ r k)
    (h_sv : ∀ k : Fin d, σ_min ≤ (modeUnfold k T_star).singularValue (r k - 1)) :
    frobeniusNorm (T_star - tuckerTangentProj (hosvd T_hat r) T_star) ≤
      (((2 ^ d - 1 : ℕ) : ℝ) / σ_min) * frobeniusNorm (T_star - T_hat) ^ 2 := by
  have heval : (hosvd T_hat r).eval = T_hat := by
    have hsq := sq_frobeniusNorm_sub_hosvd_eval_le_mul_of_rank_le T_hat hT_hat_rank
    rw [sub_self, frobeniusNorm_zero, zero_pow two_ne_zero, mul_zero] at hsq
    exact (sub_eq_zero.mp ((frobeniusNorm_eq_zero _).mp (le_antisymm
      (by nlinarith [sq_nonneg (frobeniusNorm (T_hat - (hosvd T_hat r).eval))])
      (frobeniusNorm_nonneg _)))).symm
  have hrk' : ∀ k : Fin d, (modeUnfold k T_star).rank ≤ min (r k) (n k) := fun k ↦
    le_min (h_rank k)
      (by simpa only [Fintype.card_fin] using (modeUnfold k T_star).rank_le_card_height)
  have hsv' : ∀ k : Fin d,
      σ_min ≤ (modeUnfold k T_star).singularValue (min (r k) (n k) - 1) := fun k ↦
    (h_sv k).trans ((modeUnfold k T_star).singularValue_antitone
      (Nat.sub_le_sub_right (Nat.min_le_left _ _) 1))
  simpa only [heval] using
    frobeniusNorm_sub_tuckerTangentProj_le_sq_div (hosvd T_hat r) (isOrthogonal_hosvd T_hat r)
      hσ hrk' hsv'

end TangentCurvature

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

/-- Concrete `2 × 2` rank-`(1, 1)` witness for
`Matrix.frobeniusNorm_sub_tuckerTangentProj_le_sq_div`: for `T_star = e₀ ⊗ e₀` (`σ_min = 1`) and
an orthogonal rotated rank-`(1, 1)` Tucker approximation `T_hat` with `T_hat.eval ≠ T_star`,
the quadratic normal-projection curvature bound holds on nontrivial tensors. -/
theorem exists_tuckerTangentProj_quad_bound_fin_two :
    ∃ (T_hat : TuckerDecomp 2 ![2, 2] ![1, 1] ℝ)
      (T_star : ((k : Fin 2) → Fin (![2, 2] k)) → ℝ),
      T_hat.IsOrthogonal ∧ T_star ≠ 0 ∧ T_hat.eval ≠ T_star ∧
      (∀ k : Fin 2, (modeUnfold k T_star).rank ≤ ![1, 1] k) ∧
      (∀ k : Fin 2, (1 : ℝ) ≤ (modeUnfold k T_star).singularValue (![1, 1] k - 1)) ∧
      frobeniusNorm (T_star - tuckerTangentProj T_hat T_star) ≤
        (((2 ^ 2 - 1 : ℕ) : ℝ) / 1) * frobeniusNorm (T_star - T_hat.eval) ^ 2 := by
  let T_star : ((k : Fin 2) → Fin (![2, 2] k)) → ℝ := outerProd finTwoBasisVec
  let u_hat : (k : Fin 2) → Matrix (Fin (![2, 2] k)) (Fin (![1, 1] k)) ℝ :=
    fun _ ↦ Matrix.of fun i _ ↦ if (i : ℕ) = 0 then (3 : ℝ) / 5 else 4 / 5
  let T_hat : TuckerDecomp 2 ![2, 2] ![1, 1] ℝ := ⟨fun _ ↦ 1, u_hat⟩
  have hOrth : T_hat.IsOrthogonal := fun k ↦ by
    rw [isOrthonormalCols_iff]
    fin_cases k
    · ext i j; fin_cases i; fin_cases j
      rw [Matrix.mul_apply]; dsimp only [T_hat, u_hat]
      simp only [Matrix.transpose_apply, Matrix.of_apply]
      erw [Fin.sum_univ_two]; norm_num
    · ext i j; fin_cases i; fin_cases j
      rw [Matrix.mul_apply]; dsimp only [T_hat, u_hat]
      simp only [Matrix.transpose_apply, Matrix.of_apply]
      erw [Fin.sum_univ_two]; norm_num
  let idx0 : (k : Fin 2) → Fin (![2, 2] k) := fun k ↦ ⟨0, by fin_cases k <;> decide⟩
  let idx1 : (k : Fin 2) → Fin (![2, 2] k) := fun k ↦ ⟨1, by fin_cases k <;> decide⟩
  have hStar : T_star ≠ 0 := fun h ↦ by
    have h0 := congr_fun h idx0
    simp [T_star, outerProd_apply, finTwoBasisVec, idx0] at h0
  have hNe : T_hat.eval ≠ T_star := fun h ↦ by
    have h1 := congr_fun h idx1
    let c0 : (k : Fin 2) → Fin (![1, 1] k) := fun k ↦ ⟨0, by fin_cases k <;> decide⟩
    have huniq : ∀ f : ((k : Fin 2) → Fin (![1, 1] k)) → ℝ, (∑ idx, f idx) = f c0 := fun f ↦
      Finset.sum_eq_single c0
        (fun idx _ hne ↦ False.elim (hne (funext fun k ↦ Fin.ext (by
          fin_cases k
          · have hlt : (idx 0 : ℕ) < 1 := (idx 0).isLt; simp [c0]; omega
          · have hlt : (idx 1 : ℕ) < 1 := (idx 1).isLt; simp [c0]; omega))))
        (fun hc ↦ False.elim (hc (Finset.mem_univ c0)))
    simp only [T_hat, TuckerDecomp.eval_apply, Fin.prod_univ_two, huniq, u_hat, Matrix.of_apply,
      T_star, outerProd_apply, finTwoBasisVec, idx1] at h1
    norm_num at h1
  obtain ⟨hRk, hSv⟩ := fin_two_e0_modeUnfold_rank_and_sv T_star rfl
  exact ⟨T_hat, T_star, hOrth, hStar, hNe, hRk, hSv,
    frobeniusNorm_sub_tuckerTangentProj_le_sq_div T_hat hOrth zero_lt_one hRk hSv⟩

end Witnesses

end Matrix
